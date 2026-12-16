import LeanDarkEnergy.ObserverInterface

/-! Characteristic decomposition of the loaded axial equation.
The unit diagonal is an algebraic factorization. The Courant defect stays
in the identity. It is not an assumption of unit physical speed. -/
namespace LeanDarkEnergy.Station
open LeanDarkEnergy.Line LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.PopulationBound LeanDarkEnergy.SpatialRelease
noncomputable section
set_option maxHeartbeats 1800000

abbrev WaveHistory := ℕ → State ℤ × State ℤ
def rayH (q : State ℤ) (i : ℤ) := helix (q.chi i)
def lapH (q : State ℤ) (i : ℤ) := rayH q (i+1) - 2*rayH q i + rayH q (i-1)
def wedgeH (q : State ℤ) (i : ℤ) :=
  helix (fun j => -((2 / chi0 ^ 2 : ℝ) : ℂ) *
    standardCross (c3Conj (q.psi i)) (areaResponse axial q i) j)
def defect (dt : ℝ) (q : State ℤ) (i : ℤ) :=
  (12*(dt:ℂ)^2-1) * lapH q i + (dt:ℂ)^2 *
    (wedgeH q i - (loadTerm q i : ℂ)*rayH q i)
def slip (x : WaveHistory) (t : ℕ) (i : ℤ) :=
  rayH (x t).2 i - rayH (x t).1 (i-1)

theorem axialStencil (q : State ℤ) (i : ℤ) (j : Fin 3) :
    chiSpringResponse axial q i j =
    -6 * (q.chi (i+1) j - 2*q.chi i j + q.chi (i-1) j) := by
  norm_num [chiSpringResponse,c19Response,axial,c19Coord,c19Weight,Fin.sum_univ_succ,sub_eq_add_neg]
  ring

theorem rayStep (x : WaveHistory) (dt : ℝ) (live : Clump.Free axial dt x)
    (t : ℕ) (i : ℤ) :
    slip x (t+1) i = slip x t (i+1) + defect dt (x t).2 i := by
  unfold slip
  rw [live t,add_sub_cancel_right]
  dsimp only
  apply Complex.ext <;>
    simp [defect,wedgeH,lapH,rayH,helix,push,stepVector,chiAcceleration,axialStencil,
      loadTerm,Complex.mul_re,Complex.mul_im,pow_two] <;> ring

/-- Error carried by the opposite characteristic plus the full native forcing. -/
def correction (x : WaveHistory) (dt : ℝ) (a n : ℕ) (j : ℤ) :=
  slip x a (j+n) + ∑ k ∈ Finset.range n, defect dt (x (a+k)).2 (j+n-1-k)

theorem slipSum (x : WaveHistory) (dt : ℝ) (live : Clump.Free axial dt x)
    (a n : ℕ) (j : ℤ) :
    slip x (a+n) j = correction x dt a n j := by
  induction n generalizing j with
  | zero => simp [correction]
  | succ n ih =>
    rw [← Nat.add_assoc,rayStep x dt live,ih]
    unfold correction
    rw [Finset.sum_range_succ]
    push_cast
    rw [show j + ((n:ℤ) + 1) = j+1+n by ring,
        show j+1+(n:ℤ)-1-n = j by ring,add_assoc]

def scatter (x : WaveHistory) (dt : ℝ) (a n : ℕ) (i : ℤ) :=
  ∑ k ∈ Finset.range n, correction x dt a (k+1) (i+k+1)

/-- Exact propagation over arbitrary symbolic separation. No assumption
that a bare signal survives the two live fields without distortion. -/
theorem rayTransfer (x : WaveHistory) (dt : ℝ) (live : Clump.Free axial dt x)
    (a n : ℕ) (i : ℤ) :
    rayH (x (a+n)).2 (i+n) = rayH (x a).2 i + scatter x dt a n i := by
  induction n with
  | zero => simp [scatter]
  | succ n ih =>
    have p := slipSum x dt live a (n+1) (i+n+1)
    unfold slip at p
    rw [add_sub_cancel_right,← Nat.add_assoc,live (a+n)] at p
    dsimp only at p
    unfold scatter at *
    rw [Finset.sum_range_succ,← add_assoc (rayH (x a).2 i),← ih,← Nat.add_assoc,live (a+n)]
    push_cast
    rw [← add_assoc i]
    exact (sub_eq_iff_eq_add'.mp p)

def productAt (x : WaveHistory) (t : ℕ) (j : ℤ) :=
  star (rayH (x (t+1)).2 j) * rayH (x t).2 j

def distortion (x : WaveHistory) (dt : ℝ) (a n : ℕ) (i : ℤ) :=
  star (rayH (x (a+1)).2 i) * scatter x dt a n i +
  star (scatter x dt (a+1) n i) * (rayH (x a).2 i + scatter x dt a n i)

theorem receivedProduct (x : WaveHistory) (dt : ℝ) (live : Clump.Free axial dt x)
    (a n : ℕ) (i : ℤ) :
    productAt x (a+n) (i+n) = productAt x a i + distortion x dt a n i := by
  unfold productAt distortion
  rw [show a+n+1 = a+1+n by omega,rayTransfer x dt live (a+1),rayTransfer x dt live a,star_add]
  ring

theorem receivedLine (x : WaveHistory) (dt : ℝ) (live : Clump.Free axial dt x)
    (a n : ℕ) (i : ℤ) :
    (record axial (i+n) x (a+n)).line =
    (productAt x a i + distortion x dt a n i).arg := by
  rw [← receivedProduct x dt live]
  rfl

/-- The purely co-moving case preserves the optical phase. A simultaneous
comparison of identical emissions on equal receiving clocks then has zero shift. -/
theorem undistorted (x : WaveHistory) (dt : ℝ) (live : Clump.Free axial dt x)
    (a n : ℕ) (i : ℤ)
    (h : scatter x dt a n i = 0) (k : scatter x dt (a+1) n i = 0) :
    (record axial (i+n) x (a+n)).line = (record axial i x a).line := by
  rw [receivedLine x dt live,distortion,h,k]
  simp only [mul_zero,star_zero,zero_mul,add_zero]
  rfl

end
end LeanDarkEnergy.Station
