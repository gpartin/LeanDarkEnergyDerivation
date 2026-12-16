import LeanDarkEnergy.PsiPhaseCurrent
import LeanDarkEnergy.BlochCarrierReduction

/-! P1.1. Storage at the owning site, transfer across cuts and the
local and bond contributions to the chi equation. All sums use the
production enumeration. No matter or cosmology identification. -/
namespace LeanDarkEnergy.TransportSplit

open LeanDarkEnergy.V37Substrate LeanDarkEnergy.PsiPhaseCurrent
open LeanDarkEnergy.EnergyTransfer LeanDarkEnergy.GeometryAudit
open LeanDarkEnergy.BlochCarrierReduction
noncomputable section
variable {S : Type}

/-- True selects faces, false selects edges. -/
def weight (faces : Bool) (d : C19Neighbor) : ℝ :=
  if decide (d.val < 6) = faces then c19Weight d else 0

theorem split_weight (d : C19Neighbor) :
    weight true d + weight false d = c19Weight d := by
  by_cases h : d.val < 6 <;> simp [weight,h]

theorem reverse_weight (f : Bool) (d : C19Neighbor) :
    weight f (c19Reverse d) = weight f d := by
  fin_cases d <;> rfl

theorem no_center_direction (d : C19Neighbor) :
    ∃ j : Fin 3, c19Coord j d ≠ 0 := by
  revert d
  decide

theorem self_current_zero (w : ℝ) (v : C3) : phaseInflow w v v = 0 := by
  simp [phaseInflow, imagPair_self]

/-- A uniform phase advance can store charge even at zero spatial flux. -/
theorem rotor_link (v : C3) (r s : ℝ) :
    phaseChargeLink v (fun j => ((r : ℂ) + (s : ℂ)*Complex.I)*v j) =
    s * density v := by
  unfold phaseChargeLink imagPair density
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
  ring

def bond (f : Bool) (g : C19Lattice S) (q : State S) (e : C19Edge S) : ℝ :=
  let j := g.neighbor e.1 e.2
  phaseInflow (weight f e.2) (area (q.chi e.1) (q.psi e.1)) (area (q.chi j) (q.psi j))

def net (f : Bool) (g : C19Lattice S) (q : State S) (i : S) : ℝ :=
  ∑ d : C19Neighbor, bond f g q (i,d)

theorem total_inflow (g : C19Lattice S) (q : State S) (i : S) :
    phaseInflowAt g q i = net true g q i + net false g q i := by
  unfold net phaseInflowAt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp only [bond, phaseInflow]
  rw [← split_weight d]
  ring

theorem split_continuity (g : C19Lattice S) (q : State S) (i : S)
    (dt : ℝ) (prev next : C3)
    (h : imagPair (q.psi i) (secondDifferenceC3 prev (q.psi i) next) =
      dt^2 * phaseInflowAt g q i) :
    phaseChargeLink (q.psi i) next - phaseChargeLink prev (q.psi i) =
      dt^2 * (net true g q i + net false g q i) := by
  rw [← total_inflow]
  exact local_centered_phase_continuity _ _ _ _ _ h

theorem reverse_bond (f : Bool) (g : C19Lattice S) (q : State S) (e : C19Edge S) :
    bond f g q (reverseEdge g e) = -bond f g q e := by
  rcases e with ⟨i,d⟩
  simp only [bond,reverseEdge,reverse_weight,g.neighbor_reverse]
  exact phase_inflow_antisymmetric _ _ _

theorem orbit_boundary [Fintype S] (f : Bool) (g : C19Lattice S) (q : State S)
    (inside : S → Prop) [DecidablePred inside] :
    (∑ e : C19Edge S, if inside e.1 then bond f g q e else 0) =
    ∑ e : C19Edge S, if inside e.1 ∧ ¬inside (g.neighbor e.1 e.2)
      then bond f g q e else 0 := by
  exact finite_region_current_eq_outward_boundary (reverseEdgeEquiv g)
    (reverse_edge_involution g) (bond f g q) (reverse_bond f g q)
    (fun e => inside e.1)

/-- Sum only the bonds crossing the next plane in the positive direction.
No assumption about cancellation with the other side of a slab. -/
def cut (axis : Fin 3) (f : Bool) (g : C19Lattice S) (q : State S) (i : S) : ℝ :=
  ∑ d : C19Neighbor, if c19Coord axis d = 1 then bond f g q (i,d) else 0

set_option maxHeartbeats 1200000 in
theorem cut_weight (axis : Fin 3) (f : Bool) :
    (∑ d : C19Neighbor, if c19Coord axis d = 1 then weight f d else 0) =
      if f then 2 else 4 := by
  fin_cases axis <;> cases f <;>
    norm_num [Fin.sum_univ_succ, weight, c19Weight, c19Coord]

theorem axial_cut (axis : Fin 3) (f : Bool) (g : C19Lattice S) (q : State S)
    (i : S) (v : C3) (plane : ∀ d, c19Coord axis d = 1 →
      area (q.chi (g.neighbor i d)) (q.psi (g.neighbor i d)) = v) :
    cut axis f g q i =
      (if f then 2 else 4) * phaseInflow 1 (area (q.chi i) (q.psi i)) v := by
  rw [← cut_weight axis f, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : c19Coord axis d = 1
  · simp only [ite_eq_left h, bond, plane d h, phaseInflow]
    ring
  · simp [h]

theorem axial_edge_twice_face (axis : Fin 3) (g : C19Lattice S) (q : State S)
    (i : S) (v : C3) (plane : ∀ d, c19Coord axis d = 1 →
      area (q.chi (g.neighbor i d)) (q.psi (g.neighbor i d)) = v) :
    cut axis false g q i = 2 * cut axis true g q i := by
  rw [axial_cut axis false g q i v plane, axial_cut axis true g q i v plane]
  simp
  ring

theorem uniform_zero_current (g : C19Lattice S) (q : State S) (i : S)
    (same : ∀ j, area (q.chi j) (q.psi j) = area (q.chi i) (q.psi i)) :
    phaseInflowAt g q i = 0 := by
  apply Finset.sum_eq_zero
  intro d _
  rw [same (g.neighbor i d)]
  exact self_current_zero _ _

theorem stored_without_transport (g : C19Lattice S) (q : State S) (i : S)
    (same : ∀ j, area (q.chi j) (q.psi j) = area (q.chi i) (q.psi i))
    (populated : 0 < density (q.psi i)) (r s : ℝ) (hs : s ≠ 0) :
    phaseInflowAt g q i = 0 ∧
    phaseChargeLink (q.psi i) (fun j => ((r : ℂ) + (s : ℂ)*Complex.I)*q.psi i j) ≠ 0 := by
  exact ⟨uniform_zero_current g q i same, by
    rw [rotor_link]
    exact mul_ne_zero hs populated.ne'⟩

def response (f : Bool) (g : C19Lattice S) (v : S → C3) (i : S) : C3 :=
  fun j => ∑ d : C19Neighbor, (weight f d : ℂ) * (v i j - v (g.neighbor i d) j)

theorem response_split (g : C19Lattice S) (v : S → C3) (i : S) :
    c19Response g v i = response true g v i + response false g v i := by
  funext j
  simp only [Pi.add_apply, c19Response, response, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [← split_weight d, Complex.ofReal_add, add_mul]

def localChi (q : State S) (i : S) : C3 :=
  fun j => -((density (q.psi i) + radialCoefficient q i : ℝ) : ℂ) * q.chi i j

def bondChi (f : Bool) (g : C19Lattice S) (q : State S) (i : S) : C3 :=
  fun j => -((2 / chi0^2 : ℝ) : ℂ) *
    standardCross (c3Conj (q.psi i)) (response f g (crossAreaField q) i) j -
    2 * response f g q.chi i j

theorem chi_force_split (g : C19Lattice S) (q : State S) (i : S) :
    chiAcceleration g q i = localChi q i + bondChi true g q i + bondChi false g q i := by
  funext j
  simp only [chiAcceleration, areaResponse, chiSpringResponse, response_split,
    Pi.add_apply, localChi, bondChi]
  fin_cases j <;> simp [standardCross] <;> ring

theorem local_balance (q : State S) (i : S)
    (h : density (q.psi i) + radialCoefficient q i = 0) : localChi q i = 0 := by
  funext j
  simp [localChi,h]

/-- A positive quarter turn on each axis, with negative steps reversed. -/
def turn (n : ℤ) : ℂ := if n = 0 then 1 else if n = 1 then Complex.I else -Complex.I

def quarter (d : C19Neighbor) : ℂ :=
  turn (c19Coord 0 d) * turn (c19Coord 1 d) * turn (c19Coord 2 d)

theorem edge_quarter_real (d : C19Neighbor) (hd : 6 ≤ d.val) :
    (quarter d).im = 0 := by
  fin_cases d <;> norm_num [quarter,turn,c19Coord] at *

theorem positive_face_quarter (axis : Fin 3) (d : C19Neighbor)
    (hd : d.val < 6) (ha : c19Coord axis d = 1) : (quarter d).im = 1 := by
  fin_cases d <;> norm_num [quarter, turn, c19Coord] at *
  all_goals fin_cases axis <;> norm_num at *

/-- Current on an individual bond with the specified three-axis phase. -/
theorem quarter_current (d : C19Neighbor) (v : C3) :
    phaseInflow (c19Weight d) v (fun j => quarter d * v j) =
    2 * c19Weight d / chi0^2 * ((quarter d).im * density v) := by
  have h := rotor_link v (quarter d).re (quarter d).im
  rw [Complex.re_add_im] at h
  rw [phaseInflow, ← h]
  rfl

theorem quarter_edge_zero (d : C19Neighbor) (hd : 6 ≤ d.val) (v : C3) :
    phaseInflow (c19Weight d) v (fun j => quarter d * v j) = 0 := by
  rw [quarter_current,edge_quarter_real d hd]
  ring

theorem quarter_face_positive (axis : Fin 3) (d : C19Neighbor)
    (hd : d.val < 6) (ha : c19Coord axis d = 1) (v : C3) (hv : 0 < density v) :
    0 < phaseInflow (c19Weight d) v (fun j => quarter d * v j) := by
  rw [quarter_current,positive_face_quarter axis d hd ha, face_neighbor_weight d hd]
  unfold chi0
  positivity

set_option maxHeartbeats 1200000 in
theorem quarter_symbol :
    (∑ d : C19Neighbor, (c19Weight d : ℂ) * (1 - quarter d)) = 24 := by
  norm_num [Fin.sum_univ_succ,quarter,turn,c19Weight,c19Coord]
  ring

/-- Reduced tilt test at b/chi0^2 = 1/3. The numerical audit checks
the restriction of the native force. This theorem certifies only the
sign of the cubic discriminant after that restriction. -/
def tiltDiscriminant (g p b : ℝ) : ℝ :=
  let s := p + (1+g)*b
  let l := g*(p+b)/s
  let c := -2*g*p/s
  -- Monic cubic t^3 - 2 t^2 + l t + c, t = y/Omega.
  4*l^2 - 4*l^3 + 32*c - 27*c^2 - 36*l*c

theorem quarter_tilt_sign :
    let g := 48 / chi0^2
    let p := (32/81)*chi0^2/(1+g)
    tiltDiscriminant g p (chi0^2/3) < 0 := by
  norm_num [tiltDiscriminant,chi0]

end
end LeanDarkEnergy.TransportSplit
