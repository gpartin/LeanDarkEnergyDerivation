import LeanDarkEnergy.SustainedPortion

namespace LeanDarkEnergy.Matched
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.QuarterCell
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.RelaxationSplit
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.IntervalCapacity
open LeanDarkEnergy.PreparedSplit LeanDarkEnergy.CapacityBridge
open LeanDarkEnergy.CarrierCapacity LeanDarkEnergy.SlowRelease
open LeanDarkEnergy.FlatZoom LeanDarkEnergy.FaceNeighborhood
open LeanDarkEnergy.FaceFamily LeanDarkEnergy.TransportSplit
open LeanDarkEnergy.PsiPhaseCurrent LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.FiniteHistory LeanDarkEnergy.EdgeEvolution
open LeanDarkEnergy.RelaxationWindow (History)
open Filter Topology
noncomputable section
open LeanDarkEnergy.Regional LeanDarkEnergy.PopulationBound LeanDarkEnergy.Stored
open Complex (normSq)

def ray (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖:ℂ)
theorem unit_ray (z : ℂ) : normSq (ray z) = 1 := by
  by_cases h : z = 0
  · simp [ray,h]
  simp [ray,h,Complex.normSq_eq_norm_sq,norm_ne_zero_iff.mpr h]

theorem aligned (z : ℂ) : (starRingEnd ℂ (ray z) * z).im = 0 := by
  by_cases h : z = 0
  · simp [h]
  unfold ray
  rw [ite_eq_right h,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,mul_comm,Complex.mul_conj]
  simp

def radialPart (u a : ℂ) := (starRingEnd ℂ u * a).re
def mid (p : Pair) (t : ℝ) : Pair :=
  (⟨fun i j => ((1-t:ℝ):ℂ)*p.1.psi i j + (t:ℂ)*ray (p.2.psi i j),
    fun i j => ((1-t:ℝ):ℂ)*p.1.chi i j + (t:ℂ)*ray (p.2.chi i j)⟩,
   ⟨fun i j => ((1-t:ℝ):ℂ)*p.2.psi i j,
    fun i j => ((1-t:ℝ):ℂ)*p.2.chi i j⟩)

def kickP (p : Pair) (t : ℝ) (i : Site) (j : Fin 3) :=
  radialPart (ray (p.2.psi i j)) ((vel (mid p t)).psiDot i j) / 64
def kickC (p : Pair) (t : ℝ) (i : Site) (j : Fin 3) :=
  radialPart (ray (p.2.chi i j)) ((vel (mid p t)).chiDot i j) / 64

def launch (p : Pair) (k t : ℝ) : Pair :=
  (⟨fun i j => (mid p t).1.psi i j - ((k*t*kickC p t i j : ℝ):ℂ)*ray (p.2.psi i j),
    fun i j => (mid p t).1.chi i j + ((k*t*kickP p t i j : ℝ):ℂ)*ray (p.2.chi i j)⟩,
   (mid p t).2)

theorem start_pair (p : Pair) (k : ℝ) : launch p k 0 = p := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [launch,mid]

theorem paired_vel (p : Pair) (k t : ℝ) (i : Site) (j : Fin 3) :
    let a := (vel (mid p t)).psiDot i j
    let b := (vel (mid p t)).chiDot i j
    let u := ray (p.2.psi i j)
    let v := ray (p.2.chi i j)
    (vel (launch p k t)).psiDot i j = a + ((k*t*radialPart v b : ℝ):ℂ)*u ∧
    (vel (launch p k t)).chiDot i j = b - ((k*t*radialPart u a : ℝ):ℂ)*v := by
  simp only [launch,kickP,kickC,vel,velocity,nextPair,push,c3Scale,difference,stepVector]
  constructor <;> push_cast <;> ring

theorem cancellation (a b u v : ℂ) (t : ℝ) :
    normSq (a + ((1*t*radialPart v b : ℝ):ℂ)*u) + normSq (b - ((1*t*radialPart u a : ℝ):ℂ)*v) =
    normSq (a + (((-1)*t*radialPart v b : ℝ):ℂ)*u) + normSq (b - (((-1)*t*radialPart u a : ℝ):ℂ)*v) := by
  simp [radialPart,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem same_energy (p : Pair) (t : ℝ) : totalH (launch p 1 t) = totalH (launch p (-1) t) := by
  have a (i : Site) : density ((vel (launch p 1 t)).psiDot i) + density ((vel (launch p 1 t)).chiDot i) =
      density ((vel (launch p (-1) t)).psiDot i) + density ((vel (launch p (-1) t)).chiDot i) := by
    unfold density
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [(paired_vel p 1 t i j).1,(paired_vel p 1 t i j).2,
      (paired_vel p (-1) t i j).1,(paired_vel p (-1) t i j).2]
    exact cancellation _ _ _ _ _
  have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => a i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at e
  unfold totalH H
  apply congrArg (· + potential grid (mid p t).2)
  unfold kinetic
  linarith only [e]

theorem preserve (x z : ℂ) (c r : ℝ) :
    (starRingEnd ℂ (x + (r:ℂ)*ray z)*((c:ℂ)*z)).im =
    (starRingEnd ℂ x*((c:ℂ)*z)).im := by
  rw [map_add,add_mul,map_mul,Complex.conj_ofReal,
    show (r:ℂ)*starRingEnd ℂ (ray z)*((c:ℂ)*z) =
      ((r*c:ℝ):ℂ)*(starRingEnd ℂ (ray z)*z) by push_cast; ring]
  rw [Complex.add_im, Complex.mul_im ((r*c:ℝ):ℂ), aligned]
  simp

theorem same_links (p : Pair) (k t : ℝ) (i : Site) :
    qPsi (launch p k t) i = qPsi (mid p t) i ∧
    qChi (launch p k t) i = qChi (mid p t) i := by
  constructor <;> simp only [qPsi,qChi,imagPair]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [launch,sub_eq_add_neg,← neg_mul,← Complex.ofReal_neg]
    exact preserve _ _ _ _
  · apply Finset.sum_congr rfl
    intro j _
    exact preserve _ _ _ _

end
end LeanDarkEnergy.Matched
