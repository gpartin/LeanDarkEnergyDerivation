import LeanDarkEnergy.EdgeShares

namespace LeanDarkEnergy.Regional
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

open LeanDarkEnergy.GeometryAudit
variable {S : Type} [Fintype S]

def shift (g : C19Lattice S) (d : C19Neighbor) : S ≃ S where
  toFun i := g.neighbor i d
  invFun i := g.neighbor i (c19Reverse d)
  left_inv i := g.neighbor_reverse i d
  right_inv i := by simpa only [c19_reverse_involution] using
    g.neighbor_reverse i (c19Reverse d)

/-- Read a site statistic in every translated stencil, counting positions once per owner. -/
def tally (g : C19Lattice S) (f : S → ℝ) (w : C19Neighbor → ℝ) :=
  ∑ i, ∑ d, w d * f (g.neighbor i d)

theorem multiplicity (g : C19Lattice S) (f : S → ℝ) (w : C19Neighbor → ℝ) :
    tally g f w = (∑ d, w d) * ∑ i, f i := by
  unfold tally
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.mul_sum]
  exact congrArg (w d * ·) ((shift g d).sum_comp f)

def faceCounted (g : C19Lattice S) (f : S → ℝ) :=
  tally g f (fun d => if d.val < 6 then 1 else 0)

def restCounted (g : C19Lattice S) (f : S → ℝ) :=
  (∑ i, f i) + tally g f (fun d => if d.val < 6 then 0 else 1)

theorem positions (g : C19Lattice S) (f : S → ℝ) :
    faceCounted g f = 6 * ∑ i, f i ∧ restCounted g f = 13 * ∑ i, f i := by
  unfold faceCounted restCounted
  rw [multiplicity,multiplicity]
  have a : (∑ d : C19Neighbor, if d.val < 6 then (1:ℝ) else 0) = 6 := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    norm_num
  have b : (∑ d : C19Neighbor, if d.val < 6 then (0:ℝ) else 1) = 12 := by
    norm_num [Fin.sum_univ_succ]
  rw [a,b]
  exact ⟨rfl,by ring⟩

theorem any_profile (g : C19Lattice S) (f : S → ℝ) (h : (∑ i, f i) ≠ 0) :
    restCounted g f / (faceCounted g f + restCounted g f) = 13/19 := by
  rw [(positions g f).1,(positions g f).2]
  generalize (∑ i, f i) = a at *
  rw [show 6*a+13*a = 19*a by ring]
  field_simp

theorem actual_weights (g : C19Lattice S) (f : S → ℝ) :
    tally g f (weight true) = 12 * ∑ i, f i ∧
    tally g f (weight false) = 12 * ∑ i, f i := by
  rw [multiplicity,multiplicity]
  norm_num [Fin.sum_univ_succ,weight,c19Weight]

/-- Using distinct observables requires equal aggregate weights to recover the count. -/
theorem two_profiles (g : C19Lattice S) (m v : S → ℝ)
    (h : faceCounted g m + restCounted g v ≠ 0) :
    restCounted g v / (faceCounted g m + restCounted g v) = 13/19 ↔
      (∑ i, v i) = ∑ i, m i := by
  rw [div_eq_div_iff h (by norm_num : (19:ℝ) ≠ 0), (positions g m).1, (positions g v).2]
  constructor <;> intro k <;> linarith

theorem no_empty_center (q : State Site) (h : supported q) (i : Site) :
    q.psi i ≠ (fun _ => 0) ∧ q.chi i ≠ (fun _ => 0) := by
  have a : 0 ≤ edges q i := by
    unfold edges
    exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  have k := h.2.1 i 0 0 (by decide) (by decide)
  have j : 0 < 3000*count*flux q i 0 :=
    lt_of_lt_of_le h.1 (by linarith only [k,mul_nonneg count_pos.le a])
  have u : crossAreaField q i ≠ (fun _ => 0) := by
    intro e
    simp [flux,e,phaseInflow,imagPair] at j
  constructor <;> intro e <;> apply u <;> funext t <;>
    fin_cases t <;> simp [crossAreaField,standardCross,e]

end
end LeanDarkEnergy.Regional
