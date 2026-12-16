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

open LeanDarkEnergy.EnergyTransfer
open LeanDarkEnergy.PopulationBound
open scoped Classical
abbrev Layer := State Site
abbrev Pair := Layer × Layer
def side (i : Site) := parity i = 1
def group := Finset.univ.filter side
def storeQ (p : Pair) := ∑ i ∈ group, qPsi p i
def rate (q : Layer) := ∑ i ∈ group, influx q i
def massA (q : Layer) := ∑ i ∈ group, density (q.psi i)
def intensityChange (p : Pair) :=
  massA p.2 * total p.1.psi - massA p.1 * total p.2.psi
def contrast (q : Layer) := density (q.chi zeroSite) - density (q.chi plus)

theorem inside : side zeroSite := by norm_num [side,parity,phase,zeroSite,root]
theorem across (i : Site) (hi : side i) (d : C19Neighbor) :
    side (grid.neighbor i d) ↔ 6 ≤ d.val := by
  unfold side at *
  rw [QuarterCell.sign,hi]
  split <;> norm_num <;> omega

theorem boundary (q : Layer) :
    rate q = ∑ i ∈ group, ∑ d : C19Neighbor, if d.val < 6 then flux q i d else 0 := by
  let b := fun e : C19Edge Site => flux q e.1 e.2
  have hb (e : C19Edge Site) : b (reverseEdge grid e) = -b e := by
    rcases e with ⟨i,d⟩
    simp only [b,flux,reverseEdge,GeometryAudit.c19_reverse_weight,grid.neighbor_reverse]
    exact phase_inflow_antisymmetric _ _ _
  have h := finite_region_current_eq_outward_boundary (reverseEdgeEquiv grid)
    (reverse_edge_involution grid) b hb (fun e => side e.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  unfold rate influx group
  rw [Finset.sum_filter,Finset.sum_filter]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, b] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : side i
  · simp [hi,reverseEdgeEquiv,reverseEdge,across i hi,not_le]
  · simp [hi]

theorem balance (x : History) (live : Clump.Free grid tick x) (n : ℕ) :
    storeQ (x (n+1)) - storeQ (x n) = tick^2 * rate (x n).2 := by
  unfold storeQ rate
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (transfer x tick live n i).1

theorem fraction_change (p : Pair) (h : intensityChange p ≠ 0)
    (a : total p.1.psi ≠ 0) (b : total p.2.psi ≠ 0) :
    massA p.2 / total p.2.psi ≠ massA p.1 / total p.1.psi := by
  intro he
  exact h (sub_eq_zero.mpr ((div_eq_div_iff b a).mp he))

/-- Only an algebraic witness for a nonzero polynomial. -/
def examplePair : Pair := (
  { psi := fun i => transversePsi 1 (if side i then 0 else 1)
    chi := fun _ => axisChi 1 },
  { psi := fun i => transversePsi 1 (if side i then 1 else Complex.I)
    chi := fun i => axisChi (if side i then 2 else 1) })

def changing (p : Pair) := rate p.2 * intensityChange p * contrast p.2

theorem nontrivial_example : changing examplePair ≠ 0 := by
  have ho : ¬ side plus := by
    rw [plus,across zeroSite inside]; decide
  have hz : zeroSite ∈ group := Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside⟩
  have r : 0 < rate examplePair.2 := by
    rw [boundary]
    apply Finset.sum_pos _ ⟨_,hz⟩
    intro i hi
    have a := (Finset.mem_filter.mp hi).2
    have j (d : C19Neighbor) (hd : d.val < 6) : 0 < flux examplePair.2 i d := by
      have b : ¬ side (grid.neighbor i d) := (across i a d).not.mpr (not_le.mpr hd)
      norm_num [flux,phaseInflow,imagPair,crossAreaField,examplePair,axisChi,
        transversePsi,standardCross,Fin.sum_univ_succ,a,b,GeometryAudit.face_neighbor_weight d hd,chi0]
    apply Finset.sum_pos'
    · intro d _
      split
      · exact (j d ‹_›).le
      · exact le_rfl
    · exact ⟨0,Finset.mem_univ _,by simpa using j 0 (by decide)⟩
  have z : massA examplePair.1 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [examplePair,transversePsi,density,Fin.sum_univ_succ,(Finset.mem_filter.mp hi).2]
  have m : 0 < massA examplePair.2 :=
    Finset.sum_pos' (fun _ _ => positive_density _) ⟨zeroSite,hz,by
      norm_num [density,examplePair,transversePsi,inside,Fin.sum_univ_succ]⟩
  have n : 0 < total examplePair.1.psi :=
    Finset.sum_pos' (fun _ _ => positive_density _) ⟨plus,Finset.mem_univ _,by
      norm_num [density,examplePair,transversePsi,ho,Fin.sum_univ_succ]⟩
  have t : 0 < contrast examplePair.2 := by
    norm_num [contrast,examplePair,density_axisChi,inside,ho]
  unfold changing intensityChange
  rw [z,zero_mul,sub_zero]
  positivity

end
end LeanDarkEnergy.Regional
