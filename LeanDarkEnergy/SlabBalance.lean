import LeanDarkEnergy.CenteredEnergyCheck

namespace LeanDarkEnergy.Slab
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
open LeanDarkEnergy.EnergyTransfer LeanDarkEnergy.GeometryAudit
open scoped Classical
open Complex (normSq)

abbrev Region := Finset Site

def strip : Region := Finset.univ.filter fun i => i 0 = 0 ∨ i 0 = 1

def rim (A : Region) (J : Site → C19Neighbor → ℝ) :=
  ∑ i ∈ A, ∑ d, if grid.neighbor i d ∈ A then 0 else J i d

theorem reduce_rim (A : Region) (J : Site → C19Neighbor → ℝ)
    (anti : ∀ i d, J (grid.neighbor i d) (c19Reverse d) = -J i d) :
    (∑ i ∈ A, ∑ d, J i d) = rim A J := by
  let b := fun e : C19Edge Site => J e.1 e.2
  have hb (e : C19Edge Site) : b (reverseEdge grid e) = -b e := anti _ _
  have h := finite_region_current_eq_outward_boundary (reverseEdgeEquiv grid)
    (reverse_edge_involution grid) b hb (fun e => e.1 ∈ A)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,b,reverseEdgeEquiv] at h
  unfold rim
  have f : A = Finset.univ.filter (fun i => i ∈ A) := by ext i; simp
  conv_lhs => arg 1; rw [f]
  conv_rhs => arg 1; rw [f]
  rw [Finset.sum_filter,Finset.sum_filter,h]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ A <;> simp [hi,reverseEdge]

def charge (A : Region) (p : Pair) := (∑ i ∈ A, qPsi p i) / tick

def faceNet (A : Region) (q : Layer) :=
  rim A (fun i d => if d.val < 6 then flux q i d else 0)
def edgeNet (A : Region) (q : Layer) :=
  rim A (fun i d => if d.val < 6 then 0 else flux q i d)

theorem net (A : Region) (q : Layer) :
    ∑ i ∈ A, influx q i = faceNet A q + edgeNet A q := by
  have k (i : Site) (d : C19Neighbor) :
      flux q (grid.neighbor i d) (c19Reverse d) = -flux q i d := by
    unfold flux
    rw [c19_reverse_weight,grid.neighbor_reverse,phase_inflow_antisymmetric]
  unfold influx
  rw [reduce_rim A _ k]
  unfold faceNet edgeNet rim
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : d.val < 6 <;> simp [h]

theorem one_step (A : Region) (x : History) (live : Clump.Free grid tick x) (n : ℕ) :
    charge A (x (n+1)) - charge A (x n) =
      tick * (faceNet A (x n).2 + edgeNet A (x n).2) := by
  unfold charge
  rw [← net,← sub_div,← Finset.sum_sub_distrib]
  simp only [(fun i => (transfer x tick live n i).1), ← Finset.mul_sum]
  unfold tick
  ring

def integral (x : History) (l m : ℕ) (f : Layer → ℝ) :=
  tick * ∑ n ∈ Finset.range m, f (x (l+n)).2

theorem window (A : Region) (x : History) (live : Clump.Free grid tick x) (l m : ℕ) :
    charge A (x (l+m)) - charge A (x l) =
      integral x l m (faceNet A) + integral x l m (edgeNet A) := by
  induction m with
  | zero => simp [integral]
  | succ m ih =>
    unfold integral at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.add_succ]
    linarith only [ih,one_step A x live (l+m)]

end
end LeanDarkEnergy.Slab
