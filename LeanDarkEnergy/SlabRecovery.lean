import LeanDarkEnergy.SlabBalance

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

def deltaB (x : Site → C3) (i : Site) (d : C19Neighbor) :=
  c19Weight d * (density (x i) - density (x (grid.neighbor i d)))

def regionalCost (A : Region) (x : Site → C3) :=
  (∑ i ∈ A, ∑ d, c19Weight d * density (difference (x i) (x (grid.neighbor i d)))) +
    rim A (deltaB x)

theorem regional_gradient (A : Region) (x : Site → C3) :
    2*(∑ i ∈ A, realPair (x i) (c19Response grid x i)) = regionalCost A x := by
  have h (i : Site) (d : C19Neighbor) :
      deltaB x (grid.neighbor i d) (c19Reverse d) = -deltaB x i d := by
    simp [deltaB,c19_reverse_weight,grid.neighbor_reverse]
    ring
  rw [regionalCost,← reduce_rim _ _ h,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [gather,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [deltaB,← polarization]
  ring

theorem complement (A : Region) (x : Site → C3) :
    regionalCost A x + regionalCost Aᶜ x = cost grid x := by
  rw [← regional_gradient,← regional_gradient,← mul_add,Finset.sum_add_sum_compl,closed_gradient]

def drive (A : Region) (q : Layer) :=
  (∑ i ∈ A, (-radialCoefficient q i - density (q.psi i))*density (q.chi i)) -
  regionalCost A (crossAreaField q)/chi0^2 - regionalCost A q.chi

theorem local_work (A : Region) (q : Layer) :
    ∑ i ∈ A, realPair (q.chi i) (chiAcceleration grid q i) = drive A q := by
  unfold drive
  rw [← regional_gradient,← regional_gradient,Finset.mul_sum,Finset.mul_sum,Finset.sum_div,
      ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold chiAcceleration
  rw [on_site]
  unfold areaResponse chiSpringResponse crossAreaField
  ring

def level (A : Region) (q : Layer) := ∑ i ∈ A, density (q.chi i)
def travel (A : Region) (q r : Layer) :=
  ∑ i ∈ A, density (difference (q.chi i) (r.chi i))
def change (A : Region) (p : Pair) := level A p.2 - level A p.1

theorem regional_step (A : Region) (p : Pair) :
    change A (nextPair p) - change A p =
    travel A p.2 (nextPair p).2 + travel A p.2 p.1 + 2*tick^2 * drive A p.2 := by
  rw [← local_work]
  simp only [change,nextPair,level,travel,Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show ∀ a b c : ℝ, a-b-(b-c)=a-2*b+c by intros; ring]
  exact centered_density _ _ _ _

theorem joint_recovery_window (A : Region) (x : History) (live : Clump.Free grid tick x)
    (l m : ℕ) :
    change A (x (l+m)) - change A (x l) =
      ∑ n ∈ Finset.range m,
        (travel A (x (l+n)).2 (x (l+n+1)).2 + travel A (x (l+n)).2 (x (l+n)).1 +
         2*tick^2 * drive A (x (l+n)).2) := by
  have k (n : ℕ) : x (n+1) = nextPair (x n) := live n
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,Nat.add_succ,k (l+m)]
    linarith only [ih,regional_step A (x (l+m))]

end
end LeanDarkEnergy.Slab
