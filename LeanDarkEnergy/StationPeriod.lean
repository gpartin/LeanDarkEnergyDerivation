import LeanDarkEnergy.StationRecords

namespace LeanDarkEnergy.Station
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
open LeanDarkEnergy.Slab
open scoped Classical
open Complex (normSq)

variable {S : Type}
def repeatAt (u : S → S) (q : State S) :=
  ∀ i, q.psi (u i) = q.psi i ∧ q.chi (u i) = q.chi i

theorem push_repeat (g : C19Lattice S) (u : S → S)
    (hu : ∀ i d, g.neighbor (u i) d = u (g.neighbor i d))
    (dt : ℝ) (o q : State S) (a : repeatAt u o) (b : repeatAt u q) :
    repeatAt u (push g dt o q) := by
  intro i
  have ps (j) := (b j).1
  have ch (j) := (b j).2
  have ar : areaResponse g q (u i) = areaResponse g q i := by
    funext j
    simp only [areaResponse,c19Response,crossAreaField,hu,ps,ch]
  constructor <;> funext j <;>
    simp only [push,stepVector,psiAcceleration,chiAcceleration,localS,radialCoefficient,
      chiSpringResponse,ar,c19Response,hu,ps,ch,(a i).1,(a i).2]

theorem identical_records (g : C19Lattice S) (u : S → S)
    (hu : ∀ i d, g.neighbor (u i) d = u (g.neighbor i d))
    (dt : ℝ) (x : ℕ → State S × State S) (h : Clump.Free g dt x)
    (a : repeatAt u (x 0).1) (b : repeatAt u (x 0).2) (i : S) :
    record g (u i) x = record g i x := by
  have k (n : ℕ) : repeatAt u (x n).1 ∧ repeatAt u (x n).2 := by
    induction n with
    | zero => exact ⟨a,b⟩
    | succ n ih =>
      rw [h n]
      exact ⟨ih.2,push_repeat g u hu dt _ _ ih.1 ih.2⟩
  funext n
  simp only [record,sample,localPower,read,hu,fun v => ((k n).1 v).2,
    fun v => ((k n).2 v).2,fun v => ((k (n+1)).2 v).2,
    ((k n).2 i).1,((k (n+1)).2 i).1]

theorem identical_result (a : Sample) (ha : valid a) :
    redshift a a = 0 ∧ distance a a = 1 := by
  have hp : 0 < power a := div_pos ha.2.2 ha.1
  have hf : 0 < frequency a := div_pos ha.2.1 ha.1
  simp [redshift,distance,div_self hp.ne',div_self hf.ne']

/-- A period repeated freely in both initial layers can give no
    flux distance contrast between corresponding local instruments. -/
theorem repeated_control (g : C19Lattice S) (u : S → S)
    (hu : ∀ i d, g.neighbor (u i) d = u (g.neighbor i d))
    (dt : ℝ) (x : ℕ → State S × State S) (h : Clump.Free g dt x)
    (a : repeatAt u (x 0).1) (b : repeatAt u (x 0).2) (i : S) (l m : ℕ)
    (c : clear (record g i x) l m) :
    let p := collect (record g i x) l m
    let r := collect (record g (u i) x) l m
    redshift p r = 0 ∧ distance p r = 1 := by
  rw [identical_records g u hu dt x h a b i]
  exact identical_result _ (resolved_window _ _ _ c)

end
end LeanDarkEnergy.Station
