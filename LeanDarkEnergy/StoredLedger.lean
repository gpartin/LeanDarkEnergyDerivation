import LeanDarkEnergy.RegionalDistribution
import LeanDarkEnergy.VacuumAudit

namespace LeanDarkEnergy.Stored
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
open LeanDarkEnergy.Regional LeanDarkEnergy.PopulationBound
open Complex (normSq)

variable {S : Type} [Fintype S]

def wellU (q : State S) := ∑ i, radialWell (density (q.chi i))
def selfU (q : State S) := ∑ i, density (q.psi i)^2 / 4
def shared (g : C19Lattice S) (q : State S) :=
  NonuniformBudget.load q / 2 + cost g (crossAreaField q) / (2*chi0^2)
def chiOnly (g : C19Lattice S) (q : State S) (v : Velocity S) :=
  total v.chiDot/2 + wellU q + cost g q.chi / 2
def H (g : C19Lattice S) (q : State S) (v : Velocity S) := kinetic v + potential g q

theorem bond_identity (g : C19Lattice S) (q : State S) :
    potential g q = wellU q + selfU q + NonuniformBudget.load q / 2 +
      (drag true g q + drag false g q) / 2 := by
  have eq (a b c d : C3) :
      density (difference (wedge a b) (wedge c d)) =
      density (difference (standardCross a b) (standardCross c d)) := by
    rw [standardCross_eq_hodgeArea_wedge,standardCross_eq_hodgeArea_wedge,
      ← density_hodgeArea (difference (wedge a b) (wedge c d))]
    congr 1
    funext j
    fin_cases j <;> simp [hodgeArea,difference]
    ring
  unfold potential drag
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  have r (u v x y : ℝ) : (u/chi0^2+v+(x/chi0^2+y))/2 =
      (u+x)/(2*chi0^2)+(v+y)/2 := by ring
  rw [r,split,split]
  unfold wellU selfU NonuniformBudget.load cost crossAreaField
  simp only [Finset.sum_add_distrib,Finset.sum_div,eq,div_mul_eq_mul_div,mul_comm]
  ring

theorem ledger (g : C19Lattice S) (q : State S) (v : Velocity S) :
    H g q v = total v.psiDot/2 + selfU q + shared g q + chiOnly g q v := by
  rw [H,bond_identity]
  unfold kinetic shared chiOnly drag total
  rw [← split,← split]
  ring

theorem empty_reference (g : C19Lattice S) (c : C3) (hc : density c = chi0^2) :
    H g (VacuumAudit.homogeneousVacuum S c) (VacuumAudit.zeroVelocity S) = 0 := by
  rw [H,VacuumAudit.kinetic_zero,VacuumAudit.potential_homogeneous_vacuum_zero g c hc,zero_add]

def bare (q : State S) : State S := ⟨fun _ _ => 0,q.chi⟩
def still (v : Velocity S) : Velocity S := ⟨fun _ _ => 0,v.chiDot⟩

theorem background (g : C19Lattice S) (q : State S) (v : Velocity S) :
    H g (bare q) (still v) = chiOnly g q v := by
  rw [ledger]
  simp [selfU,shared,total,NonuniformBudget.load,cost,chiOnly,wellU,bare,still,density,
    difference,crossAreaField,show ∀ u : C3, standardCross u (fun _ => 0) = (fun _ => 0) by
      intro u; funext j; fin_cases j <;> simp [standardCross]]

theorem nonneg_shared (g : C19Lattice S) (q : State S) : 0 ≤ shared g q := by
  unfold shared
  rw [← split]
  exact add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (positive_density _) (positive_density _)) (by norm_num))
    (div_nonneg (add_nonneg (nonnegative _ _ _) (nonnegative _ _ _)) (by positivity))

def velocity (a b : Layer) : Velocity Site where
  psiDot i := c3Scale 32 (difference (a.psi i) (b.psi i))
  chiDot i := c3Scale 32 (difference (a.chi i) (b.chi i))

def vel (p : Pair) := velocity p.1 (nextPair p).2
def motion (p : Pair) := total (vel p).psiDot/2
def totalH (p : Pair) := H grid p.2 (vel p)
def restH (p : Pair) := chiOnly grid p.2 (vel p)
def faceH (p : Pair) := drag true grid p.2 / 2

theorem midpoint_scale : 1/(2*tick) = 32 := by norm_num [tick]

theorem decomposition (p : Pair) :
    totalH p = motion p + selfU p.2 + shared grid p.2 + restH p := ledger _ _ _

end
end LeanDarkEnergy.Stored
