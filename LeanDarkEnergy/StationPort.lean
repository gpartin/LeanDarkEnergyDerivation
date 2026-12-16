import LeanDarkEnergy.SlabRobust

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

/-- Local beat between the populated Psi axis and a counter-rotating component. -/
def beat (a : C3) := a 1 * star (a 0)
def helix (b : C3) : ℂ := (b 1).re + Complex.I * (b 2).re
def optical (b : C3) : C3 := fun j => if j = 0 then 0 else b j
def delta (a b : ℂ) := Complex.arg (star a * b)

theorem beat_invariant (a : C3) (u : ℂ) (h : star u * u = 1) :
    beat (fun j => u * a j) = beat a := by
  unfold beat
  rw [star_mul]
  calc
    _ = (star u * u) * (a 1 * star (a 0)) := by ring
    _ = _ := by rw [h, one_mul]

/-- One sample of the two real transverse quadratures. -/
def port (a b : C3) := (beat a,helix b)
def detector {S : Type} (q : State S) (i : S) := port (q.psi i) (q.chi i)

def work (w : ℝ) (a b da db : C3) := chiBondCurrent w (optical a) (optical b)
  (optical da) (optical db)

theorem reverse_work (w : ℝ) (a b da db : C3) :
    work w a b da db = -work w b a db da := by
  unfold work
  rw [chi_bond_current_antisymmetric]

/-- Spring-channel balance on a single centered time link. The two velocity
    arguments are centered displacements per update, before clock conversion. -/
def half (a b : C3) : C3 := fun j => (b j - a j)/2

def kinetic (a b : C3) := density (difference a b) / 2

theorem link_kinetic (a b c : C3) :
    kinetic b c - kinetic a b =
    realPair (fun j => c j - 2*b j + a j) (half a c) := by
  simp only [kinetic,density,realPair,Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [half,difference,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

def storedLink (w : ℝ) (a b x y : C3) :=
  w / 2 * realPair (difference a b) (difference x y)

theorem link_work (w : ℝ) (a b x y c d : C3) :
    2*w * realPair (difference x y) (half a c) +
    (storedLink w x y c d - storedLink w a b x y) =
    -chiBondCurrent w x y (half a c) (half b d) := by
  simp only [storedLink,chiBondCurrent,realPair,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [c3Add,half,difference,Complex.mul_re]
  ring

/-- The receiver obtains work per local turn by dividing link work by
    its own clock increment. The common simulator step cancels. -/
theorem native_time_cancels (j beats dt : ℝ) (ht : 0 < dt) :
    (j/dt) / (beats/dt) = j/beats := by
  exact div_div_div_cancel_right₀ ht.ne' _ _

end
end LeanDarkEnergy.Station
