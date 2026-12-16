import LeanDarkEnergy.LineRatio
import LeanDarkEnergy.LineMaxwell

namespace LeanDarkEnergy.Line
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
open LeanDarkEnergy.Station
open scoped Classical
open Complex (normSq)

/-- The predicted relative change from two instantaneous centered clocks.
    None of the observer functions calls this approximation. -/
def predicted (dt r s p q : ℝ) :=
  beatAngle dt s q / beatAngle dt r p - 1

theorem predicted_rise (dt r s p q : ℝ) (hd : 0 < dt) (hr : 0 < r) (hp : 0 ≤ p)
    (h : r < s) (e : p-q < s^2-r^2) (band : dt*Real.sqrt (transverse s q)/2 ≤ 1)
    (base : 0 < beatAngle dt r p) :
    0 < predicted dt r s p q := by
  unfold predicted
  rw [sub_pos,lt_div_iff₀ base,one_mul]
  exact beat_rise _ _ _ _ _ hd hr hp h e band

/-- Error budget allowing time dependence, loading, finite trains and nonuniformity.
    The two error bounds must come from the history being observed. -/
theorem line_budget (a b : Sample) (l m w e f : ℝ) (ha : valid a) (hb : valid b)
    (hl : 0 < l) (hm : 0 < m) (hw : |waveShift a b l m| ≤ w)
    (hc : |clockShift a b l m - f| ≤ e) :
    |redshift a b - f| ≤ w*(1 + clockShift a b l m) + e := by
  exact le_trans (abs_sub_le _ (clockShift a b l m) _)
    (add_le_add (leakage a b l m w ha hb hl hm hw) hc)

theorem recovery_redshift (a b : Sample) (l m w e dt r s p q : ℝ)
    (ha : valid a) (hb : valid b) (hl : 0 < l) (hm : 0 < m)
    (hd : 0 < dt) (hr : 0 < r) (hp : 0 ≤ p)
    (h : r < s) (load : p-q < s^2-r^2) (band : dt*Real.sqrt (transverse s q)/2 ≤ 1)
    (base : 0 < beatAngle dt r p)
    (hw : |waveShift a b l m| ≤ w)
    (hc : |clockShift a b l m - predicted dt r s p q| ≤ e)
    (gap : w*(1 + clockShift a b l m) + e < |predicted dt r s p q|) :
    0 < redshift a b := by
  have hg := predicted_rise dt r s p q hd hr hp h load band base
  rw [abs_of_pos hg] at gap
  have t := line_budget _ _ _ _ _ _ _ ha hb hl hm hw hc
  linarith only [(abs_le.mp t).1,gap]

/-- A local launch standard and a remote emission standard may differ.
    If the fractional mismatch is bounded, so is the observer bias. -/
theorem reference_error (a b c : Sample) (ha : valid a) (hb : valid b)
    (e : ℝ) (h : |redshift c a| ≤ e) :
    |redshift c b - redshift a b| ≤ e * (1 + redshift a b) := by
  have x : 0 < Station.frequency a := div_pos ha.2.1 ha.1
  have y : 0 < Station.frequency b := div_pos hb.2.1 hb.1
  have u : 0 < 1 + redshift a b := by
    rw [redshift,add_comm,sub_add_cancel]
    exact div_pos x y
  have eq : redshift c b - redshift a b = redshift c a * (1 + redshift a b) := by
    unfold redshift
    field_simp
    ring
  rw [eq, abs_mul, abs_of_pos u]
  exact mul_le_mul_of_nonneg_right h u.le

/-- Two simultaneous lines share a clock. A changing detector clock
    alone cannot separate their colors in this same window. -/
theorem common_epoch (a b : Sample) (hb : valid b)
    (same : a.clock = b.clock) :
    redshift a b = a.line / b.line - 1 := by
  have bc := hb.1
  have bl := hb.2.1
  unfold redshift Station.frequency
  rw [same]
  field_simp

/-- Comparing to a stored emission ratio requires testing whether the
    actual local source reproduces that ratio at the later epoch. -/
theorem local_standard (launchRef localRef light : Sample)
    (stable : Station.frequency localRef = Station.frequency launchRef) :
    redshift localRef light = redshift launchRef light := by
  rw [redshift,redshift,stable]

end
end LeanDarkEnergy.Line
