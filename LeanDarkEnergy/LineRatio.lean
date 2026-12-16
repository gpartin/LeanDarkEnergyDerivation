import LeanDarkEnergy.LinePhase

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

/-- Common indexing is diagnostic only. The observer uses redshift directly. -/
def waveShift (a b : Sample) (l m : ℝ) := (a.line/l)/(b.line/m)-1
def clockShift (a b : Sample) (l m : ℝ) := (b.clock/m)/(a.clock/l)-1

theorem line_factor (a b : Sample) (l m : ℝ) (ha : valid a) (hb : valid b)
    (hl : 0 < l) (hm : 0 < m) :
    1 + redshift a b = (1 + waveShift a b l m)*(1 + clockShift a b l m) := by
  have ac := ha.1
  have bc := hb.1
  have bl := hb.2.1
  unfold redshift Station.frequency waveShift clockShift
  simp only [ add_comm (1:ℝ) (_ - 1), sub_add_cancel]
  field_simp

theorem resolved_factor (r : ℕ → Sample) (a b c d : ℕ)
    (hr : clear r a b) (hs : clear r c d) :
    let A := collect r a b
    let B := collect r c d
    let l : ℝ := ↑(b-a)
    let m : ℝ := ↑(d-c)
    1 + redshift A B = (1 + waveShift A B l m)*(1 + clockShift A B l m) := by
  exact line_factor _ _ _ _ (resolved_window _ _ _ hr) (resolved_window _ _ _ hs)
    (by exact_mod_cast Nat.sub_pos_of_lt hr.1) (by exact_mod_cast Nat.sub_pos_of_lt hs.1)

theorem leakage (a b : Sample) (l m e : ℝ) (ha : valid a) (hb : valid b)
    (hl : 0 < l) (hm : 0 < m) (hw : |waveShift a b l m| ≤ e) :
    |redshift a b - clockShift a b l m| ≤ e * (1 + clockShift a b l m) := by
  have h : 0 < 1 + clockShift a b l m := by
    unfold clockShift
    rw [add_comm, sub_add_cancel]
    exact div_pos (div_pos hb.1 hm) (div_pos ha.1 hl)
  have id : redshift a b - clockShift a b l m =
      waveShift a b l m * (1 + clockShift a b l m) := by
    linarith only [line_factor a b l m ha hb hl hm]
  rw [id, abs_mul, abs_of_pos h]
  exact mul_le_mul_of_nonneg_right hw h.le

theorem robust_sign (a b : Sample) (l m e : ℝ) (ha : valid a) (hb : valid b)
    (hl : 0 < l) (hm : 0 < m) (hw : |waveShift a b l m| ≤ e)
    (gap : e * (1 + clockShift a b l m) < |clockShift a b l m|) :
    0 < redshift a b * clockShift a b l m := by
  have h := lt_of_le_of_lt (leakage a b l m e ha hb hl hm hw) gap
  rcases le_total 0 (clockShift a b l m) with k|k
  · rw [abs_of_nonneg k] at h
    exact mul_pos (by linarith [(abs_lt.mp h).1]) (by linarith [abs_nonneg (redshift a b - clockShift a b l m)])
  · rw [abs_of_nonpos k] at h
    exact mul_pos_of_neg_of_neg (by linarith [(abs_lt.mp h).2]) (by linarith [abs_nonneg (redshift a b - clockShift a b l m)])

variable {S : Type}
def launch (o : State S) (dt v : ℝ) : State S :=
  ⟨o.psi, fun i j => o.chi i j - (if j = 0 then ((dt:ℂ)*v) else 0)⟩

/-- Vary only the initial radial velocity. Even the first measured
    optical and clock increments are unchanged, for any loaded state. -/
theorem matched_launch (g : C19Lattice S) (o q : State S) (dt v : ℝ) (i : S) :
    let x := push g dt (launch o dt v) q
    let y := push g dt o q
    x.chi i 0 = y.chi i 0 + (dt:ℂ)*v ∧ x.psi i = y.psi i ∧
    detector x i = detector y i ∧ detector (launch o dt v) i = detector o i := by
  simp [detector,port,helix,push,stepVector,launch]
  ring

end
end LeanDarkEnergy.Line
