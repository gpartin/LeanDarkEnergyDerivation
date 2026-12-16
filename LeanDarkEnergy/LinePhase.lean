import LeanDarkEnergy.LineClock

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

def angle (dt k : ℝ) := 2*Real.arcsin (dt*Real.sqrt k/2)
def beatAngle (dt r p : ℝ) := angle dt (longitudinal r p) + angle dt (transverse r p)

/-- Real part of the unit rotation in the exact centered recurrence. -/
theorem dispersion (dt k : ℝ) (hd : 0 < dt) (hk : 0 ≤ k)
    (band : dt*Real.sqrt k/2 ≤ 1) :
    2*Real.cos (angle dt k) = 2 - dt^2*k := by
  have h : -1 ≤ dt*Real.sqrt k/2 := by
    have : 0 ≤ dt*Real.sqrt k/2 := by positivity
    linarith
  rw [angle,Real.cos_two_mul_eq_one_sub,Real.sin_arcsin h band]
  ring_nf
  rw [Real.sq_sqrt hk]

theorem angle_rise (dt k l : ℝ) (hd : 0 < dt) (hk : 0 ≤ k) (he : k < l)
    (band : dt*Real.sqrt l/2 ≤ 1) : angle dt k < angle dt l := by
  have h : -1 ≤ dt*Real.sqrt k/2 := by
    have : 0 ≤ dt*Real.sqrt k/2 := by positivity
    linarith
  have c := Real.sqrt_lt_sqrt hk he
  unfold angle
  exact mul_lt_mul_of_pos_left (Real.arcsin_lt_arcsin h
    (by nlinarith [mul_lt_mul_of_pos_left c hd]) band) (by norm_num)

theorem beat_rise (dt r s p q : ℝ) (hd : 0 < dt) (hr : 0 < r) (hp : 0 ≤ p)
    (h : r < s) (e : p-q < s^2-r^2) (band : dt*Real.sqrt (transverse s q)/2 ≤ 1) :
    beatAngle dt r p < beatAngle dt s q := by
  obtain ⟨u,v⟩ := both_rise hr h e
  have l : longitudinal s q ≤ transverse s q := by nlinarith [clock_gap s q]
  have k : dt*Real.sqrt (longitudinal s q)/2 ≤ 1 := by
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt l) hd.le) (by norm_num)) band
  exact add_lt_add (angle_rise _ _ _ hd (by unfold longitudinal; positivity) u k)
    (angle_rise _ _ _ hd (by unfold transverse; positivity) v band)

/-- If the two counter-rotating phasors move through the indicated angles,
    the beat moves through their sum, modulo phase wrapping. -/
theorem phase_product (u v : ℝ) (b : C3) :
    beat ![Complex.exp (-Complex.I*u)*b 0, Complex.exp (Complex.I*v)*b 1, (0:ℂ)] =
    Complex.exp (Complex.I*(u+v)) * beat b := by
  simp [beat,← Complex.exp_conj, mul_add,Complex.exp_add]
  ring

end
end LeanDarkEnergy.Line
