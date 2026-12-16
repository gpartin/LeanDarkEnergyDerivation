import LeanDarkEnergy.StationPeriod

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

/-- Algebraic enclosure, independent of how the instrument errors were obtained. -/
theorem ratio_bounds {a b da db : ℝ} (u : 0 < a-da) (v : 0 < b-db)
    (x y : ℝ) (ex : |x-a| ≤ da) (ey : |y-b| ≤ db) :
    (a-da)/(b+db) ≤ x/y ∧ x/y ≤ (a+da)/(b-db) := by
  obtain ⟨xa,xb⟩ := abs_le.mp ex
  obtain ⟨ya,yb⟩ := abs_le.mp ey
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have pos : 0 < b+db := by linarith
  constructor
  · rw [div_le_div_iff₀ pos hy]
    exact mul_le_mul (by linarith) (by linarith) hy.le hx.le
  · rw [div_le_div_iff₀ hy v]
    exact mul_le_mul (by linarith) (by linarith) v.le (by linarith)

theorem line_bounds (a b : Sample) (da db x y : ℝ)
    (u : 0 < frequency a-da) (v : 0 < frequency b-db)
    (ex : |x-frequency a| ≤ da) (ey : |y-frequency b| ≤ db) :
    (frequency a-da)/(frequency b+db) - 1 ≤ x/y-1 ∧
    x/y-1 ≤ (frequency a+da)/(frequency b-db) - 1 := by
  obtain ⟨h,k⟩ := ratio_bounds u v x y ex ey
  exact ⟨sub_le_sub_right h _,sub_le_sub_right k _⟩

theorem distance_bounds (a b : Sample) (da db x y : ℝ)
    (u : 0 < power a-da) (v : 0 < power b-db)
    (ex : |x-power a| ≤ da) (ey : |y-power b| ≤ db) :
    Real.sqrt ((power a-da)/(power b+db)) ≤ Real.sqrt (x/y) ∧
    Real.sqrt (x/y) ≤ Real.sqrt ((power a+da)/(power b-db)) := by
  obtain ⟨h,k⟩ := ratio_bounds u v x y ex ey
  exact ⟨Real.sqrt_le_sqrt h,Real.sqrt_le_sqrt k⟩

/-- Identifiability check. If the emitted line at each station is free,
    every positive transfer ratio fits a given observed positive frequency. -/
theorem unknown_line (b : Sample) (hb : valid b) (r : ℝ) (hr : 0 < r) :
    ∃ f : ℝ, 0 < f ∧ f / frequency b = r := by
  have k : 0 < frequency b := div_pos hb.2.1 hb.1
  exact ⟨r * frequency b,mul_pos hr k,mul_div_cancel_right₀ _ k.ne'⟩

theorem unknown_luminosity (b : Sample) (hb : valid b) (d : ℝ) (hd : 0 < d) :
    ∃ L : ℝ, 0 < L ∧ L / d^2 = power b := by
  have k : 0 < power b := div_pos hb.2.2 hb.1
  exact ⟨power b * d^2,mul_pos k (by positivity),mul_div_cancel_right₀ _ (by positivity)⟩

/-- A control pulse with resolved opposite color excludes a common
    strictly red interpretation if its error is smaller than that sign gap. -/
theorem sign_robust (z e x : ℝ) (u : z+e < 0) (v : |x-z| ≤ e) : x < 0 := by
  linarith [(abs_le.mp v).2]

def bracket (a b : Sample) (zl zh dl dh : ℝ) :=
  valid a ∧ valid b ∧ zl < redshift a b ∧ redshift a b < zh ∧
  dl < distance a b ∧ distance a b < dh

theorem by_squares (a b : Sample) (zl zh dl dh : ℝ) (x : valid a) (y : valid b)
    (zz : zl < redshift a b ∧ redshift a b < zh)
    (l : 0 ≤ dl) (p : 0 < dh)
    (lo : dl^2 < (a.energy*b.clock)/(b.energy*a.clock))
    (hi : (a.energy*b.clock)/(b.energy*a.clock) < dh^2) :
    bracket a b zl zh dl dh := by
  rw [← measured_distance_sq a b x y] at lo hi
  have u : 0 ≤ distance a b := Real.sqrt_nonneg _
  exact ⟨x,y,zz.1,zz.2,by nlinarith,by nlinarith⟩

end
end LeanDarkEnergy.Station
