import LeanDarkEnergy.ChronoPorts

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

/-- Age increases towards the present. zHi is the older observation. -/
def avgRate (zLo zHi span : ℝ) :=
  Real.log ((1+zHi)/(1+zLo)) / span

theorem rate_bounds (a b t : ℝ) (ha : 0 < 1+a) (hb : 0 < 1+b) (ht : 0 < t) :
    (b-a)/(1+b)/t ≤ avgRate a b t ∧ avgRate a b t ≤ (b-a)/(1+a)/t := by
  have x := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have y := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div ha.ne' hb.ne'] at x
  rw [Real.log_div hb.ne' ha.ne'] at y
  unfold avgRate
  rw [Real.log_div hb.ne' ha.ne']
  have u : (b-a)/(1+b) = 1-(1+a)/(1+b) := by field_simp; ring
  have v : (b-a)/(1+a) = (1+b)/(1+a)-1 := by field_simp; ring
  rw [u,v]
  constructor <;> apply div_le_div_of_nonneg_right _ ht.le <;> linarith

theorem rate_positive (a b t : ℝ) (ha : 0 < 1+a) (hab : a < b) (ht : 0 < t) :
    0 < avgRate a b t := by
  have hb : 0 < 1+b := by linarith
  exact lt_of_lt_of_le (div_pos (div_pos (sub_pos.mpr hab) hb) ht)
    (rate_bounds a b t ha hb ht).1

/-- Sufficient condition for a robust order test without a log approximation. -/
theorem wrong_order (a b c d u v : ℝ) (ha : 0 ≤ a) (ab : a < b)
    (bc : b < c) (cd : c < d) (hu : 0 < u) (hv : 0 < v)
    (gap : (d-c)*u < (b-a)*v) :
    avgRate c d v < avgRate a b u := by
  have x : 0 < 1+b := by linarith
  have y : 0 < 1+c := by linarith
  have l := (rate_bounds a b u (by linarith) x hu).1
  have r := (rate_bounds c d v y (by linarith) hv).2
  apply lt_of_le_of_lt r
  apply lt_of_lt_of_le _ l
  rw [div_right_comm, div_right_comm (b-a)]
  exact lt_of_lt_of_le
    (div_lt_div_of_pos_right ((div_lt_div_iff₀ hv hu).mpr gap) y)
    (div_le_div_of_nonneg_left (div_pos (sub_pos.mpr ab) hu).le x (by linarith))

/-- Standard flat matter plus constant comparator. Equal fractions
    across epochs, at nonnegative redshifts, with one positive scale. -/
def flatSquare (m H z : ℝ) := H^2 * (1 + m*((1+z)^3-1))

theorem flat_direction (m H a b : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a) (hab : a ≤ b) :
    flatSquare m H a ≤ flatSquare m H b := by
  have h := pow_le_pow_left₀ (show 0 ≤ 1+a by linarith) (show 1+a ≤ 1+b by linarith) 3
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (by linarith only [h]) hm)) (sq_nonneg H)

/-- Only endpoint envelopes on bin averages are needed. -/
theorem excludes_envelopes (m H b c x y : ℝ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hy : 0 ≤ y) (h : y < x) (near : x^2 ≤ flatSquare m H b)
    (far : flatSquare m H c ≤ y^2) : False := by
  have q := le_trans (le_trans near (flat_direction m H b c hm hb hbc)) far
  nlinarith

end
end LeanDarkEnergy.Line
