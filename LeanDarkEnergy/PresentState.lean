import LeanDarkEnergy.C19ClockFlux
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Present-state implications. The comparison curve is an observer
diagnostic only. No cosmology is assumed in the native lattice equations. -/
namespace LeanDarkEnergy.PresentState
open LeanDarkEnergy.C19ClockFlux LeanDarkEnergy.SpectralAudit
noncomputable section

def x : ℝ := 1/3

theorem matched_population : normalizedPopulation x = 32/81 := by
  norm_num [x, normalizedPopulation]

theorem matched_clock : normalizedClockSq x = 59/81 := by
  norm_num [x, normalizedClockSq, normalizedPopulation]

theorem matched_clock_derivative :
    HasDerivAt normalizedClockSq (-53/27) x := by
  have h := ((hasDerivAt_id' x).const_sub 1).pow 5
  convert (hasDerivAt_id' x).add (h.const_mul 3) using 1
  · rfl
  norm_num [x]

theorem matched_clock_slope : clockLogResponse x = -53/59 := by
  norm_num [x, clockLogResponse, normalizedClockSq, normalizedPopulation]

theorem matched_charge_slope : phaseChargeLogResponse x = -348/59 := by
  rw [phaseChargeLogResponse, matched_clock_slope]
  norm_num [x]

/-- Conditional differential on the supported family. -/
theorem fixed_charge_blocks_drift (r : ℝ)
    (h : phaseChargeLogResponse x * r = 0) : r = 0 := by
  rw [matched_charge_slope] at h
  linarith

theorem edge_deficit (a b c : ℝ) :
    2 * faceSymbol a b c - edgeSymbol a b c =
    4 * ((1-Real.cos a)*(1-Real.cos b) + (1-Real.cos a)*(1-Real.cos c) +
      (1-Real.cos b)*(1-Real.cos c)) := by
  unfold faceSymbol edgeSymbol
  ring

theorem edge_bound (a b c : ℝ) (hk : 0 < c19Symbol a b c) :
    edgeSymbol a b c / c19Symbol a b c ≤ 2/3 := by
  have ha := sub_nonneg.mpr (Real.cos_le_one a)
  have hb := sub_nonneg.mpr (Real.cos_le_one b)
  have hc := sub_nonneg.mpr (Real.cos_le_one c)
  have h : 0 ≤ 2 * faceSymbol a b c - edgeSymbol a b c := by
    rw [edge_deficit]
    positivity
  apply (div_le_iff₀ hk).mpr
  unfold c19Symbol
  linarith

theorem edge_excludes_count (a b c : ℝ) (hk : 0 < c19Symbol a b c) :
    edgeSymbol a b c / c19Symbol a b c < 13/19 :=
  lt_of_le_of_lt (edge_bound a b c hk) (by norm_num)

/-- Late-time flat matter plus constant comparator. -/
def rateSq (f z : ℝ) : ℝ := (1-f)*(1+z)^3 + f
def inferred (y z : ℝ) : ℝ := ((1+z)^3-y)/((1+z)^3-1)

theorem today_degenerate (f : ℝ) : rateSq f 0 = 1 := by
  unfold rateSq
  ring

theorem recover_fraction (f z : ℝ) (hz : (1+z)^3 ≠ 1) :
    inferred (rateSq f z) z = f := by
  unfold inferred rateSq
  apply (div_eq_iff (sub_ne_zero.mpr hz)).mpr
  ring

theorem count_slope :
    HasDerivAt (rateSq (13/19)) (18/19) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).const_add 1).pow 3).const_mul (1-13/19)
  convert h.add_const (13/19) using 1
  · rfl
  norm_num

/-- Only a separately derived change of the curve can move the inference. -/
theorem history_correction (z residual : ℝ) (hz : (1+z)^3 ≠ 1) :
    inferred (rateSq (13/19) z + residual) z =
      13/19 - residual / ((1+z)^3-1) := by
  unfold inferred rateSq
  have hn := sub_ne_zero.mpr hz
  field_simp
  ring

end
end LeanDarkEnergy.PresentState
