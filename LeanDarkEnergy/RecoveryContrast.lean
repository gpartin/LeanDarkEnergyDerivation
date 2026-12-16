import LeanDarkEnergy.MaterialIntervals
import LeanDarkEnergy.HelixTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A sign and band test in native fields at a common epoch. The well
contribution is separated from the entire remaining optical product. -/
namespace LeanDarkEnergy.Station
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.Line LeanDarkEnergy.Line.Enclose.Rules
noncomputable section
set_option maxHeartbeats 1600000

structure Epoch where
  x : WaveHistory
  dt : ℝ
  live : Clump.Free axial dt x
  t : ℕ

namespace Epoch
variable (E : Epoch)

def now := (E.x E.t).2
def old := (E.x E.t).1
def obs (i : ℤ) := record axial i E.x E.t
def base (i : ℤ) := opticalBase axial E.dt E.old E.now i
def material (i : ℤ) := clockProduct axial E.dt E.old E.now i
def area (i : ℤ) := E.dt^2 * Complex.normSq (rayH E.now i)
def well (i : ℤ) := -radialCoefficient E.now i * E.area i / (E.base i).im
def other (i : ℤ) :=
  ((E.base i).re - density (E.now.psi i) * E.area i) / (E.base i).im
def lag (i : ℤ) := E.other i + E.well i

/-- With the well contribution taken out of the algebraic split the
remaining terms oppose or cancel the ordering. No dynamics are edited. -/
def driven (i j : ℤ) : Prop :=
  E.other j ≤ E.other i ∧ E.other i - E.other j < E.well j - E.well i

def ready (i : ℤ) : Prop :=
  0 < (E.base i).im ∧ 0 < E.lag i ∧
  0 < (E.material i).re ∧ 0 < (E.material i).im ∧ 0 < (E.obs i).energy

theorem optics (i : ℤ) :
    E.lag i = (productAt E.x E.t i).re / (productAt E.x E.t i).im := by
  have p : productAt E.x E.t i = E.base i - (radialPart E.dt E.now i : ℂ) := by
    unfold productAt rayH base old now
    rw [E.live E.t]
    exact opticalProduct _ _ _ _ _
  rw [p]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    lag,well,other,area,radialPart,loadTerm,rayH]
  ring

theorem phase (i : ℤ) (h : E.ready i) :
    (E.obs i).line = Real.pi/2 - Real.arctan (E.lag i) ∧
    (E.obs i).clock = (E.material i).arg ∧ valid (E.obs i) := by
  obtain ⟨v,l,r,k,p⟩ := h
  have im : 0 < (productAt E.x E.t i).im := by
    unfold productAt rayH
    rw [E.live E.t]
    simp only [opticalProduct,Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact v
  have re : 0 < (productAt E.x E.t i).re := by
    rw [E.optics,lt_div_iff₀ im,zero_mul] at l
    exact l
  have light : (E.obs i).line = Real.pi/2 - Real.arctan (E.lag i) := by
    change (productAt E.x E.t i).arg = _
    rw [phaseSlope _ re,← Real.arctan_inv_of_pos l,E.optics,inv_div]
  have clk : (E.obs i).clock = (E.material i).arg := by
    unfold obs
    rw [free_record axial i E.dt E.x E.live]
    exact clockProjection _ _ _ _ _
  refine ⟨light,clk,?_,?_,p⟩
  · rw [clk,phaseSlope _ r]
    exact Real.arctan_pos.mpr (div_pos k r)
  · rw [light]
    exact sub_pos.mpr (Real.arctan_lt_pi_div_two _)

theorem ordered {i j : ℤ} (hi : E.ready i) (hj : E.ready j)
    (same : (E.material i).arg = (E.material j).arg) (h : E.driven i j) :
    frequency (E.obs j) < frequency (E.obs i) := by
  have a := E.phase i hi
  have b := E.phase j hj
  have pos := a.2.2.1
  rw [a.2.1,same] at pos
  have w : E.lag i < E.lag j := by unfold lag; linarith only [h.2]
  rw [frequency,frequency,a.1,b.1,a.2.1,b.2.1,same]
  exact (div_lt_div_iff_of_pos_right pos).mpr (sub_lt_sub_left (Real.arctan_strictMono w) _)

private theorem atanLip {u v : ℝ} (p : 0 < u) (q : u < v) :
    Real.arctan v - Real.arctan u ≤ v-u := by
  have h := mul_pos (p.trans q) p
  have s : v * (-u) < 1 := by linarith
  rw [sub_eq_add_neg,← Real.arctan_neg,Real.arctan_add s]
  have d : 0 < 1 - v*(-u) := by linarith
  refine (Real.arctan_le_self (div_nonneg (by linarith) d.le)).trans ?_
  rw [div_le_iff₀ d]
  linarith only [mul_pos (sub_pos.mpr q) h]

/-- The inequalities are on the native force and phase products. A
positive outward drive at just one detector would be insufficient. -/
theorem colors {i j k : ℤ} (hi : E.ready i) (hj : E.ready j) (hk : E.ready k)
    (s : (E.material i).arg = (E.material j).arg)
    (t : (E.material j).arg = (E.material k).arg)
    (a : E.driven i j) (b : E.driven j k)
    (budget : 10*(E.lag k - E.lag i) ≤ Real.pi/2 - Real.arctan (E.lag i)) :
    0 < deficit (E.obs i) (E.obs j) ∧
    deficit (E.obs i) (E.obs j) < deficit (E.obs i) (E.obs k) ∧
    deficit (E.obs i) (E.obs k) ≤ 0.1 := by
  have w : E.lag i < E.lag k := by unfold lag; linarith only [a.2,b.2]
  obtain ⟨L,C,V⟩ := E.phase i hi
  obtain ⟨M,D,_⟩ := E.phase k hk
  have f : 0 < frequency (E.obs i) := div_pos V.2.1 V.1
  unfold deficit
  refine ⟨sub_pos.mpr ((div_lt_one f).mpr (E.ordered hi hj s a)),
    sub_lt_sub_left ((div_lt_div_iff_of_pos_right f).mpr (E.ordered hj hk t b)) _,?_⟩
  have ce : (E.obs k).clock = (E.obs i).clock := D.trans ((s.trans t).symm.trans C.symm)
  rw [frequency,frequency,ce,div_div_div_cancel_right₀ V.1.ne',sub_le_comm,le_div_iff₀ V.2.1]
  linarith only [L,M,budget,atanLip hi.2.1 w]

/-- A diagnostic of the proposed mechanism. With equal normalized
amplitude, clocks and other terms, a larger local chi density gives
a higher optical frequency. Motion through a recovering medium cannot
be inferred from the sign of that local change alone. -/
theorem densityDirection {i j : ℤ} (hi : E.ready i) (hj : E.ready j)
    (same : (E.material i).arg = (E.material j).arg)
    (otherEq : E.other i = E.other j)
    (gain : E.area i / (E.base i).im = E.area j / (E.base j).im)
    (nz : 0 < E.area i)
    (rise : density (E.now.chi i) < density (E.now.chi j)) :
    frequency (E.obs i) < frequency (E.obs j) := by
  have r : radialCoefficient E.now i < radialCoefficient E.now j := by
    unfold radialCoefficient
    apply div_lt_div_of_pos_right _ (by norm_num [chi0])
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    exact (show Odd 5 by decide).strictMono_pow (sub_lt_sub_right rise _)
  have w : E.well j < E.well i := by
    unfold well
    rw [mul_div_assoc,mul_div_assoc,← gain]
    exact mul_lt_mul_of_pos_right (neg_lt_neg r) (div_pos nz hi.1)
  exact E.ordered hj hi same.symm ⟨otherEq.le,by linarith⟩

/-- A sufficient and necessary sub-vacuum test for the positive
local well term in the active detector band. -/
theorem recoveryTest (i : ℤ) (h : 0 < E.area i) (v : 0 < (E.base i).im) :
    0 < E.well i ↔ density (E.now.chi i) < chi0^2 := by
  have m : 0 < chi0^8 := by norm_num [chi0]
  rw [well,lt_div_iff₀ v,zero_mul,mul_pos_iff_of_pos_right h,neg_pos,
    radialCoefficient,div_lt_iff₀ m,zero_mul]
  have m0 : (0:ℝ) = 3 * (0:ℝ)^5 := by norm_num
  have e : (density (E.now.chi i) - chi0^2)^5 < (0:ℝ)^5 ↔
      density (E.now.chi i) - chi0^2 < 0 :=
    (show Odd 5 by decide).strictMono_pow.lt_iff_lt
  rw [m0,mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 3),e,sub_neg]

end Epoch
end
end LeanDarkEnergy.Station
