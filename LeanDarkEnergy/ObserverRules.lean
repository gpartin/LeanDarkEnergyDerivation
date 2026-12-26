import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import LeanDarkEnergy.ApparentModel
namespace LeanDarkEnergy.Line.Enclose.Rules
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

/-- x = 1 - F/F0. Continuous extension outside the small observational
domain only. On the domain the max disappears by 'exactWeight'. -/
def den (m x : ℝ) := m+(1-m)*(1-x)^3
def weight (m x : ℝ) := Real.sqrt ((1-x)/max (1/2) (den m x))
def span (m a b : ℝ) := ∫ x in a..b, weight m x
def gap (x y d e m : ℝ) := e*span m 0 x - d*span m x y
def fitsBoth (x y d e m H : ℝ) := 0 < H ∧ span m 0 x = H*d ∧ span m x y = H*e

theorem denom {m x : ℝ} (hm : m ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 0.1) :
    1/2 < den m x := by
  have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.9)
    (by linarith [hx.2] : 0.9 ≤ 1-x) 3
  unfold den
  nlinarith [hm.1,hm.2,mul_le_mul_of_nonneg_left t (sub_nonneg.mpr hm.2)]

theorem exactWeight {m x : ℝ} (hm : m ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 0.1) :
    weight m x = Real.sqrt ((1-x)/den m x) := by
  rw [weight,max_eq_right (denom hm hx).le]

theorem reciprocal {m x : ℝ} (hm : m ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 0.1) :
    0 < weight m x ∧ weight m x ^ 2 * speedSqA m 1 (1-x) = 1 := by
  have a : 0 < 1-x := by linarith [hx.2]
  have b : 0 < den m x := by linarith [denom hm hx]
  rw [exactWeight hm hx]
  refine ⟨Real.sqrt_pos.mpr (by positivity),?_⟩
  rw [Real.sq_sqrt (by positivity),speedSqA]
  field_simp
  unfold den
  ring

theorem joint : Continuous (Function.uncurry weight) := by
  have hnum : Continuous (fun p : ℝ × ℝ => (1:ℝ) - p.2) :=
    continuous_const.sub continuous_snd
  have hleft : Continuous (fun p : ℝ × ℝ => (1:ℝ) - p.1) :=
    continuous_const.sub continuous_fst
  have hden : Continuous (fun p : ℝ × ℝ => den p.1 p.2) := by
    unfold den
    exact continuous_fst.add (hleft.mul (hnum.pow 3))
  have hmax : Continuous (fun p : ℝ × ℝ => max (1/2:ℝ) (den p.1 p.2)) :=
    continuous_const.max hden
  have hn (p : ℝ × ℝ) : max (1/2:ℝ) (den p.1 p.2) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _))
  have hquot : Continuous (fun p : ℝ × ℝ => (1-p.2)/max (1/2:ℝ) (den p.1 p.2)) :=
    hnum.div hmax hn
  exact hquot.sqrt

attribute [local irreducible] weight den

theorem cont (m : ℝ) : Continuous (weight m) := by
  have h : Continuous (fun x : ℝ => (m,x)) := continuous_const.prodMk continuous_id
  exact joint.comp h

theorem continuousSpan (a b : ℝ) : Continuous (fun m => span m a b) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' joint a b

theorem positive {m a b : ℝ} (hm : m ∈ Icc (0:ℝ) 1)
    (l : 0 ≤ a) (ab : a < b) (u : b ≤ 0.1) : 0 < span m a b := by
  refine intervalIntegral.integral_pos ab (cont m).continuousOn
    (fun x h => (reciprocal hm ⟨l.trans h.1.le,h.2.trans u⟩).1.le) ?_
  exact ⟨a,⟨le_rfl,ab.le⟩,(reciprocal hm ⟨l,ab.le.trans u⟩).1⟩

theorem solve {x y d e lo hi : ℝ} (hx : 0 < x) (ux : x ≤ 0.1) (hd : 0 < d)
    (l : 0 ≤ lo) (le : lo < hi) (u : hi ≤ 1)
    (a : gap x y d e lo < 0) (b : 0 < gap x y d e hi) :
    ∃ m H, lo < m ∧ m < hi ∧ fitsBoth x y d e m H := by
  have c : Continuous (gap x y d e) :=
    (continuous_const.mul (continuousSpan 0 x)).sub (continuous_const.mul (continuousSpan x y))
  obtain ⟨m,⟨v,w⟩,h⟩ := intermediate_value_Icc le.le c.continuousOn (show (0:ℝ) ∈
    Icc (gap x y d e lo) (gap x y d e hi) from ⟨a.le,b.le⟩)
  have z := positive (m:=m) ⟨l.trans v,w.trans u⟩ le_rfl hx ux
  refine ⟨m,span m 0 x/d,v.lt_of_ne ?_,w.lt_of_ne ?_,div_pos z hd,
    (div_mul_cancel₀ _ hd.ne').symm,?_⟩
  · rintro rfl; linarith only [a,h]
  · rintro rfl; linarith only [b,h]
  · unfold gap at h
    field_simp
    linarith only [h]

/-- Expansion and the signs of finite changes of speed in the comparator. -/
theorem switch (m H a b : ℝ) (sa : 0 < a) (sb : 0 < b) :
    speedSqA m H b - speedSqA m H a =
      H^2*(b-a)/(a*b)*((1-m)*a*b*(a+b)-m) := by
  unfold speedSqA
  field_simp
  ring

theorem examples : speedSqA (6/19) 1 (1/2) < speedSqA (6/19) 1 (1/3) ∧
    speedSqA (6/19) 1 (3/4) < speedSqA (6/19) 1 1 ∧
    (1-(6/19:ℝ)) = 13/19 := by norm_num [speedSqA]

#print axioms solve
#print axioms reciprocal
#print axioms switch
#print axioms examples
end
end LeanDarkEnergy.Line.Enclose.Rules
