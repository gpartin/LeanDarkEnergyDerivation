import LeanDarkEnergy.ObserverFamily

/-! Exact two-interval inference. All ages here are inputs to an observer
comparison. The example ages are constructed from the comparator only. -/
namespace LeanDarkEnergy.Line.Enclose.Rules
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

theorem increasingWeight {m x y : ℝ} (hm : m ∈ Icc (0:ℝ) (1/3))
    (l : 0 ≤ x) (p : x < y) (u : y ≤ 0.1) : weight m x < weight m y := by
  have h : m ∈ Icc (0:ℝ) 1 := ⟨hm.1,by linarith [hm.2]⟩
  have a : 0 < 1-y := by linarith
  have b : 0 < 1-x := by linarith
  have f : (2/3:ℝ)*0.9*0.9*1.8 ≤ (1-m)*(1-y)*(1-x)*((1-y)+(1-x)) := by
    have k : 2/3 ≤ 1-m := by linarith [hm.2]
    gcongr <;> linarith
  have sign : 0 < (1-m)*(1-y)*(1-x)*((1-y)+(1-x))-m := by linarith [hm.2]
  have less : speedSqA m 1 (1-y) < speedSqA m 1 (1-x) := by
    apply sub_pos.mp
    rw [switch m 1 _ _ a b]
    exact mul_pos (div_pos (mul_pos (by norm_num) (by linarith)) (mul_pos a b)) sign
  obtain ⟨wx,ax⟩ := reciprocal h (show x ∈ Icc (0:ℝ) 0.1 from ⟨l,p.le.trans u⟩)
  obtain ⟨wy,ay⟩ := reciprocal h (show y ∈ Icc (0:ℝ) 0.1 from ⟨l.trans p.le,u⟩)
  have pos : 0 ≤ speedSqA m 1 (1-y) := by
    by_contra! neg
    linarith only [ay,mul_neg_of_pos_of_neg (pow_pos wy 2) neg]
  by_contra! rev
  have bad := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ wy.le rev 2) pos)
    (mul_lt_mul_of_pos_left less (pow_pos wx 2))
  linarith only [bad,ax,ay]

theorem splitAge {m x y : ℝ} (hm : m ∈ Icc (0:ℝ) (1/3))
    (l : 0 < x) (p : x < y) (u : y ≤ 0.1) :
    span m 0 x < x * weight m x ∧ (y-x) * weight m x < span m x y := by
  have c : Continuous (fun _ : ℝ => weight m x) := continuous_const
  have q := p.le.trans u
  constructor
  · have r : 0 < ∫ t in (0:ℝ)..x, weight m x - weight m t := by
      apply intervalIntegral.integral_pos l (c.sub (cont m)).continuousOn
      · intro t ht
        rcases ht.2.eq_or_lt with h|h
        · simp [h]
        exact sub_nonneg.mpr (increasingWeight hm ht.1.le h q).le
      exact ⟨0,⟨le_rfl,l.le⟩,sub_pos.mpr (increasingWeight hm le_rfl l q)⟩
    rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) ((cont m).intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,sub_zero] at r
    exact sub_pos.mp r
  · have r : 0 < ∫ t in x..y, weight m t - weight m x := by
      apply intervalIntegral.integral_pos p ((cont m).sub c).continuousOn
      · intro t ht
        exact sub_nonneg.mpr (increasingWeight hm l.le ht.1 (ht.2.trans u)).le
      exact ⟨y,⟨p.le,le_rfl⟩,sub_pos.mpr (increasingWeight hm l.le p u)⟩
    rw [intervalIntegral.integral_sub ((cont m).intervalIntegrable _ _) (c.intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul] at r
    exact sub_pos.mp r

/-- The one scale-free condition is necessary and sufficient. In this
range it also gives positive and increasing finite expansion rates. -/
theorem oneCondition {m x y d e : ℝ} (hm : m ∈ Icc (0:ℝ) (1/3))
    (l : 0 < x) (p : x < y) (u : y ≤ 0.1) (hd : 0 < d) (he : 0 < e) :
    gap x y d e m = 0 ↔
      (0 < (y-x)/e ∧ (y-x)/e < x/d) ∧
      ∃ H, fitsBoth x y d e m H ∧
        ∀ n G, n ∈ Icc (0:ℝ) 1 → fitsBoth x y d e n G → n = m := by
  have h : m ∈ Icc (0:ℝ) 1 := ⟨hm.1,by linarith [hm.2]⟩
  constructor
  · intro z
    have fit : fitsBoth x y d e m (span m 0 x/d) := by
      refine ⟨div_pos (positive h le_rfl l (p.le.trans u)) hd,
        (div_mul_cancel₀ _ hd.ne').symm,?_⟩
      unfold gap at z
      field_simp
      linarith only [z]
    refine ⟨⟨div_pos (sub_pos.mpr p) he,?_⟩,_,fit,fun _ _ hn g => unique hn h l p u g fit⟩
    obtain ⟨a,b⟩ := splitAge hm l p u
    rw [div_lt_div_iff₀ he hd]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ weight m x from
      (reciprocal h ⟨l.le,p.le.trans u⟩).1.le)
    unfold gap at z
    linarith only [mul_lt_mul_of_pos_right a he,mul_lt_mul_of_pos_right b hd,z]
  · rintro ⟨_,H,⟨_,a,b⟩,_⟩
    rw [gap,a,b]
    ring

/-- Examples at the inference layer. The two intervals are calculated
from m at unit scale. No native clock-reading claim is made. -/
def comparison (m : ℝ) : Prop :=
    let x : ℝ := 1/100
    let y : ℝ := 1/20
    let d := span m 0 x
    let e := span m x y
    0 < d ∧ 0 < e ∧ (0 < (y-x)/e ∧ (y-x)/e < x/d) ∧
    ∃ H, fitsBoth x y d e m H ∧
      ∀ n G, n ∈ Icc (0:ℝ) 1 → fitsBoth x y d e n G → n = m

theorem comparisonExample (m : ℝ) (hm : m ∈ Icc (0:ℝ) (1/3)) : comparison m := by
  have h : m ∈ Icc (0:ℝ) 1 := ⟨hm.1,by linarith [hm.2]⟩
  have d := positive (a:=0) (b:=1/100) h le_rfl (by norm_num) (by norm_num)
  have e := positive (a:=1/100) (b:=1/20) h (by norm_num) (by norm_num) (by norm_num)
  refine ⟨d,e,(oneCondition hm (by norm_num) (by norm_num) (by norm_num) d e).mp ?_⟩
  unfold gap
  ring

theorem suppliedNumbers :
    (1:ℝ)/(1-1/100)-1 = 1/99 ∧ (1:ℝ)/(1-1/20)-1 = 1/19 ∧
    (1:ℝ)-63/200 = 137/200 ∧ (1:ℝ)-6/19 = 13/19 ∧
    (6/19:ℝ)-63/200 = 3/3800 ∧ |(6/19:ℝ)-63/200| < 7/1000 := by norm_num

theorem nominalComparison : comparison (63/200) := comparisonExample (63/200) (by norm_num [Set.mem_Icc])
theorem geometryComparison : comparison (6/19) := comparisonExample (6/19) (by norm_num [Set.mem_Icc])

/-- Sufficient test for a supplied matter interval, using only its endpoints.
No best-fit search or extra acceleration premise. -/
theorem bracket {x y d e lo hi : ℝ} (l : 0 < x) (p : x < y) (u : y ≤ 0.1)
    (hd : 0 < d) (he : 0 < e) (a : 0 ≤ lo) (b : lo < hi) (c : hi ≤ 1/3)
    (left : gap x y d e lo < 0) (right : 0 < gap x y d e hi) :
    (0 < (y-x)/e ∧ (y-x)/e < x/d) ∧
    ∃ m H, lo < m ∧ m < hi ∧ fitsBoth x y d e m H ∧
      ∀ n G, n ∈ Icc (0:ℝ) 1 → fitsBoth x y d e n G → n = m := by
  obtain ⟨m,H,r,s,f⟩ := solve l (p.le.trans u) hd a b (by linarith) left right
  have h : m ∈ Icc (0:ℝ) (1/3) := ⟨a.trans r.le,s.le.trans c⟩
  have z : gap x y d e m = 0 := by rw [gap,f.2.1,f.2.2]; ring
  obtain ⟨acc,G,t,v⟩ := (oneCondition h l p u hd he).mp z
  exact ⟨acc,m,G,r,s,t,v⟩

end
end LeanDarkEnergy.Line.Enclose.Rules
