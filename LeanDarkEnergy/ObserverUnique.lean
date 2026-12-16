import LeanDarkEnergy.ObserverRules
namespace LeanDarkEnergy.Line.Enclose.Rules
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

theorem tilted {m n x y : ℝ} (hm : m ∈ Icc (0:ℝ) 1) (hn : n ∈ Icc (0:ℝ) 1)
    (mn : m < n) (l : 0 ≤ x) (p : x < y) (u : y ≤ 0.1) :
    weight m x*weight n y < weight n x*weight m y := by
  have a : x ∈ Icc (0:ℝ) 0.1 := ⟨l,p.le.trans u⟩
  have b : y ∈ Icc (0:ℝ) 0.1 := ⟨l.trans p.le,u⟩
  have v : 0 < 1-y := by linarith
  have w : 0 < 1-x := by linarith
  have q := mul_pos (sub_pos.mpr mn) (sub_pos.mpr
    (pow_lt_pow_left₀ (by linarith : 1-y < 1-x) v.le (by decide : (3:ℕ) ≠ 0)))
  have z : den n x * den m y < den m x * den n y := by
    unfold den
    linarith only [q]
  have r {t i : ℝ} (h : t ∈ Icc (0:ℝ) 1) (j : i ∈ Icc (0:ℝ) 0.1) : 0 < den t i :=
    lt_trans (by norm_num) (denom h j)
  rw [exactWeight hm a, exactWeight hn b,exactWeight hn a,exactWeight hm b,
      ← Real.sqrt_mul (div_nonneg w.le (r hm a).le),
      ← Real.sqrt_mul (div_nonneg w.le (r hn a).le), div_mul_div_comm,div_mul_div_comm]
  apply Real.sqrt_lt_sqrt (div_nonneg (mul_pos w v).le (mul_pos (r hm a) (r hn b)).le)
  exact div_lt_div_of_pos_left (mul_pos w v) (mul_pos (r hn a) (r hm b)) z

theorem strictSpan {m n a b c d : ℝ} (ab : a < b)
    (k : ∀ x ∈ Icc a b, c*weight m x ≤ d*weight n x)
    (w : ∃ x ∈ Icc a b, c*weight m x < d*weight n x) :
    c*span m a b < d*span n a b := by
  let f := fun x => d*weight n x-c*weight m x
  have p : 0 < ∫ x in a..b, f x := by
    obtain ⟨x,h,g⟩ := w
    exact intervalIntegral.integral_pos ab
      (((continuous_const.mul (cont n)).sub (continuous_const.mul (cont m))).continuousOn)
      (fun i l => sub_nonneg.mpr (k i ⟨l.1.le,l.2⟩)) ⟨x,h,sub_pos.mpr g⟩
  unfold f at p
  rw [intervalIntegral.integral_sub ((show Continuous (fun x => d*weight n x) from continuous_const.mul (cont n)).intervalIntegrable a b)
    ((show Continuous (fun x => c*weight m x) from continuous_const.mul (cont m)).intervalIntegrable a b),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at p
  exact sub_pos.mp p

theorem separation {m n x y : ℝ} (hm : m ∈ Icc (0:ℝ) 1) (hn : n ∈ Icc (0:ℝ) 1)
    (mn : m < n) (l : 0 < x) (p : x < y) (u : y ≤ 0.1) :
    span m 0 x * span n x y < span n 0 x * span m x y := by
  have k (i : ℝ) (hi : i ∈ Icc x y) :
      weight n i * span m 0 x < weight m i * span n 0 x := by
    have pos (j : ℝ) (hj : 0 ≤ j) (f : j < i) :
        weight n i * weight m j < weight m i * weight n j := by
      rw [mul_comm,mul_comm (weight m i)]
      exact tilted hm hn mn hj f (hi.2.trans u)
    apply strictSpan l
    · intro j hj
      rcases (hj.2.trans hi.1).eq_or_lt with rfl|e
      · exact le_of_eq (mul_comm _ _)
      · exact (pos j hj.1 e).le
    · exact ⟨0,⟨le_rfl,l.le⟩,pos 0 le_rfl (l.trans_le hi.1)⟩
  apply strictSpan p
  · intro i hi
    rw [mul_comm,mul_comm (span n 0 x)]
    exact (k i hi).le
  · refine ⟨x,⟨le_rfl,p.le⟩,?_⟩
    rw [mul_comm,mul_comm (span n 0 x)]
    exact k x ⟨le_rfl,p.le⟩

theorem unique {m n x y d e H G : ℝ} (hm : m ∈ Icc (0:ℝ) 1) (hn : n ∈ Icc (0:ℝ) 1)
    (l : 0 < x) (p : x < y) (u : y ≤ 0.1)
    (s : fitsBoth x y d e m H) (t : fitsBoth x y d e n G) : m = n := by
  rcases lt_trichotomy m n with v|v|v
  · have b := separation hm hn v l p u
    rw [s.2.1,s.2.2,t.2.1,t.2.2] at b
    linarith only [b]
  · exact v
  · have b := separation hn hm v l p u
    rw [s.2.1,s.2.2,t.2.1,t.2.2] at b
    linarith only [b]
#print axioms unique
end
end LeanDarkEnergy.Line.Enclose.Rules
