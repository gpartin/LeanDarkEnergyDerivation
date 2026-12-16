import LeanDarkEnergy.ObserverInterface

/-! Invert the fraction test with independently supplied clock intervals.
No elapsed time is assigned from the comparison integral. -/
namespace LeanDarkEnergy.Line.Enclose.Rules
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

private theorem meanBounds {a b : ℝ} (l : 0 ≤ a) (ab : a < b) (u : b ≤ 0.1) :
    b-a < span (6/19) a b ∧ span (6/19) a b < (b-a)*(20/19) := by
  have hm : (6/19:ℝ) ∈ Icc (0:ℝ) (1/3) := by constructor <;> norm_num
  have zero : weight (6/19) 0 = 1 := by norm_num [weight,den]
  have top : weight (6/19) 0.1 < 20/19 := by
    rw [weight,Real.sqrt_lt' (by norm_num)]
    norm_num [den]
  have lo (t : ℝ) (h : t ∈ Ioc a b) : 1 < weight (6/19) t := by
    rw [← zero]
    exact increasingWeight hm le_rfl (l.trans_lt h.1) (h.2.trans u)
  have hi (t : ℝ) (h : t ∈ Icc a b) : weight (6/19) t < 20/19 := by
    rcases (h.2.trans u).eq_or_lt with e|e
    · exact e.symm ▸ top
    exact (increasingWeight hm (l.trans h.1) e le_rfl).trans top
  have c (v : ℝ) : Continuous (fun _ : ℝ => v) := continuous_const
  constructor
  · have p : 0 < ∫ t in a..b, weight (6/19) t - 1 := by
      apply intervalIntegral.integral_pos ab ((cont _).sub (c 1)).continuousOn
      · exact fun t h => sub_nonneg.mpr (lo t h).le
      exact ⟨b,⟨ab.le,le_rfl⟩,sub_pos.mpr (lo b ⟨ab,le_rfl⟩)⟩
    rw [intervalIntegral.integral_sub ((cont _).intervalIntegrable _ _) ((c 1).intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,mul_one] at p
    exact sub_pos.mp p
  · have p : 0 < ∫ t in a..b, 20/19 - weight (6/19) t := by
      apply intervalIntegral.integral_pos ab ((c _).sub (cont _)).continuousOn
      · exact fun t h => sub_nonneg.mpr (hi t ⟨h.1.le,h.2⟩).le
      exact ⟨b,⟨ab.le,le_rfl⟩,sub_pos.mpr (hi b ⟨ab.le,le_rfl⟩)⟩
    rw [intervalIntegral.integral_sub ((c _).intervalIntegrable _ _) ((cont _).intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul] at p
    exact sub_pos.mp p

/-- Algebraic endpoint tests. For any positive independent ages the
earlier mean rate has to be strictly between 95% and 100% of the recent
one for an exact 6/19 fit in this band. -/
theorem rateSigns {x y d e : ℝ} (hx : 0 < x) (xy : x < y) (uy : y ≤ 0.1)
    (hd : 0 < d) (he : 0 < e) :
    (20 * d * (y-x) ≤ 19 * e * x → 0 < gap x y d e (6/19)) ∧
    (e*x ≤ d*(y-x) → gap x y d e (6/19) < 0) := by
  constructor
  · intro h
    have a := (meanBounds le_rfl hx (xy.le.trans uy)).1
    have b := (meanBounds hx.le xy uy).2
    unfold gap
    linarith only [h,mul_lt_mul_of_pos_left a he,mul_lt_mul_of_pos_left b hd]
  · intro h
    have hm : (6/19:ℝ) ∈ Icc (0:ℝ) (1/3) := by constructor <;> norm_num
    obtain ⟨a,b⟩ := splitAge hm hx xy uy
    have w := (reciprocal (m:=6/19) (by constructor <;> norm_num) ⟨hx.le,xy.le.trans uy⟩).1
    unfold gap
    linarith only [mul_le_mul_of_nonneg_right h w.le,mul_lt_mul_of_pos_left a he,
      mul_lt_mul_of_pos_left b hd]

/-- The same ages cannot yield two far colors at this target. -/
theorem farColor {x d e : ℝ} (hx : 0 < x) (hd : 0 < d) (he : 0 < e)
    (room : x + e*x/d ≤ 0.1) :
    ∃! y, x < y ∧ y ≤ 0.1 ∧ gap x y d e (6/19) = 0 := by
  let a := x + (19/20)*(e*x/d)
  let b := x + e*x/d
  have xp : 0 < e*x/d := by positivity
  have xa : x < a := by unfold a; linarith
  have ab : a ≤ b := by unfold a b; linarith
  have eq : d*(e*x/d) = e*x := by field_simp
  have l := (rateSigns hx xa (ab.trans room) hd he).1 (by unfold a; linarith only [eq])
  have r := (rateSigns hx (xa.trans_le ab) room hd he).2 (by unfold b; linarith only [eq])
  have c : Continuous (fun y => -gap x y d e (6/19)) := by
    have v : Continuous (fun y => span (6/19) x y) :=
      (spanEndpoints _).comp (continuous_const.prodMk continuous_id)
    exact (continuous_const.sub (continuous_const.mul v)).neg
  obtain ⟨y,h,z⟩ := intermediate_value_Icc ab c.continuousOn
    (show (0:ℝ) ∈ Icc (-gap x a d e (6/19)) (-gap x b d e (6/19)) from
      ⟨neg_nonpos.mpr l.le,neg_nonneg.mpr r.le⟩)
  have gz := neg_eq_zero.mp z
  have strict (j k : ℝ) (hj : 0 ≤ j) (jk : j < k) (hk : k ≤ 0.1) :
      gap x k d e (6/19) < gap x j d e (6/19) := by
    have p := positive (m:=6/19) (by constructor <;> norm_num) hj jk hk
    have add : span (6/19) x j + span (6/19) j k = span (6/19) x k :=
      intervalIntegral.integral_add_adjacent_intervals
        ((cont _).intervalIntegrable _ _) ((cont _).intervalIntegrable _ _)
    rw [gap,gap,← add,mul_add]
    linarith only [mul_pos hd p]
  have xy := xa.trans_le h.1
  have yu := h.2.trans room
  refine ⟨y,⟨xy,yu,gz⟩,?_⟩
  rintro t ⟨xt,tu,tz⟩
  rcases lt_trichotomy t y with f|f|f
  · linarith only [strict t y (hx.trans xt).le f yu,tz,gz]
  · exact f
  · linarith only [strict y t (hx.trans xy).le f tu,tz,gz]

/-- A continuous family crossing two algebraic endpoints suffices.
No target integral, observed fraction or fit appears in the family data. -/
theorem rateCrossing {a b : ℝ} (ab : a ≤ b) (x y d e : ℝ → ℝ)
    (cx : ContinuousOn x (Icc a b)) (cy : ContinuousOn y (Icc a b))
    (cd : ContinuousOn d (Icc a b)) (ce : ContinuousOn e (Icc a b))
    (ok : ∀ t ∈ Icc a b, 0 < x t ∧ x t < y t ∧ y t ≤ 0.1 ∧ 0 < d t ∧ 0 < e t)
    (left : e a*x a ≤ d a*(y a-x a))
    (right : 20*d b*(y b-x b) ≤ 19*e b*x b) :
    ∃ t ∈ Icc a b, (0 < (y t-x t)/e t ∧ (y t-x t)/e t < x t/d t) ∧
      ∃ H, fitsBoth (x t) (y t) (d t) (e t) (6/19) H ∧
        ∀ n G, n ∈ Icc (0:ℝ) 1 → fitsBoth (x t) (y t) (d t) (e t) n G → n = 6/19 := by
  obtain ⟨p,q,u,j,k⟩ := ok a ⟨le_rfl,ab⟩
  obtain ⟨r,s,v,f,g⟩ := ok b ⟨ab,le_rfl⟩
  obtain ⟨t,ht,H,fit,uniq⟩ := fixedFraction (m:=6/19) (by constructor <;> norm_num)
    ab x y d e cx cy cd ce ok ((rateSigns p q u j k).2 left).le
      ((rateSigns r s v f g).1 right).le
  obtain ⟨l,w,z,h,i⟩ := ok t ht
  refine ⟨t,ht,(oneCondition (m:=6/19) (by constructor <;> norm_num) l w z h i).mp ?_⟩
  rw [gap,fit.2.1,fit.2.2]
  ring

end
end LeanDarkEnergy.Line.Enclose.Rules
