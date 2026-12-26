import LeanDarkEnergy.ObserverUnique

/-! Fix the proposed fraction and vary a family of observer readings.
The family and its validity must be proved from the action separately. -/
namespace LeanDarkEnergy.Line.Enclose.Rules
open Set MeasureTheory
noncomputable section

theorem spanEndpoints (m : ℝ) : Continuous (fun p : ℝ × ℝ => span m p.1 p.2) := by
  have c : Continuous (span m 0) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (f := fun (_ : ℝ) t => weight m t)
      (show Continuous (fun p : ℝ × ℝ => weight m p.2) from (cont m).comp continuous_snd)
      (a₀ := 0) (s := fun t : ℝ => t) continuous_id
  have eq : (fun p : ℝ × ℝ => span m p.1 p.2) =
      fun p => span m 0 p.2 - span m 0 p.1 := by
    funext p
    exact eq_sub_iff_add_eq.mpr (by
      rw [add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((cont m).intervalIntegrable _ _) ((cont m).intervalIntegrable _ _))
  rw [eq]
  exact (c.comp continuous_snd).sub (c.comp continuous_fst)

attribute [local irreducible] weight den span gap fitsBoth

/-- A sufficient rule for any family. The sign and admissibility hypotheses
must hold on one parameter interval. The time scale is common to both bins. -/
theorem fixedFraction {m a b : ℝ} (hm : m ∈ Icc (0:ℝ) 1) (ab : a ≤ b)
    (x y d e : ℝ → ℝ)
    (cx : ContinuousOn x (Icc a b)) (cy : ContinuousOn y (Icc a b))
    (cd : ContinuousOn d (Icc a b)) (ce : ContinuousOn e (Icc a b))
    (valid : ∀ t ∈ Icc a b, 0 < x t ∧ x t < y t ∧ y t ≤ 0.1 ∧ 0 < d t ∧ 0 < e t)
    (left : gap (x a) (y a) (d a) (e a) m ≤ 0)
    (right : 0 ≤ gap (x b) (y b) (d b) (e b) m) :
    ∃ t ∈ Icc a b, ∃ H, fitsBoth (x t) (y t) (d t) (e t) m H ∧
      ∀ n G, n ∈ Icc (0:ℝ) 1 → fitsBoth (x t) (y t) (d t) (e t) n G → n = m := by
  let g (t : ℝ) := gap (x t) (y t) (d t) (e t) m
  have c : ContinuousOn g (Icc a b) := by
    have p : ContinuousOn (fun t => span m 0 (x t)) (Icc a b) :=
      (spanEndpoints m).comp_continuousOn (continuousOn_const.prodMk cx)
    have q : ContinuousOn (fun t => span m (x t) (y t)) (Icc a b) :=
      (spanEndpoints m).comp_continuousOn (cx.prodMk cy)
    unfold g gap
    exact (ce.mul p).sub (cd.mul q)
  obtain ⟨t,ht,zero⟩ := intermediate_value_Icc ab c (show (0:ℝ) ∈ Icc (g a) (g b) from
    ⟨left,right⟩)
  obtain ⟨p,q,u,h,_⟩ := valid t ht
  have fit : fitsBoth (x t) (y t) (d t) (e t) m (span m 0 (x t)/d t) := by
    unfold fitsBoth
    refine ⟨div_pos (positive hm le_rfl p (q.le.trans u)) h,
      (div_mul_cancel₀ _ h.ne').symm,?_⟩
    unfold g gap at zero
    field_simp
    linarith only [zero]
  exact ⟨t,ht,_,fit,fun _ _ hn f => unique hn hm p q u f fit⟩

end
end LeanDarkEnergy.Line.Enclose.Rules
