import LeanDarkEnergy.SlabSeed

namespace LeanDarkEnergy.Slab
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
open scoped Classical
open Complex (normSq)
def path (p : Pair) (s : ℝ) : Pair :=
  (Regional.segment p.1 testPair.1 s, Regional.segment p.2 testPair.2 s)

theorem path_zero (p : Pair) : path p 0 = p := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [path,Regional.segment]

theorem path_one (p : Pair) : path p 1 = testPair := by
  have h (a b : Layer) : Regional.segment a b 1 = b := by
    rcases b with ⟨x,y⟩
    simp [Regional.segment]
  exact Prod.ext (h _ _) (h _ _)

theorem analytic_rate (p q : Layer) (s : ℝ) :
    AnalyticAt ℝ (fun t => ∑ i ∈ strip, influx (Regional.segment p q t) i) s := by
  have k (a b : ℂ) : AnalyticAt ℝ (fun t : ℝ => a + (t:ℂ)*b) s :=
    analyticAt_const.add ((Complex.ofRealCLM.analyticAt s).mul analyticAt_const)
  have a (i : Site) (j : Fin 3) :
      AnalyticAt ℝ (fun t => crossAreaField (Regional.segment p q t) i j) s := by
    fin_cases j <;> simp only [crossAreaField,standardCross,Regional.segment] <;>
      exact ((k _ _).mul (k _ _)).sub ((k _ _).mul (k _ _))
  unfold influx flux phaseInflow imagPair
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro d _
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (Complex.imCLM.analyticAt _).comp
    (((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (a i j)).mul
      (a (grid.neighbor i d) j))

theorem analytic_motion (p : Pair) (s : ℝ) :
    AnalyticAt ℝ (fun t => shifts (path p t)) s := by
  have m (a b : Layer) (u : Finset Site) :
      AnalyticAt ℝ (fun t => ∑ i ∈ u, density ((Regional.segment a b t).psi i)) s :=
    Finset.analyticAt_fun_sum _ fun i _ => (analytic_density a b s i).1
  exact ((analytic_rate p.2 testPair.2 s).mul
    (((m p.2 testPair.2 strip).mul (m p.1 testPair.1 Finset.univ)).sub
     ((m p.1 testPair.1 strip).mul (m p.2 testPair.2 Finset.univ)))).mul
       ((analytic_density p.2 testPair.2 s zeroSite).2.sub
        (analytic_density p.2 testPair.2 s outer).2)

theorem nearby (p : Pair) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, shifts (path p t) ≠ 0 := by
  apply (analytic_motion p 0).eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro h
  have hf : AnalyticOnNhd ℝ (fun t => shifts (path p t)) Set.univ :=
    fun t _ => analytic_motion p t
  have k := hf.eq_of_eventuallyEq (g := fun _ => 0) (fun _ _ => analyticAt_const) (z₀:=0) h
  exact test_changes (by simpa only [path_one] using congrFun k 1)


theorem movement_open (f : ℝ → Pair) (h : smoothPair f) (k : shifts (f 0) ≠ 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), shifts (f s) ≠ 0 := by
  have m (q : ℝ → Layer) (u : Finset Site) (r : regular q) :
      Continuous (fun s => ∑ i ∈ u, density ((q s).psi i)) :=
    continuous_finsetSum _ fun i _ => cont_density _ (r.1 i)
  have a : Continuous (fun s => ∑ i ∈ strip, influx (f s).2 i) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun d _ => cont_flux _ h.2 i d
  have b : Continuous (fun s => shifts (f s)) :=
    (a.mul (((m _ strip h.2).mul (m _ Finset.univ h.1)).sub
      ((m _ strip h.1).mul (m _ Finset.univ h.2)))).mul
        ((cont_density _ (h.2.2 zeroSite)).sub (cont_density _ (h.2.2 outer)))
  exact b.continuousAt.eventually_ne k

/-- Density of finite strings of strict changes, relative to any open constraints.
    The inverse is a proof device for choosing the two initial layers only. -/
theorem sustain (P : Pair → Prop) (p : Pair) (hp : P p) (hp0 : prepared p)
    (stable : ∀ f, smoothPair f → P (f 0) → ∀ᶠ s : ℝ in 𝓝 0, P (f s))
    (m : ℕ) : ∃ q, prepared q ∧ P q ∧ ∀ n < m, shifts (runFrom q n) ≠ 0 := by
  induction m with
  | zero => exact ⟨p,hp0,hp,by simp⟩
  | succ m ih =>
    obtain ⟨q,hs,hq,old⟩ := ih
    let r := runFrom q m
    let f := fun s => prior^[m] (path r s)
    have reg : smoothPair (path r) := by
      constructor <;> constructor <;> intro i j <;> simp only [path,Regional.segment] <;> fun_prop
    have hf : smoothPair f := backward_curve _ reg m
    have h0 : f 0 = q := by unfold f; rw [path_zero]; exact (back m q).1
    have prev : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i : Fin m, shifts (runFrom (f s) i.val) ≠ 0 := by
      rw [Filter.eventually_all]
      intro i
      apply movement_open _ (forward_curve _ hf i.val)
      rw [h0]
      exact old _ i.isLt
    have good := ((stable f hf (h0.symm ▸ hq)).and prev).filter_mono
      (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)
    obtain ⟨s,⟨g,a⟩,k⟩ := (good.and (nearby r)).exists
    have sy : prepared (path r s) := by
      have z : prepared r := forward_sym q hs m
      have comb (a b : Layer) (ha : pattern a) (hb : pattern b) : pattern (Regional.segment a b s) := by
        intro j hj i
        constructor <;> funext k <;>
          simp only [Regional.segment,(ha j hj i).1,(ha j hj i).2,(hb j hj i).1,(hb j hj i).2]
        ring
      exact ⟨comb _ _ z.1 test_sym.1,comb _ _ z.2 test_sym.2⟩
    refine ⟨f s,prior_sym _ sy m,g,fun n hn => ?_⟩
    by_cases he : n = m
    · subst n
      change shifts (nextPair^[m] (prior^[m] (path r s))) ≠ 0
      rw [(back _ _).2]
      exact k
    exact a ⟨n,by omega⟩

end
end LeanDarkEnergy.Slab
