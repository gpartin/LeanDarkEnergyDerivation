import LeanDarkEnergy.AnalyticLedger
import LeanDarkEnergy.MatchedEndpoints

namespace LeanDarkEnergy.Matched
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
open Complex (normSq)

def response (N : ℕ) (p : Pair) (t : ℝ) :=
  signal N (launch p 1 t) (launch p (-1) t)

theorem a_signal (N : ℕ) (p : Pair) (s : ℝ) : AnalyticAt ℝ (response N p) s := by
  have a (k : ℝ) : AnalyticAt ℝ (fun t => whole N (launch p k t)) s := by
    unfold whole sumOver
    exact Finset.analyticAt_fun_sum _ fun n _ => (a_energy _ (evolution _ (a_launch p k s) n)).1
  have b (k : ℝ) : AnalyticAt ℝ (fun t => bg N (launch p k t)) s := by
    unfold bg sumOver
    exact Finset.analyticAt_fun_sum _ fun n _ => (a_energy _ (evolution _ (a_launch p k s) n)).2
  exact (((b 1).mul (a (-1))).sub ((b (-1)).mul (a 1))).mul
    (((a 1).sub (b 1)).sub ((a (-1)).sub (b (-1))))

theorem distinct_near (N : ℕ) (hn : 0 < N) (p : Pair) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, response N p t ≠ 0 := by
  apply (a_signal N p 0).eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro h
  have hf : AnalyticOnNhd ℝ (response N p) Set.univ := fun t _ => a_signal N p t
  have k := hf.eq_of_eventuallyEq (g := fun _ => 0) (fun _ _ => analyticAt_const) (z₀:=0) h
  exact endpoint p N hn (congrFun k 1)

theorem separate (N : ℕ) (hn : 0 < N) (P : Pair → Prop) (p : Pair) (hp : P p)
    (stable : ∀ f, smoothPair f → P (f 0) → ∀ᶠ t : ℝ in 𝓝 0, P (f t)) :
    ∃ a b, P a ∧ P b ∧ a.2 = b.2 ∧ totalH a = totalH b ∧
      (∀ i, qPsi a i = qPsi b i ∧ qChi a i = qChi b i) ∧ signal N a b ≠ 0 := by
  have ok (k : ℝ) : ∀ᶠ t : ℝ in 𝓝[≠] 0, P (launch p k t) :=
    (stable _ (smooth_of _ (a_launch p k)) (by rw [start_pair]; exact hp)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,⟨ha,hb⟩,z⟩ := (((ok 1).and (ok (-1))).and (distinct_near N hn p)).exists
  refine ⟨_,_,ha,hb,rfl,same_energy p t,fun i => ?_,z⟩
  have a := same_links p 1 t i
  have b := same_links p (-1) t i
  exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

end
end LeanDarkEnergy.Matched
