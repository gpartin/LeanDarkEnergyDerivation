import LeanDarkEnergy.UnevenChi
import LeanDarkEnergy.RedistributingHistory

namespace LeanDarkEnergy.EdgeEvolution
open LeanDarkEnergy.FiniteHistory LeanDarkEnergy.EnergyTransfer
open LeanDarkEnergy.RelaxationWindow (History)
open Filter Topology
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.QuarterCell
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.RelaxationSplit
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.IntervalCapacity
open LeanDarkEnergy.PreparedSplit LeanDarkEnergy.CapacityBridge
open LeanDarkEnergy.CarrierCapacity LeanDarkEnergy.SlowRelease
open LeanDarkEnergy.FlatZoom LeanDarkEnergy.FaceNeighborhood
open LeanDarkEnergy.FaceFamily LeanDarkEnergy.TransportSplit
open LeanDarkEnergy.PsiPhaseCurrent LeanDarkEnergy.BlochCarrierReduction
open Complex (normSq)
noncomputable section

def splitBounds (q : State Site) :=
  let f := drag true grid q
  let e := drag false grid q
  2*(f+e) < 5*e ∧ 5*e < 3*(f+e) ∧ 10*f < resistance grid q

section
attribute [local irreducible] grid drag

theorem split_near (q : ℝ → State Site) (hq : regular q) (h : splitBounds (q 0)) :
    ∀ᶠ e : ℝ in 𝓝 0, splitBounds (q e) := by
  have a := cont_drag true q hq
  have b := cont_drag false q hq
  have hm : Continuous (fun e => NonuniformBudget.load (q e)) :=
    continuous_finsetSum _ fun i _ =>
      (cont_density _ (hq.1 i)).mul (cont_density _ (hq.2 i))
  have c2 : Continuous (fun _ : ℝ => (2 : ℝ)) := continuous_const
  have c3 : Continuous (fun _ : ℝ => (3 : ℝ)) := continuous_const
  have c5 : Continuous (fun _ : ℝ => (5 : ℝ)) := continuous_const
  have c10 : Continuous (fun _ : ℝ => (10 : ℝ)) := continuous_const
  exact ((c2.mul (a.add b)).continuousAt.eventually_lt
      (c5.mul b).continuousAt h.1).and
    (((c5.mul b).continuousAt.eventually_lt
      (c3.mul (a.add b)).continuousAt h.2.1).and
    ((c10.mul a).continuousAt.eventually_lt
      ((hm.add a).add b).continuousAt h.2.2))

end

section
attribute [local irreducible] grid drag qPsi shell well inc splitBounds

theorem shares {d : ℝ} {N : ℕ} (h : Horizon d N) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ n < N, splitBounds (perturbed d profilePair e n).2 := by
  suffices k : ∀ᶠ e : ℝ in 𝓝 0, ∀ n : Fin N,
      splitBounds (perturbed d profilePair e n.val).2 from
    k.mono fun _ p n hn => p ⟨n,hn⟩
  rw [Filter.eventually_all]
  intro i
  have hd := h.small
  have hp0 : splitBounds (perturbed d profilePair 0 i.val).2 := by
    unfold perturbed
    rw [at_center grid tick d turn0 (seed d) phase profilePair unit symbol hd
      (by rw [spin]; norm_num) (by unfold seed; positivity) i.val]
    change splitBounds (trace d i.val).2
    obtain ⟨_,hp,_,he,hf,hb⟩ := face_work h i.val i.isLt.le
    rw [CollectiveResponse.native] at hb
    have k := mul_pos count_pos hp
    unfold splitBounds
    dsimp only
    rw [hf,he]
    and_intros <;> linarith only [hb,k]
  exact split_near (fun e => (perturbed d profilePair e i.val).2)
    (continuous_family grid tick d turn0 (seed d) phase profilePair i.val).2 hp0

attribute [local irreducible] active total clear perturbed density

theorem three_tests (N : ℕ) (hn : 8192 ≤ N) :
    ∃ x : History, active N x ∧ qPsi (x 0) zeroSite < qPsi (x 1) zeroSite ∧
      shell false grid (x 0).2.chi = 0 ∧ 0 < shell false grid (x 1).2.chi ∧
      density ((x 1).2.chi testSite) < density ((x 1).2.chi zeroSite) ∧
      (∀ n < N, splitBounds (x n).2) ∧
      ∀ a n : ℕ, 0 < n → a+n ≤ N →
        7/10 < (inc (x (a+n))-inc (x a)) /
          (2*tick^2*(∑ j ∈ Finset.range n, well (x (a+j)).2)) := by
  let d := Real.sqrt (1/(2*(N:ℝ)))
  have h : LongRun d N := long_gap N hn
  have hd := h.small
  have ht : 0 < tick := by norm_num [tick]
  have pos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have small : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨e,⟨ok,_,p,_,b,c,k⟩,s,he,hu⟩ := ((interval N hn).and
    (((shares h.toHorizon).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).and
    (pos.and small))).exists
  let x := perturbed d profilePair e
  have live : Clump.Free grid tick x := by
    unfold active at ok
    exact ok.2.1
  have old : ∀ i, (x 0).1.chi i = axisChi (radius d 1) := by
    intro i
    unfold x perturbed
    change axisChi (radius d (1+0)) = _
    rw [add_zero]
  have now : (x 0).2 = shapedState (radius d 1) (seed d) (shape e) := by
    unfold x perturbed
    rfl
  have hr : 0 < radius d 1 := by unfold radius; linarith [h.upper]
  have hz : 0 < normSq ((seed d) : ℂ) := by
    rw [Complex.normSq_ofReal,← sq,seed_sq hd]
    positivity
  have rs : density ((x 1).2.chi testSite) < density ((x 1).2.chi zeroSite) :=
    radius_split x tick (radius d 1) (seed d) e live ht old now hr hz he hu
  have su : ∀ a n : ℕ, 0 < n → a+n ≤ N →
      7/10 < (inc (x (a+n))-inc (x a)) / (2*tick^2*(∑ j ∈ Finset.range n, well (x (a+j)).2)) :=
    fun a n hp hl => (subinterval x N ok k a n hp hl).2
  exact ⟨x,ok,p,b,c,rs,s,su⟩

end
end
end LeanDarkEnergy.EdgeEvolution
