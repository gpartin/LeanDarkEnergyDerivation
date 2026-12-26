import LeanDarkEnergy.LongCurrent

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

open LeanDarkEnergy.CollectiveResponse
open LeanDarkEnergy.FaceFamily (stepData)
open LeanDarkEnergy.RelaxationWindow (window)
open LeanDarkEnergy.PopulationBound
variable {d : ℝ} {N : ℕ}

theorem reserve (h : LongRun d N) (n : ℕ) (hn : n ≤ N) :
    resistance grid (trace d n).2 < 3/10*well (trace d n).2 := by
  let y := (track d n).y
  let z := (track d n).z
  have hd := h.small
  have u : y ≤ 1 := (range_y h.toHorizon n hn).2
  have l : 93/100 ≤ y := (shortfall h n hn).1
  have c : d*y^2 ≤ 1/128 :=
    (mul_le_of_le_one_right hd.le (by nlinarith : y^2 ≤ 1)).trans h.tiny
  have k : 68/100 ≤ (y-d*y^2/4)^5 := by
    exact le_trans (by norm_num : (68:ℝ)/100 ≤ (928/1000)^5)
      (pow_le_pow_left₀ (by norm_num) (by linarith) 5)
  have p : normSq z < 190*d^5 := intensity h n hn
  have v : (409/361)*normSq z < 3/10*(3*19^2*d^5*(y-d*y^2/4)^5) := by
    linarith only [p,pow_pos hd 5,mul_le_mul_of_nonneg_left k (pow_pos hd 5).le]
  have rp : 0 < radius d y := by unfold radius; nlinarith [h.tiny]
  have kp := count_pos
  have e : resistance grid (trace d n).2 = 409/4*count*strength d n := by
    have w := (face_work h.toHorizon n hn).2.2.2.2.2
    rw [CollectiveResponse.native] at w
    linarith
  rw [e]
  change 409/4*count*faceRate (radius d y) z < 3/10*well (state phase z (radius d y))
  rw [identify,(CollectiveResponse.carrier _ _).1,well_factor]
  unfold faceRate
  linarith only [mul_lt_mul_of_pos_left v (by positivity : 0 < count*(radius d y)^2)]

section
attribute [local irreducible] grid well drag inc stepChi move

theorem reserve_near (q : ℝ → State Site) (hq : regular q)
    (p : resistance grid (q 0) < 3/10*well (q 0)) :
    ∀ᶠ e in 𝓝 (0:ℝ), resistance grid (q e) < 3/10*well (q e) := by
  have hm : Continuous (fun e => NonuniformBudget.load (q e)) :=
    continuous_finsetSum _ fun i _ =>
      (cont_density _ (hq.1 i)).mul (cont_density _ (hq.2 i))
  have hr := (hm.add (cont_drag true q hq)).add (cont_drag false q hq)
  exact hr.continuousAt.eventually_lt (continuous_const.mul (cont_well q hq)).continuousAt p

def clear (x : History) (N : ℕ) :=
  (∀ n < N, 7/10 < stepData tick (x n) (x (n+1))) ∧
  (∀ n, 0 < n → n ≤ N → 7/10 < window tick x n)

theorem above (x : History) (N : ℕ) (ha : active N x)
    (h : ∀ n < N, resistance grid (x n).2 < 3/10*well (x n).2) :
    clear x N := by
  have ht : 0 < tick := by norm_num [tick]
  have step (i : ℕ) (hi : i < N) :
      7/10*(2*tick^2*well (x i).2) < inc (x (i+1))-inc (x i) := by
    have m (a b : Site → C3) : 0 ≤ move a b := by
      unfold move
      exact Finset.sum_nonneg fun _ _ => positive_density _
    have kn : 0 ≤ kinematic grid tick (x i) := add_nonneg (m _ _) (m _ _)
    rw [ha.2.1 i,ledger_step,signed,add_sub_cancel_right,CollectiveResponse.native]
    linarith only [kn,mul_lt_mul_of_pos_left (h i hi) (sq_pos_of_pos ht)]
  have wp (i : ℕ) (hi : i < N) : 0 < well (x i).2 :=
    (ha.2.2.1 i hi).1.1
  constructor
  · intro i hi
    have w := wp i hi
    exact (lt_div_iff₀ (by positivity : 0 < 2*tick^2*well (x i).2)).mpr (step i hi)
  intro n hp hn
  have pos : 0 < integrated x well n :=
    Finset.sum_pos (fun i hi => wp i (lt_of_lt_of_le (Finset.mem_range.mp hi) hn))
      ⟨0,Finset.mem_range.mpr hp⟩
  unfold window
  apply (lt_div_iff₀ (by positivity)).mpr
  unfold integrated
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_range_sub (fun i => inc (x i)) n]
  exact Finset.sum_lt_sum_of_nonempty ⟨0,Finset.mem_range.mpr hp⟩ fun i hi =>
    step i (lt_of_lt_of_le (Finset.mem_range.mp hi) hn)

def perturbed (d : ℝ) (s : Site → ℝ) (e : ℝ) :=
  CapacityBridge.family grid tick d turn0 (seed d) phase s e

theorem above_near (N : ℕ) (hn : 8192 ≤ N) (s : Site → ℝ) (hs : ∑ i, s i = 0) :
    let d := Real.sqrt (1/(2*(N:ℝ)))
    ∀ᶠ e : ℝ in 𝓝[>] 0,
      let x := perturbed d s e
      active N x ∧ total (x 0).2.psi = count*(128*d^5) ∧ clear x N := by
  let d := Real.sqrt (1/(2*(N:ℝ)))
  have h := long_gap N hn
  have hd : 0 < d := h.small
  have good : ∀ᶠ e : ℝ in 𝓝 0, ∀ i : Fin N,
      resistance grid (perturbed d s e i.val).2 < 3/10*well (perturbed d s e i.val).2 := by
    rw [Filter.eventually_all]
    intro i
    have k : perturbed d s 0 i.val = trace d i.val :=
      at_center grid tick d turn0 (seed d) phase s unit symbol hd
        (by rw [spin]; norm_num) (by unfold seed; positivity) i.val
    have p : resistance grid (perturbed d s 0 i.val).2 < 3/10*well (perturbed d s 0 i.val).2 := by
      rw [k]
      exact reserve h i.val i.isLt.le
    exact reserve_near (fun e => (perturbed d s e i.val).2)
      (continuous_family grid tick d turn0 (seed d) phase s i.val).2 p
  filter_upwards [uneven N (by omega) s hs,good.filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with e ok k
  exact ⟨ok.1,ok.2.1,above _ _ ok.1 (fun i hi => k ⟨i,hi⟩)⟩

end
end
end LeanDarkEnergy.EdgeEvolution
