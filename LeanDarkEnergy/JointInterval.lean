import LeanDarkEnergy.CurrentRecovery

namespace LeanDarkEnergy.FiniteHistory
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

open LeanDarkEnergy.Persistence (rms)
variable {d : ℝ} {N : ℕ}

theorem radius_readout (h : Horizon d N) (n : ℕ) (hn : n ≤ N) :
    rms (trace d n).2 = 19-gap d*(track d n).y := by
  have hr := (SlowWindow.floor d _ h.small h.upper (range_y h n hn).1 (range_y h n hn).2).1
  have hp : 0 ≤ radius d (track d n).y := by unfold radius; linarith
  change Real.sqrt (total (state phase (track d n).z (radius d (track d n).y)).chi / count) = _
  rw [LiveResponse.sum_radius,mul_div_cancel_left₀ _ count_pos.ne',Real.sqrt_sq hp]
  unfold radius gap
  ring

theorem speed_bounds (h : Horizon d N) (n : ℕ) (hn : n < N) :
    let delta := rms (trace d (n+1)).2 - rms (trace d n).2
    0 < delta ∧ 4*(N+1:ℝ)*delta ≤ gap d := by
  have hd := h.small
  have hp : 0 < gap d := by unfold gap; positivity
  have hs : 0 < scale tick d := by unfold scale tick; positivity
  obtain ⟨_,_,vl,vu,_⟩ := controlled h (n+1) hn
  have vp : 0 < (track d (n+1)).v := lt_of_lt_of_le (by positivity) vl
  have le : ((n+1:ℕ):ℝ) ≤ N := by exact_mod_cast hn
  have k := mul_le_mul_of_nonneg_right (vu.trans (mul_le_mul_of_nonneg_left le hs.le))
    (show 0 ≤ (N:ℝ)+1 by positivity)
  have hh := mul_le_mul_of_nonneg_left (k.trans h.cap) hp.le
  have drift : (track d (n+1)).y = (track d n).y - (track d (n+1)).v := rfl
  dsimp only
  rw [radius_readout h _ hn,radius_readout h _ hn.le,drift]
  constructor <;> linarith only [hh,mul_pos hp vp]

theorem distance_bounds (h : Horizon d N) :
    let recovered := rms (trace d N).2 - rms (trace d 0).2
    gap d/512 ≤ recovered ∧ recovered ≤ gap d/8 := by
  have hd := h.small
  have hp : 0 < gap d := by unfold gap; positivity
  have low (n : ℕ) (hn : n ≤ N) :
      (track d n).y ≤ 1-scale tick d*n*(n+1)/64 := by
    induction n with
    | zero => simp [track,run]
    | succ n ih =>
      have vl := (controlled h (n+1) hn).2.2.1
      have e : (track d (n+1)).y = (track d n).y - (track d (n+1)).v := rfl
      rw [e]
      push_cast at vl ⊢
      linarith only [vl,ih (by omega)]
  have small : 7/8 ≤ (track d N).y := (range_y h N le_rfl).1
  have big : (track d N).y ≤ 1-1/512 := by linarith [low N le_rfl,h.duration]
  dsimp only
  rw [radius_readout h _ le_rfl,radius_readout h _ (Nat.zero_le N),
    show (track d 0).y = 1 by rfl]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left small hp.le,
    mul_le_mul_of_nonneg_left big hp.le]

/-- One history, with no target fraction in the preparation.
The native interval N is an input, not an observer clock. -/
theorem joint (N : ℕ) (hn : 128 ≤ N) :
    let d := Real.sqrt (1/(2*(N:ℝ)))
    let x := trace d
    0 < gap d ∧ Clump.Free grid tick x ∧
    rms (x 0).2 = 19-gap d ∧
    (∀ n < N, faces (x n).2 ∧ 0 < well (x n).2 ∧
      well (x n).2/20 < resistance grid (x n).2 ∧
      resistance grid (x n).2 < 5/6*well (x n).2 ∧
      rms (x n).2 < rms (x (n+1)).2 ∧
      4*(N+1:ℝ)*(rms (x (n+1)).2-rms (x n).2) ≤ gap d) ∧
    gap d/512 ≤ rms (x N).2 - rms (x 0).2 ∧
    rms (x N).2 - rms (x 0).2 ≤ gap d/8 := by
  let d := Real.sqrt (1/(2*(N:ℝ)))
  have h : Horizon d N := choose_gap N hn
  have hd := h.small
  have hp : 0 < gap d := by unfold gap; positivity
  refine ⟨hp,native_step h,?_,?_,distance_bounds h⟩
  · rw [radius_readout h _ (Nat.zero_le N),show (track d 0).y = 1 by rfl,mul_one]
  intro n hj
  obtain ⟨hf,_,_,_,_,hb⟩ := face_work h n hj.le
  obtain ⟨hw,a,b⟩ := strength_bound h n hj.le
  have eq : resistance grid (trace d n).2 = 409/4*count*strength d n := by
    rw [CollectiveResponse.native] at hb
    linarith
  have k := speed_bounds h n hj
  rw [eq]
  exact ⟨hf,hw,a,b,sub_pos.mp k.1,k.2⟩

end
end LeanDarkEnergy.FiniteHistory
