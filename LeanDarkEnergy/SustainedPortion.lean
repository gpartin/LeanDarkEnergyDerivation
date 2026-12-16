import LeanDarkEnergy.MovingEnergy

namespace LeanDarkEnergy.Stored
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
open LeanDarkEnergy.Regional LeanDarkEnergy.PopulationBound
open Complex (normSq)

open Persistence (rms cont_rms)

def excursion (N : ℕ) (d : ℝ) (p : Pair) :=
  let gain := rms (runFrom p N).2 - rms (runFrom p 0).2
  gap d / 1024 < gain ∧ gain < gap d / 7

theorem variable_distance {d a : ℝ} {N : ℕ} (h : Horizon d N)
    (ha : 0 ≤ a) (hu : a ≤ seed d) :
    let gain := rms (familyAt d a N).2 - rms (familyAt d a 0).2
    gap d/512 ≤ gain ∧ gain ≤ gap d/8 := by
  have hd := h.small
  have hp : 0 < gap d := by unfold gap; positivity
  have low (n : ℕ) (hn : n ≤ N) :
      (run tick d turn0 a n).y ≤ 1-scale tick d*n*(n+1)/64 := by
    induction n with
    | zero => simp [run]
    | succ n ih =>
      have vl := (varying_safe h ha hu (n+1) hn).2.2.1
      have e : (run tick d turn0 a (n+1)).y =
          (run tick d turn0 a n).y - (run tick d turn0 a (n+1)).v := rfl
      rw [e]
      push_cast at vl ⊢
      linarith only [vl,ih (by omega)]
  have small := (y_range h ha hu N le_rfl).1
  have big : (run tick d turn0 a N).y ≤ 1-1/512 := by linarith [low N le_rfl,h.duration]
  dsimp only
  rw [readout h ha hu _ le_rfl,readout h ha hu _ (Nat.zero_le N),
    show (run tick d turn0 a 0).y = 1 by rfl]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left small hp.le,
    mul_le_mul_of_nonneg_left big hp.le]

theorem sustained_portion (N : ℕ) (hn : 8192 ≤ N) (s tol eps : ℝ)
    (lo : 1/40 ≤ s) (hi : s < 1) (ht : 0 < tol) (he : 0 < eps) :
    let d := Real.sqrt (1/(2*(N:ℝ)))
    ∃ p, nearTarget N d s tol eps p ∧ excursion N d p ∧ ∀ n < N,
      let x := runFrom p
      storeQ (x (n+1)) ≠ storeQ (x n) ∧ share (x (n+1)).2 ≠ share (x n).2 ∧
      contrast (x n).2 ≠ 0 := by
  let d := Real.sqrt (1/(2*(N:ℝ)))
  have hd : LongRun d N := long_gap N hn
  obtain ⟨a,pa,ua,live,e,k⟩ := attainable N hn s lo hi
  have gp : 0 < gap d := by have := hd.small; unfold gap; positivity
  have init : nearTarget N d s tol eps (familyAt d a 0) := by
    unfold nearTarget
    rw [same_run _ live]
    refine ⟨sum_pos hd.toHorizon pa.le ua.le (by omega),by rw [e,sub_self,abs_zero]; exact ht,
      fun n h => ?_⟩
    obtain ⟨hf,x,y⟩ := k n h
    exact ⟨carrier_limited eps he _ _ hf,sub_pos.mp x,by linarith only [gp,y]⟩
  have trip : excursion N d (familyAt d a 0) := by
    unfold excursion
    rw [same_run _ live]
    obtain ⟨u,v⟩ := variable_distance hd.toHorizon pa.le ua.le
    exact ⟨by linarith only [gp,u], by linarith only [gp,v]⟩
  let test := fun p => nearTarget N d s tol eps p ∧ excursion N d p
  have oo (f : ℝ → Pair) (hf : smoothPair f) (z : test (f 0)) :
      ∀ᶠ t in 𝓝 (0:ℝ), test (f t) := by
    have c (n : ℕ) : Continuous (fun t => rms (runFrom (f t) n).2) :=
      cont_rms _ (forward_curve f hf n).2
    have u := ((c N).sub (c 0)).continuousAt (x:=0)
    exact (near_open N d s tol eps f hf z.1).and
      ((u.eventually (lt_mem_nhds z.2.1)).and (u.eventually (gt_mem_nhds z.2.2)))
  obtain ⟨p,⟨h,dist⟩,m⟩ := keep_moving test _ ⟨init,trip⟩ oo (N+1)
  refine ⟨p,h,dist,fun n hN => ?_⟩
  have u := mul_ne_zero_iff.mp (m n (by omega))
  have v := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (m (n+1) (by omega))).1).2
  dsimp only
  refine ⟨sub_ne_zero.mp ?_,?_,u.2⟩
  · rw [Regional.balance _ (free_from p) n]
    exact mul_ne_zero (by norm_num [tick]) (mul_ne_zero_iff.mp u.1).1
  · have w := changing_share _ v
    rwa [show (runFrom p (n+1)).1 = (runFrom p n).2 from congrArg Prod.fst (free_from p n)] at w


theorem moving_near (N : ℕ) (hn : 8192 ≤ N) (s tol eps : ℝ)
    (lo : 1/40 ≤ s) (hi : s < 1) (ht : 0 < tol) (he : 0 < eps) :
    let d := Real.sqrt (1/(2*(N:ℝ)))
    ∃ p, nearTarget N d s tol eps p ∧ ∀ n < N,
      let x := runFrom p
      storeQ (x (n+1)) ≠ storeQ (x n) ∧ share (x (n+1)).2 ≠ share (x n).2 ∧
      contrast (x n).2 ≠ 0 := by
  obtain ⟨p,h,_,k⟩ := sustained_portion N hn s tol eps lo hi ht he
  exact ⟨p,h,k⟩

end
end LeanDarkEnergy.Stored
