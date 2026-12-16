import LeanDarkEnergy.StoredLedger
import LeanDarkEnergy.CurrentFloor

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

def familyAt (d a : ℝ) : History := fun n => layers phase d (run tick d turn0 a n)
variable {d a : ℝ} {N : ℕ}

theorem varying_safe (h : Horizon d N) (ha : 0 ≤ a) (hu : a ≤ seed d)
    (n : ℕ) (hn : n ≤ N) : safe tick d n (run tick d turn0 a n) := by
  have hd := h.small
  have ht : 0 < tick := by norm_num [tick]
  have aa := pow_le_pow_left₀ ha hu 2
  rw [seed_sq hd] at aa
  have ap : a^2 ≤ P d := by unfold P; linarith [pow_pos hd 5]
  apply capacity tick d ht le_rfl hd h.upper turn0 a N h.cap h.drift ap _ n hn
  have hp : P d ≤ 1 := by unfold P; linarith [pow_le_pow_left₀ hd.le h.upper 5]
  have hb := (bounds d 1 hd h.upper (by norm_num) le_rfl).2
  have k : W tick d (run tick d turn0 a 0) ≤ tick^2*410 := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simp only [run,Complex.normSq_ofReal]
    nlinarith
  rw [start_energy]
  apply (mul_le_mul_of_nonneg_right (add_le_add_left k _) (sq_nonneg a)).trans
  unfold tick P
  linarith [pow_pos hd 5]

theorem y_range (h : Horizon d N) (ha : 0 ≤ a) (hu : a ≤ seed d) (n : ℕ) (hn : n ≤ N) :
    7/8 ≤ (run tick d turn0 a n).y ∧ (run tick d turn0 a n).y ≤ 1 := by
  have hl := varying_safe h ha hu n hn
  have le : (n:ℝ) ≤ N := by exact_mod_cast hn
  have sp : 0 ≤ scale tick d := by unfold scale; positivity
  have k := mul_le_mul (mul_le_mul_of_nonneg_left le sp)
    (add_le_add_left le 1) (by positivity) (by positivity)
  exact ⟨by linarith [h.cap,hl.1],hl.2.1⟩

theorem varying_live (hd : 0 < d) (ha : 0 < a) :
    Clump.Free grid tick (familyAt d a) :=
  fun n => (PreparedSplit.history tick d hd turn0 (by rw [spin]; norm_num) a ha n).1

open LeanDarkEnergy.Persistence (rms)

theorem readout (h : Horizon d N) (ha : 0 ≤ a) (hu : a ≤ seed d) (n : ℕ) (hn : n ≤ N) :
    rms (familyAt d a n).2 = 19-gap d*(run tick d turn0 a n).y := by
  obtain ⟨l,u⟩ := y_range h ha hu n hn
  have hr := (SlowWindow.floor d _ h.small h.upper l u).1
  have hp : 0 ≤ radius d (run tick d turn0 a n).y := by unfold radius; linarith
  unfold rms familyAt layers
  dsimp only
  rw [LiveResponse.sum_radius,mul_div_cancel_left₀ _ count_pos.ne',Real.sqrt_sq hp]
  unfold radius gap
  ring

theorem changing_load (h : Horizon d N) (ha : 0 < a) (hu : a ≤ seed d) (n : ℕ) (hn : n < N) :
    let q := familyAt d a
    faces (q n).2 ∧ 0 < rms (q (n+1)).2-rms (q n).2 ∧
      4*(N+1:ℝ)*(rms (q (n+1)).2-rms (q n).2) ≤ gap d := by
  have hd := h.small
  have hp : 0 < gap d := by unfold gap; positivity
  have hs : 0 < scale tick d := by unfold scale tick; positivity
  obtain ⟨_,_,vl,vu,_⟩ := varying_safe h ha.le hu (n+1) hn
  have vp : 0 < (run tick d turn0 a (n+1)).v := lt_of_lt_of_le (by positivity) vl
  have le : ((n+1:ℕ):ℝ) ≤ N := by exact_mod_cast hn
  have k := mul_le_mul_of_nonneg_right (vu.trans (mul_le_mul_of_nonneg_left le hs.le))
    (show 0 ≤ (N:ℝ)+1 by positivity)
  have hh := mul_le_mul_of_nonneg_left (k.trans h.cap) hp.le
  have drift : (run tick d turn0 a (n+1)).y =
      (run tick d turn0 a n).y - (run tick d turn0 a (n+1)).v := rfl
  dsimp only
  refine ⟨?_,?_⟩
  · let z := (run tick d turn0 a n).z
    let r := radius d (run tick d turn0 a n).y
    have nz : z ≠ 0 := by
      intro hz
      have key := current tick d turn0 a n
      change Concentration.link z _ = _ at key
      rw [hz,spin] at key
      simp [Concentration.link,ha.ne'] at key
    obtain ⟨l,u⟩ := y_range h ha.le hu n hn.le
    have rp : 0 < r := by unfold r radius; nlinarith [h.upper]
    have fp : 0 < faceRate r z := by
      have := Complex.normSq_pos.mpr nz
      unfold faceRate; positivity
    exact ⟨fun i ax j hj hax => fp.trans_eq (oriented r z i ax j hj hax).symm,
      fun i j hj => silent r z i j hj⟩
  rw [readout h ha.le hu _ hn,readout h ha.le hu _ hn.le,drift]
  constructor <;> linarith only [hh,mul_pos hp vp]

end
end LeanDarkEnergy.Stored
