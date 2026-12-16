import LeanDarkEnergy.LoadEndpoints
import LeanDarkEnergy.MovingBudget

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

open Persistence (rms)
def portion (N : ℕ) (x : History) := sumOver N x restH / sumOver N x totalH

theorem high_load {d : ℝ} {N : ℕ} (h : LongRun d N) (hn : 0 < N) :
    portion N (familyAt d (seed d)) < 1/40 := by
  have k := pooled (trace d) (Finset.range N) ⟨0,Finset.mem_range.mpr hn⟩
    (fun n hn => central_bounds h n (Finset.mem_range.mp hn))
    (fun n => motion (trace d n)) (fun _ _ => le_rfl)
  exact k.2.1

theorem attainable (N : ℕ) (hn : 8192 ≤ N) (s : ℝ) (lo : 1/40 ≤ s) (hi : s < 1) :
    let d := Real.sqrt (1/(2*(N:ℝ)))
    ∃ a, 0 < a ∧ a < seed d ∧ Clump.Free grid tick (familyAt d a) ∧
      portion N (familyAt d a) = s ∧ ∀ n < N,
        faces (familyAt d a n).2 ∧
        0 < rms (familyAt d a (n+1)).2 - rms (familyAt d a n).2 ∧
        4*(N+1:ℝ)*(rms (familyAt d a (n+1)).2-rms (familyAt d a n).2) ≤ gap d := by
  let d := Real.sqrt (1/(2*(N:ℝ)))
  have h : LongRun d N := long_gap N hn
  have hp : 0 < N := by omega
  have hd := h.small
  have seedp : 0 < seed d := by unfold seed; positivity
  let u := fun a => portion N (familyAt d a)
  obtain ⟨l,t⟩ := continuous_sums d N
  have cont : ContinuousOn u (Set.Icc 0 (seed d)) :=
    l.continuousOn.div t.continuousOn
      (fun _ k => (sum_pos h.toHorizon k.1 k.2 hp).ne')
  have left : u 0 = 1 := by
    have k := sum_pos h.toHorizon le_rfl seedp.le hp
    unfold u portion
    rw [← empty_load,div_self k.ne']
  have right : u (seed d) < s := (high_load h hp).trans_le lo
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc' seedp.le cont
    (show s ∈ Set.Icc (u (seed d)) (u 0) from ⟨right.le,by rw [left]; exact hi.le⟩)
  have pa : 0 < a := lt_of_le_of_ne ha.1 (by intro k; rw [k,e] at left; exact hi.ne left)
  have ua : a < seed d := lt_of_le_of_ne ha.2 (by intro k; rw [k] at e; exact right.ne e)
  exact ⟨a,pa,ua,varying_live hd pa,e,changing_load h.toHorizon pa ua.le⟩

theorem count_possible (N : ℕ) (hn : 8192 ≤ N) :
    ∃ x : History, Clump.Free grid tick x ∧ portion N x = 13/19 ∧
      1 - portion N x = 6/19 ∧
      ∀ n < N, faces (x n).2 ∧ rms (x n).2 < rms (x (n+1)).2 := by
  obtain ⟨a,_,_,live,v,w⟩ := attainable N hn (13/19) (by norm_num) (by norm_num)
  refine ⟨_,live,v,by rw [v]; norm_num,fun n k => ?_⟩
  exact ⟨(w n k).1,sub_pos.mp (w n k).2.1⟩

end
end LeanDarkEnergy.Stored
