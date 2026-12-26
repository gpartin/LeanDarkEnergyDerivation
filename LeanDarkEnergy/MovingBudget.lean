import LeanDarkEnergy.StorageContinuity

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

theorem reference_ok {d : ℝ} {N : ℕ} (h : Horizon d N) (eps : ℝ) (he : 0 < eps) :
    admissible N eps (trace d 0) := by
  have live := native_step h
  unfold admissible
  rw [same_run _ live]
  constructor
  · have k := survives h (fun _ => trace d) (fun _ => live) rfl
      ⟨fun _ _ => continuous_const,fun _ _ => continuous_const⟩
      ⟨fun _ _ => continuous_const,fun _ _ => continuous_const⟩
    exact k.self_of_nhds
  intro n le
  refine ⟨center_support h n le,fun i => ?_⟩
  have hf := (face_work h n le).1
  have z : edges (trace d n).2 i = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    split
    · exact abs_eq_zero.mpr (hf.2 i j ‹_›)
    · rfl
  obtain ⟨_,pos,fw,_⟩ := face_work h n le
  rw [z,fw i 0 0 (by decide) (by decide)]
  refine ⟨mul_pos he pos,fun j hj => ?_⟩
  have dirs : ∀ t : C19Neighbor, t.val < 6 →
      (∃ a, c19Coord a t = 1) ∨
      ((c19Reverse t).val < 6 ∧ ∃ a, c19Coord a (c19Reverse t) = 1) := by decide
  rcases dirs j hj with ⟨a,ha⟩ | ⟨hr,a,ha⟩
  · rw [fw i a j hj ha,abs_of_pos pos]; linarith
  have flip : flux (trace d n).2 (grid.neighbor i j) (c19Reverse j) =
      -flux (trace d n).2 i j := by
    unfold flux
    rw [GeometryAudit.c19_reverse_weight,grid.neighbor_reverse,phase_inflow_antisymmetric]
  rw [← abs_neg,← flip,fw _ a _ hr ha,abs_of_pos pos]
  linarith


theorem moving_budget (N : ℕ) (hn : 8192 ≤ N) (eps : ℝ) (he : 0 < eps) :
    ∃ x : History, (∀ n < N, strictBudget (x n)) ∧ active N x ∧ (∀ n ≤ N, limited eps (x n).2) ∧
      ∀ n < N, storeQ (x (n+1)) ≠ storeQ (x n) ∧
        share (x (n+1)).2 ≠ share (x n).2 ∧ contrast (x n).2 ≠ 0 ∧
        Clump.charge (x (n+1)) = Clump.charge (x 0) ∧
        rate (x n).2 = ∑ i ∈ group, ∑ d : C19Neighbor,
          if d.val < 6 then flux (x n).2 i d else 0 := by
  let d := Real.sqrt (1/(2*(N:ℝ)))
  have hd : LongRun d N := long_gap N hn
  let pick : Pair → Prop := fun p => admissible N eps p ∧
    ∀ n < N, strictBudget (runFrom p n)
  have ok : pick (trace d 0) := by
    refine ⟨reference_ok hd.toHorizon eps he,?_⟩
    rw [same_run _ (native_step hd.toHorizon)]
    exact central_bounds hd
  have nearby_ok (f : ℝ → Pair) (hf : smoothPair f) (a : pick (f 0)) :
      ∀ᶠ t in 𝓝 (0:ℝ), pick (f t) := by
    have all : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j : Fin N, strictBudget (runFrom (f t) j.val) := by
      rw [Filter.eventually_all]
      intro j
      exact open_bounds _ (forward_curve f hf j.val) (a.2 j.val j.isLt)
    exact ((admissible_open N eps f hf a.1).and all).mono
      fun _ z => ⟨z.1,fun n h => z.2 ⟨n,h⟩⟩
  obtain ⟨q,⟨h,bounds⟩,k⟩ := keep_moving pick _ ok nearby_ok (N+1)
  let x := runFrom q
  have live : Clump.Free grid tick x := free_from _
  refine ⟨x,bounds,h.1,fun n le => (h.2 n le).2,fun n le => ?_⟩
  have a : changing (x n) ≠ 0 := k n (by omega)
  have b : changing (x (n+1)) ≠ 0 := k _ (by omega)
  unfold changing at a b
  have r := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp a).1).1
  have t := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp b).1).2
  refine ⟨sub_ne_zero.mp ?_,?_,(mul_ne_zero_iff.mp a).2,
    Clump.conserved grid tick x live _,boundary _⟩
  · rw [balance x live n]
    exact mul_ne_zero (by norm_num [tick]) r
  have u : (x (n+1)).1 = (x n).2 := congrArg Prod.fst (live n)
  unfold share
  rw [← u]
  apply fraction_change _ t
  · rw [u]
    exact (amount_pos _ (h.2 n le.le).1).ne'
  · exact (amount_pos _ (h.2 _ le).1).ne'


section
attribute [local irreducible] grid motion totalH restH selfU shared

theorem all_assignments (p : Pair) (h : strictBudget p)
    (part : ℝ) (a : 0 ≤ part) (b : part ≤ shared grid p.2) :
    let m := motion p + selfU p.2 + part
    let v := restH p + (shared grid p.2 - part)
    m+v = totalH p ∧ 6/19 < m/totalH p ∧ v/totalH p < 13/19 ∧ restH p ≤ v := by
  have u : 0 ≤ selfU p.2 := by
    unfold selfU
    exact Finset.sum_nonneg fun _ _ => by positivity
  have j := allocation p h (motion p + selfU p.2 + part) (by linarith)
  dsimp only
  refine ⟨by rw [decomposition]; ring,j.1,?_,by linarith⟩
  rw [show restH p + (shared grid p.2 - part) =
        totalH p - (motion p + selfU p.2 + part) by rw [decomposition]; ring]
  exact j.2.1

end
end
end LeanDarkEnergy.Stored
