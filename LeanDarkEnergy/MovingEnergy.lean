import LeanDarkEnergy.AttainableEnergy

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
def nearTarget (N : ℕ) (d s tol eps : ℝ) (p : Pair) :=
  let x := runFrom p
  0 < sumOver N x totalH ∧ |portion N x - s| < tol ∧
    ∀ n < N, limited eps (x n).2 ∧ rms (x n).2 < rms (x (n+1)).2 ∧
      3*(N+1:ℝ)*(rms (x (n+1)).2 - rms (x n).2) < gap d

theorem near_open (N : ℕ) (d s tol eps : ℝ) (f : ℝ → Pair)
    (h : smoothPair f) (a : nearTarget N d s tol eps (f 0)) :
    ∀ᶠ t in 𝓝 (0:ℝ), nearTarget N d s tol eps (f t) := by
  let x := fun t => runFrom (f t)
  have r := forward_curve f h
  have u : Continuous (fun t => sumOver N (x t) restH) :=
    continuous_finsetSum _ fun j _ => (continuity _ (r j)).2.2.1
  have z : Continuous (fun t => sumOver N (x t) totalH) :=
    continuous_finsetSum _ fun j _ => (continuity _ (r j)).2.1
  have q : ContinuousAt (fun t => |portion N (x t) - s|) 0 :=
    ((u.continuousAt.div z.continuousAt a.1.ne').sub continuousAt_const).abs
  have rc (n : ℕ) : Continuous (fun t => rms (x t n).2) := cont_rms _ (r n).2
  have st : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i : Fin N,
      limited eps (x t i.val).2 ∧ rms (x t i.val).2 < rms (x t (i.val+1)).2 ∧
      3*(N+1:ℝ)*(rms (x t (i.val+1)).2 - rms (x t i.val).2) < gap d := by
    rw [Filter.eventually_all]
    intro i
    have b := a.2.2 i.val i.isLt
    exact (limited_open _ _ (r i.val).2 b.1).and
      (((rc _).continuousAt.eventually_lt (rc _).continuousAt b.2.1).and
       ((continuous_const.mul ((rc _).sub (rc _))).continuousAt.eventually_lt
          continuousAt_const b.2.2))
  filter_upwards [st,z.continuousAt.eventually (lt_mem_nhds a.1),
    q.eventually (gt_mem_nhds a.2.1)] with t k l m
  exact ⟨l,m,fun n hn => k ⟨n,hn⟩⟩

theorem carrier_limited (eps : ℝ) (he : 0 < eps) (z : ℂ) (r : ℝ)
    (hf : faces (state phase z r)) : limited eps (state phase z r) := by
  intro i
  have eq : edges (state phase z r) i = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    split
    · exact abs_eq_zero.mpr (hf.2 i j ‹_›)
    · rfl
  have fw := oriented r z
  have pos : 0 < faceRate r z :=
    (hf.1 i 0 0 (by decide) (by decide)).trans_eq (fw i 0 0 (by decide) (by decide))
  rw [eq,fw i 0 0 (by decide) (by decide)]
  refine ⟨mul_pos he pos,fun j hj => ?_⟩
  have dirs : ∀ t : C19Neighbor, t.val < 6 →
      (∃ a, c19Coord a t = 1) ∨
      ((c19Reverse t).val < 6 ∧ ∃ a, c19Coord a (c19Reverse t) = 1) := by decide
  rcases dirs j hj with ⟨a,ha⟩ | ⟨hr,a,ha⟩
  · rw [fw i a j hj ha,abs_of_pos pos]; linarith
  have flip : flux (state phase z r) (grid.neighbor i j) (c19Reverse j) =
      -flux (state phase z r) i j := by
    unfold flux
    rw [GeometryAudit.c19_reverse_weight,grid.neighbor_reverse,phase_inflow_antisymmetric]
  rw [← abs_neg,← flip,fw _ a _ hr ha,abs_of_pos pos]
  linarith

theorem changing_share (p : Pair) (h : intensityChange p ≠ 0) :
    share p.2 ≠ share p.1 := by
  have lt (q : Layer) : 0 ≤ massA q ∧ massA q ≤ total q.psi := by
    refine ⟨Finset.sum_nonneg (fun _ _ => positive_density _),?_⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => positive_density _)
  apply fraction_change _ h
  · intro z
    have e : massA p.1 = 0 := by linarith [lt p.1]
    simp [intensityChange,e,z] at h
  · intro z
    have e : massA p.2 = 0 := by linarith [lt p.2]
    simp [intensityChange,e,z] at h

end
end LeanDarkEnergy.Stored
