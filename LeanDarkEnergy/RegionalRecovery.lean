import LeanDarkEnergy.RegionalHistory
import LeanDarkEnergy.SlotDistribution

namespace LeanDarkEnergy.Regional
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

open LeanDarkEnergy.Persistence (rms cont_rms)
open LeanDarkEnergy.PopulationBound

/-- Uniform scale separation at the same owner. Direction zero is the +x face. -/
def limited (eps : ℝ) (q : Layer) := ∀ i,
  edges q i < eps * flux q i 0 ∧
  ∀ d : C19Neighbor, d.val < 6 → flux q i 0 / 2 < |flux q i d|

def admissible (N : ℕ) (eps : ℝ) (p : Pair) :=
  let x := runFrom p
  active N x ∧ ∀ n ≤ N, supported (x n).2 ∧ limited eps (x n).2

theorem limited_open (eps : ℝ) (q : ℝ → Layer) (h : regular q) (k : limited eps (q 0)) :
    ∀ᶠ s in 𝓝 (0:ℝ), limited eps (q s) := by
  unfold limited
  rw [Filter.eventually_all]
  intro i
  have he : Continuous (fun s => edges (q s) i) := by
    apply continuous_finsetSum
    intro d _
    by_cases hd : 6 ≤ d.val
    · simp only [ite_eq_left hd]; exact (cont_flux q h i d).abs
    · simp only [ite_eq_right hd]; exact continuous_const
  refine (he.continuousAt.eventually_lt (continuous_const.mul (cont_flux q h i 0)).continuousAt (k i).1).and ?_
  rw [Filter.eventually_all]
  intro j
  by_cases hj : j.val < 6
  · exact (((cont_flux q h i 0).div_const _).continuousAt.eventually_lt
      (cont_flux q h i j).abs.continuousAt ((k i).2 j hj)).mono fun _ u _ => u
  exact Eventually.of_forall (fun _ u => (hj u).elim)

theorem admissible_open (N : ℕ) (eps : ℝ) (f : ℝ → Pair) (hf : smoothPair f)
    (k : admissible N eps (f 0)) :
    ∀ᶠ s in 𝓝 (0:ℝ), admissible N eps (f s) := by
  let x := fun s => runFrom (f s)
  let r := fun n s => rms (x s n).2
  let G := fun s => 19-r 0 s
  have reg := forward_curve f hf
  have rc (n : ℕ) : Continuous (r n) := cont_rms _ (reg n).2
  have gc : Continuous G := continuous_const.sub (rc 0)
  have supp : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i : Fin (N+1),
      supported (x s i.val).2 ∧ limited eps (x s i.val).2 := by
    rw [Filter.eventually_all]
    intro i
    have h := k.2 i.val (Nat.le_of_lt_succ i.isLt)
    exact (regular_support _ (reg i.val).2 h.1).and (limited_open _ _ (reg i.val).2 h.2)
  have speed : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i : Fin N,
      r i.val s < r (i.val+1) s ∧ 3*(N+1:ℝ)*(r (i.val+1) s-r i.val s) < G s := by
    rw [Filter.eventually_all]
    intro i
    have h := (k.1.2.2.1 i.val i.isLt).2
    exact ((rc _).continuousAt.eventually_lt (rc _).continuousAt h.1).and
      ((continuous_const.mul ((rc _).sub (rc _))).continuousAt.eventually_lt gc.continuousAt h.2)
  have diff := ((rc N).sub (rc 0)).continuousAt (x:=0)
  filter_upwards [supp, speed, gc.continuousAt.eventually (lt_mem_nhds k.1.1),
    (gc.div_const _).continuousAt.eventually_lt diff k.1.2.2.2.1,
    diff.eventually_lt (gc.div_const _).continuousAt k.1.2.2.2.2] with s a b c d e
  exact ⟨⟨c,free_from _,fun n hn => ⟨(a ⟨n,by omega⟩).1,b ⟨n,hn⟩⟩,d,e⟩,
    fun n hn => a ⟨n,by omega⟩⟩

theorem prepare (N : ℕ) (hn : 128 ≤ N) (eps : ℝ) (he : 0 < eps) :
    ∃ p, admissible N eps p := by
  let d := Real.sqrt (1/(2*(N:ℝ)))
  have h : Horizon d N := choose_gap N hn
  have live := native_step h
  refine ⟨trace d 0,?_⟩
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

theorem amount_pos (q : Layer) (h : supported q) : 0 < total q.psi := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (no_empty_center q h zeroSite).1
  exact Finset.sum_pos' (fun _ _ => positive_density _)
    ⟨zeroSite,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
     ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hj⟩⟩

def share (q : Layer) := massA q / total q.psi

theorem sustained (N : ℕ) (hn : 128 ≤ N) (eps : ℝ) (he : 0 < eps) :
    ∃ x : History, active N x ∧ (∀ n ≤ N, limited eps (x n).2) ∧
      ∀ n < N, storeQ (x (n+1)) ≠ storeQ (x n) ∧
        share (x (n+1)).2 ≠ share (x n).2 ∧ contrast (x n).2 ≠ 0 ∧
        Clump.charge (x (n+1)) = Clump.charge (x 0) ∧
        rate (x n).2 = ∑ i ∈ group, ∑ d : C19Neighbor,
          if d.val < 6 then flux (x n).2 i d else 0 := by
  obtain ⟨p,hp⟩ := prepare N hn eps he
  obtain ⟨q,h,k⟩ := keep_moving _ p hp (admissible_open N eps) (N+1)
  let x := runFrom q
  have live : Clump.Free grid tick x := free_from _
  refine ⟨x,h.1,fun n le => (h.2 n le).2,fun n le => ?_⟩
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

end
end LeanDarkEnergy.Regional
