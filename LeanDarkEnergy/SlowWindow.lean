import LeanDarkEnergy.RelaxationWindow

/-! A counterexample over a finite fraction of the recovery, distinct
from the fixed-horizon, vanishing-deficit limit. -/
namespace LeanDarkEnergy.SlowWindow
open LeanDarkEnergy.QuarterCell LeanDarkEnergy.PreparedSplit
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.CollectiveResponse
open LeanDarkEnergy.IntervalCapacity LeanDarkEnergy.SpatialRelease
open LeanDarkEnergy.CapacityBridge LeanDarkEnergy.RelaxationWindow
open LeanDarkEnergy.FlatZoom LeanDarkEnergy.SlowRelease
open LeanDarkEnergy.PsiPhaseCurrent LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.TransportSplit LeanDarkEnergy.V37Substrate
open LeanDarkEnergy.FaceFamily
open Filter Topology
noncomputable section

theorem small (dt d : ℝ) (hd : 0 < d) (u : ℂ) (N : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ n < N, 0 ≤ SlowRelease.load d (run dt d u a n).z ∧
      SlowRelease.load d (run dt d u a n).z < 1/16 := by
  have few : ∀ᶠ a : ℝ in 𝓝 0, ∀ n : Fin N, SlowRelease.load d (run dt d u a n.val).z < 1/16 := by
    rw [Filter.eventually_all]
    intro n
    have hp : Continuous (fun a => Complex.normSq (run dt d u a n.val).z) :=
      Complex.continuous_normSq.comp (continuous_run dt d u n.val).1
    have hc : Continuous (fun a => SlowRelease.load d (run dt d u a n.val).z) := by
      unfold SlowRelease.load
      fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by
      simp [SlowRelease.load,(SlowRelease.zero dt d u n.val).1]))
  have pos : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,h⟩ := (pos.and (few.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨a,ha,fun n hn => ⟨?_,h ⟨n,hn⟩⟩⟩
  unfold SlowRelease.load BalancedCarrier.spatialFactor chi0
  have hp := Complex.normSq_nonneg (run dt d u a n).z
  positivity

theorem floor (d y : ℝ) (hd : 0 < d) (hm : d ≤ 1/16)
    (hl : 7/8 ≤ y) (hh : y ≤ 1) :
    31/32 ≤ 1-d*y/2 ∧  9/20 < (y-d*y^2/4)^5 := by
  have hy : 0 ≤ y := by linarith
  have e : d*y^2 ≤ 1/16 :=
    (mul_le_of_le_one_right hd.le (by nlinarith : y^2 ≤ 1)).trans hm
  have l : 55/64 ≤ y-d*y^2/4 := by linarith
  constructor
  · nlinarith
  · exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) l 5)

theorem response (d y : ℝ) (z : ℂ) (hd : 0 < d) (hm : d ≤ 1/16)
    (hl : 7/8 ≤ y) (hh : y ≤ 1) (hz : z ≠ 0)
    (hu : SlowRelease.load d z < 1/16) :
    let x := state phase z (radius d y)
    faces x ∧ 0 < well x ∧ 4/5 < fraction grid x ∧
      1/3 < drive d y (SlowRelease.load d z) := by
  obtain ⟨h1,h2⟩ := floor d y hd hm hl hh
  have hr : 0 < radius d y := by unfold radius; linarith
  have hc := count_pos
  have hp := Complex.normSq_pos.mpr hz
  have w : 3*(361-(radius d y)^2)^5/19^8 =
      3*19^2*d^5*(y-d*y^2/4)^5 := by
    rw [show 361-(radius d y)^2 = 19^2*d*(y-d*y^2/4) by unfold radius; ring]
    ring
  have k := SlowRelease.normalized d hd z
  unfold BalancedCarrier.spatialFactor chi0 at k
  have lim : (409/361)*Complex.normSq z < 1/5*(3*(361-radius d y^2)^5/19^8) := by
    rw [w]
    have e := mul_lt_mul_of_pos_left hu (pow_pos hd 5)
    have l := mul_lt_mul_of_pos_left h2 (pow_pos hd 5)
    linarith [pow_pos hd 5]
  dsimp only
  rw [identify]
  obtain ⟨hw,hb⟩ := carrier (radius d y) z
  have wp : 0 < well (init (radius d y) 0 z) := by
    rw [hw,w]
    have hpos : 0 < (y-d*y^2/4)^5 := by linarith
    exact mul_pos (by positivity) (mul_pos (by positivity) hpos)
  refine ⟨⟨?_,?_⟩,wp,?_,?_⟩
  · intro i axis b hb' ha
    rw [flow,positive_face_quarter axis b hb' ha,
        LeanDarkEnergy.GeometryAudit.face_neighbor_weight b hb' ]
    unfold chi0
    positivity
  · intro i b hb'
    rw [flow,edge_quarter_real b hb']
    ring
  · apply (lt_div_iff₀ wp).mpr
    rw [hw,hb,mul_left_comm (4/5 : ℝ)]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    linarith
  · unfold drive
    nlinarith [mul_le_mul h1 (show (3:ℝ)/8 ≤ (y-d*y^2/4)^5-SlowRelease.load d z by
      linarith) (by norm_num) (by linarith)]

theorem lower (dt : ℝ) (ht : 0 < dt) (x : History)
    (live : ∀ n, x (n+1) = ((x n).2,push grid dt (x n).1 (x n).2))
    (N : ℕ) (hn : 0 < N)
    (good : ∀ n < N, 0 < well (x n).2 ∧ 4/5 < fraction grid (x n).2) :
    4/5 < window dt x N := by
  have ne : (Finset.range N).Nonempty := ⟨0,Finset.mem_range.mpr hn⟩
  have hw : 0 < integrated x well N :=
    Finset.sum_pos (fun j hj => (good j (Finset.mem_range.mp hj)).1) ne
  have work : 4/5*integrated x well N < integrated x well N -
      integrated x (RelaxationSplit.resistance grid) N := by
    unfold integrated
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_lt_sum_of_nonempty ne
    intro n hn'
    rw [← CollectiveResponse.native]
    exact (lt_div_iff₀ (good n (Finset.mem_range.mp hn')).1).mp
      (good n (Finset.mem_range.mp hn')).2
  have hl : 0 ≤ links grid dt x N := by
    have m (a b : Site → C3) : 0 ≤ move a b :=
      Finset.sum_nonneg fun _ _ => PopulationBound.positive_density _
    exact Finset.sum_nonneg fun _ _ => add_nonneg (m _ _) (m _ _)
  rw [window,evolution grid dt x live]
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith [mul_lt_mul_of_pos_left work (show 0 < 2*dt^2 by positivity)]

def record (dt d : ℝ) (u : ℂ) (a : ℝ) (n : ℕ) :=
  layers phase d (run dt d u a n)

section
attribute [local irreducible] grid well fraction faces window push

theorem recovery (dt d : ℝ) (ht : 0 < dt) (hd : 0 < d) (hm : d ≤ 1/16)
    (u : ℂ) (hi : u.im ≠ 0) (N : ℕ)
    (long : 1/8 ≤ scale dt d*N*(N+1)) (short : scale dt d*N*(N+1) ≤ 1/4) :
    ∃ a : ℝ, 0 < a ∧
      (∀ n, record dt d u a (n+1) = ((record dt d u a n).2,
         push grid dt (record dt d u a n).1 (record dt d u a n).2)) ∧
      (∀ n < N, faces (record dt d u a n).2 ∧ 0 < well (record dt d u a n).2 ∧
         4/5 < fraction grid (record dt d u a n).2 ∧
         4/5 < window dt (record dt d u a) (n+1)) ∧
      19-radius d (run dt d u a N).y ≤ (47/48)*(19-radius d 1) := by
  obtain ⟨a,ha,hp⟩ := small dt d hd u N
  have hs : 0 < scale dt d := by unfold scale; positivity
  have live (n : ℕ) := (PreparedSplit.history dt d hd u hi a ha n).1
  have bounds := slow_interval d (scale dt d) hd hm hs
    (fun n => (run dt d u a n).y) (fun n => (run dt d u a n).v)
    (fun n => SlowRelease.load d (run dt d u a n).z) rfl rfl N short
    (fun n hn => ⟨(hp n hn).1,by linarith [(hp n hn).2]⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have info (n : ℕ) (hn : n < N) :
      faces (record dt d u a n).2 ∧ 0 < well (record dt d u a n).2 ∧
      4/5 < fraction grid (record dt d u a n).2 ∧
      1/3 < drive d (run dt d u a n).y (SlowRelease.load d (run dt d u a n).z) := by
    have le : (n:ℝ) ≤ N := by exact_mod_cast hn.le
    have k := mul_le_mul (mul_le_mul_of_nonneg_left le hs.le)
      (add_le_add_left le 1) (by positivity) (by positivity)
    have hz : (run dt d u a n).z ≠ 0 := by
      intro h
      have key := current dt d u a n
      rw [h] at key
      simp [LeanDarkEnergy.Concentration.link] at key
      exact key.elim ha.ne' hi
    exact response d (run dt d u a n).y (run dt d u a n).z hd hm (by linarith [(bounds n hn.le).1])
      (bounds n hn.le).2.1 hz (hp n hn).2
  refine ⟨a,ha,live,?_,?_⟩
  · intro n hn
    obtain ⟨f,w,c,_⟩ := info n hn
    have good : ∀ j < n+1, 0 < well (record dt d u a j).2 ∧
        4/5 < fraction grid (record dt d u a j).2 := by
      intro j hj
      have h := info j (lt_of_le_of_lt (Nat.le_of_lt_succ hj) hn)
      exact ⟨h.2.1,h.2.2.1⟩
    have hw : 4/5 < window dt (record dt d u a) (n+1) :=
      lower dt ht (record dt d u a) live (n+1) (Nat.succ_pos n) good
    exact ⟨f,w,c,hw⟩
  · have ramp : ∀ n ≤ N, scale dt d*n/3 ≤ (run dt d u a n).v ∧
        (run dt d u a n).y ≤ 1-scale dt d*n*(n+1)/6 := by
      intro n
      induction n with
      | zero => intro; simp [run]
      | succ n ih =>
        intro hn
        obtain ⟨b,e⟩ := ih (Nat.le_of_succ_le hn)
        have k := mul_lt_mul_of_pos_left (info n hn).2.2.2 hs
        rw [run]
        simp only [SlowRelease.next,kick]
        push_cast
        constructor <;> linarith
    have final : (run dt d u a N).y ≤ 47/48 := by linarith [(ramp N le_rfl).2]
    unfold radius
    nlinarith

theorem five_thousand :
    ∃ a : ℝ, 0 < a ∧
      (∀ n < 5000, faces (record (1/128) (1/64) Complex.I a n).2 ∧
        4/5 < window (1/128) (record (1/128) (1/64) Complex.I a) (n+1)) ∧
      19-radius (1/64) (run (1/128) (1/64) Complex.I a 5000).y ≤
        (47/48)*(19-radius (1/64) 1) := by
  obtain ⟨a,ha,_,h,k⟩ := recovery (1/128) (1/64) (by norm_num) (by norm_num)
    (by norm_num) Complex.I (by simp) 5000 (by norm_num [scale]) (by norm_num [scale])
  exact ⟨a,ha,fun n hn => ⟨(h n hn).1,(h n hn).2.2.2⟩,k⟩

end
end
end LeanDarkEnergy.SlowWindow
