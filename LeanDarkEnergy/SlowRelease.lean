import LeanDarkEnergy.FlatZoom

/-! Finite-time existence on the spatially uniform-density
quarter-phase orbit. No prescribed history for the Psi load. -/
namespace LeanDarkEnergy.SlowRelease
open LeanDarkEnergy.FlatZoom LeanDarkEnergy.BalancedCarrier
open Filter Topology
noncomputable section

structure Orbit where
  z : ℂ
  old : ℂ
  y : ℝ
  v : ℝ

def load (d : ℝ) (z : ℂ) : ℝ :=
  Complex.normSq z * spatialFactor 24 / (3*19^2*d^5)

def kick (dt d : ℝ) (q : Orbit) :=
  q.v + scale dt d * drive d q.y (load d q.z)

def phaseStep (dt d : ℝ) (q : Orbit) :=
  2 - dt^2 * carrierFrequencySq (radius d q.y) (Complex.normSq q.z) 24

def next (dt d : ℝ) (q : Orbit) : Orbit where
  z := (phaseStep dt d q : ℂ)*q.z - q.old
  old := q.z
  y := q.y - kick dt d q
  v := kick dt d q

def run (dt d : ℝ) (u : ℂ) (a : ℝ) : ℕ → Orbit
  | 0 => ⟨a, u*a, 1, 0⟩
  | n+1 => next dt d (run dt d u a n)

theorem normalized (d : ℝ) (hd : 0 < d) (z : ℂ) :
    Complex.normSq z * spatialFactor 24 = 3*19^2*d^5*load d z := by
  unfold load
  field_simp

theorem zero (dt d : ℝ) (u : ℂ) (n : ℕ) :
    (run dt d u 0 n).z = 0 ∧ (run dt d u 0 n).old = 0 := by
  induction n with
  | zero => simp [run]
  | succ n ih => simp [run,next,ih.1,ih.2]

theorem continuous_run (dt d : ℝ) (u : ℂ) (n : ℕ) :
    Continuous (fun a => (run dt d u a n).z) ∧
    Continuous (fun a => (run dt d u a n).old) ∧
    Continuous (fun a => (run dt d u a n).y) ∧
    Continuous (fun a => (run dt d u a n).v) := by
  induction n with
  | zero => simp only [run]; and_intros <;> fun_prop
  | succ n ih =>
    obtain ⟨hz,ho,hy,hv⟩ := ih
    have hnorm : Continuous (fun a => Complex.normSq (run dt d u a n).z) :=
      Complex.continuous_normSq.comp hz
    have hk : Continuous (fun a => kick dt d (run dt d u a n)) := by
      unfold kick drive load
      fun_prop
    have hp : Continuous (fun a => phaseStep dt d (run dt d u a n)) := by
      unfold phaseStep carrierFrequencySq radius
      fun_prop
    simp only [run,next]
    exact ⟨by fun_prop,hz,hy.sub hk,hk⟩

theorem small_launch (dt d : ℝ) (hd : 0 < d) (u : ℂ) (N : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ n < N,
      0 ≤ load d (run dt d u a n).z ∧ load d (run dt d u a n).z ≤ 3/8 := by
  have few : ∀ᶠ a : ℝ in 𝓝 0, ∀ n : Fin N, load d (run dt d u a n.val).z < 3/8 := by
    rw [Filter.eventually_all]
    intro n
    have hnorm : Continuous (fun a => Complex.normSq (run dt d u a n.val).z) :=
      Complex.continuous_normSq.comp (continuous_run dt d u n.val).1
    have hc : Continuous (fun a => load d (run dt d u a n.val).z) := by
      unfold load
      fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by
      simp [load,(zero dt d u n.val).1]))
  have pos : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,h⟩ := (pos.and (few.filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))).exists
  refine ⟨a,ha,fun n hn => ⟨?_,(h ⟨n,hn⟩).le⟩⟩
  unfold load spatialFactor
  have hn0 := Complex.normSq_nonneg (run dt d u a n).z
  positivity

theorem current (dt d : ℝ) (u : ℂ) (a : ℝ) (n : ℕ) :
    LeanDarkEnergy.Concentration.link (run dt d u a n).z (run dt d u a n).old =
      a^2 * u.im := by
  induction n with
  | zero => simp [run,LeanDarkEnergy.Concentration.link,Complex.mul_im]; ring
  | succ n ih =>
    rw [← ih,run]
    simp [next,LeanDarkEnergy.Concentration.link,Complex.mul_im,Complex.mul_re]
    ring

theorem finite_rise (dt d : ℝ) (ht : 0 < dt) (hd : 0 < d) (hmax : d ≤ 1/16)
    (u : ℂ) (hu : u.im ≠ 0) (N : ℕ) (h : scale dt d*N*(N+1) ≤ 1/4) :
    ∃ a : ℝ, 0 < a ∧ ∀ n < N,
      (run dt d u a n).z ≠ 0 ∧
      radius d (run dt d u a n).y < radius d (run dt d u a (n+1)).y := by
  obtain ⟨a,ha,hload⟩ := small_launch dt d hd u N
  have hs : 0 < scale dt d := by unfold scale; positivity
  have bound := slow_interval d (scale dt d) hd hmax hs
    (fun n => (run dt d u a n).y) (fun n => (run dt d u a n).v)
    (fun n => load d (run dt d u a n).z) rfl rfl N h hload
    (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨a,ha,fun n hn => ⟨?_,?_⟩⟩
  · intro hz
    have key := current dt d u a n
    rw [hz] at key
    simp [LeanDarkEnergy.Concentration.link] at key
    exact key.elim ha.ne' hu
  · have lower := (bound (n+1) hn).2.2.1
    push_cast at lower
    exact step_rise d (scale dt d) _ (run dt d u a (n+1)).v n hd hs lower

theorem limit_force (y f : ℝ) :
    Tendsto (fun d => drive d y f) (𝓝 0) (𝓝 (y^5-f)) := by
  have hc : Continuous (fun d => drive d y f) := by unfold drive; fun_prop
  simpa [drive] using hc.tendsto 0

theorem any_finite_horizon (dt : ℝ) (ht : 0 < dt) (u : ℂ) (hu : u.im ≠ 0) (N : ℕ) :
    ∃ d a : ℝ, 0 < d ∧ d ≤ 1/16 ∧ 0 < a ∧ ∀ n < N,
      (run dt d u a n).z ≠ 0 ∧
      radius d (run dt d u a n).y < radius d (run dt d u a (n+1)).y := by
  have hc : Continuous (fun d => scale dt d*N*(N+1)) := by unfold scale; fun_prop
  have es : ∀ᶠ d : ℝ in 𝓝 0, scale dt d*N*(N+1) < 1/4 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simp [scale]))
  have eb : ∀ᶠ d : ℝ in 𝓝 0, d < 1/16 := gt_mem_nhds (by norm_num)
  have pos : ∀ᶠ d : ℝ in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hb,hs⟩ := (pos.and ((eb.and es).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨a,ha,h⟩ := finite_rise dt d ht hd hb.le u hu N hs.le
  exact ⟨d,a,hd,hb.le,ha,h⟩

end
end LeanDarkEnergy.SlowRelease