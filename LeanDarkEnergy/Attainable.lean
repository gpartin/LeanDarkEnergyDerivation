import LeanDarkEnergy.FaceNeighborhood
import Mathlib.Topology.Order.IntermediateValue

/-! Exact attainable values of the accumulated response at a specified
finite endpoint. Selection of an amplitude is explicit in the theorem. -/
namespace LeanDarkEnergy.Attainable
open LeanDarkEnergy.QuarterCell LeanDarkEnergy.PreparedSplit
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.CollectiveResponse
open LeanDarkEnergy.IntervalCapacity LeanDarkEnergy.SpatialRelease
open LeanDarkEnergy.FaceFamily LeanDarkEnergy.RelaxationWindow
open LeanDarkEnergy.LiveResponse LeanDarkEnergy.ScaledCarrier
open Filter Topology Set
noncomputable section

def series (dt : ℝ) (u : ℂ) (n : ℕ) (x : ℝ × ℝ) :=
  orbit dt u (amp x.2) x.1 n

theorem regular (dt : ℝ) (u : ℂ) (n : ℕ) :
    Continuous (fun x => (series dt u n x).z) ∧
    Continuous (fun x => (series dt u n x).old) ∧
    Continuous (fun x => (series dt u n x).y) ∧
    Continuous (fun x => (series dt u n x).v) := by
  unfold series
  induction n with
  | zero => simp only [orbit,amp]; and_intros <;> fun_prop
  | succ n ih =>
    obtain ⟨hz,ho,hy,hv⟩ := ih
    have hp := Complex.continuous_normSq.comp hz
    simp only [Function.comp_def] at hp
    simp only [orbit,advance,BalancedCarrier.carrierFrequencySq,FlatZoom.radius,
      FlatZoom.scale,FlatZoom.drive,scaledLoad]
    and_intros <;> fun_prop

def good (t : ℝ) (q : SlowRelease.Orbit) :=
  0 < Complex.normSq q.z ∧ 0 < r t q ∧ 0 < bare t q.y ∧ 0 < radial t q

private theorem eventually_positive_quad (f g h k : ℝ × ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hk : Continuous k)
    (h0 : ∀ c ∈ Icc (1/2 : ℝ) (9/10), 0 < f (0,c) ∧ 0 < g (0,c) ∧ 0 < h (0,c) ∧ 0 < k (0,c)) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ c ∈ Icc (1/2 : ℝ) (9/10),
      0 < f (t,c) ∧ 0 < g (t,c) ∧ 0 < h (t,c) ∧ 0 < k (t,c) := by
  have cz : Continuous (fun _ : ℝ × ℝ => (0 : ℝ)) := continuous_const
  have op : IsOpen {x | 0 < f x ∧ 0 < g x ∧ 0 < h x ∧ 0 < k x} :=
    (isOpen_lt cz hf).inter ((isOpen_lt cz hg).inter ((isOpen_lt cz hh).inter (isOpen_lt cz hk)))
  have sub : ({0} : Set ℝ) ×ˢ Icc (1/2 : ℝ) (9/10) ⊆ {x | 0 < f x ∧ 0 < g x ∧ 0 < h x ∧ 0 < k x} := by
    rintro ⟨t,c⟩ ⟨ht,hc⟩
    change t = 0 at ht
    subst t
    exact h0 c hc
  obtain ⟨U,V,hU,_,a,b,k'⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc op sub
  filter_upwards [hU.mem_nhds (a (mem_singleton _))] with t ht
  intro c hc
  exact k' (show (t,c) ∈ U ×ˢ V from ⟨ht,b hc⟩)

section
attribute [local irreducible] orbit r bare radial

theorem uniform (dt : ℝ) (u : ℂ) (hu : Circular dt u) (n : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ c ∈ Icc (1/2 : ℝ) (9/10),
      good t (orbit dt u (amp c) t n) := by
  let q := series dt u n
  obtain ⟨hz,_,hy,_⟩ := regular dt u n
  change Continuous (fun x => (q x).y) at hy
  have hp : Continuous (fun x => Complex.normSq (q x).z) :=
    Complex.continuous_normSq.comp hz
  have hr : Continuous (fun x => r x.1 (q x)) := by unfold r FlatZoom.radius; fun_prop
  have hb : Continuous (fun x => bare x.1 (q x).y) := by unfold bare; fun_prop
  have hk : Continuous (fun x => radial x.1 (q x)) := by unfold radial; fun_prop
  have h0 : ∀ c ∈ Icc (1/2 : ℝ) (9/10), good 0 (orbit dt u (amp c) 0 n) := by
    intro c hc
    obtain ⟨hl,hh⟩ := hc
    obtain ⟨p,_,y,_⟩ := ScaledCarrier.zero dt u (amp c) hu n
    change (1:ℝ)/2 ≤ c at hl
    change c ≤ (9:ℝ)/10 at hh
    have ha : 0 < (1-c)*(3*19^2)*(361/409) := by linarith
    simp only [good,radial,r,FlatZoom.radius,bare,p,y]
    rw [amp,Real.sq_sqrt ha.le]
    norm_num
    constructor <;> linarith
  exact eventually_positive_quad (fun x => Complex.normSq (q x).z) (fun x => r x.1 (q x))
    (fun x => bare x.1 (q x).y) (fun x => radial x.1 (q x)) hp hr hb hk h0

end

def x (dt : ℝ) (u : ℂ) (t c : ℝ) := path dt u (amp c) t

theorem cont (dt : ℝ) (u : ℂ) (t : ℝ) (n : ℕ) :
    Continuous (fun c => inc (x dt u t c n)) ∧
    Continuous (fun c => well (x dt u t c n).2) := by
  obtain ⟨_,_,hy,hv⟩ := regular dt u n
  have pair : Continuous (fun c : ℝ => (t,c)) := by fun_prop
  have h1 : Continuous (fun c => (orbit dt u (amp c) t n).y) := hy.comp pair
  have h2 : Continuous (fun c => (orbit dt u (amp c) t n).v) := hv.comp pair
  constructor
  · simp only [inc,x,path,packet,CapacityBridge.layers,lift,sum_radius,FlatZoom.radius]
    fun_prop
  · simp only [x,path,(fields t _).1,r,bare,FlatZoom.radius]
    fun_prop

section
attribute [local irreducible] grid well budget faces window push inc

theorem interval (dt : ℝ) (hd : 0 < dt) (u : ℂ) (hu : Circular dt u)
    (N : ℕ) (hn : 0 < N) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ b ∈ Icc (51/100 : ℝ) (89/100),
      ∃ c ∈ Icc (1/2 : ℝ) (9/10),
        let q := x dt u t c
        (∀ n, q (n+1) = ((q n).2,push grid dt (q n).1 (q n).2)) ∧
        (∀ n < N, faces (q n).2 ∧ 0 < well (q n).2 ∧
          0 < budget grid (q n).2 ∧ 0 < inc (q (n+1))) ∧ window dt q N = b := by
  have all : ∀ᶠ t : ℝ in 𝓝 0, ∀ n : Fin N, ∀ c ∈ Icc (1/2 : ℝ) (9/10),
      good t (orbit dt u (amp c) t n.val) := by
    rw [Filter.eventually_all]
    exact fun n => uniform dt u hu n.val
  have lo := family dt hd u hu (1/2) (49/100) (51/100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) N
  have hi := family dt hd u hu (9/10) (89/100) (91/100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) N
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [pos,all.filter_mono nhdsWithin_le_nhds,lo,hi] with t ht data L H
  have hc := count_pos
  have step (c : ℝ) (h : c ∈ Icc (1/2 : ℝ) (9/10)) (n : ℕ) (hN : n < N) :
      faces (x dt u t c n).2 ∧ 0 < well (x dt u t c n).2 ∧
      0 < budget grid (x dt u t c n).2 ∧
      inc (x dt u t c n) < inc (x dt u t c (n+1)) := by
    obtain ⟨p,rp,hb,hr⟩ := data ⟨n,hN⟩ c h
    refine ⟨transport t _ ht rp p,?_,?_,?_⟩
    · unfold x path
      rw [(fields t _).1]
      positivity
    · unfold x path
      rw [(fields t _).2]
      positivity
    · apply sub_pos.mp
      unfold x
      rw [curvature,curve]
      positivity
  have totalPos (c : ℝ) (h : c ∈ Icc (1/2 : ℝ) (9/10)) :
      0 < integrated (x dt u t c) well N :=
    Finset.sum_pos (fun i hi => (step c h i (Finset.mem_range.mp hi)).2.1)
      ⟨0,Finset.mem_range.mpr hn⟩
  have totalCont : Continuous (fun c => integrated (x dt u t c) well N) :=
    continuous_finsetSum _ fun n _ => (cont dt u t n).2
  have continuous : ContinuousOn (fun c => window dt (x dt u t c) N) (Icc (1/2) (9/10)) := by
    unfold window
    exact ((cont dt u t N).1.sub (cont dt u t 0).1).continuousOn.div
      (continuous_const.mul totalCont).continuousOn
      (fun c h => (mul_pos (by positivity) (totalPos c h)).ne')
  intro b hb
  have low := (L.2.2.2 N hn le_rfl).2.2.2
  have high := (H.2.2.2 N hn le_rfl).2.2.1
  obtain ⟨c,hc',eq⟩ := intermediate_value_Icc (by norm_num) continuous
    (show b ∈ Icc (window dt (x dt u t (1/2)) N) (window dt (x dt u t (9/10)) N) from
      ⟨low.le.trans hb.1,hb.2.trans high.le⟩)
  have ha : 0 < amp c := Real.sqrt_pos.mpr (by
    have : 0 < 1-c := by linarith [hc'.2]
    positivity)
  refine ⟨c,hc',?_,?_,eq⟩
  · intro n
    have key := (PreparedSplit.history dt (t^2) (by positivity) u hu.2.1
      (t^5*amp c) (by positivity) n).1
    simp only [conjugacy dt t ht] at key
    exact key
  · intro n hN
    obtain ⟨f,w,p,k⟩ := step c hc' n hN
    have hk : 0 ≤ inc (x dt u t c n) := by
      clear k f w p
      induction n with
      | zero =>
        simp [inc,x,path,packet,CapacityBridge.layers,lift,orbit,sum_radius]
      | succ n ih => exact (ih (Nat.lt_of_succ_lt hN)).trans (step c hc' n (Nat.lt_of_succ_lt hN)).2.2.2.le
    exact ⟨f,w,p,lt_of_le_of_lt hk k⟩

theorem exact_share (dt : ℝ) (hd : 0 < dt) (hs : dt^2*409 < 4)
    (N : ℕ) (hn : 0 < N) :
    ∃ q : History, (∀ n, q (n+1) = ((q n).2,push grid dt (q n).1 (q n).2)) ∧
      inc (q 0) = 0 ∧
      (∀ n < N, faces (q n).2 ∧ 0 < well (q n).2 ∧
        0 < budget grid (q n).2 ∧ 0 < inc (q (n+1))) ∧
      window dt q N = 13/19 := by
  obtain ⟨u,hu⟩ := available dt hd hs
  obtain ⟨t,h⟩ := (interval dt hd u hu N hn).exists
  obtain ⟨c,_,live,good,eq⟩ := h (13/19) (by constructor <;> norm_num)
  refine ⟨x dt u t c,live,?_,good,eq⟩
  simp [inc,x,path,packet,CapacityBridge.layers,lift,orbit,sum_radius]

end
end
end LeanDarkEnergy.Attainable
