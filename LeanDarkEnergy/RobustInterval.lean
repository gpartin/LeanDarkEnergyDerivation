import LeanDarkEnergy.JointInterval

/-! Strict inequalities persist under simultaneous perturbations of all
components of both native layers. The neighborhood may depend on N. -/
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

open LeanDarkEnergy.Persistence (rms cont_rms running smooth)
open Filter Topology
open LeanDarkEnergy.RelaxationWindow (History)

def directed (q : State Site) :=
  ∀ (i : Site) (ax : Fin 3) (j : C19Neighbor), j.val < 6 → c19Coord ax j = 1 →
    well q + 3000*count*19*edges q i < 3000*count*flux q i j

theorem directed_near (q : ℝ → State Site) (hq : regular q)
    (h : directed (q 0)) :
    ∀ᶠ e : ℝ in 𝓝 0, directed (q e) := by
  unfold directed
  rw [Filter.eventually_all]
  intro i
  have he : Continuous (fun e => edges (q e) i) := by
    apply continuous_finsetSum
    intro d _
    by_cases hd : 6 ≤ d.val
    · simp only [ite_eq_left hd]; exact (cont_flux q hq i d).abs
    · simp only [ite_eq_right hd]; exact continuous_const
  rw [Filter.eventually_all]
  intro ax
  rw [Filter.eventually_all]
  intro j
  by_cases h₁ : j.val < 6
  · by_cases h₂ : c19Coord ax j = 1
    · have a := ((cont_well q hq).add (continuous_const.mul he)).continuousAt.eventually_lt
        (continuous_const.mul (cont_flux q hq i j)).continuousAt (h i ax j h₁ h₂)
      exact a.mono fun _ k _ _ => k
    · exact Eventually.of_forall (fun _ _ k => (h₂ k).elim)
  · exact Eventually.of_forall (fun _ k => (h₁ k).elim)

theorem cont_shell (f : Bool) (v : ℝ → Site → C3)
    (hv : ∀ i j, Continuous (fun e => v e i j)) :
    Continuous (fun e => shell f grid (v e)) := by
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  apply Continuous.const_mul
  apply cont_density
  intro k
  exact (hv (grid.neighbor i j) k).sub (hv i k)

theorem cont_drag (f : Bool) (q : ℝ → State Site) (h : regular q) :
    Continuous (fun e => drag f grid (q e)) := by
  have ha := cont_shell f (fun e => crossAreaField (q e))
    (fun i => cont_cross (fun e => (q e).chi i) (fun e => (q e).psi i) (h.2 i) (h.1 i))
  exact (ha.div_const _).add (cont_shell f _ h.2)

def supported (q : State Site) :=
  0 < well q ∧ directed q ∧ well q < 400*drag false grid q ∧
  well q/20 < resistance grid q ∧ resistance grid q < 5/6*well q

section
attribute [local irreducible] grid well drag directed

theorem regular_support (q : ℝ → State Site) (hq : regular q)
    (h : supported (q 0)) : ∀ᶠ e : ℝ in 𝓝 0, supported (q e) := by
  have hw := cont_well q hq
  have hm : Continuous (fun e => NonuniformBudget.load (q e)) :=
    continuous_finsetSum _ fun i _ =>
      (cont_density _ (hq.1 i)).mul (cont_density _ (hq.2 i))
  have hr := (hm.add (cont_drag true q hq)).add (cont_drag false q hq)
  obtain ⟨p,f,c,l,u⟩ := h
  refine (hw.continuousAt.eventually (lt_mem_nhds p)).and ((directed_near q hq f).and ?_)
  refine (hw.continuousAt.eventually_lt (continuous_const.mul
    (cont_drag false q hq)).continuousAt c).and ?_
  exact ((hw.div_const _).continuousAt.eventually_lt hr.continuousAt l).and
    (hr.continuousAt.eventually_lt (continuous_const.mul hw).continuousAt u)

end

theorem center_support {d : ℝ} {N : ℕ} (h : Horizon d N) (n : ℕ) (hn : n ≤ N) :
    supported (trace d n).2 := by
  obtain ⟨hf,hp,j,e,_,hb⟩ := face_work h n hn
  obtain ⟨hw,a,b⟩ := strength_bound h n hn
  have eq : resistance grid (trace d n).2 = 409/4*count*strength d n := by
    rw [CollectiveResponse.native] at hb
    linarith
  have k := mul_pos count_pos hp
  refine ⟨hw,?_,?_,by rw [eq]; exact a,by rw [eq]; exact b⟩
  · intro i ax t ht hax
    have he : edges (trace d n).2 i = 0 := by
      apply Finset.sum_eq_zero
      intro d _
      split
      · rename_i hd
        exact abs_eq_zero.mpr (hf.2 i d hd)
      · rfl
    rw [he,j i ax t ht hax]
    linarith only [k,a]
  · rw [e]
    linarith only [k,a]

def active (N : ℕ) (x : History) :=
  let G := 19-rms (x 0).2
  0 < G ∧ Clump.Free grid tick x ∧
  (∀ n < N, supported (x n).2 ∧ rms (x n).2 < rms (x (n+1)).2 ∧
    3*(N+1:ℝ)*(rms (x (n+1)).2-rms (x n).2) < G) ∧
  G/1024 < rms (x N).2-rms (x 0).2 ∧ rms (x N).2-rms (x 0).2 < G/7

theorem survives {d : ℝ} {N : ℕ} (h : Horizon d N)
    (x : ℝ → History) (live : running tick x) (hx : x 0 = trace d)
    (a : regular (fun e => (x e 0).1)) (b : regular (fun e => (x e 0).2)) :
    ∀ᶠ e : ℝ in 𝓝 0, active N (x e) := by
  have reg := smooth x live a b
  let r := fun (n : ℕ) (e : ℝ) => rms (x e n).2
  let G := fun e => 19-r 0 e
  have rc (n : ℕ) : Continuous (r n) := cont_rms _ (reg n).2
  have gc : Continuous G := continuous_const.sub (rc 0)
  have ge : G 0 = gap d := by
    unfold G r
    rw [hx,radius_readout h _ (Nat.zero_le N),show (track d 0).y = 1 by rfl]
    ring
  have gp : 0 < G 0 := by rw [ge]; unfold gap; have := h.small; positivity
  have steps : ∀ᶠ e in 𝓝 (0:ℝ), ∀ i : Fin N,
      supported (x e i.val).2 ∧ r i.val e < r (i.val+1) e ∧
      3*(N+1:ℝ)*(r (i.val+1) e-r i.val e) < G e := by
    rw [Filter.eventually_all]
    intro i
    have p : supported (x 0 i.val).2 := by rw [hx]; exact center_support h _ i.isLt.le
    have l : r i.val 0 < r (i.val+1) 0 := by
      unfold r
      rw [hx]
      exact sub_pos.mp (speed_bounds h _ i.isLt).1
    have u : 3*(N+1:ℝ)*(r (i.val+1) 0-r i.val 0) < G 0 := by
      have k := (speed_bounds h _ i.isLt).2
      unfold r
      rw [hx]
      linarith only [gp,ge,k]
    exact (regular_support _ (reg i.val).2 p).and
      (((rc _).continuousAt.eventually_lt (rc _).continuousAt l).and
        ((continuous_const.mul ((rc _).sub (rc _))).continuousAt.eventually_lt gc.continuousAt u))
  have lo : G 0/1024 < r N 0-r 0 0 := by
    unfold r
    rw [hx]
    linarith only [gp,ge,(distance_bounds h).1]
  have hi : r N 0-r 0 0 < G 0/7 := by
    unfold r
    rw [hx]
    linarith only [gp,ge,(distance_bounds h).2]
  have diff := ((rc N).sub (rc 0)).continuousAt (x:=0)
  filter_upwards [gc.continuousAt.eventually (lt_mem_nhds gp), steps,
    (gc.div_const _).continuousAt.eventually_lt diff lo,
    diff.eventually_lt (gc.div_const _).continuousAt hi] with e p k l u
  exact ⟨p,live e,fun n hn => k ⟨n,hn⟩,l,u⟩

/-- Keep total initial Psi density fixed while varying its spatial distribution.
All inequalities concern one freely running history per choice of profile. -/
theorem uneven (N : ℕ) (hn : 128 ≤ N) (s : Site → ℝ) (hs : ∑ i, s i = 0) :
    let d := Real.sqrt (1/(2*(N:ℝ)))
    ∀ᶠ e : ℝ in 𝓝[>] 0,
      let x := CapacityBridge.family grid tick d turn0 (seed d) phase s e
      active N x ∧ total (x 0).2.psi = count*(128*d^5) ∧
      ∀ i, density ((x 0).2.psi i) = 128*d^5*(1+e*s i) := by
  let d := Real.sqrt (1/(2*(N:ℝ)))
  have h : Horizon d N := choose_gap N hn
  have hd := h.small
  let x := CapacityBridge.family grid tick d turn0 (seed d) phase s
  have mid : x 0 = trace d := by
    funext n
    exact at_center grid tick d turn0 (seed d) phase s unit symbol hd
      (by rw [spin]; norm_num) (by unfold seed; positivity) n
  have reg := continuous_family grid tick d turn0 (seed d) phase s 0
  have ok := survives h x (fun _ _ => rfl) mid reg.1 reg.2
  have pos : ∀ᶠ e : ℝ in 𝓝 0, ∀ i, 0 ≤ 1+e*s i := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun e : ℝ => 1+e*s i) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simp : (0:ℝ) < 1+0*s i))).mono
      fun _ u => u.le
  filter_upwards [(ok.and pos).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with e he
  refine ⟨he.1,?_,?_⟩
  · exact (fixed_total grid tick d turn0 (seed d) phase s e unit he.2 hs).trans
      (by rw [seed_sq hd]; rfl)
  · intro i
    exact (profile grid tick d turn0 (seed d) phase s e i (unit i) (he.2 i)).trans
      (by rw [seed_sq hd])

end
end LeanDarkEnergy.FiniteHistory
