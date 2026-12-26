import LeanDarkEnergy.SlowWindow

/-! Perturb the initial Psi profile, at fixed total intensity for
mean-zero shapes. All fluxes below are unsigned bond magnitudes. -/
namespace LeanDarkEnergy.FaceNeighborhood
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.QuarterCell
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.CollectiveResponse
open LeanDarkEnergy.IntervalCapacity LeanDarkEnergy.SpatialRelease
open LeanDarkEnergy.PsiPhaseCurrent LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.FaceFamily LeanDarkEnergy.RelaxationWindow
open LeanDarkEnergy.LiveResponse
open Filter Topology
noncomputable section

def flux (q : State Site) (i : Site) (d : C19Neighbor) :=
  phaseInflow (c19Weight d) (crossAreaField q i)
    (crossAreaField q (grid.neighbor i d))

def edges (q : State Site) (i : Site) :=
  ∑ d : C19Neighbor, if 6 ≤ d.val then |flux q i d| else 0

/-- Even a single face exceeds nineteen times all edge magnitudes. -/
def dominant (q : State Site) := ∀ i, 19*edges q i < flux q i 0

theorem strict (q : State Site) (h : faces q) : dominant q := by
  intro i
  have he : edges q i = 0 := by
    apply Finset.sum_eq_zero
    intro d _
    split
    · rename_i hd
      exact abs_eq_zero.mpr (h.2 i d hd)
    · rfl
  rw [he,mul_zero]
  exact h.1 i 0 0 (by decide) (by decide)

theorem cont_flux (q : ℝ → State Site) (hq : regular q) (i : Site) (d : C19Neighbor) :
    Continuous (fun e => flux (q e) i d) := by
  have hc (i : Site) := cont_cross (fun e => (q e).chi i) (fun e => (q e).psi i)
    (hq.2 i) (hq.1 i)
  unfold flux phaseInflow imagPair crossAreaField
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro k _
  exact Complex.continuous_im.comp
    ((Complex.continuous_conj.comp (hc i k)).mul (hc (grid.neighbor i d) k))

theorem nearby_flow (q : ℝ → State Site) (hq : regular q) (h : faces (q 0)) :
    ∀ᶠ e : ℝ in 𝓝 0, dominant (q e) := by
  unfold dominant
  rw [Filter.eventually_all]
  intro i
  have he : Continuous (fun e => edges (q e) i) := by
    apply continuous_finsetSum
    intro d _
    by_cases hd : 6 ≤ d.val
    · simp only [ite_eq_left hd]; exact (cont_flux q hq i d).abs
    · simp only [ite_eq_right hd]; exact continuous_const
  exact (continuous_const.mul he).continuousAt.eventually_lt
    (cont_flux q hq i 0).continuousAt (strict _ h i)

theorem cont_inc (q : ℝ → State Site × State Site)
    (h1 : regular (fun e => (q e).1)) (h2 : regular (fun e => (q e).2)) :
    Continuous (fun e => inc (q e)) := by
  have hc2 : Continuous (fun e => ∑ i : Site, density ((q e).2.chi i)) :=
    continuous_finsetSum (Finset.univ : Finset Site) fun i _ =>
      cont_density (fun e => (q e).2.chi i) (h2.2 i)
  have hc1 : Continuous (fun e => ∑ i : Site, density ((q e).1.chi i)) :=
    continuous_finsetSum (Finset.univ : Finset Site) fun i _ =>
      cont_density (fun e => (q e).1.chi i) (h1.2 i)
  exact hc2.sub hc1

theorem cont_well (q : ℝ → State Site) (h : regular q) :
    Continuous (fun e => well (q e)) := by
  apply continuous_finsetSum
  intro i _
  have hb := cont_density (fun e => (q e).chi i) (h.2 i)
  unfold radialCoefficient
  fun_prop

def shaped (dt : ℝ) (u : ℂ) (a t : ℝ) (s : Site → ℝ) :=
  CapacityBridge.family grid dt (t^2) u (t^5*a) phase s

theorem near (dt : ℝ) (u : ℂ) (a t : ℝ) (s : Site → ℝ)
    (ht : 0 < t) (hu : u.im ≠ 0) (ha : 0 < a) (hd : 0 < dt)
    (l h : ℝ) (N : ℕ) (ok : test dt l h N (path dt u a t))
    (hs : ∑ i, s i = 0) :
    ∀ᶠ e : ℝ in 𝓝 0,
      let x := shaped dt u a t s e
      (∑ i, density ((x 0).2.psi i)) = Fintype.card Site * (t^5*a)^2 ∧
      (∀ n, x (n+1) = ((x n).2,push grid dt (x n).1 (x n).2)) ∧
      (∀ n < N, dominant (x n).2 ∧ 0 < well (x n).2 ∧
        stepData dt (x n) (x (n+1)) ∈ Set.Ioo l h) ∧
      (∀ n, 0 < n → n ≤ N → window dt x n ∈ Set.Ioo l h) := by
  let x := shaped dt u a t s
  have eq (n : ℕ) : x 0 n = path dt u a t n := by
    unfold x shaped path packet
    rw [CapacityBridge.at_center grid dt _ _ _ _ s unit PreparedSplit.symbol
      (by positivity) hu (by positivity),ScaledCarrier.conjugacy dt t ht]
  have reg := CapacityBridge.continuous_family grid dt (t^2) u (t^5*a) phase s
  have hi (n : ℕ) : Continuous (fun e => inc (x e n)) :=
    cont_inc _ (reg n).1 (reg n).2
  have hx : ∀ᶠ e : ℝ in 𝓝 0, ∀ i, 0 ≤ 1+e*s i := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun e : ℝ => 1+e*s i) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simp : (0:ℝ) < 1+0*s i))).mono
      fun _ h => h.le
  have all : ∀ᶠ e : ℝ in 𝓝 0, ∀ i : Fin N, dominant (x e i.val).2 ∧
      0 < well (x e i.val).2 ∧ stepData dt (x e i.val) (x e (i.val+1)) ∈ Set.Ioo l h := by
    rw [Filter.eventually_all]
    intro i
    obtain ⟨f,w,_,b⟩ := ok.2.2.1 i.val i.isLt
    rw [← eq] at f w
    rw [← eq,← eq (i.val+1)] at b
    have cw : Continuous (fun e => well (x e i.val).2) := cont_well _ (reg i.val).2
    have cm : ContinuousAt (fun e => stepData dt (x e i.val) (x e (i.val+1))) 0 :=
      ((hi _).sub (hi _)).continuousAt.div (continuous_const.mul cw).continuousAt
        (by positivity)
    exact (nearby_flow _ (reg i.val).2 f).and
      ((cw.continuousAt.eventually (lt_mem_nhds w)).and (cm.eventually (isOpen_Ioo.mem_nhds b)))
  filter_upwards [hx,all] with e hp good
  refine ⟨CapacityBridge.fixed_total grid dt (t^2) u (t^5*a) phase s e unit hp hs,
    fun _ => rfl,fun n hn => good ⟨n,hn⟩,?_⟩
  intro n hn hn'
  exact accumulate dt hd _ _ hn l h (fun j hj => (good ⟨j,lt_of_lt_of_le hj hn'⟩).2)

end
end LeanDarkEnergy.FaceNeighborhood
