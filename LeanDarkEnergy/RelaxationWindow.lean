import LeanDarkEnergy.FaceFamily

/-! Face-only transport and recovery over an arbitrary preassigned
finite interval. Quantifiers matter. The initial data may depend on
the horizon and desired accuracy. -/
namespace LeanDarkEnergy.RelaxationWindow
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.QuarterCell
open LeanDarkEnergy.PreparedSplit LeanDarkEnergy.LiveResponse
open LeanDarkEnergy.FaceFamily LeanDarkEnergy.ScaledCarrier
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.CollectiveResponse
open LeanDarkEnergy.IntervalCapacity LeanDarkEnergy.SpatialRelease
open Filter Topology
noncomputable section

abbrev History := ℕ → State Site × State Site

def window (dt : ℝ) (x : History) (n : ℕ) :=
  (inc (x n)-inc (x 0))/(2*dt^2*integrated x well n)

theorem accumulate (dt : ℝ) (hd : 0 < dt) (x : History) (n : ℕ)
    (hn : 0 < n) (l h : ℝ) (hdata : ∀ j < n, 0 < well (x j).2 ∧
      stepData dt (x j) (x (j+1)) ∈ Set.Ioo l h) :
    window dt x n ∈ Set.Ioo l h := by
  have hp : 0 < integrated x well n :=
    Finset.sum_pos (fun i hi => (hdata i (Finset.mem_range.mp hi)).1)
      ⟨0,Finset.mem_range.mpr hn⟩
  have aux : ∀ j ≤ n,
      (j = 0 ∧ inc (x j) = inc (x 0)) ∨
      l * (2*dt^2*integrated x well j) < inc (x j)-inc (x 0) ∧
      inc (x j)-inc (x 0) < h * (2*dt^2*integrated x well j) := by
    intro j
    induction j with
    | zero => intro; exact Or.inl ⟨rfl,rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨p,b,c⟩ := hdata j hj
      have pl := (lt_div_iff₀ (by positivity : 0 < 2*dt^2*well (x j).2)).mp b
      have pu := (div_lt_iff₀ (by positivity : 0 < 2*dt^2*well (x j).2)).mp c
      right
      rw [show integrated x well (j+1) = integrated x well j + well (x j).2
          from Finset.sum_range_succ _ _]
      rcases ih (Nat.le_of_succ_le hj) with ⟨rfl,_⟩ | ⟨a,d⟩
      · simp [integrated]
        exact ⟨pl,pu⟩
      · constructor <;> linarith
  have k := (aux n le_rfl).resolve_left (fun e => hn.ne' e.1)
  exact ⟨(lt_div_iff₀ (by positivity)).mpr k.1,(div_lt_iff₀ (by positivity)).mpr k.2⟩

def test (dt l h : ℝ) (N : ℕ) (x : History) : Prop :=
  (∀ n, x (n+1) = ((x n).2,push grid dt (x n).1 (x n).2)) ∧
  inc (x 0) = 0 ∧
  (∀ n < N, faces (x n).2 ∧ 0 < well (x n).2 ∧
    fraction grid (x n).2 ∈ Set.Ioo l h ∧
    stepData dt (x n) (x (n+1)) ∈ Set.Ioo l h) ∧
  (∀ n, 0 < n → n ≤ N → 0 < inc (x n) ∧
    integrated x (budget grid) n / integrated x well n ∈ Set.Ioo l h ∧
    window dt x n ∈ Set.Ioo l h)

def amp (c : ℝ) := Real.sqrt ((1-c)*(3*19^2)*(361/409))

theorem family (dt : ℝ) (hd : 0 < dt) (u : ℂ) (hu : Circular dt u)
    (c l h : ℝ) (hl : 0 < l) (lc : l < c) (ch : c < h)
    (hc : c < 1) (N : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, test dt l h N (path dt u (amp c) t) := by
  have ha : 0 < amp c := Real.sqrt_pos.2 (by have := sub_pos.mpr hc; positivity)
  have eq : 1-(409/361)*(amp c)^2/(3*19^2) = c := by
    rw [amp,Real.sq_sqrt (by have := sub_pos.mpr hc; positivity)]
    ring
  have all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : Fin N,
      let x := path dt u (amp c) t
      faces (x i.val).2 ∧ 0 < well (x i.val).2 ∧
      fraction grid (x i.val).2 ∈ Set.Ioo l h ∧
      stepData dt (x i.val) (x (i.val+1)) ∈ Set.Ioo l h := by
    rw [Filter.eventually_all]
    intro i
    exact nearby dt u _ i.val hd hu ha l h (by rw [eq]; exact lc) (by rw [eq]; exact ch)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [pos,all] with t ht good
  let x := path dt u (amp c) t
  have initial : inc (x 0) = 0 := by
    simp [x,inc,path,packet,LeanDarkEnergy.CapacityBridge.layers,lift,orbit,sum_radius]
  refine ⟨?_,initial,fun n hn => good ⟨n,hn⟩,?_⟩
  · intro n
    have key := (PreparedSplit.history dt (t^2) (by positivity) u hu.2.1
      (t^5*amp c) (by positivity) n).1
    simp only [conjugacy dt t ht] at key
    exact key
  · intro n hn hn'
    have hh (i : ℕ) (hi : i < n) := good ⟨i,lt_of_lt_of_le hi hn'⟩
    obtain ⟨hw,w1,w2⟩ := CollectiveResponse.prefix_band grid x n hn l h (by
      intro i hi
      exact ⟨(hh i hi).2.1,(hh i hi).2.2.1⟩)
    have ret := accumulate dt hd x n hn l h (by
      intro i hi
      exact ⟨(hh i hi).2.1,(hh i hi).2.2.2⟩)
    refine ⟨?_,⟨w1,w2⟩,ret⟩
    have z := (lt_div_iff₀ (by positivity : 0 < 2*dt^2*integrated x well n)).mp ret.1
    rw [initial,sub_zero] at z
    exact lt_trans (by positivity) z

theorem same_geometry (dt : ℝ) (hd : 0 < dt) (hs : dt^2*409 < 4) (N : ℕ)
    (eps : ℝ) (he : 0 < eps) :
    ∃ (t : ℝ) (u : ℂ), 0 < t ∧ t < eps ∧ Circular dt u ∧
      test dt (49/100) (51/100) N (path dt u (amp (1/2)) t) ∧
      test dt (13/19-min eps (1/100)) (13/19+min eps (1/100)) N (path dt u (amp (13/19)) t) ∧
      test dt (89/100) (91/100) N (path dt u (amp (9/10)) t) := by
  obtain ⟨u,hu⟩ := available dt hd hs
  have hm : 0 < min eps (1/100) := lt_min he (by norm_num)
  have l := family dt hd u hu (1/2) (49/100) (51/100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) N
  have m := family dt hd u hu (13/19) (13/19-min eps (1/100)) (13/19+min eps (1/100))
    (by linarith [min_le_right eps (1/100)]) (by linarith) (by linarith) (by norm_num) N
  have h := family dt hd u hu (9/10) (89/100) (91/100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) N
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t < eps :=
    (gt_mem_nhds he : ∀ᶠ t in 𝓝 (0:ℝ), t < eps).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,p,s,a,b,c⟩ := (pos.and (small.and (l.and (m.and h)))).exists
  exact ⟨t,u,p,s,hu,a,b,c⟩

end
end LeanDarkEnergy.RelaxationWindow
