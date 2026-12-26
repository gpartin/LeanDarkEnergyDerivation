import LeanDarkEnergy.SlowRelease

/-! Exact two-layer dynamics, with arbitrary finite spatial perturbations. -/
namespace LeanDarkEnergy.SpatialRelease
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.PopulationBound LeanDarkEnergy.FlatZoom
open Filter Topology LeanDarkEnergy.BalancedCarrier
noncomputable section
variable {S : Type}

def push (g : C19Lattice S) (dt : ℝ) (old q : State S) : State S where
  psi i := stepVector (old.psi i) (q.psi i) (psiAcceleration g q i) dt
  chi i := stepVector (old.chi i) (q.chi i) (chiAcceleration g q i) dt

def base (d y : ℝ) : State S where
  psi _ := fun _ => 0
  chi _ := axisChi (radius d y)

def start (d a : ℝ) (u : State S) : State S where
  psi i := c3Scale a (u.psi i)
  chi i := fun j => axisChi (radius d 1) j + a*u.chi i j

def trajectory (g : C19Lattice S) (dt d : ℝ) (u v : State S) (a : ℝ) :
    ℕ → State S × State S
  | 0 => (start d a u, start d a v)
  | n+1 =>
    let p := trajectory g dt d u v a n
    (p.2, push g dt p.1 p.2)

def regular (q : ℝ → State S) :=
  (∀ i j, Continuous (fun a => (q a).psi i j)) ∧
  (∀ i j, Continuous (fun a => (q a).chi i j))

theorem cont_density (x : ℝ → C3) (hx : ∀ j, Continuous (fun a => x a j)) :
    Continuous (fun a => density (x a)) := by
  unfold density
  exact continuous_finsetSum _ fun j _ => Complex.continuous_normSq.comp (hx j)

theorem cont_cross (x y : ℝ → C3)
    (hx : ∀ j, Continuous (fun a => x a j)) (hy : ∀ j, Continuous (fun a => y a j))
    (j : Fin 3) : Continuous (fun a => standardCross (x a) (y a) j) := by
  fin_cases j
  · change Continuous (fun a => x a 1 * y a 2 - x a 2 * y a 1)
    exact ((hx 1).mul (hy 2)).sub ((hx 2).mul (hy 1))
  · change Continuous (fun a => x a 2 * y a 0 - x a 0 * y a 2)
    exact ((hx 2).mul (hy 0)).sub ((hx 0).mul (hy 2))
  · change Continuous (fun a => x a 0 * y a 1 - x a 1 * y a 0)
    exact ((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0))

theorem cont_response (g : C19Lattice S) (x : ℝ → S → C3)
    (hx : ∀ i j, Continuous (fun a => x a i j)) (i : S) (j : Fin 3) :
    Continuous (fun a => c19Response g (x a) i j) := by
  unfold c19Response
  apply continuous_finsetSum
  intro k _
  fun_prop

theorem regular_push (g : C19Lattice S) (dt : ℝ) (r q : ℝ → State S)
    (hr : regular r) (hq : regular q) :
    regular (fun a => push g dt (r a) (q a)) := by
  obtain ⟨rp,rc⟩ := hr
  obtain ⟨hp,hc⟩ := hq
  have ha := cont_response g (fun a => crossAreaField (q a))
    (fun i => cont_cross (fun a => (q a).chi i) (fun a => (q a).psi i) (hc i) (hp i))
  have hh := cont_response g (fun a => (q a).chi) hc
  have hd (i : S) := cont_density (fun a => (q a).psi i) (hp i)
  have hb (i : S) := cont_density (fun a => (q a).chi i) (hc i)
  constructor
  · intro i j
    have ht := cont_cross (fun a => areaResponse g (q a) i) (fun a => c3Conj ((q a).chi i))
      (ha i) (by intro k; unfold c3Conj; exact Complex.continuous_conj.comp (hc i k)) j
    simp only [push,stepVector,psiAcceleration,localS]
    fun_prop
  · intro i j
    have ht := cont_cross (fun a => c3Conj ((q a).psi i)) (fun a => areaResponse g (q a) i)
      (by intro k; unfold c3Conj; exact Complex.continuous_conj.comp (hp i k)) (ha i) j
    simp only [push,stepVector,chiAcceleration,radialCoefficient,chiSpringResponse]
    fun_prop

theorem regular_trajectory (g : C19Lattice S) (dt d : ℝ) (u v : State S) (n : ℕ) :
    regular (fun a => (trajectory g dt d u v a n).1) ∧
    regular (fun a => (trajectory g dt d u v a n).2) := by
  induction n with
  | zero => simp only [trajectory,regular,start,c3Scale]; and_intros <;> intros <;> fun_prop
  | succ n ih => exact ⟨ih.2, regular_push g dt _ _ ih.1 ih.2⟩

def free (s : ℝ) (d : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 =>
    let p := free s d n
    let v := p.2+s*drive d p.1 0
    (p.1-v,v)

theorem base_step (g : C19Lattice S) (dt d y v : ℝ) :
    push g dt (base d (y+v)) (base d y) =
      base d (y-(v+scale dt d*drive d y 0)) := by
  have hh (i : S) : areaResponse g (base d y) i = fun _ => 0 := by
    have t (k : S) : crossAreaField (base d y) k = fun _ => 0 := by
      funext j
      fin_cases j <;> simp [crossAreaField,base,standardCross]
    funext j
    simp [areaResponse,c19Response,t]
  have eq : 2 * radius d y - radius d (y+v) +
      dt^2 * (3*(19^2-radius d y^2)^5/19^8 * radius d y) =
      radius d (y-(v+scale dt d*drive d y 0)) := by
    have key := eigen_force d y 0 0 (by ring)
    simp only [chiForcePerAmplitude,zero_mul,sub_zero,chi0] at key
    rw [key, centered_zoom,show 2*y-(y+v)-scale dt d*drive d y 0 =
      y-(v+scale dt d*drive d y 0) by ring]
  suffices h1 : (push g dt (base d (y+v)) (base d y)).psi =
        (base (S:=S) d (y-(v+scale dt d*drive d y 0))).psi by
    have h2 : (push g dt (base d (y+v)) (base d y)).chi =
        (base (S:=S) d (y-(v+scale dt d*drive d y 0))).chi := by
      funext i j
      have e : radialCoefficient (base (S:=S) d y) i =
          3*(radius d y^2-19^2)^5/19^8 := by
        simp [radialCoefficient,base,density_axisChi,chi0]
      have z : density ((base (S:=S) d y).psi i) = 0 := by simp [base,density]
      have t : chiSpringResponse g (base d y) i = fun _ => 0 := by
        funext k
        simp [chiSpringResponse,c19Response,base]
      have eq' : (2:ℂ)*radius d y - radius d (y+v) +
          (dt:ℂ)^2 * ((3*(19^2-radius d y^2)^5/19^8:ℝ) * (radius d y:ℂ)) =
          (radius d (y-(v+scale dt d*drive d y 0)):ℂ) := by exact_mod_cast eq
      fin_cases j <;> simp only [push,stepVector,chiAcceleration,hh,t,e,z] <;>
        simp [base,axisChi,standardCross,c3Conj]
      rw [← eq']
      push_cast
      ring
    exact congrArg₂ State.mk h1 h2
  funext i j
  fin_cases j <;> simp only [push,stepVector,psiAcceleration,hh] <;>
    simp [base,standardCross]

theorem at_zero (g : C19Lattice S) (dt d : ℝ) (u v : State S) (n : ℕ) :
    let p := free (scale dt d) d n
    trajectory g dt d u v 0 n = (base d (p.1+p.2), base d p.1) := by
  induction n with
  | zero =>
    simp [trajectory,free,start,base]
    constructor <;> funext i j <;> simp [c3Scale]

  | succ n ih =>
    dsimp only at ih
    rw [trajectory,ih]
    simp only [free,base_step,sub_add_cancel]

theorem base_rise (dt d : ℝ) (ht : 0 < dt) (hd : 0 < d) (hd' : d ≤ 1/16)
    (N : ℕ) (small : scale dt d*N*(N+1) ≤ 1/4) (n : ℕ) (hn : n < N) :
    radius d (free (scale dt d) d n).1 ^ 2 <
    radius d (free (scale dt d) d (n+1)).1 ^ 2 := by
  have hs : 0 < scale dt d := by unfold scale; positivity
  have h := slow_interval d (scale dt d) hd hd' hs
    (fun j => (free (scale dt d) d j).1) (fun j => (free (scale dt d) d j).2)
    (fun _ => 0) rfl rfl N small (by intros; norm_num)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have l := (h (n+1) hn).2.2.1
  push_cast at l
  have r := step_rise d (scale dt d) (free (scale dt d) d n).1
    (free (scale dt d) d (n+1)).2 n hd hs l
  have pos : 0 < radius d (free (scale dt d) d n).1 := by
    unfold radius
    nlinarith [(h n hn.le).2.1]
  exact pow_lt_pow_left₀ r pos.le (by decide)

theorem live_rise [Fintype S] (g : C19Lattice S) (dt d : ℝ)
    (ht : 0 < dt) (hd : 0 < d) (hd' : d ≤ 1/16) (N : ℕ)
    (small : scale dt d*N*(N+1) ≤ 1/4) (u v : State S) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ n < N, ∀ i : S,
      density ((trajectory g dt d u v a n).2.chi i) <
        density ((trajectory g dt d u v a (n+1)).2.chi i) := by
  let b := fun (n : ℕ) (i : S) (a : ℝ) => density ((trajectory g dt d u v a n).2.chi i)
  have cont (n : ℕ) (i : S) : Continuous (b n i) :=
    cont_density _ ((regular_trajectory g dt d u v n).2.2 i)
  have fixed : ∀ᶠ a : ℝ in 𝓝 0, ∀ n : Fin N, ∀ i : S, b n.val i a < b (n.val+1) i a := by
    rw [Filter.eventually_all]
    intro n
    rw [Filter.eventually_all]
    intro i
    have h0 : b n.val i 0 < b (n.val+1) i 0 := by
      simp only [b,at_zero,base,density_axisChi]
      exact base_rise dt d ht hd hd' N small n.val n.isLt
    have hc := (cont (n.val+1) i).sub (cont n.val i)
    have hl : ∀ᶠ a in 𝓝 (0:ℝ), 0 < b (n.val+1) i a - b n.val i a :=
      hc.continuousAt.eventually (lt_mem_nhds (sub_pos.mpr h0))
    exact hl.mono fun _ h => sub_pos.mp h
  exact fixed.mono fun a h n hn => h ⟨n,hn⟩

theorem positive_launch [Fintype S] (g : C19Lattice S) (dt d : ℝ)
    (ht : 0 < dt) (hd : 0 < d) (hd' : d ≤ 1/16) (N : ℕ)
    (small : scale dt d*N*(N+1) ≤ 1/4) (u v : State S) :
    ∃ a : ℝ, 0 < a ∧ ∀ n < N, ∀ i : S,
      density ((trajectory g dt d u v a n).2.chi i) <
        density ((trajectory g dt d u v a (n+1)).2.chi i) := by
  have pos : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  exact (pos.and ((live_rise g dt d ht hd hd' N small u v).filter_mono
    nhdsWithin_le_nhds)).exists

theorem initial_density (d a : ℝ) (v : State S) (i : S) :
    density ((start d a v).psi i) = a^2 * density (v.psi i) := by
  simp [start,c3Scale,density,map_mul,Finset.mul_sum,pow_two]

theorem initial_contrast (d a : ℝ) (ha : 0 < a) (v : State S) (i j : S)
    (hc : density (v.psi i) < density (v.psi j)) :
    density ((start d a v).psi i) < density ((start d a v).psi j) := by
  rw [initial_density,initial_density]
  exact mul_lt_mul_of_pos_left hc (sq_pos_of_pos ha)

theorem initial_current (d a w : ℝ) (v : State S) (i j : S)
    (zero : ∀ k l, v.chi k l = 0) :
    LeanDarkEnergy.PsiPhaseCurrent.phaseInflow w (crossAreaField (start d a v) i)
      (crossAreaField (start d a v) j) =
    a^2 * LeanDarkEnergy.PsiPhaseCurrent.phaseInflow w
      (standardCross (axisChi (radius d 1)) (v.psi i))
      (standardCross (axisChi (radius d 1)) (v.psi j)) := by
  have h (k : S) : crossAreaField (start d a v) k =
      c3Scale a (standardCross (axisChi (radius d 1)) (v.psi k)) := by
    funext l
    fin_cases l <;> simp [crossAreaField,start,zero,c3Scale,standardCross] <;> ring
  rw [h,h]
  unfold LeanDarkEnergy.PsiPhaseCurrent.phaseInflow LeanDarkEnergy.PsiPhaseCurrent.imagPair
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [c3Scale,Complex.mul_im,Complex.mul_re]
  ring

end
end LeanDarkEnergy.SpatialRelease