import LeanDarkEnergy.CarrierCapacity
import LeanDarkEnergy.SpatialRelease

/-! The live scalar recurrence on a unit C19 eigenphase lifts to
both native complex vectors. Its face and edge currents are readouts. -/
namespace LeanDarkEnergy.CapacityBridge
open LeanDarkEnergy.SlowRelease LeanDarkEnergy.FlatZoom
open LeanDarkEnergy.BalancedCarrier LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.SpatialRelease
open LeanDarkEnergy.PopulationBound LeanDarkEnergy.PsiPhaseCurrent
open Complex (normSq)
noncomputable section
variable {S : Type}

def state (h : S → ℂ) (z : ℂ) (r : ℝ) :=
  carrierState (fun i => z*h i) 1 r

def layers (h : S → ℂ) (d : ℝ) (q : Orbit) :=
  (state h q.old (radius d (q.y+q.v)),state h q.z (radius d q.y))

theorem native (g : C19Lattice S) (h : S → ℂ)
    (hu : ∀ i, normSq (h i) = 1)
    (he : ∀ i, phaseC19Response g h i = 24*h i)
    (z : ℂ) (hz : z ≠ 0) (r : ℝ) (i : S) :
    psiAcceleration g (state h z r) i =
      c3Scale (-(carrierFrequencySq r (normSq z) 24)) (transversePsi 1 (z*h i)) ∧
    chiAcceleration g (state h z r) i =
      c3Scale (chiForcePerAmplitude (normSq z) r 24) (axisChi r) := by
  let a := ‖z‖
  let k := z/(a:ℂ)
  let p := fun j => k*h j
  have ha : a ≠ 0 := norm_ne_zero_iff.mpr hz
  have ak : (a:ℂ)*k = z := by
    unfold k
    rw [mul_div_cancel₀ _ (show (a:ℂ) ≠ 0 by exact_mod_cast ha)]
  have hu' : normSq (p i) = 1 := by
    simp only [p,k,map_mul,map_div₀,hu,Complex.normSq_ofReal]
    rw [Complex.normSq_eq_norm_sq]
    change a^2/(a*a)*1 = 1
    field_simp
  have he' : phaseC19Response g p i = ((24:ℝ):ℂ)*p i := by
    calc
      _ = k*phaseC19Response g h i := by
        unfold phaseC19Response p
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        ring
      _ = _ := by rw [he]; simp [p]; ring
  have eq (j : S) : transversePsi a (p j) = transversePsi 1 (z*h j) := by
    funext l
    fin_cases l <;> simp [transversePsi,p,← mul_assoc,ak]
  have st : state h z r = carrierState p a r := by
    unfold state carrierState
    congr 1
    exact funext fun j => (eq j).symm
  have hp := psi_acceleration_on_carrier g p a r 24 i hu' he'
  have hc := chi_acceleration_on_carrier g p a r 24 i hu' he'
  rw [eq] at hp
  rw [st,show normSq z = a^2 from Complex.normSq_eq_norm_sq _]
  exact ⟨hp,hc⟩

theorem advance (g : C19Lattice S) (h : S → ℂ)
    (hu : ∀ i, normSq (h i) = 1)
    (he : ∀ i, phaseC19Response g h i = 24*h i)
    (dt d : ℝ) (hd : 0 < d) (q : Orbit) (hz : q.z ≠ 0) :
    layers h d (next dt d q) = ((layers h d q).2,
      push g dt (layers h d q).1 (layers h d q).2) := by
  have hf := eigen_force d q.y _ _ (normalized d hd q.z)
  have hy : (next dt d q).y+(next dt d q).v = q.y := sub_add_cancel _ _
  have hc : radius d (next dt d q).y = 2*radius d q.y - radius d (q.y+q.v) +
      dt^2*(chiForcePerAmplitude (normSq q.z) (radius d q.y) 24 * radius d q.y) := by
    rw [hf,centered_zoom]
    simp only [next,kick]
    congr 1
    ring
  unfold layers
  dsimp only
  rw [hy]
  refine Prod.ext rfl ?_
  change state h (next dt d q).z (radius d (next dt d q).y) = push g dt _ _
  have ext : ∀ x y : State S, x.psi = y.psi → x.chi = y.chi → x = y := by
    rintro ⟨_,_⟩ ⟨_,_⟩; simp; exact fun a b => ⟨a,b⟩
  apply ext
  · funext i j
    simp only [push,(native g h hu he q.z hz (radius d q.y) i).1]
    fin_cases j <;> simp [stepVector,state,carrierState,transversePsi,c3Scale,next,phaseStep]
    ring
  · funext i j
    simp only [push,(native g h hu he q.z hz (radius d q.y) i).2]
    rw [hc]
    fin_cases j <;> simp [state,carrierState,axisChi,stepVector,c3Scale]

theorem live (g : C19Lattice S) (h : S → ℂ)
    (hu : ∀ i, normSq (h i) = 1)
    (he : ∀ i, phaseC19Response g h i = 24*h i)
    (dt d : ℝ) (hd : 0 < d) (u : ℂ) (hi : u.im ≠ 0) (a : ℝ) (ha : 0 < a)
    (n : ℕ) :
    let p := layers h d (run dt d u a n)
    layers h d (run dt d u a (n+1)) = (p.2, push g dt p.1 p.2) := by
  apply advance g h hu he dt d hd
  intro hz
  have key := current dt d u a n
  rw [hz] at key
  simp [LeanDarkEnergy.Concentration.link] at key
  exact key.elim ha.ne' hi

theorem bond (h : S → ℂ) (z : ℂ) (r w : ℝ) (i j : S) :
    phaseInflow w (crossAreaField (state h z r) i) (crossAreaField (state h z r) j) =
    2*w/chi0^2 * r^2 * normSq z * (starRingEnd ℂ (h i)*h j).im := by
  simp [phaseInflow,imagPair,crossAreaField,state,carrierState,axisChi,transversePsi,
    standardCross,Fin.sum_univ_succ,Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  ring

theorem direction (h : S → ℂ) (z : ℂ) (r w : ℝ) (i j : S)
    (hu : normSq (h i) = 1) (m : ℂ) (hm : h j = m*h i) :
    phaseInflow w (crossAreaField (state h z r) i) (crossAreaField (state h z r) j) =
    2*w/chi0^2 * r^2 * normSq z * m.im := by
  rw [bond,hm]
  have key : starRingEnd ℂ (h i)*(m*h i) = m := by
    rw [mul_left_comm, mul_comm (starRingEnd ℂ (h i)),Complex.mul_conj,hu]
    simp
  rw [key]

open Filter Topology

/-- The shape changes the two initial layers only. -/
def shaped (h : S → ℂ) (x : S → ℝ) (e : ℝ) :=
  fun i => (Real.sqrt (1+e*x i) : ℂ)*h i

def family (g : C19Lattice S) (dt d : ℝ) (u : ℂ) (a : ℝ)
    (h : S → ℂ) (x : S → ℝ) (e : ℝ) : ℕ → State S × State S
  | 0 => layers (shaped h x e) d (run dt d u a 0)
  | n+1 =>
    let p := family g dt d u a h x e n
    (p.2,push g dt p.1 p.2)

theorem profile (g : C19Lattice S) (dt d : ℝ) (u : ℂ) (a : ℝ)
    (h : S → ℂ) (x : S → ℝ) (e : ℝ) (i : S) (hu : normSq (h i) = 1)
    (hx : 0 ≤ 1+e*x i) :
    density ((family g dt d u a h x e 0).2.psi i) = a^2*(1+e*x i) := by
  simp [family,layers,run,state,carrierState,density,Fin.sum_univ_succ,
    transversePsi,shaped,map_mul,hu,Complex.normSq_ofReal,← sq,Real.sq_sqrt hx]

theorem fixed_total [Fintype S] (g : C19Lattice S) (dt d : ℝ) (u : ℂ) (a : ℝ)
    (h : S → ℂ) (x : S → ℝ) (e : ℝ) (hu : ∀ i, normSq (h i) = 1)
    (hx : ∀ i, 0 ≤ 1+e*x i) (zero : ∑ i, x i = 0) :
    (∑ i, density ((family g dt d u a h x e 0).2.psi i)) = Fintype.card S * a^2 := by
  simp_rw [fun i => profile g dt d u a h x e i (hu i) (hx i)]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,zero]
  simp [mul_comm]

theorem continuous_family (g : C19Lattice S) (dt d : ℝ) (u : ℂ) (a : ℝ)
    (h : S → ℂ) (x : S → ℝ) (n : ℕ) :
    regular (fun e => (family g dt d u a h x e n).1) ∧
    regular (fun e => (family g dt d u a h x e n).2) := by
  induction n with
  | zero =>
    simp only [family,layers,state,carrierState,regular]
    and_intros <;> intro i j <;> fin_cases j <;>
      simp [axisChi,transversePsi,shaped] <;> fun_prop
  | succ n ih => exact ⟨ih.2,regular_push g dt _ _ ih.1 ih.2⟩

theorem at_center (g : C19Lattice S) (dt d : ℝ) (u : ℂ) (a : ℝ)
    (h : S → ℂ) (x : S → ℝ) (hu : ∀ i, normSq (h i) = 1)
    (he : ∀ i, phaseC19Response g h i = 24*h i)
    (hd : 0 < d) (hi : u.im ≠ 0) (ha : 0 < a) (n : ℕ) :
    family g dt d u a h x 0 n = layers h d (run dt d u a n) := by
  induction n with
  | zero => rw [family,show shaped h x 0 = h by funext i; simp [shaped]]
  | succ n ih =>
    rw [family,ih]
    exact (live g h hu he dt d hd u hi a ha n).symm

def delta (p : State S × State S) (i : S) :=
  density (p.2.chi i) - density (p.1.chi i)

theorem positive (d dt : ℝ) (hd : 0 < d) (hm : d ≤ 1/16)
    (h : S → ℂ) (i : S) (n : ℕ) (q : Orbit)
    (ok : CarrierCapacity.safe dt d (n+1) q)
    (small : scale dt d*(↑(n+1 : ℕ)) ≤ 1/4)
    (rise : radius d (q.y+q.v) < radius d q.y) :
    0 < delta (layers h d q) i := by
  have hv : q.v ≤ 1/4 := ok.2.2.2.1.trans small
  have hp : 0 < radius d (q.y+q.v) := by
    unfold radius
    nlinarith [ok.2.1]
  simp only [delta,layers,state,carrierState,density_axisChi]
  nlinarith

private theorem eventual_between (f : ℝ → ℝ) (v : ℝ)
    (hf : ContinuousAt f 0) (h0 : f 0 = v) (hv : 0 < v) :
    ∀ᶠ e : ℝ in 𝓝 0, 0 < f e ∧ v/2 < f e ∧ f e < 2*v := by
  have hl0 : v/2 < f 0 := by rw [h0]; linarith only [hv]
  have hr0 : f 0 < 2*v := by rw [h0]; linarith only [hv]
  have hl : ∀ᶠ e : ℝ in 𝓝 0, v/2 < f e := hf.eventually (lt_mem_nhds hl0)
  have hr : ∀ᶠ e : ℝ in 𝓝 0, f e < 2*v := hf.eventually (gt_mem_nhds hr0)
  exact (hl.and hr).mono fun _ he => ⟨by linarith only [hv, he.1], he⟩

/-- Fixed total load, nonconstant initial intensities allowed.
The size of the allowed contrast neighborhood remains existential. -/
theorem neighborhood [Fintype S] (g : C19Lattice S) (h : S → ℂ) (x : S → ℝ)
    (unit : ∀ i, normSq (h i) = 1) (he : ∀ i, phaseC19Response g h i = 24*h i)
    (zero : ∑ i, x i = 0)
    (dt d : ℝ) (ht : 0 < dt) (hm : dt ≤ 1/64)
    (hd : 0 < d) (hdm : d ≤ 1/16) (u : ℂ) (a : ℝ) (N : ℕ)
    (hs : scale dt d*N*(N+1) ≤ 1/4) (hnp : N*CarrierCapacity.P d ≤ 10)
    (ha : 820*a^2 ≤ 320*CarrierCapacity.P d) (ha' : 0 < a)
    (hu : normSq u = 1) (hi : u.im ≠ 0)
    (hc : u.re = 1 - CarrierCapacity.W dt d (run dt d u a 0)/2) :
    ∀ᶠ e : ℝ in 𝓝 0,
      (∑ i, density ((family g dt d u a h x e 0).2.psi i)) = Fintype.card S * a^2 ∧
      ∀ n < N, ∀ i : S,
        let v := delta (layers h d (run dt d u a (n+1))) i
        let t := delta (family g dt d u a h x e (n+1)) i
        0 < t ∧ v/2 < t ∧ t < 2*v := by
  have hh : ∀ᶠ e : ℝ in 𝓝 0, ∀ i, 0 < 1+e*x i := by
    rw [Filter.eventually_all]
    intro i
    have co : Continuous (fun e : ℝ => 1+e*x i) := by fun_prop
    exact co.continuousAt.eventually (lt_mem_nhds (by simp))
  let b := fun (n : ℕ) (i : S) (e : ℝ) => delta (family g dt d u a h x e (n+1)) i
  have H : ∀ᶠ e : ℝ in 𝓝 0, ∀ n : Fin N, ∀ i : S,
      let v := delta (layers h d (run dt d u a (n.val+1))) i
      0 < b n.val i e ∧ v/2 < b n.val i e ∧ b n.val i e < 2*v := by
    rw [Filter.eventually_all]
    intro n
    rw [Filter.eventually_all]
    intro i
    let v := delta (layers h d (run dt d u a (n.val+1))) i
    have eq : b n.val i 0 = v := by
      unfold b v
      rw [at_center g dt d u a h x unit he hd hi ha']
    obtain ⟨_,rise,ok⟩ := CarrierCapacity.circular dt d ht hm hd hdm u a N hs hnp ha ha' hu hi hc n.val n.isLt
    have sp : 0 < scale dt d := by unfold scale; positivity
    have le : (↑(n.val+1 : ℕ) : ℝ) ≤ N := by exact_mod_cast n.isLt
    have small : scale dt d*↑(n.val+1 : ℕ) ≤ 1/4 := by
      linarith [mul_le_mul_of_nonneg_left le sp.le,
        mul_nonneg sp.le (sq_nonneg (N:ℝ))]
    have vp : 0 < v := by
      apply positive d dt hd hdm h i n.val _ ok small
      simpa only [run,next,sub_add_cancel] using rise
    have rr := continuous_family g dt d u a h x (n.val+1)
    have cont : Continuous (b n.val i) :=
      (cont_density _ (rr.2.2 i)).sub (cont_density _ (rr.1.2 i))
    exact eventual_between (b n.val i) v cont.continuousAt eq vp
  exact (hh.and H).mono fun e t =>
    ⟨fixed_total g dt d u a h x e unit (fun i => (t.1 i).le) zero,
      fun n hn => t.2 ⟨n,hn⟩⟩

end
end LeanDarkEnergy.CapacityBridge
