import LeanDarkEnergy.SlowRelease

/-! Explicit initial-data capacity for the live quarter-phase carrier.
The quadratic form below bounds the centered oscillator, without freezing
its coefficient or assuming any later Psi load. -/
namespace LeanDarkEnergy.CarrierCapacity
open LeanDarkEnergy.SlowRelease LeanDarkEnergy.FlatZoom
open LeanDarkEnergy.BalancedCarrier LeanDarkEnergy.V37Substrate
open Complex (normSq normSq_nonneg)
noncomputable section

def dot (x y : ℂ) := x.re*y.re + x.im*y.im
def E (w : ℝ) (x y : ℂ) := normSq x + normSq y - (2-w)*dot x y
def P (d : ℝ) := 350*d^5
def b (d y : ℝ) := 409*(1-d*y/2)^2
def W (dt d : ℝ) (q : Orbit) := dt^2*(b d q.y + normSq q.z)

theorem invariant (w : ℝ) (x y : ℂ) :
    E w (((2-w : ℝ) : ℂ)*x-y) x = E w x y := by
  simp [E,dot,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem coercive (w : ℝ) (x y : ℂ) : w*(1-w/4)*normSq x ≤ E w x y := by
  have h : E w x y = w*(1-w/4)*normSq x + normSq (y-((1-w/2 : ℝ) : ℂ)*x) := by
    simp [E,dot,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  rw [h]
  exact le_add_of_nonneg_right (normSq_nonneg _)

theorem dot_bound (x y : ℂ) (p : ℝ) (hx : normSq x ≤ p) (hy : normSq y ≤ p) :
    |dot x y| ≤ p := by
  simp only [dot,Complex.normSq_apply] at *
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (x.re+y.re),sq_nonneg (x.im+y.im)]
  · nlinarith [sq_nonneg (x.re-y.re),sq_nonneg (x.im-y.im)]

theorem bounds (d y : ℝ) (hd : 0 < d) (hm : d ≤ 1/16)
    (hl : 7/8 ≤ y) (hu : y ≤ 1) : 380 ≤ b d y ∧ b d y ≤ 409 := by
  have a : 31/32 ≤ 1-d*y/2 := by nlinarith
  have c : 1-d*y/2 ≤ 1 := by nlinarith
  unfold b
  constructor <;> nlinarith

theorem load_bound (d : ℝ) (hd : 0 < d) (z : ℂ) (hz : normSq z ≤ P d) :
    0 ≤ load d z ∧ load d z ≤ 3/8 := by
  have hp := normSq_nonneg z
  unfold load spatialFactor chi0
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).mpr
    unfold P at hz
    linarith [pow_pos hd 5]

theorem advance (dt d : ℝ) (ht : 0 < dt) (hm : dt ≤ 1/64) (q : Orbit)
    (hb : 380 ≤ b d q.y) (hu : b d q.y ≤ 409)
    (hz : normSq q.z ≤ P d) (hp : P d ≤ 1)
    (he : E (W dt d q) q.z q.old ≤ dt^2*P d*360) :
    normSq (next dt d q).z ≤ P d ∧
    E (W dt d q) (next dt d q).z q.z = E (W dt d q) q.z q.old := by
  have eq : phaseStep dt d q = 2-W dt d q := by
    unfold phaseStep W b carrierFrequencySq radius chi0
    ring
  have inv : E (W dt d q) (next dt d q).z q.z = E (W dt d q) q.z q.old := by
    simp only [next,eq]
    exact invariant _ _ _
  have l : dt^2*380 ≤ W dt d q :=
    mul_le_mul_of_nonneg_left (by linarith [normSq_nonneg q.z]) (sq_nonneg _)
  have u : W dt d q ≤ (1/64)^2*410 :=
    mul_le_mul (pow_le_pow_left₀ ht.le hm 2) (by linarith)
      (by linarith [normSq_nonneg q.z]) (by norm_num)
  have c : dt^2*360 ≤ W dt d q*(1-W dt d q/4) := by
    have hh := mul_le_mul l (show (97:ℝ)/100 ≤ 1-W dt d q/4 by linarith)
      (by norm_num) (le_trans (by positivity) l)
    linarith [sq_nonneg dt]
  refine ⟨?_,inv⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < dt^2*360)
  exact (mul_le_mul_of_nonneg_right c (normSq_nonneg _)).trans
    ((coercive _ _ _).trans (by rw [inv]; linarith))

theorem perturb (dt d : ℝ) (q t : Orbit) (hb : b d q.y ≤ b d t.y)
    (hx : normSq q.z ≤ P d) (hy : normSq t.z ≤ P d) :
    E (W dt d t) t.z q.z ≤ E (W dt d q) t.z q.z +
      dt^2 * P d * (b d t.y - b d q.y + P d) := by
  have hw : |W dt d t - W dt d q| ≤ dt^2*(b d t.y-b d q.y+P d) := by
    unfold W
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg dt)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply abs_le.mpr
    constructor <;> linarith [normSq_nonneg q.z,normSq_nonneg t.z]
  have k := mul_le_mul hw (dot_bound _ _ _ hy hx) (abs_nonneg _)
    ((abs_nonneg _).trans hw)
  rw [← abs_mul] at k
  unfold E
  linarith [(le_abs_self _).trans k]

def safe (dt d : ℝ) (n : ℕ) (q : Orbit) : Prop :=
  1-scale dt d*n*(n+1)/2 ≤ q.y ∧ q.y ≤ 1 ∧
  scale dt d*n/32 ≤ q.v ∧ q.v ≤ scale dt d*n ∧
  normSq q.z ≤ P d ∧
  E (W dt d q) q.z q.old ≤ dt^2*P d*(b d q.y - 60 + n*P d)

theorem capacity (dt d : ℝ) (ht : 0 < dt) (hm : dt ≤ 1/64)
    (hd : 0 < d) (hdm : d ≤ 1/16) (u : ℂ) (a : ℝ) (N : ℕ)
    (hs : scale dt d*N*(N+1) ≤ 1/4) (hnp : N*P d ≤ 10)
    (ha : a^2 ≤ P d)
    (hE : E (W dt d (run dt d u a 0)) a (u*a) ≤ dt^2*P d*320) :
    ∀ n ≤ N, safe dt d n (run dt d u a n) := by
  have sp : 0 < scale dt d := by unfold scale; positivity
  have pp : 0 < P d := by unfold P; positivity
  have hp : P d ≤ 1 := by
    unfold P
    linarith [pow_le_pow_left₀ hd.le hdm 5]
  have lower : ∀ j : ℕ, j ≤ N → 7/8 ≤ 1-scale dt d*j*(j+1)/2 := by
    intro j hj
    have le : (j:ℝ) ≤ N := by exact_mod_cast hj
    have t := mul_le_mul (mul_le_mul_of_nonneg_left le sp.le)
      (add_le_add_left le 1) (by positivity) (by positivity)
    linarith
  intro n
  induction n with
  | zero =>
    intro _
    have lo := (bounds d 1 hd hdm (by norm_num) le_rfl).1
    have e := hE.trans (mul_le_mul_of_nonneg_left
      (show (320:ℝ) ≤ b d 1 - 60 by linarith) (by positivity))
    simpa [safe,run,Complex.normSq_apply,pow_two] using And.intro ha e
  | succ n ih =>
    intro hn
    have le : n ≤ N := Nat.le_of_succ_le hn
    let q := run dt d u a n
    let t := next dt d q
    obtain ⟨yl,yu,vl,vu,hz,he⟩ : safe dt d n q := ih le
    have ly := (lower n le).trans yl
    obtain ⟨bl,bu⟩ := bounds d q.y hd hdm ly yu
    obtain ⟨fl,fu⟩ := load_bound d hd q.z hz
    obtain ⟨dl,du⟩ := drive_bounds d q.y _ hd.le hdm ly yu fl fu
    have up := mul_le_mul_of_nonneg_left du sp.le
    have low := mul_le_mul_of_nonneg_left dl sp.le
    have vv : scale dt d*((n:ℝ)+1)/32 ≤ t.v ∧ t.v ≤ scale dt d*((n:ℝ)+1) := by
      change _ ≤ kick dt d q ∧ kick dt d q ≤ _
      unfold kick
      constructor <;> linarith
    have ty : t.y = q.y - t.v := rfl
    have vp : 0 < t.v := lt_of_lt_of_le (by positivity) vv.1
    have ty1 : 1-scale dt d*(↑(n+1 : ℕ))*(↑(n+1 : ℕ)+1)/2 ≤ t.y := by
      push_cast
      linarith [vv.2]
    have ty2 := (lower _ hn).trans ty1
    have bm : b d q.y ≤ b d t.y := by
      unfold b
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply pow_le_pow_left₀ (by nlinarith)
      nlinarith
    have np := (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ N by exact_mod_cast le) pp.le).trans hnp
    have he' := he.trans (mul_le_mul_of_nonneg_left
      (show b d q.y - 60 + ↑n*P d ≤ 360 by linarith) (by positivity))
    obtain ⟨htz,inv⟩ := advance dt d ht hm q bl bu hz hp he'
    change safe dt d (n+1) t
    refine ⟨ty1,by linarith,by push_cast; exact vv.1,by push_cast; exact vv.2,htz,?_⟩
    change E (W dt d t) t.z q.z ≤ _
    apply (perturb dt d q t bm hz htz).trans
    rw [show E (W dt d q) t.z q.z = _ from inv]
    push_cast
    linarith

theorem circular (dt d : ℝ) (ht : 0 < dt) (hm : dt ≤ 1/64)
    (hd : 0 < d) (hdm : d ≤ 1/16) (u : ℂ) (a : ℝ) (N : ℕ)
    (hs : scale dt d*N*(N+1) ≤ 1/4) (hnp : N*P d ≤ 10)
    (ha : 820*a^2 ≤ 320*P d) (ha' : 0 < a)
    (hu : normSq u = 1) (hi : u.im ≠ 0)
    (hc : u.re = 1 - W dt d (run dt d u a 0)/2) :
    ∀ n < N, (run dt d u a n).z ≠ 0 ∧
      radius d (run dt d u a n).y < radius d (run dt d u a (n+1)).y ∧
      safe dt d (n+1) (run dt d u a (n+1)) := by
  have h : a^2 ≤ P d := by linarith [sq_nonneg a]
  have hp : P d ≤ 1 := by unfold P; linarith [pow_le_pow_left₀ hd.le hdm 5]
  let w := W dt d (run dt d u a 0)
  have hw : w ≤ dt^2*410 := by
    have b1 := (bounds d 1 hd hdm (by norm_num) le_rfl).2
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg dt)
    simp only [run,Complex.normSq_ofReal]
    nlinarith
  have eq : E w a (u*a) = (2*w - w^2/2)*a^2 := by
    change u.re = 1-w/2 at hc
    simp [E,dot,map_mul,hu,Complex.mul_re,hc,Complex.normSq_ofReal]
    ring
  have hE : E w a (u*a) ≤ dt^2*P d*320 := by
    rw [eq]
    linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg a),
      mul_le_mul_of_nonneg_left ha (sq_nonneg dt),mul_nonneg (sq_nonneg w) (sq_nonneg a)]
  intro n hn
  have hstep := capacity dt d ht hm hd hdm u a N hs hnp h hE (n+1) hn
  refine ⟨?_,?_,hstep⟩
  · intro hz
    have key := current dt d u a n
    rw [hz] at key
    simp [LeanDarkEnergy.Concentration.link] at key
    exact key.elim ha'.ne' hi
  · have low := hstep.2.2.1
    push_cast at low
    exact step_rise d (scale dt d) _ (run dt d u a (n+1)).v n hd
      (by unfold scale; positivity) low

end
end LeanDarkEnergy.CarrierCapacity
