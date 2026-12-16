import LeanDarkEnergy.Distributed

/-! Two different zooms. Positive-frequency KG applies on the free tangent.
Slow radial motion uses the loaded Bloch response instead. -/
namespace LeanDarkEnergy.FlatZoom
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BalancedCarrier
open LeanDarkEnergy.BlochCarrierReduction
noncomputable section

theorem free_envelope (w u : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (h : w^2 = 361 + 12*u) :
    (6/19)*u - (w-19) = (w-19)^2/38 ∧
    0 ≤ (6/19)*u - (w-19) ∧
    (6/19)*u - (w-19) ≤ (6/19)^2*u^2/38 := by
  have e : (6/19)*u - (w-19) = (w-19)^2/38 := by linarith
  have a : 19 ≤ w := by nlinarith
  have b : w-19 ≤ 6/19*u := by nlinarith [sq_nonneg (w-19)]
  refine ⟨e, by linarith, ?_⟩
  rw [e, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) b 2) (by norm_num)

def radius (d y : ℝ) := 19*(1-d*y/2)
def drive (d y f : ℝ) := (1-d*y/2)*((y-d*y^2/4)^5-f)
def scale (dt d : ℝ) := 6*19^2*dt^2*d^4

theorem eigen_force (d y f rho : ℝ)
    (h : rho * spatialFactor 24 = 3*19^2*d^5*f) :
    chiForcePerAmplitude rho (radius d y) 24 * radius d y =
      3*19^3*d^5*drive d y f := by
  unfold chiForcePerAmplitude
  rw [h]
  unfold radius chi0 drive
  ring

theorem native_slow_force {S : Type} (g : C19Lattice S) (phase : S → ℂ)
    (a d y f : ℝ) (i : S) (hu : Complex.normSq (phase i) = 1)
    (he : phaseC19Response g phase i = (24:ℂ)*phase i)
    (hf : a^2 * spatialFactor 24 = 3*19^2*d^5*f) :
    chiAcceleration g (carrierState phase a (radius d y)) i 0 =
      ((3*19^3*d^5*drive d y f : ℝ):ℂ) := by
  rw [chi_acceleration_on_carrier g phase a (radius d y) 24 i hu (by simpa using he)]
  rw [← eigen_force d y f (a^2) hf]
  simp [c3Scale,axisChi]

theorem centered_zoom (dt d y prev f : ℝ) :
    2*radius d y - radius d prev + dt^2*(3*19^3*d^5*drive d y f) =
    radius d (2*y-prev-scale dt d*drive d y f) := by
  unfold radius scale
  ring

theorem dyadic (dt d : ℝ) : scale dt (d/2) = scale dt d/16 := by
  unfold scale
  ring

theorem drive_bounds (d y f : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1/16)
    (hy : 7/8 ≤ y) (hy' : y ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ 3/8) :
    1/32 ≤ drive d y f ∧ drive d y f ≤ 1 := by
  have yp : 0 ≤ y := by linarith
  have a : d*y ≤ 1/16 := by nlinarith
  have b : d*y^2 ≤ 1/16 := by
    rw [sq, ← mul_assoc]
    nlinarith [mul_nonneg hd yp]
  have z : 55/64 ≤ y-d*y^2/4 := by linarith
  have z' : y-d*y^2/4 ≤ 1 := by nlinarith [mul_nonneg hd (sq_nonneg y)]
  have l := pow_le_pow_left₀ (by norm_num) z 5
  have u := pow_le_pow_left₀ (by linarith) z' 5
  have m : 1/16 ≤ (y-d*y^2/4)^5-f := by norm_num at l; linarith
  have t : (y-d*y^2/4)^5-f ≤ 1 := by norm_num at u; linarith
  unfold drive
  constructor
  · nlinarith [mul_le_mul (show (1:ℝ)/2 ≤ 1-d*y/2 by linarith) m
      (by norm_num) (by linarith)]
  · nlinarith [mul_nonneg (mul_nonneg hd yp)
      (show 0 ≤ (y-d*y^2/4)^5-f by linarith)]

/-- v is the incoming decrement of y. The first layer has v=0.
The dimensionless load may change at every update. -/
theorem slow_interval (d s : ℝ) (hd : 0 < d) (hd' : d ≤ 1/16)
    (hs : 0 < s) (y v f : ℕ → ℝ) (y0 : y 0 = 1) (v0 : v 0 = 0)
    (N : ℕ) (small : s*N*(N+1) ≤ 1/4)
    (load : ∀ n < N, 0 ≤ f n ∧ f n ≤ 3/8)
    (kick : ∀ n < N, v (n+1) = v n + s * drive d (y n) (f n))
    (drift : ∀ n < N, y (n+1) = y n - v (n+1)) :
    ∀ n ≤ N, 1-s*n*(n+1)/2 ≤ y n ∧ y n ≤ 1 ∧
      s*n/32 ≤ v n ∧ v n ≤ s*n := by
  intro n
  induction n with
  | zero => intro; simp [y0,v0]
  | succ n ih =>
    intro hn
    have lt : n < N := hn
    obtain ⟨a,b,c,e⟩ := ih lt.le
    have le : (n:ℝ) ≤ N := by exact_mod_cast lt.le
    have bound := mul_le_mul (mul_le_mul_of_nonneg_left le hs.le)
      (add_le_add_left le 1) (by positivity) (by positivity)
    have lower : 7/8 ≤ y n := by linarith
    obtain ⟨l,u⟩ := drive_bounds d (y n) (f n) hd.le hd' lower b (load n lt).1 (load n lt).2
    have vl := mul_le_mul_of_nonneg_left l hs.le
    have vu := mul_le_mul_of_nonneg_left u hs.le
    rw [drift n lt,kick n lt]
    push_cast
    have t : 0 ≤ s*(n:ℝ) := by positivity
    and_intros <;> linarith

theorem step_rise (d s y v : ℝ) (n : ℕ) (hd : 0 < d) (hs : 0 < s)
    (hv : s*(n+1)/32 ≤ v) :
    radius d y < radius d (y-v) := by
  have vp : 0 < v := lt_of_lt_of_le (by positivity) hv
  unfold radius
  nlinarith [mul_pos hd vp]

theorem mean_shift {S : Type} [Fintype S] (u : Equiv.Perm S) (r : S → ℝ) :
    (∑ i, (r (u i)-r i)) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp, sub_self]

end
end LeanDarkEnergy.FlatZoom
