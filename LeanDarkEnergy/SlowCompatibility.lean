import LeanDarkEnergy.SlowBranch
import LeanDarkEnergy.MatchedGuide

/-! P2.2-3. Quantitative first variation and a centered work identity.
No observer quantity occurs here. -/
namespace LeanDarkEnergy.SlowCompatibility
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.PopulationBound LeanDarkEnergy.SlowBranch
noncomputable section

/-- Vary actual amplitudes along the real quadrature. -/
theorem restoring_derivative (A R X Y : ℝ) (hr : R^2 = b0) :
    HasDerivAt (fun t : ℝ => restoring ((A+t*X)^2) ((R+t*Y)^2))
      (2*(A*X+(80/27)*R*Y)) 0 := by
  have a := ((hasDerivAt_id' (0 : ℝ)).mul_const X).const_add A
  have b := ((hasDerivAt_id' (0 : ℝ)).mul_const Y).const_add R
  have h := (a.pow 2).add (((((b.pow 2).sub_const (chi0^2)).pow 5).const_mul 3).div_const (chi0^8))
  convert h using 1
  · rfl
  norm_num [Pi.pow_apply,hr]
  norm_num [b0,chi0]
  ring

theorem product_derivative (A R X Y : ℝ) :
    HasDerivAt (fun t : ℝ => (A+t*X)*(R+t*Y)) (R*X+A*Y) 0 := by
  have a := ((hasDerivAt_id' (0 : ℝ)).mul_const X).const_add A
  have b := ((hasDerivAt_id' (0 : ℝ)).mul_const Y).const_add R
  convert a.mul b using 1
  norm_num
  ring

theorem response_exact (A R K y X Y : ℝ)
    (hr : R^2 = b0)
    (row : 2*A*R*(1+K/chi0^2)*X + dd K y*Y = 0) :
    R*(1+K/chi0^2)*(2*(A*X+(80/27)*R*Y)) = -K*(22/27-y)*Y := by
  unfold dd yy p0 b0 chi0 at row
  unfold b0 chi0 at hr
  unfold chi0
  linear_combination row + 2*(80/27)*(1+K/19^2)*Y*hr

/-- A nonzero first variation is compatible with a very small residual.
The coefficient multiplying K lies strictly between 0.73 and 0.75. -/
theorem response_bounds (K y : ℝ) (hk : 0 < K) (hy : y ∈ Set.Ioo (7/100) (8/100)) :
    73/100*K < K*(22/27-y) ∧ K*(22/27-y) < 75/100*K := by
  constructor <;> nlinarith [hy.1,hy.2]

theorem coupled_branch (u K : ℝ) (hu : tested u) (hk : 0 < K) (ht : K ≤ 1) :
    let A := Real.sqrt p0
    let R := Real.sqrt b0
    ∃ y G X Y U V : ℝ, y ∈ Set.Ioo (7/100) (8/100) ∧
      0 < u*K*y ∧ u*K*y < 1 ∧ G^2 = K*gyro u K y ∧ Y ≠ 0 ∧
      modeRows (aa u K y) (2*A*R*(1+K/chi0^2)) (dd K y)
        (xx u y) (2*A*R/chi0^2) (yy y) G K X Y U V ∧
      A*X + (80/27)*R*Y ≠ 0 ∧ K*(R*X+A*Y) ≠ 0 ∧
      R*(1+K/chi0^2)*(2*(A*X+(80/27)*R*Y)) = -K*(22/27-y)*Y := by
  obtain ⟨y,G,X,Y,U,V,hy,h1,h2,hg,hn,rows⟩ := slow_chi_mode u K hu hk ht
  have hp : 0 ≤ p0 := by norm_num [p0,chi0]
  have hb : 0 ≤ b0 := by norm_num [b0,chi0]
  rw [Real.sqrt_mul hp, ← mul_assoc 2 (Real.sqrt p0) (Real.sqrt b0)] at rows
  have hr := Real.sq_sqrt hb
  have hm := slow_mismatch _ _ _ _ _ _ (Real.sq_sqrt hp) hr hk hy.2 hn rows.2.1
  exact ⟨y,G,X,Y,U,V,hy,h1,h2,hg,hn,rows,hm.1,mul_ne_zero hk.ne' hm.2,
    response_exact _ _ _ _ _ _ hr rows.2.1⟩

/-- An arbitrarily long but finite stretch of a standing oscillation can
be monotone. The step angle must fit the stated window. -/
theorem monotone_window (t : ℝ) (ht : 0 < t) (N : ℕ) (hN : N*t ≤ Real.pi)
    (n : ℕ) (hn : n < N) :
    Real.cos (((n:ℝ)+1)*t) < Real.cos (n*t) := by
  apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
  · apply le_trans _ hN
    have h : (n:ℝ)+1 ≤ N := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right h ht.le
  · linarith

def stiff (A R K X Y U V : ℝ) :=
  2*((A*X+R*Y)^2 + 53/27*(R*Y)^2) +
  2*K*((R*X+A*Y)^2/chi0^2 + (R*U+A*V)^2/chi0^2 + Y^2+V^2)

theorem pair_bound (A R X Y : ℝ) (ha : A^2 ≤ 150) (hr : R^2 ≤ 150) :
    (A*X+R*Y)^2 ≤ 300*(X^2+Y^2) := by
  nlinarith [sq_nonneg (A*X-R*Y),mul_le_mul_of_nonneg_right ha (sq_nonneg X),
    mul_le_mul_of_nonneg_right hr (sq_nonneg Y)]

theorem stiffness_bound (A R K X Y U V : ℝ) (ha : A^2 = p0) (hr : R^2 = b0)
    (hk : 0 ≤ K) (ht : K ≤ 32) :
    0 ≤ stiff A R K X Y U V ∧ stiff A R K X Y U V ≤ 1500*(X^2+Y^2+U^2+V^2) := by
  have a : A^2 ≤ 150 := by rw [ha]; norm_num [p0,chi0]
  have r : R^2 ≤ 150 := by rw [hr]; norm_num [b0,chi0]
  unfold stiff chi0
  refine ⟨by positivity,?_⟩
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 2 by norm_num)) (by positivity)))
  nlinarith [pair_bound A R X Y a r, pair_bound R A X Y r a,
    pair_bound R A U V r a,mul_le_mul_of_nonneg_right r (sq_nonneg Y),
    sq_nonneg X,sq_nonneg Y,sq_nonneg U,sq_nonneg V]

theorem timestep_margin (A R K X Y U V u : ℝ) (ha : A^2 = p0) (hr : R^2 = b0)
    (hk : 0 ≤ K) (ht : K ≤ 32) (hu : tested u) :
    4*u*stiff A R K X Y U V ≤
      2*((1-2*omegaSq*u)*(X^2+U^2)+Y^2+V^2) := by
  have hb := (stiffness_bound A R K X Y U V ha hr hk ht).2
  rcases hu with rfl|rfl|rfl <;> unfold omegaSq p0 b0 chi0 <;>
    linarith [sq_nonneg X,sq_nonneg Y,sq_nonneg U,sq_nonneg V]

/- Exact work accounting for a rotating centered linear block.
M and H are symmetric forms. The skew term vanishes on the endpoint
difference. No assertion of conservation for the full nonlinear step. -/
variable {V : Type}
def link (M H : V → V → ℝ) (a b : V) :=
  M a a + M b b - 2*M a b + H a b

theorem work_balance (M H : V → V → ℝ) (a b c : V) (work : ℝ)
    (sm : ∀ x y, M x y = M y x) (sh : ∀ x y, H x y = H y x)
    (row : M c c - M c a - 2*(M b c - M b a) + M a c - M a a +
      H b c - H b a = work) :
    link M H b c - link M H a b = work := by
  rw [sm c a,sm b a,sh b a] at row
  unfold link
  linarith

theorem discrete_stability (M H : V → V → ℝ) (a b : V)
    (bound : H a a + H b b - 2*H a b ≤ 2*(M a a + M b b - 2*M a b)) :
    (M a a + M b b - 2*M a b)/2 + (H a a + H b b + 2*H a b)/4 ≤
      link M H a b := by
  unfold link
  linarith

/-- Changing stiffness contributes work even if each frozen step has
positive energy. -/
theorem changing_work (M H Hnext : V → V → ℝ) (a b c : V)
    (h : link M H b c = link M H a b) :
    link M Hnext b c - link M H a b = Hnext b c - H b c := by
  rw [← h]
  unfold link
  ring

end
end LeanDarkEnergy.SlowCompatibility
