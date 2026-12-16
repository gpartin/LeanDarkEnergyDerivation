import LeanDarkEnergy.NativeRows

/-! P2. Uniform supported family, reduced radial instability.
k = K / 361, u = dt^2/4, h = (lambda+lambda^-1-2)/dt^2.
D is the derivative of the local chi well coefficient w.r.t. b. -/
namespace LeanDarkEnergy.LoadResponse
open Filter Topology
noncomputable section

def support (b : ℝ) := 3*(361-b)^5/361^4
def slope (b : ℝ) := 15*(361-b)^4/361^4

theorem supported_slope (b : ℝ) :
    HasDerivAt (fun x => support x + x) (1-slope b) b := by
  unfold support slope
  convert (((((hasDerivAt_const b (361:ℝ)).sub (hasDerivAt_id' b)).pow 5).const_mul 3).div_const
    (361^4)).add (hasDerivAt_id' b) using 1
  simp only [Pi.sub_apply]
  ring

theorem matched_sign : 1-slope (361/3) = -53/27 := by norm_num [slope]

def x (b c k h : ℝ) := 2*k*b+c*h
def y (p k h : ℝ) := 2*k*(361+p)+h
def realDet (p b D c k h : ℝ) :=
  (2*p+x b c k h)*(2*b*D+y p k h)-4*p*b*(1+k)^2
def imagDet (p b c k h : ℝ) :=
  x b c k h*y p k h-4*p*b*k^2
def secular (p b D c u k h : ℝ) :=
  realDet p b D c k h * imagDet p b c k h +
    4*(p+b)*(1-(p+b)*u)*h*(1+u*h)*(2*b*D+y p k h)*y p k h

theorem long_band (p b D c : ℝ) (hp : 0 < p) (hb : 0 < b) (hs : D < 1) :
    ∀ᶠ k in 𝓝 (0:ℝ), realDet p b D c k 0 < 0 := by
  have hc : Continuous (fun k => realDet p b D c k 0) := by
    unfold realDet x y
    fun_prop
  apply hc.continuousAt.eventually_lt continuousAt_const
  change realDet p b D c 0 0 < 0
  unfold realDet x y
  have hh := mul_pos (mul_pos hp hb) (sub_pos.mpr hs)
  linarith

theorem growing_root (p b D c u k : ℝ) (hp : 0 < p) (hb : 0 < b)
    (hd : 0 ≤ D) (hc : 1/2 ≤ c) (hu : 0 < u) (hw : (p+b)*u < 1)
    (hk : 0 < k) (hr : realDet p b D c k 0 < 0) :
    ∃ h : ℝ, 0 < h ∧ secular p b D c u k h = 0 := by
  have he : imagDet p b c k 0 = 1444*b*k^2 := by unfold imagDet x y; ring
  have hl : secular p b D c u k 0 < 0 := by
    unfold secular
    rw [he]
    simpa using mul_neg_of_neg_of_pos hr (show 0 < 1444*b*k^2 by positivity)
  let v := 4*p*b*(1+k)^2
  let m := 2*(v+1)
  have hv : 0 < v := by unfold v; positivity
  have hm : 0 < m := by unfold m; positivity
  have hx : v+1 ≤ x b c k m := by
    unfold x
    have hs := mul_le_mul_of_nonneg_right hc hm.le
    unfold m at *
    linarith [mul_pos hk hb]
  have hy : 1 ≤ y p k m := by
    unfold y m
    linarith [mul_pos hk (show 0 < 361+p by positivity)]
  have hq : v < x b c k m*y p k m :=
    calc
      v < (v+1)*1 := by linarith
      _ ≤ _ := mul_le_mul hx hy zero_le_one (by linarith)
  have hi : 0 < imagDet p b c k m := by
    have hk' : 4*p*b*k^2 ≤ v := by
      unfold v
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    exact sub_pos.mpr (lt_of_le_of_lt hk' hq)
  have hy0 : 0 < y p k m := by linarith
  have hr' : 0 < realDet p b D c k m := by
    apply sub_pos.mpr
    apply lt_of_lt_of_le hq
    exact mul_le_mul (by linarith) (le_add_of_nonneg_left (by positivity)) hy0.le (by linarith)
  have hh : 0 < secular p b D c u k m := by
    have hh' := sub_pos.mpr hw
    unfold secular
    positivity
  have hcont : Continuous (secular p b D c u k) := by
    unfold secular realDet imagDet x y
    fun_prop
  obtain ⟨h,hhm,hh0⟩ := intermediate_value_Icc hm.le hcont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (secular p b D c u k 0) (secular p b D c u k m) from ⟨hl.le,hh.le⟩)
  refine ⟨h,lt_of_le_of_ne hhm.1 ?_,hh0⟩
  intro e
  rw [← e] at hh0
  linarith

theorem growing_multiplier (u h : ℝ) (hu : 0 < u) (hh : 0 < h) :
    ∃ r : ℝ, 1 < r ∧ r + 1/r - 2 = 4*u*h := by
  let a := 2*u*h
  have ha : 0 < a := by unfold a; positivity
  let z := Real.sqrt (a*(a+2))
  have hz : z^2 = a*(a+2) := Real.sq_sqrt (by positivity)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  refine ⟨1+a+z,by linarith,?_⟩
  have hr : 1+a+z ≠ 0 := by linarith
  field_simp
  unfold a at *
  nlinarith

theorem exponential_gyro (w u h r s : ℝ) (hu : 0 < u) (hr : 1 < r)
    (he : r+1/r-2 = 4*u*h) (hs : s^2 = 4*w*u*(1-w*u)) :
    (s*(r-1/r)/(4*u))^2 = 4*w*(1-w*u)*h*(1+u*h) := by
  have hr0 : 0 < r := by linarith
  have hz : (r-1/r)^2 = (r+1/r)^2-4 := by field_simp; ring
  rw [div_pow,mul_pow,hs,hz,show r+1/r = 4*u*h+2 by linarith]
  field_simp
  ring

theorem exponential_rows (A B D a b d G : ℝ)
    (hr : (A*D-B^2)*(a*d-b^2)+G^2*D*d = 0)
    (hB : B ≠ 0) (hG : G ≠ 0) (hd : d ≠ 0) :
    ∃ X Y U V : ℝ, Y ≠ 0 ∧ A*X+B*Y+G*U = 0 ∧ B*X+D*Y = 0 ∧
      -G*X+a*U+b*V = 0 ∧ b*U+d*V = 0 := by
  refine ⟨D*G*d,-B*G*d,-(A*D-B^2)*d,(A*D-B^2)*b,by simp [hB,hG,hd],
    by ring,by ring,?_,by ring⟩
  linear_combination -hr

theorem rising_frequency_obstruction (p b u : ℝ)
    (hp : 0 < p) (hb : 0 < b) (hu : 0 < u)
    (hs : 0 < 1-slope b) (hw : (p+b)*u ≤ 1/4) :
    let c := 1-2*(p+b)*u
    ∀ᶠ k in 𝓝 (0:ℝ), 0 < k →
      ∃ h r X Y U V : ℝ, 0 < h ∧ 1 < r ∧ r+1/r-2 = 4*u*h ∧ Y ≠ 0 ∧
        let G := Real.sqrt (4*(p+b)*(1-(p+b)*u)*h*(1+u*h))
        let m := 2*Real.sqrt (p*b)
        let a := x b c k h
        let d := y p k h
        (2*p+a)*X+m*(1+k)*Y+G*U = 0 ∧
        m*(1+k)*X+(2*b*slope b+d)*Y = 0 ∧
        -G*X+a*U+m*k*V = 0 ∧ m*k*U+d*V = 0 := by
  intro c
  filter_upwards [long_band p b (slope b) c hp hb (by linarith)] with k hr
  intro hk
  have hw' : (p+b)*u < 1 := by linarith
  have hc : 1/2 ≤ c := by unfold c; linarith
  obtain ⟨h,hh,hz⟩ := growing_root p b (slope b) c u k hp hb
    (by unfold slope; positivity) hc hu hw' hk hr
  obtain ⟨r,hr',he⟩ := growing_multiplier u h hu hh
  let g := 4*(p+b)*(1-(p+b)*u)*h*(1+u*h)
  have hg : 0 < g := by
    have h0 := sub_pos.mpr hw'
    unfold g
    positivity
  let m := 2*Real.sqrt (p*b)
  have hm : m^2 = 4*p*b := by
    unfold m
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hm' : 0 < m := by unfold m; positivity
  have hd : 0 < y p k h := by unfold y; positivity
  have heq := exponential_rows (2*p+x b c k h) (m*(1+k)) (2*b*slope b+y p k h)
    (x b c k h) (m*k) (y p k h) (Real.sqrt g)
  obtain ⟨X,Y,U,V,hY,rows⟩ := heq (by
    rw [mul_pow m,mul_pow m,hm,Real.sq_sqrt hg.le]
    exact hz) (by positivity) (by positivity) hd.ne'
  exact ⟨h,r,X,Y,U,V,hh,hr',he,hY,rows⟩

end
end LeanDarkEnergy.LoadResponse
