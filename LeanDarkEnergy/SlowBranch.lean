import LeanDarkEnergy.PopulationBound

/-! Reduced, rotating-frame, centered linear block of the matched state.
K denotes the positive C19 symbol and y the centered frequency squared / K. -/
namespace LeanDarkEnergy.SlowBranch
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.PopulationBound
noncomputable section

def xx (u y : ℝ) := 2*b0/chi0^2 - (1-2*omegaSq*u)*y
def yy (y : ℝ) := 2*(1+p0/chi0^2)-y
def aa (u K y : ℝ) := 2*p0+K*xx u y
def dd (K y : ℝ) := 2*b0*(80/27)+K*yy y
def gyro (u K y : ℝ) := 4*omegaSq*(1-omegaSq*u)*y*(1-u*K*y)

def poly (u K y : ℝ) :=
  (aa u K y*dd K y - 4*p0*b0*(1+K/chi0^2)^2) *
    (xx u y*yy y - 4*p0*b0/chi0^4) -
      gyro u K y*dd K y*yy y

def tested (u : ℝ) : Prop :=
  u = 1/(4*64^2) ∨ u = 1/(4*128^2) ∨ u = 1/(4*256^2)

set_option maxHeartbeats 1200000 in
theorem signs (u K : ℝ) (hu : tested u) (hk : 0 ≤ K) (ht : K ≤ 1) :
    0 < poly u K (7/100) ∧ poly u K (8/100) < 0 := by
  have h2 : K^2 ≤ 1 := by nlinarith
  rcases hu with rfl|rfl|rfl
  all_goals
    unfold poly aa dd gyro xx yy omegaSq b0 p0 chi0
    constructor <;> ring_nf <;> linarith [sq_nonneg K]

theorem slow_root (u K : ℝ) (hu : tested u) (hk : 0 < K) (ht : K ≤ 1) :
    ∃ y : ℝ, y ∈ Set.Ioo (7/100) (8/100) ∧ poly u K y = 0 := by
  have hs := signs u K hu hk.le ht
  have hc : Continuous (poly u K) := by
    unfold poly aa dd gyro xx yy
    fun_prop
  obtain ⟨y,hy,hy0⟩ := intermediate_value_Icc' (by norm_num : (7/100:ℝ) ≤ 8/100)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (poly u K (8/100)) (poly u K (7/100)) from
    ⟨hs.2.le,hs.1.le⟩)
  refine ⟨y, ⟨lt_of_le_of_ne hy.1 ?_,lt_of_le_of_ne hy.2 ?_⟩,hy0⟩
  · intro e
    rw [← e] at hy0
    linarith [hs.1]
  · intro e
    rw [e] at hy0
    linarith [hs.2]

/-- Real radial components X,Y and imaginary components U,V in quadrature.
No division by a possible resonance. Y is the chi amplitude. -/
def modeRows (A B D a b d G K X Y U V : ℝ) : Prop :=
    A*X+B*Y+G*U = 0 ∧ B*X+D*Y = 0 ∧
    G*X+K*(a*U+b*V) = 0 ∧ b*U+d*V = 0

theorem construct_mode (A B D a b d G K : ℝ)
    (h : K*((A*D-B^2)*(a*d-b^2)) = G^2*D*d)
    (hB : B ≠ 0) (hG : G ≠ 0) (hd : d ≠ 0) :
    ∃ X Y U V, Y ≠ 0 ∧ modeRows A B D a b d G K X Y U V := by
  refine ⟨D*G*d,-B*G*d,-(A*D-B^2)*d,(A*D-B^2)*b,by simp [hB,hG,hd],?_⟩
  unfold modeRows
  refine ⟨by ring,by ring,?_,by ring⟩
  linear_combination -h

theorem real_gyro (u K y : ℝ) (hu : tested u) (hk : 0 < K) (ht : K ≤ 1)
    (hy : y ∈ Set.Ioo (7/100) (8/100)) :
    0 < K*gyro u K y ∧ 0 < u*K*y ∧ u*K*y < 1 := by
  have hu' : 0 < u ∧ u ≤ 1/16384 := by
    rcases hu with rfl|rfl|rfl <;> norm_num
  have h0 : 0 < y := by linarith [hy.1]
  have h1 : 0 < u := hu'.1
  have h2 : u*K*y < 1 := by
    calc
      u*K*y ≤ 1/16384*1*(8/100) := by
        gcongr
        · exact hu'.2
        · exact hy.2.le
      _ < 1 := by norm_num
  have h3 : 0 < 1-omegaSq*u := by
    unfold omegaSq p0 b0 chi0
    linarith [hu'.2]
  have h4 := sub_pos.mpr h2
  have h5 : 0 < omegaSq := by norm_num [omegaSq,p0,b0,chi0]
  unfold gyro
  exact ⟨by positivity,by positivity,h2⟩

theorem slow_chi_mode (u K : ℝ) (hu : tested u) (hk : 0 < K) (ht : K ≤ 1) :
    ∃ y G X Y U V : ℝ, y ∈ Set.Ioo (7/100) (8/100) ∧
      0 < u*K*y ∧ u*K*y < 1 ∧ G^2 = K*gyro u K y ∧ Y ≠ 0 ∧
      modeRows (aa u K y) (2*Real.sqrt (p0*b0)*(1+K/chi0^2)) (dd K y)
        (xx u y) (2*Real.sqrt (p0*b0)/chi0^2) (yy y) G K X Y U V := by
  obtain ⟨y,hy,h⟩ := slow_root u K hu hk ht
  obtain ⟨hg,lo,hi⟩ := real_gyro u K y hu hk ht hy
  let G := Real.sqrt (K*gyro u K y)
  have hG : G^2 = K*gyro u K y := Real.sq_sqrt hg.le
  have hp : 0 < p0*b0 := by norm_num [p0,b0,chi0]
  refine ⟨y,G,?_⟩
  suffices hx : ∃ X Y U V : ℝ, Y ≠ 0 ∧
      modeRows (aa u K y) (2*Real.sqrt (p0*b0)*(1+K/chi0^2)) (dd K y)
        (xx u y) (2*Real.sqrt (p0*b0)/chi0^2) (yy y) G K X Y U V by
    obtain ⟨X,Y,U,V,hx⟩ := hx
    exact ⟨X,Y,U,V,hy,lo,hi,hG,hx⟩
  apply construct_mode
  · rw [hG,mul_pow,div_pow,mul_pow,Real.sq_sqrt hp.le]
    unfold poly at h
    linear_combination K*h
  · have hc : 0 < chi0 := by norm_num [chi0]
    exact ne_of_gt (by positivity)
  · exact (Real.sqrt_pos.mpr hg).ne'
  · unfold yy p0 chi0
    linarith [hy.2]

theorem oscillatory (u K y : ℝ) (hl : 0 < u*K*y) (hu : u*K*y < 1) :
    ∃ t : ℝ, 0 < t ∧ t < Real.pi ∧ Real.cos t = 1-2*u*K*y ∧
      ∀ a : ℝ, Real.cos (a+t) - 2*Real.cos a + Real.cos (a-t) =
        -4*u*K*y*Real.cos a := by
  let t := Real.arccos (1-2*u*K*y)
  have h : Real.cos t = 1-2*u*K*y := Real.cos_arccos (by linarith) (by linarith)
  refine ⟨t,?_,?_,h,?_⟩
  · exact Real.arccos_pos.mpr (by linarith)
  · exact Real.arccos_lt_pi.mpr (by linarith)
  · intro a
    rw [Real.cos_add,Real.cos_sub,h]
    ring

/-- The real chi row forces two distinct first-order departures.
    The derivative of p + D(b) and the real part of the change
    in r*a cannot vanish for a slow mode with Y nonzero. -/
theorem slow_mismatch (A R K y X Y : ℝ)
    (ha : A^2 = p0) (hr : R^2 = b0) (hk : 0 < K)
    (hy : y < 8/100) (hn : Y ≠ 0)
    (row : 2*A*R*(1+K/chi0^2)*X + dd K y*Y = 0) :
    A*X + (80/27)*R*Y ≠ 0 ∧ R*X + A*Y ≠ 0 := by
  have hl : 0 < yy y - 2*(80/27)*b0/chi0^2 := by
    unfold yy b0 p0 chi0
    linarith
  have hl' : 0 < dd K y - 2*p0*(1+K/chi0^2) := by
    unfold dd yy b0 p0 chi0
    nlinarith
  unfold dd at row
  constructor
  · intro h
    have hz : K*(yy y - 2*(80/27)*b0/chi0^2)*Y = 0 := by
      linear_combination row - 2*R*(1+K/chi0^2)*h + 2*(80/27)*(1+K/chi0^2)*Y*hr
    exact (mul_ne_zero (mul_pos hk hl).ne' hn) hz
  · intro h
    have hz : (dd K y - 2*p0*(1+K/chi0^2))*Y = 0 := by
      unfold dd
      linear_combination row - 2*A*(1+K/chi0^2)*h + 2*(1+K/chi0^2)*Y*ha
    exact (mul_ne_zero hl'.ne' hn) hz

end
end LeanDarkEnergy.SlowBranch
