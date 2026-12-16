import LeanDarkEnergy.SignedRecovery

/-! A quantitative load floor, in addition to the pre-existing capacity
ceiling. The same initial velocity and amplitude rule work at every scale. -/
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

def tick : ℝ := 1/64
def turn0 : ℂ := 1 + (5/16 : ℂ)*Complex.I
def seed (d : ℝ) := Real.sqrt (128*d^5)
def track (d : ℝ) := run tick d turn0 (seed d)

theorem spin : turn0.im = 5/16 := by norm_num [turn0]

theorem seed_sq {d : ℝ} (hd : 0 < d) : (seed d)^2 = 128*d^5 :=
  Real.sq_sqrt (by positivity)

theorem link_energy (w : ℝ) (z v : ℂ) (hw : 0 ≤ w) (hu : w ≤ 4) :
    (Concentration.link z v)^2 ≤ normSq z * E w z v := by
  have e : normSq z * E w z v - (Concentration.link z v)^2 =
      (dot z v - (1-w/2)*normSq z)^2 + w*(1-w/4)*(normSq z)^2 := by
    simp only [E,Concentration.link,dot,Complex.normSq_apply,Complex.mul_im,
      Complex.conj_im,Complex.conj_re]
    ring
  apply sub_nonneg.mp
  rw [e]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hw (by linarith)) (sq_nonneg _))

theorem start_energy (w a : ℝ) :
    E w (a:ℂ) (turn0*a) = (w+25/256)*a^2 := by
  norm_num [E,dot,turn0,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

structure Horizon (d : ℝ) (N : ℕ) : Prop where
  small : 0 < d
  upper : d ≤ 1/16
  duration : 1/8 ≤ scale tick d*N*(N+1)
  cap : scale tick d*N*(N+1) ≤ 1/4
  drift : N*P d ≤ 10

variable {d : ℝ} {N : ℕ}

theorem horizon (d : ℝ) (N : ℕ) (hd : 0 < d) (hm : d ≤ 1/16)
    (hn : 2*(N:ℝ)*d^2 = 1) : Horizon d N := by
  have e : scale tick d*N*(N+1) = (6*19^2/64^2)*(1/4+d^2/2) := by
    unfold scale tick
    linear_combination (6*19^2/64^2)*(2*N*d^2+1+2*d^2)/4 * hn
  refine ⟨hd,hm,?_,?_,?_⟩
  · rw [e]; linarith [sq_nonneg d]
  · rw [e]; linarith [pow_le_pow_left₀ hd.le hm 2]
  · rw [P,show (N:ℝ)*(350*d^5)=175*d^3 by linear_combination 175*d^3*hn]
    linarith [pow_le_pow_left₀ hd.le hm 3]

theorem choose_gap (N : ℕ) (hn : 128 ≤ N) :
    Horizon (Real.sqrt (1/(2*(N:ℝ)))) N := by
  have lo : (128:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 1/(2*(N:ℝ)) by positivity)
  apply horizon _ _ (by positivity)
  · have k : (1:ℝ)/(2*(N:ℝ)) ≤ (1/16)^2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    nlinarith
  · rw [e]
    field_simp

theorem controlled (h : Horizon d N) (n : ℕ) (hn : n ≤ N) :
    safe tick d n (track d n) := by
  have hd := h.small
  have ht : 0 < tick := by norm_num [tick]
  have ha : (seed d)^2 ≤ P d := by
    rw [seed_sq hd,P]
    linarith [pow_pos hd 5]
  apply capacity tick d ht le_rfl hd h.upper turn0 (seed d) N h.cap h.drift ha _ n hn
  have hp : P d ≤ 1 := by
    unfold P
    linarith [pow_le_pow_left₀ hd.le h.upper 5]
  have hb := (bounds d 1 hd h.upper (by norm_num) le_rfl).2
  have k : W tick d (run tick d turn0 (seed d) 0) ≤ tick^2*410 := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simp only [run,Complex.normSq_ofReal]
    nlinarith
  rw [start_energy,seed_sq hd]
  apply (mul_le_mul_of_nonneg_right (add_le_add_left k _)
    (by positivity : 0 ≤ 128*d^5)).trans
  unfold tick P
  linarith [pow_pos hd 5]

theorem range_y (h : Horizon d N) (n : ℕ) (hn : n ≤ N) :
    7/8 ≤ (track d n).y ∧ (track d n).y ≤ 1 := by
  have hl := controlled h n hn
  have le : (n:ℝ) ≤ N := by exact_mod_cast hn
  have sp : 0 ≤ scale tick d := by unfold scale; positivity
  have k := mul_le_mul (mul_le_mul_of_nonneg_left le sp)
    (add_le_add_left le 1) (by positivity) (by positivity)
  exact ⟨by linarith [h.cap,hl.1],hl.2.1⟩

theorem two_sided (h : Horizon d N) (n : ℕ) (hn : n ≤ N) :
    50*d^5 ≤ normSq (track d n).z ∧ normSq (track d n).z ≤ 350*d^5 := by
  let q := track d n
  have hd := h.small
  obtain ⟨_,_,_,_,hz,he⟩ : safe tick d n q := controlled h n hn
  obtain ⟨bl,bu⟩ := bounds d q.y hd h.upper (range_y h n hn).1 (range_y h n hn).2
  have np := (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ N by exact_mod_cast hn)
    (show 0 ≤ P d by unfold P; positivity)).trans h.drift
  have hp : P d ≤ 1 := by unfold P; linarith [pow_le_pow_left₀ hd.le h.upper 5]
  have hw : 0 ≤ W tick d q := mul_nonneg (sq_nonneg _) (by linarith [Complex.normSq_nonneg q.z])
  have hu : W tick d q ≤ 4 := by unfold W tick; linarith
  have eh : E (W tick d q) q.z q.old ≤ 32*d^5 := by
    refine he.trans ?_
    apply (mul_le_mul_of_nonneg_left (show b d q.y - 60 + n*P d ≤ 360 by linarith)
      (by unfold P; positivity : 0 ≤ tick^2*P d)).trans
    unfold P tick
    linarith [pow_pos hd 5]
  have key := (link_energy _ q.z q.old hw hu).trans
    (mul_le_mul_of_nonneg_left eh (Complex.normSq_nonneg q.z))
  have hc : Concentration.link q.z q.old = 40*d^5 := by
    rw [show Concentration.link q.z q.old = _ from current tick d turn0 (seed d) n,
      spin,seed_sq hd]
    ring
  rw [hc] at key
  refine ⟨?_,hz⟩
  change _ ≤ normSq q.z
  apply le_of_mul_le_mul_right _ (pow_pos hd 5)
  linarith only [key]

end
end LeanDarkEnergy.FiniteHistory
