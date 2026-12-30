import LeanDarkEnergy.PulseRead

namespace LeanDarkEnergy.Station.CircularSector.Pulse
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.Line LeanDarkEnergy.Line.Enclose.Rules
open Set
noncomputable section
set_option maxHeartbeats 2000000

def phi := Real.pi/8
def rad := Real.sqrt (8*(1-Real.cos phi))
def turn (t : ℝ) := Complex.exp (t*Complex.I)
def mark (n : ℕ) := turn (2*(n*phi))
def pend (v : ℝ) : Amplitudes :=
  ⟨fun _ => rad*turn (-v),fun _ => rad*turn v,fun _ => 0,fun _ => 0⟩
def dialAt (v : ℝ) : Block := (pend (v-phi),pend v)

theorem radRule : 0 < rad ∧ rad^2 = 8*(1-Real.cos phi) := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x:=0) (y:=phi) le_rfl
    (by unfold phi; linarith [Real.pi_pos]) (by unfold phi; positivity)
  rw [Real.cos_zero] at h
  have a : 0 < 8*(1-Real.cos phi) := by linarith
  exact ⟨Real.sqrt_pos.mpr a,Real.sq_sqrt a.le⟩

theorem tAdd (x y : ℝ) : turn (x+y) = turn x * turn y := by
  simp [turn,add_mul,Complex.exp_add]
theorem tStar (x : ℝ) : star (turn x) = turn (-x) := by
  simp [turn,← Complex.exp_conj]
theorem unit (x : ℝ) : Complex.normSq (turn x) = 1 := by
  simp [turn,Complex.normSq_eq_norm_sq,Complex.norm_exp]
theorem marked (n : ℕ) : Complex.normSq (mark n) = 1 := unit _

theorem harmonics (x : ℝ) :
    turn (x-phi) + turn (x+phi) = 2 * (Real.cos phi : ℂ) * turn x := by
  rw [sub_eq_add_neg,tAdd,tAdd]
  have h : turn (-phi)+turn phi = 2*(Real.cos phi:ℂ) := by
    unfold turn
    rw [Complex.exp_mul_I,Complex.exp_mul_I]
    simp
    ring
  rw [← mul_add,h,mul_comm]

theorem clockStep (v : ℝ) : step (dialAt v) = dialAt (v+phi) := by
  have s (i : ℤ) : localS (fields (pend v)) i = 3*rad^2 := by
    simp [localS,fields,Rising.densityVec,pend,map_mul,unit,Complex.normSq_ofReal]
    ring
  have kin (x : ℝ) :
      2*(rad*turn x)-rad*turn (x-phi)+1/12*
        (-((3*rad^2:ℝ):ℂ)*(rad*turn x)) = rad*turn (x+phi) := by
    rw [radRule.2]
    push_cast
    have u := harmonics x
    push_cast at u
    linear_combination -(rad:ℂ) * u
  have extA {a b : Amplitudes} (a₁ : a.a=b.a) (b₁ : a.b=b.b)
      (r : a.r=b.r) (z : a.z=b.z) : a=b := by cases a; cases b; simp_all only
  apply Prod.ext
  · simp only [step,dialAt,add_sub_cancel_right]
  apply extA <;> funext i <;> simp only [step,dialAt,next,advance,s,stepSq] <;>
    simp [det,bond,pend]
  · have a := kin (-v)
    rw [show -v-phi = -phi-v by ring,show -v+phi = phi-v by ring] at a
    push_cast at a
    linear_combination a
  · have a := kin v
    push_cast at a
    linear_combination a

theorem clockRun (n : ℕ) : run (dialAt 0) n = dialAt (n*phi) := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [succ,ih,clockStep]; push_cast; ring_nf

theorem clockTag (n : ℕ) (i : ℤ) :
    beatTag (run (dialAt 0) n) i = ((rad^2:ℝ):ℂ) * mark n := by
  rw [clockRun,(marks _ _).2]
  simp only [dialAt,pend,star_mul,tStar,neg_neg,Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_pow,mark,two_mul,tAdd]
  ring

theorem phaseGap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n k : ℕ) (hk : k ≤ 4) :
    delta (a*mark n) (b*mark (n+k)) = k*(Real.pi/4) := by
  have e : star ((a:ℂ)*mark n) * (b*mark (n+k)) =
      ((a*b:ℝ):ℂ) * turn (k*(Real.pi/4)) := by
    rw [mark,mark,star_mul,tStar,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]
    rw [show (k:ℝ)*(Real.pi/4) = -(2*(n*phi))+2*((↑(n+k):ℝ)*phi) by
      unfold phi; push_cast; ring,tAdd]
    ring
  rw [delta,e,Complex.arg_ofReal_mul (mul_pos ha hb) _,turn,Complex.exp_mul_I]
  apply Complex.arg_cos_add_sin_mul_I
  have h : (k:ℝ) ≤ 4 := by exact_mod_cast hk
  constructor
  · linarith [Real.pi_pos,show 0 ≤ (k:ℝ)*(Real.pi/4) by positivity]
  · nlinarith [Real.pi_pos]

end
end LeanDarkEnergy.Station.CircularSector.Pulse
