import LeanDarkEnergy.LocalConclusion
import Mathlib.Analysis.Real.Pi.Bounds

/-! Ratios for the two leading phases. The parameter is the common
material preparation, not an age, frequency or cosmological fraction. -/
namespace LeanDarkEnergy.Station.CircularSector.Pulse
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.Line LeanDarkEnergy.Line.Enclose.Rules
open Set
noncomputable section
set_option maxHeartbeats 2000000

def dt : ℝ := Real.sqrt (1/12)
def deltaW : ℝ := 361 / 12500
def amp : ℝ := 25 * deltaW
def drag (p : ℝ) := (3+24/361)*p^2/12
def boost (p : ℝ) (n : ℕ) := amp + n*deltaW - drag p
def phase (x : ℝ) := Real.arctan (amp / x)
def loss (p : ℝ) (n : ℕ) := 1 - phase (boost p n) / phase amp
def domain := Icc (1/16:ℝ) (1/3)

theorem stepSq : (dt:ℂ)^2 = 1/12 := by
  rw [← Complex.ofReal_pow,dt,Real.sq_sqrt (by norm_num)]
  norm_num

theorem bounds {p : ℝ} (hp : p ∈ domain) :
    0 < p ∧ 0 < drag p ∧ drag p < deltaW ∧
    7/10 < amp ∧ amp < boost p 2 ∧ boost p 2 < boost p 4 ∧ boost p 4 < 21/25 := by
  have a := hp.1
  have b := hp.2
  have r := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16) a 2
  have s := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 1/16).trans a) b 2
  norm_num [boost,amp,deltaW,drag]
  and_intros <;> nlinarith

theorem phaseDiff {x y : ℝ} (hx : 0 < x) (xy : x ≤ y) :
    phase x - phase y = Real.arctan (amp*(y-x)/(x*y+amp^2)) := by
  have hy := hx.trans_le xy
  have ap : 0 < amp := by norm_num [amp,deltaW]
  have h : amp/x * -(amp/y) < 1 :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simp; positivity)) zero_lt_one
  rw [phase,phase,sub_eq_add_neg,← Real.arctan_neg,Real.arctan_add h]
  congr 1
  rw [div_eq_div_iff (by linarith : 1-amp/x * -(amp/y) ≠ 0) (by positivity)]
  field_simp
  ring

theorem base : phase amp = Real.pi/4 := by
  rw [phase,div_self (by norm_num [amp,deltaW]),Real.arctan_one]

theorem colors {p : ℝ} (hp : p ∈ domain) :
    0 < loss p 2 ∧ loss p 2 < loss p 4 ∧ loss p 4 ≤ 0.1 := by
  obtain ⟨_,d,_,c,a,b,_⟩ := bounds hp
  have l : 0 < amp := by linarith
  have h : 0 < phase amp := by rw [base]; positivity
  have dec {u v : ℝ} (pu : 0 < u) (lt : u < v) : phase v < phase u :=
    Real.arctan_strictMono (div_lt_div_of_pos_left l pu lt)
  unfold loss
  refine ⟨sub_pos.mpr ((div_lt_one h).mpr (dec l a)),
    sub_lt_sub_left ((div_lt_div_iff_of_pos_right h).mpr (dec (l.trans a) b)) _,?_⟩
  have s := phaseDiff l (a.trans b).le
  have u : amp*(boost p 4-amp)/(amp*boost p 4+amp^2) < 3/40 := by
    rw [div_lt_iff₀ (by have := l.trans (a.trans b); positivity)]
    unfold boost amp deltaW
    push_cast
    linarith
  have ar := Real.arctan_strictMono u
  have pi := Real.pi_gt_three
  rw [sub_le_comm,le_div_iff₀ h]
  linarith only [base,s,ar,Real.arctan_le_self (by norm_num : (0:ℝ) ≤ 3/40),pi]

theorem rateEnds :
    loss (1/3) 2 ≤ loss (1/3) 4 - loss (1/3) 2 ∧
    20*(loss (1/16) 4 - loss (1/16) 2) ≤ 19*loss (1/16) 2 := by
  have ap : 0 < amp := by norm_num [amp,deltaW]
  have bp : 0 < phase amp := by rw [base]; positivity
  have one (p : ℝ) (x : amp < boost p 2) : loss p 2 =
      Real.arctan (amp*(boost p 2-amp)/(amp*boost p 2+amp^2)) / phase amp := by
    rw [← phaseDiff ap x.le,sub_div,div_self bp.ne',loss]
  have two (p : ℝ) (x : 0 < boost p 2) (y : boost p 2 < boost p 4) :
      loss p 4 - loss p 2 =
      Real.arctan (amp*(boost p 4-boost p 2)/(boost p 2*boost p 4+amp^2)) / phase amp := by
    rw [← phaseDiff x y.le,sub_div,loss,loss]; ring
  constructor
  · obtain ⟨_,_,_,_,x,y,_⟩ := bounds (p:=1/3) (by constructor <;> norm_num)
    rw [two _ (ap.trans x) y,one _ x,div_le_div_iff_of_pos_right bp,Real.arctan_le_arctan_iff]
    norm_num [boost,drag,amp,deltaW]
  · obtain ⟨_,_,_,_,x,y,_⟩ := bounds (p:=1/16) (by constructor <;> norm_num)
    rw [two _ (ap.trans x) y,one _ x,← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right bp]
    have aux {u v : ℝ} (l : 0 < u) (r : u < 1/20) (s : 0 < v)
        (k : 20*v*(1002/1000) ≤ 19*u) :
        20*Real.arctan v ≤ 19*Real.arctan u := by
      have h := Real.sin_le (Real.arctan_pos.mpr l).le
      rw [Real.sin_arctan] at h
      have a : Real.sqrt (1+u^2) < 1002/1000 := by
        rw [Real.sqrt_lt' (by norm_num)]
        nlinarith
      have b := (div_lt_div_of_pos_left l (by positivity) a).trans_le h
      linarith only [k,b,Real.arctan_le_self s.le]
    apply aux <;> norm_num [boost,drag,amp,deltaW]

attribute [local irreducible] weight den span gap fitsBoth loss boost

/-- A single material preparation works for any common positive
clock unit on the two equal age intervals. -/
theorem selectLoad :
    ∃ p ∈ domain, ∀ d : ℝ, 0 < d → gap (loss p 2) (loss p 4) d d (6/19) = 0 := by
  have cont (n : ℕ) (hn : n = 2 ∨ n = 4) : ContinuousOn (fun p => loss p n) domain := by
    have bn : Continuous (fun p => boost p n) := by unfold boost drag; fun_prop
    have pos (p) (hp : p ∈ domain) : boost p n ≠ 0 := by
      obtain ⟨_,_,_,h,u,v,_⟩ := bounds hp
      rcases hn with rfl|rfl <;> linarith
    unfold loss
    exact continuousOn_const.sub ((Real.continuous_arctan.comp_continuousOn
      (continuousOn_const.div bn.continuousOn pos)).div_const (phase amp))
  let G := fun p => gap (loss p 2) (loss p 4) 1 1 (6/19)
  have a := cont 2 (Or.inl rfl)
  have b := cont 4 (Or.inr rfl)
  have cg : ContinuousOn (fun p => -G p) domain := by
    have r : ContinuousOn (fun p => span (6/19) 0 (loss p 2)) domain :=
      (spanEndpoints _).comp_continuousOn (continuousOn_const.prodMk a)
    have t : ContinuousOn (fun p => span (6/19) (loss p 2) (loss p 4)) domain :=
      (spanEndpoints _).comp_continuousOn (a.prodMk b)
    unfold G gap
    exact ((continuousOn_const.mul r).sub (continuousOn_const.mul t)).neg
  obtain ⟨x,y,z⟩ := colors (p:=1/16) (by constructor <;> norm_num)
  obtain ⟨u,v,w⟩ := colors (p:=1/3) (by constructor <;> norm_num)
  have l : 0 < G (1/16) :=
    (rateSigns x y z one_pos one_pos).1 (by linarith only [rateEnds.2])
  have r : G (1/3) < 0 :=
    (rateSigns u v w one_pos one_pos).2 (by linarith only [rateEnds.1])
  obtain ⟨p,h,e⟩ := intermediate_value_Icc (by norm_num : (1/16:ℝ) ≤ 1/3) cg
    (show (0:ℝ) ∈ Icc (-G (1/16)) (-G (1/3)) from ⟨neg_nonpos.mpr l.le,neg_nonneg.mpr r.le⟩)
  refine ⟨p,h,fun d _ => ?_⟩
  have eq := neg_eq_zero.mp e
  unfold G gap at eq
  unfold gap
  linear_combination d*eq

end
end LeanDarkEnergy.Station.CircularSector.Pulse
