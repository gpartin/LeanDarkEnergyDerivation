import LeanDarkEnergy.PulsePatch

namespace LeanDarkEnergy.Station.CircularSector.Pulse
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.Line LeanDarkEnergy.Line.Enclose.Rules
open Set
noncomputable section
set_option maxHeartbeats 2000000

def Z (T : ℂ) := (Real.sqrt (722/5) : ℂ) * T
def tailZ (T : ℂ) (v : ℝ) := ((v:ℂ) - Complex.I * amp) * Z T
def B (p : ℝ) := (3*p^2+1444/5)/12-3
def A (p : ℝ) := B p + 4/361*(722/5)
def clk (p : ℝ) := Real.arctan (1/B p)
def ac (p : ℝ) : ℂ := -(A p : ℂ)*p
def bc (p : ℝ) (T : ℂ) : ℂ := -((B p : ℂ)+Complex.I)*((p:ℂ)*T)
def beforeR (p : ℝ) (T : ℂ) :=
  4/361*Z T*p*star ((p:ℂ)*1) - tailZ T amp*ac p/bc p 1
def beforeZ (p : ℝ) (T : ℂ) := ((deltaW-drag p:ℝ):ℂ)*Z T - tailZ T amp

theorem Zsize {T : ℂ} (u : Complex.normSq T = 1) :
    Complex.normSq (Z T) = 722/5 := by
  rw [Z,map_mul,u,mul_one,Complex.normSq_ofReal,← sq,Real.sq_sqrt (by norm_num)]

theorem siteLoad (p : ℝ) {T : ℂ} (u : Complex.normSq T = 1) :
    density (vec p ((p:ℂ)*T)) = 3*p^2 ∧
    density (vec 0 (Z T)) = 1444/5 := by
  rw [Rising.densityVec,Rising.densityVec,map_mul,u,Zsize u,Complex.normSq_ofReal]
  constructor <;> simp <;> ring

/-- The two moving transverse samples share the same native load law
at launch, in transit (p=0), and at the receiver. -/
structure Head (P : Block) (i : ℤ) (T : ℂ) (p : ℝ) : Prop where
  oldA : P.1.a i = -(p:ℂ)
  oldB : P.1.b i = (-1+Complex.I)*((p:ℂ)*1)
  a : P.2.a i = p
  b : P.2.b i = (p:ℂ)*1
  r : P.2.r i = 0
  z : P.2.z i = Z T
  left : det P.2 (i-1) = 0
  right : det P.2 (i+1) = 0
  before : P.2.z (i+1) = 0

namespace Head
variable {P : Block} {i : ℤ} {T : ℂ} {p : ℝ} (h : Head P i T p)
include h

theorem area : bond (det P.2) i = -12*Z T*p := by
  rw [bond,h.left,h.right,det,h.a,h.r,h.z]
  ring

theorem coefficients (u : Complex.normSq T = 1) :
    localS (fields P.2) i = 3*p^2+1444/5 ∧
    loadTerm (fields P.2) i = 3*p^2 - 12*deltaW := by
  simp only [localS,loadTerm,radialCoefficient,fields,h.a,h.b,h.r,h.z,
    (siteLoad p (T:=1) (by simp)).1,(siteLoad p u).2,deltaW,chi0]
  exact ⟨trivial, by ring⟩

theorem clock (u : Complex.normSq T = 1) :
    (step P).2.a i = ac p ∧ (step P).2.b i = bc p 1 := by
  have z : Z T * star (Z T) = (722/5:ℂ) := by
    rw [mul_comm,Complex.star_def,← Complex.normSq_eq_conj_mul_self,Zsize u]
    norm_num
  simp only [step,next,advance,h.area,(h.coefficients u).1,h.a,h.b,h.r,h.z,h.oldA,h.oldB,
    stepSq,star_zero,ac,bc,A,B,strength,chi0]
  push_cast
  constructor
  · linear_combination (-4/361*(p:ℂ))*z
  · ring

theorem following (u : Complex.normSq T = 1) :
    (step P).2.z i = P.2.z (i-1) - P.1.z i + ((deltaW-drag p:ℝ):ℂ)*Z T := by
  simp only [step,next,advance,h.area,(h.coefficients u).2,h.a,stepSq,strength,chi0]
  rw [bond,h.z,h.before,Complex.star_def,Complex.conj_ofReal,drag]
  push_cast
  ring

theorem rear (hp : 0 < p) (u : Complex.normSq T = 1)
    (r : P.1.r i = beforeR p T) (l : P.2.r (i-1) = 0) (v : P.2.r (i+1) = 0)
    (z : (step P).2.z i = tailZ T amp) :
    det (step P).2 i = 0 := by
  have nz : (1:ℂ) ≠ 0 := one_ne_zero
  have ne : bc p 1 ≠ 0 := by
    have k : (B p:ℂ)+Complex.I ≠ 0 := by
      intro e
      have := congrArg Complex.im e
      simp at this
    exact mul_ne_zero (neg_ne_zero.mpr k) (mul_ne_zero (by exact_mod_cast hp.ne') nz)
  have f : (step P).2.r i = tailZ T amp*ac p/bc p 1 := by
    simp only [step,next,advance,h.area,h.b,h.r,stepSq,r,beforeR,strength,chi0]
    rw [bond,h.r,l,v]
    push_cast
    ring
  rw [det,f,(h.clock u).1,(h.clock u).2,z,div_mul_cancel₀ _ ne,sub_self]

end Head

end
end LeanDarkEnergy.Station.CircularSector.Pulse
