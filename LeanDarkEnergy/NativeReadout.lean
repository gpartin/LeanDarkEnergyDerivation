import LeanDarkEnergy.ObserverFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Instantaneous observer rule from both centered equations. The phase
readout retains the previous state and all spatial interactions. -/
namespace LeanDarkEnergy.Station
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.PopulationBound LeanDarkEnergy.SpatialRelease
noncomputable section
variable {S : Type}

def bondDrive (g : C19Lattice S) (q : State S) (i : S) : C3 :=
  fun j => -((2 / chi0 ^ 2 : ℝ) : ℂ) *
    standardCross (c3Conj (q.psi i)) (areaResponse g q i) j -
    2 * chiSpringResponse g q i j

def loadTerm (q : State S) (i : S) :=
  density (q.psi i) + radialCoefficient q i

def opticalBase (g : C19Lattice S) (dt : ℝ) (o q : State S) (i : S) : ℂ :=
  star (2 * helix (q.chi i) - helix (o.chi i) +
    (dt:ℂ)^2 * helix (bondDrive g q i)) * helix (q.chi i)

def radialPart (dt : ℝ) (q : State S) (i : S) :=
  dt^2 * loadTerm q i * Complex.normSq (helix (q.chi i))

/-- A real local coefficient changes the in-phase part of the detector
product. The quadrature also depends on the prior layer and spatial forces. -/
theorem opticalProduct (g : C19Lattice S) (dt : ℝ) (o q : State S) (i : S) :
    star (helix ((push g dt o q).chi i)) * helix (q.chi i) =
      opticalBase g dt o q i - (radialPart dt q i : ℂ) := by
  have split : helix ((push g dt o q).chi i) =
      (2 * helix (q.chi i) - helix (o.chi i) + (dt:ℂ)^2 * helix (bondDrive g q i)) -
      ((dt^2 * loadTerm q i : ℝ) : ℂ) * helix (q.chi i) := by
    apply Complex.ext <;> simp [push,stepVector,helix,chiAcceleration,bondDrive,loadTerm,pow_two] <;> ring
  rw [split,opticalBase,radialPart,star_sub,star_mul,Complex.star_def,
    Complex.conj_ofReal,sub_mul,Complex.ofReal_mul _ (Complex.normSq _),
    Complex.normSq_eq_conj_mul_self]
  ring

def psiNext (g : C19Lattice S) (dt : ℝ) (o q : State S) (i : S) (j : Fin 3) : ℂ :=
  (2 - (dt:ℂ)^2 * (localS q i : ℂ)) * q.psi i j - o.psi i j -
    (dt:ℂ)^2 * ((2 / chi0 ^ 2 : ℝ) : ℂ) *
      standardCross (areaResponse g q i) (c3Conj (q.chi i)) j

def clockProduct (g : C19Lattice S) (dt : ℝ) (o q : State S) (i : S) : ℂ :=
  star (beat (q.psi i)) * (psiNext g dt o q i 1 * star (psiNext g dt o q i 0))

theorem clockProjection (g : C19Lattice S) (dt : ℝ) (o q : State S) (i : S) :
    (sample g i o q (push g dt o q)).clock = (clockProduct g dt o q i).arg := by
  have eq : (push g dt o q).psi i = psiNext g dt o q i := by
    funext j
    simp only [push,stepVector,psiAcceleration,psiNext]
    ring
  simp only [sample,eq,delta,beat,clockProduct]

theorem phaseSlope (z : ℂ) (h : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  obtain ⟨a,b⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  rw [← Complex.tan_arg,Real.arctan_tan a b]

/-- Both phases are resolved on the right half-plane. No prescribed
wave or clock drift. Observational use also requires nonzero clock phase. -/
theorem nativeFrequency (g : C19Lattice S) (dt : ℝ) (o q : State S) (i : S)
    (light : radialPart dt q i < (opticalBase g dt o q i).re)
    (clock : 0 < (clockProduct g dt o q i).re)
    (ticks : 0 < (clockProduct g dt o q i).im) :
    frequency (sample g i o q (push g dt o q)) =
      Real.arctan ((opticalBase g dt o q i).im /
        ((opticalBase g dt o q i).re - radialPart dt q i)) /
      Real.arctan ((clockProduct g dt o q i).im / (clockProduct g dt o q i).re) ∧
    0 < (sample g i o q (push g dt o q)).clock := by
  rw [frequency,clockProjection,phaseSlope _ clock]
  refine ⟨?_,Real.arctan_pos.mpr (div_pos ticks clock)⟩
  have h : 0 < (opticalBase g dt o q i - (radialPart dt q i : ℂ)).re := by
    simpa using sub_pos.mpr light
  simp only [sample,delta,opticalProduct,phaseSlope _ h,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,sub_zero]

/-- Holding the history, spatial terms and signal amplitude fixed, a
larger projected local load raises the positive optical phase in this band.
A net redshift must compare this change with the material beat. -/
theorem opticalSlope {a b u v : ℝ} (ab : a < b) (bu : b < u) (hv : 0 < v) :
    Real.arctan (v / (u-a)) < Real.arctan (v / (u-b)) :=
  Real.arctan_strictMono (div_lt_div_of_pos_left hv (sub_pos.mpr bu) (by linarith))

end
end LeanDarkEnergy.Station
