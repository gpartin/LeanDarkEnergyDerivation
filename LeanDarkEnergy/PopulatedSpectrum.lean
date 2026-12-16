import LeanDarkEnergy.LinearizedVacuum

/-!
# Populated homogeneous-background spectrum

This module records exact scalar entries of the full action Hessian on the
aligned homogeneous running family used by LeanEinstein Stage 1.  The matrix
eigenvalue and timestep-refinement audit is reproducible from
`experiments/v37_populated_family_scan.py`.

Nothing here identifies a mode with matter, dark energy or cosmic expansion.
-/

namespace LeanDarkEnergy.PopulatedSpectrum

open LeanDarkEnergy.V37Substrate

noncomputable section

def population (x : ℝ) : ℝ :=
  3 * chi0 ^ 2 * (1 - x ^ 2) ^ 5

def chiAmplitude (x : ℝ) : ℝ := chi0 * x

def radialForcePerAmplitude (amplitude : ℝ) : ℝ :=
  3 * (amplitude ^ 2 - chi0 ^ 2) ^ 5 / chi0 ^ 8

def radialForceSlope (amplitude : ℝ) : ℝ :=
  15 * (amplitude ^ 2 - chi0 ^ 2) ^ 4 / chi0 ^ 8

def psiRateSq (x : ℝ) : ℝ := chiAmplitude x ^ 2 + population x

def chiRateSq (x : ℝ) : ℝ :=
  population x + radialForcePerAmplitude (chiAmplitude x)

/-- The stationary-chi Stage-1 family satisfies its exact local balance. -/
theorem stage1_chi_rate_zero (x : ℝ) : chiRateSq x = 0 := by
  norm_num [chiRateSq, population, radialForcePerAmplitude, chiAmplitude, chi0]
  ring

theorem population_nonnegative {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    0 ≤ population x := by
  have hsquare : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) lo]
  have : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr hsquare
  unfold population
  positivity

/-! The phase-zero Hessian depends on spatial momentum only through the sum
of the face and edge C19 symbols.  `ell` below is that total symbol. -/

def transversePsiStiffness (x ell : ℝ) : ℝ :=
  psiRateSq x + 2 * ell * chiAmplitude x ^ 2 / chi0 ^ 2

def transverseChiStiffness (x ell : ℝ) : ℝ :=
  chiRateSq x + 2 * ell + 2 * ell * population x / chi0 ^ 2

def transverseCoupling (x ell : ℝ) : ℝ :=
  -2 * ell * chiAmplitude x * Real.sqrt (population x) / chi0 ^ 2

def psiRadialStiffness (x : ℝ) : ℝ := psiRateSq x + 2 * population x

def chiRadialStiffness (x ell : ℝ) : ℝ :=
  chiRateSq x + 2 * chiAmplitude x ^ 2 *
    radialForceSlope (chiAmplitude x) + 2 * ell

def radialCoupling (x : ℝ) : ℝ :=
  2 * chiAmplitude x * Real.sqrt (population x)

/-- The numerical growth example has a radial Psi stiffness above the
centered-update scalar stability ceiling at `dt = 1/19`.  This exact
inequality is a diagnosis of the timestep, not a physical clumping theorem. -/
theorem radial_stiffness_exceeds_dt19_ceiling :
    4 * chi0 ^ 2 < psiRadialStiffness (19 / 50 : ℝ) := by
  norm_num [psiRadialStiffness, psiRateSq, population, chiAmplitude, chi0]

/-- Halving the timestep raises that same scalar ceiling above this entry.
The full coupled refinement result remains a numerical result, not this scalar
inequality alone. -/
theorem radial_stiffness_below_dt38_ceiling :
    psiRadialStiffness (19 / 50 : ℝ) < 4 * (38 : ℝ) ^ 2 := by
  norm_num [psiRadialStiffness, psiRateSq, population, chiAmplitude, chi0]

end

end LeanDarkEnergy.PopulatedSpectrum
