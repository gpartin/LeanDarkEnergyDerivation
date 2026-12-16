import LeanDarkEnergy.PopulatedSpectrum

/-!
# Spatially balanced V3.7 carrier

This module formalizes the reduced algebraic repair found in C11. A Bloch
carrier activates the reciprocal exterior-area force, so the local support
density must include the C19 symbol. The coordinate-by-coordinate theorem
deriving `chiForcePerAmplitude` from `V37Substrate.potential` remains a later
formal bridge; the full-action numerical implementation independently checks
that bridge. No cosmological interpretation is assumed.
-/

namespace LeanDarkEnergy.BalancedCarrier

open LeanDarkEnergy.V37Substrate

noncomputable section

/-- Multiplicative correction supplied by the reciprocal area bond force. -/
def spatialFactor (ell : ℝ) : ℝ := 1 + 2 * ell / chi0 ^ 2

/-- Support density for a carrier of chi amplitude `radius` and C19 symbol
`ell`. -/
def spatialPopulation (radius ell : ℝ) : ℝ :=
  3 * (chi0 ^ 2 - radius ^ 2) ^ 5 /
    (chi0 ^ 8 * spatialFactor ell)

/-- Radial force divided by the common chi amplitude.  Its three terms are
the sixth-power well, local Psi density, and reciprocal area stress. -/
def chiForcePerAmplitude (rho radius ell : ℝ) : ℝ :=
  3 * (chi0 ^ 2 - radius ^ 2) ^ 5 / chi0 ^ 8 -
    rho * spatialFactor ell

/-- Exact frequency squared of the prepared transverse Bloch carrier. -/
def carrierFrequencySq (radius rho ell : ℝ) : ℝ :=
  radius ^ 2 + rho + 2 * ell * radius ^ 2 / chi0 ^ 2

/-- The C11 density cancels the declared reduced local-plus-area chi-force
expression. -/
theorem spatial_population_force_balance (radius ell : ℝ)
    (factor_ne_zero : spatialFactor ell ≠ 0) :
    chiForcePerAmplitude (spatialPopulation radius ell) radius ell = 0 := by
  unfold chiForcePerAmplitude spatialPopulation
  field_simp [factor_ne_zero]
  ring

/-- The local (`ell = 0`) member reduces to the previously derived populated
family. -/
theorem spatial_population_at_origin (radius : ℝ) :
    spatialPopulation radius 0 =
      3 * (chi0 ^ 2 - radius ^ 2) ^ 5 / chi0 ^ 8 := by
  norm_num [spatialPopulation, spatialFactor]

/-- At nonnegative C19 symbol the spatial factor cannot vanish. -/
theorem spatial_factor_pos {ell : ℝ} (ell_nonnegative : 0 ≤ ell) :
    0 < spatialFactor ell := by
  norm_num [spatialFactor, chi0]
  positivity

theorem spatial_factor_ne_zero {ell : ℝ} (ell_nonnegative : 0 ≤ ell) :
    spatialFactor ell ≠ 0 :=
  ne_of_gt (spatial_factor_pos ell_nonnegative)

/-- The exact C19 axial symbol at `pi/2` is 12. -/
theorem c19_symbol_axial_pi_over_two :
    LeanDarkEnergy.SpectralAudit.c19Symbol (Real.pi / 2) 0 0 = 12 := by
  rw [LeanDarkEnergy.SpectralAudit.c19_symbol_axial]
  rw [Real.cos_pi_div_two]
  norm_num

/-- The corresponding reciprocal area correction is exactly `385/361`. -/
theorem spatial_factor_pi_over_two : spatialFactor 12 = (385 : ℝ) / 361 := by
  norm_num [spatialFactor, chi0]

end

end LeanDarkEnergy.BalancedCarrier
