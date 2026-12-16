import LeanDarkEnergy.SpectralAudit
import LeanDarkEnergy.VacuumAudit

/-!
# Linearized stationary-vacuum audit

These exact identities expose the structure of the quadratic response around
the stationary vacuum with chi directed along the first internal axis.  They
do not assume a particle, cosmological background or sector projector.
-/

namespace LeanDarkEnergy.LinearizedVacuum

open LeanDarkEnergy.V37Substrate
open LeanDarkEnergy.VacuumAudit
open LeanDarkEnergy.SpectralAudit

noncomputable section

def vacuumAxis : C3
  | 0 => 19
  | _ => 0

def parallelPsi (amplitude : ℂ) : C3
  | 0 => amplitude
  | _ => 0

theorem vacuum_axis_density : density vacuumAxis = chi0 ^ 2 := by
  norm_num [density, vacuumAxis, chi0, Complex.normSq, Fin.sum_univ_succ]

theorem wedge_vacuum_axis (psi : C3) :
    wedge vacuumAxis psi = fun component =>
      match component with
      | 0 => 19 * psi 1
      | 1 => 19 * psi 2
      | _ => 0 := by
  funext component
  fin_cases component <;> simp [wedge, vacuumAxis]

theorem parallel_psi_has_zero_area (amplitude : ℂ) :
    wedge vacuumAxis (parallelPsi amplitude) = zeroC3 := by
  funext component
  fin_cases component <;> simp [wedge, vacuumAxis, parallelPsi, zeroC3]

theorem radial_well_density_perturbation (time amplitude : ℝ) :
    radialWell (chi0 ^ 2 + time * amplitude) =
      time ^ 6 * amplitude ^ 6 / (4 * chi0 ^ 8) := by
  norm_num [radialWell, chi0]
  ring

def chiSpringFrequencySq (kx ky kz : ℝ) : ℝ :=
  2 * c19Symbol kx ky kz

theorem chi_spring_frequency_origin : chiSpringFrequencySq 0 0 0 = 0 := by
  simp [chiSpringFrequencySq, c19_symbol_origin]

theorem chi_spring_frequency_axial (k : ℝ) :
    chiSpringFrequencySq k 0 0 = 24 * (1 - Real.cos k) := by
  rw [chiSpringFrequencySq, c19_symbol_axial]
  ring

end


end LeanDarkEnergy.LinearizedVacuum

