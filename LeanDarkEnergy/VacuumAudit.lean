import LeanDarkEnergy.V37Substrate

/-!
# V3.7 vacuum and radial-well audit

The native stationary homogeneous vacuum has zero declared potential energy.
The exact factorization also records that the radial energy begins at sixth
order in an amplitude displacement from 19.  Neither theorem supplies a
positive cosmological constant.
-/

namespace LeanDarkEnergy.VacuumAudit

open BigOperators
open LeanDarkEnergy.V37Substrate

def zeroC3 : C3 := fun _ => 0

def homogeneousVacuum (Site : Type) (vacuumChi : C3) : State Site where
  psi := fun _ => zeroC3
  chi := fun _ => vacuumChi

def zeroVelocity (Site : Type) : Velocity Site where
  psiDot := fun _ => zeroC3
  chiDot := fun _ => zeroC3

theorem density_zero : density zeroC3 = 0 := by
  simp [density, zeroC3]

theorem radial_well_at_vacuum : radialWell (chi0 ^ 2) = 0 := by
  norm_num [radialWell, chi0]

theorem radial_well_displacement_factorization (delta : ℝ) :
    radialWell ((chi0 + delta) ^ 2) =
      delta ^ 6 * (delta + 38) ^ 6 / (4 * chi0 ^ 8) := by
  norm_num [radialWell, chi0]
  ring

theorem wedge_zero_right (v : C3) : wedge v zeroC3 = zeroC3 := by
  funext component
  fin_cases component <;> simp [wedge, zeroC3]

theorem difference_self (v : C3) : difference v v = zeroC3 := by
  funext component
  simp [difference, zeroC3]

theorem potential_homogeneous_vacuum_zero [Fintype Site]
    (geometry : C19Lattice Site) (vacuumChi : C3)
    (hVacuum : density vacuumChi = chi0 ^ 2) :
    potential geometry (homogeneousVacuum Site vacuumChi) = 0 := by
  simp [potential, homogeneousVacuum, hVacuum, radial_well_at_vacuum,
    density_zero, wedge_zero_right, difference_self]

theorem kinetic_zero [Fintype Site] : kinetic (zeroVelocity Site) = 0 := by
  simp [kinetic, zeroVelocity, density_zero]

theorem action_homogeneous_vacuum_zero [Fintype Site]
    (geometry : C19Lattice Site) (vacuumChi : C3)
    (hVacuum : density vacuumChi = chi0 ^ 2) :
    action geometry (homogeneousVacuum Site vacuumChi) (zeroVelocity Site) = 0 := by
  rw [action, kinetic_zero,
    potential_homogeneous_vacuum_zero geometry vacuumChi hVacuum]
  norm_num

end LeanDarkEnergy.VacuumAudit

