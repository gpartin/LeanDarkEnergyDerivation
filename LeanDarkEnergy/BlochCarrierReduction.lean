import LeanDarkEnergy.BalancedCarrier
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Full V3.7 reduction on a transverse C19 Bloch carrier

This module starts from the compact governing equations already obtained from
the V3.7 action.  It derives the C11 support and frequency formulas rather than
using those formulas as force laws.
-/

namespace LeanDarkEnergy.BlochCarrierReduction

open LeanDarkEnergy.V37Substrate
open LeanDarkEnergy.BalancedCarrier

noncomputable section

def standardCross (u v : C3) : C3
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | _ => u 0 * v 1 - u 1 * v 0

/-- Signed Hodge permutation from the action's `(01,02,12)` area basis to the
standard cross-vector `(12,20,01)` basis used by the compact equations. -/
def hodgeArea (a : C3) : C3
  | 0 => a 2
  | 1 => -a 1
  | _ => a 0

theorem standardCross_eq_hodgeArea_wedge (u v : C3) :
    standardCross u v = hodgeArea (wedge u v) := by
  funext component
  fin_cases component
  all_goals simp [standardCross, hodgeArea, wedge]

theorem density_hodgeArea (a : C3) : density (hodgeArea a) = density a := by
  norm_num [density, hodgeArea, Fin.sum_univ_succ]
  ring

theorem density_standardCross_eq_density_wedge (u v : C3) :
    density (standardCross u v) = density (wedge u v) := by
  rw [standardCross_eq_hodgeArea_wedge, density_hodgeArea]

def c3Scale (r : ℝ) (u : C3) : C3 :=
  fun component => (r : ℂ) * u component

def c3Conj (u : C3) : C3 :=
  fun component => starRingEnd ℂ (u component)

def axisChi (radius : ℝ) : C3
  | 0 => radius
  | _ => 0

def transversePsi (amplitude : ℝ) (phase : ℂ) : C3
  | 1 => amplitude * phase
  | _ => 0

/-- Directed C19 neighbor-difference response of a native C3 field. -/
def c19Response {Site : Type} (geometry : C19Lattice Site)
    (field : Site → C3) (site : Site) : C3 :=
  fun component => ∑ direction : C19Neighbor,
    (c19Weight direction : ℂ) *
      (field site component - field (geometry.neighbor site direction) component)

def crossAreaField {Site : Type} (state : State Site) : Site → C3 :=
  fun site => standardCross (state.chi site) (state.psi site)

def areaResponse {Site : Type} (geometry : C19Lattice Site)
    (state : State Site) (site : Site) : C3 :=
  c19Response geometry (crossAreaField state) site

def chiSpringResponse {Site : Type} (geometry : C19Lattice Site)
    (state : State Site) (site : Site) : C3 :=
  c19Response geometry state.chi site

def localS {Site : Type} (state : State Site) (site : Site) : ℝ :=
  density (state.psi site) + density (state.chi site)

def radialCoefficient {Site : Type} (state : State Site) (site : Site) : ℝ :=
  3 * (density (state.chi site) - chi0 ^ 2) ^ 5 / chi0 ^ 8

/-- Canonical compact Psi acceleration, including the reciprocal directed-area
factor of two. -/
def psiAcceleration {Site : Type} (geometry : C19Lattice Site)
    (state : State Site) (site : Site) : C3 :=
  fun component =>
    -(localS state site : ℂ) * state.psi site component -
      ((2 / chi0 ^ 2 : ℝ) : ℂ) *
        standardCross (areaResponse geometry state site)
          (c3Conj (state.chi site)) component

/-- Canonical compact chi acceleration, including the sixth-power well,
reciprocal area response, and direct full-vector C19 spring. -/
def chiAcceleration {Site : Type} (geometry : C19Lattice Site)
    (state : State Site) (site : Site) : C3 :=
  fun component =>
    -((density (state.psi site) + radialCoefficient state site : ℝ) : ℂ) *
        state.chi site component -
      ((2 / chi0 ^ 2 : ℝ) : ℂ) *
        standardCross (c3Conj (state.psi site))
          (areaResponse geometry state site) component -
      (2 : ℂ) * chiSpringResponse geometry state site component

def carrierState {Site : Type} (phase : Site → ℂ)
    (amplitude radius : ℝ) : State Site where
  psi site := transversePsi amplitude (phase site)
  chi _ := axisChi radius

def phaseC19Response {Site : Type} (geometry : C19Lattice Site)
    (phase : Site → ℂ) (site : Site) : ℂ :=
  ∑ direction : C19Neighbor,
    (c19Weight direction : ℂ) *
      (phase site - phase (geometry.neighbor site direction))

/-- Unit complex multiplier for an axial Bloch phase across one C19 bond. -/
def axialPhaseMultiplier (k : ℝ) (direction : C19Neighbor) : ℂ :=
  (Real.cos (k * c19Coord 0 direction) : ℂ) +
    (Real.sin (k * c19Coord 0 direction) : ℂ) * Complex.I

def axialMultiplierSymbol (k : ℝ) : ℂ :=
  ∑ direction : C19Neighbor,
    (c19Weight direction : ℂ) * (1 - axialPhaseMultiplier k direction)

/-- The actual directed C19 multiplier sum is the real C19 Fourier symbol.
This proves that both face and edge bonds contribute to an axial carrier. -/
theorem axial_multiplier_symbol_eq_c19 (k : ℝ) :
    axialMultiplierSymbol k =
      (LeanDarkEnergy.SpectralAudit.c19Symbol k 0 0 : ℂ) := by
  unfold axialMultiplierSymbol axialPhaseMultiplier
  norm_num [Fin.sum_univ_succ, c19Weight, c19Coord,
    LeanDarkEnergy.SpectralAudit.c19Symbol,
    LeanDarkEnergy.SpectralAudit.faceSymbol,
    LeanDarkEnergy.SpectralAudit.edgeSymbol,
    Real.cos_neg, Real.sin_neg]
  ring

theorem phase_c19_eigen_of_axial_bloch {Site : Type}
    (geometry : C19Lattice Site) (phase : Site → ℂ) (k : ℝ) (site : Site)
    (neighbor_phase : ∀ direction,
      phase (geometry.neighbor site direction) =
        axialPhaseMultiplier k direction * phase site) :
    phaseC19Response geometry phase site =
      (LeanDarkEnergy.SpectralAudit.c19Symbol k 0 0 : ℂ) * phase site := by
  unfold phaseC19Response
  simp_rw [neighbor_phase]
  rw [show (∑ direction : C19Neighbor,
      (c19Weight direction : ℂ) *
        (phase site - axialPhaseMultiplier k direction * phase site)) =
      axialMultiplierSymbol k * phase site by
    unfold axialMultiplierSymbol
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro direction _
    ring]
  rw [axial_multiplier_symbol_eq_c19]

theorem phase_c19_eigen_axial_pi_over_two {Site : Type}
    (geometry : C19Lattice Site) (phase : Site → ℂ) (site : Site)
    (neighbor_phase : ∀ direction,
      phase (geometry.neighbor site direction) =
        axialPhaseMultiplier (Real.pi / 2) direction * phase site) :
    phaseC19Response geometry phase site = (12 : ℂ) * phase site := by
  rw [phase_c19_eigen_of_axial_bloch geometry phase (Real.pi / 2) site
    neighbor_phase]
  rw [LeanDarkEnergy.BalancedCarrier.c19_symbol_axial_pi_over_two]
  norm_num

abbrev IntegerCubicSite := Fin 3 → ℤ

def integerC19Neighbor (site : IntegerCubicSite)
    (direction : C19Neighbor) : IntegerCubicSite :=
  fun axis => site axis + c19Coord axis direction

theorem integer_c19_neighbor_reverse (site : IntegerCubicSite)
    (direction : C19Neighbor) :
    integerC19Neighbor (integerC19Neighbor site direction)
      (c19Reverse direction) = site := by
  funext axis
  simp [integerC19Neighbor, c19_reverse_coord]

def integerC19Geometry : C19Lattice IntegerCubicSite where
  neighbor := integerC19Neighbor
  neighbor_reverse := integer_c19_neighbor_reverse

/-- Exact axial Bloch character on the infinite cubic lattice. -/
def axialBlochPhase (k : ℝ) (site : IntegerCubicSite) : ℂ :=
  Complex.exp (((k * (site 0 : ℝ) : ℝ) : ℂ) * Complex.I)

theorem axial_bloch_phase_unit (k : ℝ) (site : IntegerCubicSite) :
    Complex.normSq (axialBlochPhase k site) = 1 := by
  unfold axialBlochPhase
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem axial_bloch_neighbor (k : ℝ) (site : IntegerCubicSite)
    (direction : C19Neighbor) :
    axialBlochPhase k (integerC19Geometry.neighbor site direction) =
      axialPhaseMultiplier k direction * axialBlochPhase k site := by
  unfold axialBlochPhase integerC19Geometry integerC19Neighbor
  rw [show (((k * ((site 0 + c19Coord 0 direction : ℤ) : ℝ) : ℝ) : ℂ) *
      Complex.I) =
      (((k * (c19Coord 0 direction : ℤ) : ℝ) : ℂ) * Complex.I) +
        (((k * (site 0 : ℝ) : ℝ) : ℂ) * Complex.I) by
    push_cast
    ring]
  rw [Complex.exp_add, Complex.exp_ofReal_mul_I]
  unfold axialPhaseMultiplier
  ring

theorem axial_bloch_phase_c19_eigen (k : ℝ) (site : IntegerCubicSite) :
    phaseC19Response integerC19Geometry (axialBlochPhase k) site =
      (LeanDarkEnergy.SpectralAudit.c19Symbol k 0 0 : ℂ) *
        axialBlochPhase k site :=
  phase_c19_eigen_of_axial_bloch integerC19Geometry (axialBlochPhase k) k site
    (axial_bloch_neighbor k site)

theorem density_axisChi (radius : ℝ) : density (axisChi radius) = radius ^ 2 := by
  norm_num [density, axisChi, Fin.sum_univ_succ, Complex.normSq]
  ring

theorem density_transversePsi (amplitude : ℝ) (phase : ℂ)
    (phase_unit : Complex.normSq phase = 1) :
    density (transversePsi amplitude phase) = amplitude ^ 2 := by
  norm_num [density, transversePsi, Fin.sum_univ_succ]
  rw [phase_unit]
  ring

theorem cross_carrier (amplitude radius : ℝ) (phase : ℂ) :
    standardCross (axisChi radius) (transversePsi amplitude phase) =
      fun component => if component = 2 then (radius * amplitude : ℝ) * phase else 0 := by
  funext component
  fin_cases component
  all_goals simp [standardCross, axisChi, transversePsi]
  all_goals ring

theorem carrier_chi_spring_zero {Site : Type} (geometry : C19Lattice Site)
    (phase : Site → ℂ) (amplitude radius : ℝ) (site : Site) :
    chiSpringResponse geometry (carrierState phase amplitude radius) site =
      fun _ => 0 := by
  funext component
  unfold chiSpringResponse c19Response carrierState
  apply Finset.sum_eq_zero
  intro direction _
  simp [axisChi]

theorem carrier_area_response {Site : Type} (geometry : C19Lattice Site)
    (phase : Site → ℂ) (amplitude radius ell : ℝ) (site : Site)
    (phase_eigen : phaseC19Response geometry phase site = (ell : ℂ) * phase site) :
    areaResponse geometry (carrierState phase amplitude radius) site =
      c3Scale ell
        (standardCross (axisChi radius) (transversePsi amplitude (phase site))) := by
  funext component
  fin_cases component
  · simp [areaResponse, c19Response, crossAreaField, carrierState,
      standardCross, axisChi, transversePsi, c3Scale]
  · simp [areaResponse, c19Response, crossAreaField, carrierState,
      standardCross, axisChi, transversePsi, c3Scale]
  · simp only [areaResponse, c19Response, crossAreaField, carrierState,
      standardCross, axisChi, transversePsi, c3Scale]
    simp only [zero_mul, sub_zero]
    change (∑ direction : C19Neighbor,
        (c19Weight direction : ℂ) *
          ((radius : ℂ) * ((amplitude : ℂ) * phase site) -
            (radius : ℂ) * ((amplitude : ℂ) *
              phase (geometry.neighbor site direction)))) =
      (ell : ℂ) * ((radius : ℂ) * ((amplitude : ℂ) * phase site))
    rw [show (∑ direction : C19Neighbor,
        (c19Weight direction : ℂ) *
          ((radius : ℂ) * ((amplitude : ℂ) * phase site) -
            (radius : ℂ) * ((amplitude : ℂ) *
              phase (geometry.neighbor site direction)))) =
        (radius : ℂ) * (amplitude : ℂ) *
          phaseC19Response geometry phase site by
      unfold phaseC19Response
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro direction _
      ring]
    rw [phase_eigen]
    ring

/-- The conjugated carrier phase cancels exactly in the reciprocal chi force.
This is the step that would fail if the governing equation omitted its
componentwise conjugation. -/
theorem conjugate_cross_area_on_carrier
    (amplitude radius ell : ℝ) (phase : ℂ)
    (phase_unit : Complex.normSq phase = 1) :
    standardCross (c3Conj (transversePsi amplitude phase))
        (c3Scale ell (standardCross (axisChi radius)
          (transversePsi amplitude phase))) =
      c3Scale (ell * amplitude ^ 2) (axisChi radius) := by
  have phase_conj_mul : starRingEnd ℂ phase * phase = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, phase_unit]
    norm_num
  have cancel_phase (a b c : ℂ) :
      a * starRingEnd ℂ phase * b * c * phase = a * b * c := by
    calc
      a * starRingEnd ℂ phase * b * c * phase =
          a * b * c * (starRingEnd ℂ phase * phase) := by ring
      _ = a * b * c := by rw [phase_conj_mul]; ring
  funext component
  fin_cases component
  · simp [standardCross, axisChi, transversePsi, c3Scale, c3Conj, map_mul]
    convert cancel_phase amplitude ell (radius * amplitude) using 1 <;> ring
  · simp [standardCross, axisChi, transversePsi, c3Scale, c3Conj]
  · simp [standardCross, axisChi, transversePsi, c3Scale, c3Conj]

theorem psi_acceleration_on_carrier {Site : Type}
    (geometry : C19Lattice Site) (phase : Site → ℂ)
    (amplitude radius ell : ℝ) (site : Site)
    (phase_unit : Complex.normSq (phase site) = 1)
    (phase_eigen : phaseC19Response geometry phase site = (ell : ℂ) * phase site) :
    psiAcceleration geometry (carrierState phase amplitude radius) site =
      c3Scale (-(carrierFrequencySq radius (amplitude ^ 2) ell))
        (transversePsi amplitude (phase site)) := by
  have harea := carrier_area_response geometry phase amplitude radius ell
    site phase_eigen
  funext component
  unfold psiAcceleration localS
  rw [harea]
  simp only [carrierState]
  rw [density_transversePsi amplitude (phase site) phase_unit, density_axisChi]
  fin_cases component
  all_goals simp [standardCross, axisChi, transversePsi, c3Scale, c3Conj,
    carrierFrequencySq]
  all_goals ring

theorem chi_acceleration_on_carrier {Site : Type}
    (geometry : C19Lattice Site) (phase : Site → ℂ)
    (amplitude radius ell : ℝ) (site : Site)
    (phase_unit : Complex.normSq (phase site) = 1)
    (phase_eigen : phaseC19Response geometry phase site = (ell : ℂ) * phase site) :
    chiAcceleration geometry (carrierState phase amplitude radius) site =
      c3Scale (chiForcePerAmplitude (amplitude ^ 2) radius ell)
        (axisChi radius) := by
  have harea := carrier_area_response geometry phase amplitude radius ell
    site phase_eigen
  have hspring := carrier_chi_spring_zero geometry phase amplitude radius site
  have hcross := conjugate_cross_area_on_carrier amplitude radius ell
    (phase site) phase_unit
  funext component
  unfold chiAcceleration radialCoefficient
  rw [harea, hspring]
  simp only [carrierState]
  rw [hcross]
  rw [density_transversePsi amplitude (phase site) phase_unit, density_axisChi]
  fin_cases component
  all_goals simp [axisChi, c3Scale, chiForcePerAmplitude]
  all_goals norm_num [chi0, spatialFactor]
  all_goals ring

theorem carrier_chi_stationary_at_spatial_population {Site : Type}
    (geometry : C19Lattice Site) (phase : Site → ℂ)
    (amplitude radius ell : ℝ) (site : Site)
    (phase_unit : Complex.normSq (phase site) = 1)
    (phase_eigen : phaseC19Response geometry phase site = (ell : ℂ) * phase site)
    (factor_ne_zero : spatialFactor ell ≠ 0)
    (amplitude_balance : amplitude ^ 2 = spatialPopulation radius ell) :
    chiAcceleration geometry (carrierState phase amplitude radius) site =
      fun _ => 0 := by
  rw [chi_acceleration_on_carrier geometry phase amplitude radius ell site
    phase_unit phase_eigen]
  rw [amplitude_balance,
    spatial_population_force_balance radius ell factor_ne_zero]
  funext component
  simp [c3Scale]

theorem spatial_population_nonnegative {radius ell : ℝ}
    (radius_sq_le : radius ^ 2 ≤ chi0 ^ 2) (ell_nonnegative : 0 ≤ ell) :
    0 ≤ spatialPopulation radius ell := by
  have hbase : 0 ≤ chi0 ^ 2 - radius ^ 2 := sub_nonneg.mpr radius_sq_le
  have hfactor : 0 < spatialFactor ell := spatial_factor_pos ell_nonnegative
  unfold spatialPopulation
  positivity

theorem exists_amplitude_for_spatial_population {radius ell : ℝ}
    (radius_sq_le : radius ^ 2 ≤ chi0 ^ 2) (ell_nonnegative : 0 ≤ ell) :
    ∃ amplitude : ℝ, 0 ≤ amplitude ∧
      amplitude ^ 2 = spatialPopulation radius ell := by
  refine ⟨Real.sqrt (spatialPopulation radius ell), Real.sqrt_nonneg _, ?_⟩
  exact Real.sq_sqrt
    (spatial_population_nonnegative radius_sq_le ell_nonnegative)

end

end LeanDarkEnergy.BlochCarrierReduction
