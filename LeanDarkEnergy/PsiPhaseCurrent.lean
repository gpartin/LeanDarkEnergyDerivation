import LeanDarkEnergy.EnergyTransfer
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Native Psi phase current for the V3.7 action

This module derives the phase-current algebra before any carrier or Bloch
reduction.  The V3.7 action enumerates both orientations of every C19 bond;
the reciprocal-pair theorem below therefore carries the complete factor of
two.  The final continuity theorem is the exact centered-update Noether row.
-/

namespace LeanDarkEnergy.PsiPhaseCurrent

open LeanDarkEnergy.V37Substrate
open LeanDarkEnergy.GeometryAudit
open LeanDarkEnergy.EnergyTransfer

noncomputable section

/-- Imaginary Hermitian pairing.  For a continuous trajectory this gives the
site phase charge `Im(conj(psi) * psiDot)`. -/
def imagPair (u v : C3) : ℝ :=
  ∑ component, (starRingEnd ℂ (u component) * v component).im

def phaseDirection (u : C3) : C3 :=
  fun component => Complex.I * u component

def c3Line (u direction : C3) (eps : ℝ) : C3 :=
  fun component => u component + (eps : ℂ) * direction component

def phaseLine (u : C3) (eps : ℝ) : C3 :=
  c3Line u (phaseDirection u) eps

def areaBondEnergy (weight : ℝ) (areaI areaJ : C3) : ℝ :=
  weight / (2 * chi0 ^ 2) * density (difference areaI areaJ)

/-- Inflow to endpoint `i` from `j`.  The factor two is the contribution of
the two directed copies of the same physical C19 bond. -/
def phaseInflow (weight : ℝ) (areaI areaJ : C3) : ℝ :=
  2 * weight / chi0 ^ 2 * imagPair areaI areaJ

def secondDifferenceC3 (previous current next : C3) : C3 :=
  fun component => next component - 2 * current component + previous component

/-- The unnormalized numerator of the variational-integrator phase charge
carried by one time link.  Dividing by the nonzero time step gives the
normalization used by the numerical diagnostics. -/
def phaseChargeLink (left right : C3) : ℝ := imagPair left right

def phaseChargeHalfStep (dt : ℝ) (left right : C3) : ℝ :=
  phaseChargeLink left right / dt

def area (chi psi : C3) : C3 := wedge chi psi

def phaseInflowAt {Site : Type} (geometry : C19Lattice Site)
    (state : State Site) (site : Site) : ℝ :=
  ∑ direction : C19Neighbor,
    phaseInflow (c19Weight direction)
      (area (state.chi site) (state.psi site))
      (area (state.chi (geometry.neighbor site direction))
        (state.psi (geometry.neighbor site direction)))

def incidentAreaPhaseEnergy {Site : Type} (geometry : C19Lattice Site)
    (state : State Site) (site : Site) (eps : ℝ) : ℝ :=
  let areaI := area (state.chi site) (state.psi site)
  ∑ direction : C19Neighbor,
    let areaJ := area (state.chi (geometry.neighbor site direction))
      (state.psi (geometry.neighbor site direction))
    areaBondEnergy (c19Weight direction) (phaseLine areaI eps) areaJ +
      areaBondEnergy (c19Weight direction) areaJ (phaseLine areaI eps)

theorem imagPair_self (u : C3) : imagPair u u = 0 := by
  unfold imagPair
  apply Finset.sum_eq_zero
  intro component _
  simp [Complex.mul_im]
  ring

theorem imagPair_add_right (u v z : C3) :
    imagPair u (fun component => v component + z component) =
      imagPair u v + imagPair u z := by
  unfold imagPair
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro component _
  simp [Complex.mul_im]
  ring

theorem imagPair_scale_right (a : ℝ) (u v : C3) :
    imagPair u (fun component => (a : ℂ) * v component) =
      a * imagPair u v := by
  unfold imagPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro component _
  simp
  ring

theorem imagPair_swap (u v : C3) : imagPair v u = -imagPair u v := by
  unfold imagPair
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro component _
  simp [Complex.mul_im]
  ring

theorem phase_inflow_antisymmetric (weight : ℝ) (areaI areaJ : C3) :
    phaseInflow weight areaJ areaI = -phaseInflow weight areaI areaJ := by
  rw [phaseInflow, phaseInflow, imagPair_swap]
  ring

/-- Exact centered kinematics: the change of half-step phase charge equals
the phase projection of the centered second difference. -/
theorem phase_charge_link_difference (previous current next : C3) :
    phaseChargeLink current next - phaseChargeLink previous current =
      imagPair current (secondDifferenceC3 previous current next) := by
  rw [phaseChargeLink, phaseChargeLink, imagPair_swap current previous]
  unfold secondDifferenceC3
  rw [show (fun component =>
      next component - 2 * current component + previous component) =
      (fun component => next component +
        ((-2 : ℝ) : ℂ) * current component + previous component) by
      funext component
      push_cast
      ring]
  rw [imagPair_add_right]
  rw [imagPair_add_right]
  rw [imagPair_scale_right]
  rw [imagPair_self]
  ring

/-- One directed area-energy copy contributes half of the physical bond
torque. -/
theorem area_bond_phase_variation (weight : ℝ) (areaI areaJ : C3) :
    HasDerivAt (fun eps : ℝ => areaBondEnergy weight (phaseLine areaI eps) areaJ)
      (-weight / chi0 ^ 2 * imagPair areaI areaJ) 0 := by
  have exact_line (eps : ℝ) :
      density (difference (phaseLine areaI eps) areaJ) =
        density (difference areaI areaJ) -
          2 * eps * imagPair areaI areaJ + eps ^ 2 * density areaI := by
    unfold density difference phaseLine c3Line phaseDirection imagPair
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro component _
    simp [Complex.normSq, Complex.mul_re, Complex.mul_im]
    ring
  have polynomial :
      (fun eps : ℝ => areaBondEnergy weight (phaseLine areaI eps) areaJ) =
      (fun eps : ℝ => weight / (2 * chi0 ^ 2) *
        (density (difference areaI areaJ) -
          2 * eps * imagPair areaI areaJ + eps ^ 2 * density areaI)) := by
    funext eps
    rw [areaBondEnergy, exact_line]
  rw [polynomial]
  have h0 := hasDerivAt_const (𝕜 := ℝ) (x := 0)
    (density (difference areaI areaJ))
  have h1 := (hasDerivAt_id (0 : ℝ)).const_mul
    (-2 * imagPair areaI areaJ)
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (density areaI)
  have h := ((h0.add h1).add h2).const_mul
    (weight / (2 * chi0 ^ 2))
  convert h using 1
  · funext eps
    simp only [Pi.add_apply, id_eq]
    ring
  · ring

/-- Both directed copies of one physical bond give the full torque, equal to
minus the declared inflow. -/
theorem reciprocal_pair_phase_variation (weight : ℝ) (areaI areaJ : C3) :
    HasDerivAt (fun eps : ℝ =>
      areaBondEnergy weight (phaseLine areaI eps) areaJ +
      areaBondEnergy weight areaJ (phaseLine areaI eps))
      (-phaseInflow weight areaI areaJ) 0 := by
  have first := area_bond_phase_variation weight areaI areaJ
  have second :
      HasDerivAt (fun eps : ℝ =>
        areaBondEnergy weight areaJ (phaseLine areaI eps))
        (-weight / chi0 ^ 2 * imagPair areaI areaJ) 0 := by
    have h := area_bond_phase_variation weight areaI areaJ
    convert h using 1
    funext eps
    unfold areaBondEnergy
    rw [show density (difference (phaseLine areaI eps) areaJ) =
      density (difference areaJ (phaseLine areaI eps)) by
        unfold density difference
        apply Finset.sum_congr rfl
        intro component _
        rw [show phaseLine areaI eps component - areaJ component =
          -(areaJ component - phaseLine areaI eps component) by ring,
          Complex.normSq_neg]]
  convert first.add second using 1
  · simp [phaseInflow]
    ring

/-- The complete incident area energy produces exactly minus the C19 phase
inflow.  This is the local action derivative, including both directed bond
orientations, before any carrier reduction. -/
theorem incident_area_phase_variation {Site : Type}
    (geometry : C19Lattice Site) (state : State Site) (site : Site) :
    HasDerivAt (incidentAreaPhaseEnergy geometry state site)
      (-phaseInflowAt geometry state site) 0 := by
  unfold incidentAreaPhaseEnergy phaseInflowAt
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun direction _ =>
    reciprocal_pair_phase_variation (c19Weight direction)
      (area (state.chi site) (state.psi site))
      (area (state.chi (geometry.neighbor site direction))
        (state.psi (geometry.neighbor site direction)))) using 1
  simp only [Finset.sum_neg_distrib]

/-- The global infinitesimal phase direction changes neither endpoint density
nor an exterior-area bond to first order. -/
theorem area_bond_global_phase_invariant (weight : ℝ) (areaI areaJ : C3) :
    HasDerivAt (fun eps : ℝ =>
      areaBondEnergy weight (phaseLine areaI eps) (phaseLine areaJ eps)) 0 0 := by
  have exact_scale (eps : ℝ) :
      density (difference (phaseLine areaI eps) (phaseLine areaJ eps)) =
        (1 + eps ^ 2) * density (difference areaI areaJ) := by
    unfold density difference phaseLine c3Line phaseDirection
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro component _
    simp [Complex.normSq, Complex.mul_re, Complex.mul_im]
    ring
  have polynomial :
      (fun eps : ℝ =>
        areaBondEnergy weight (phaseLine areaI eps) (phaseLine areaJ eps)) =
      (fun eps : ℝ => weight / (2 * chi0 ^ 2) *
        ((1 + eps ^ 2) * density (difference areaI areaJ))) := by
    funext eps
    rw [areaBondEnergy, exact_scale]
  rw [polynomial]
  convert (((hasDerivAt_const (𝕜 := ℝ) (x := 0) (1 : ℝ)).add
    (hasDerivAt_pow 2 (0 : ℝ))).mul_const
      (density (difference areaI areaJ))).const_mul
      (weight / (2 * chi0 ^ 2)) using 1
  · ring

/-- A site density is invariant to first order under its native phase
direction. -/
theorem density_global_phase_invariant (u : C3) :
    HasDerivAt (fun eps : ℝ => density (phaseLine u eps)) 0 0 := by
  have exact_scale (eps : ℝ) :
      density (phaseLine u eps) = (1 + eps ^ 2) * density u := by
    unfold density phaseLine c3Line phaseDirection
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro component _
    simp [Complex.normSq, Complex.mul_re, Complex.mul_im]
    ring
  have polynomial :
      (fun eps : ℝ => density (phaseLine u eps)) =
      (fun eps : ℝ => (1 + eps ^ 2) * density u) := by
    funext eps
    rw [exact_scale]
  rw [polynomial]
  convert ((hasDerivAt_const (𝕜 := ℝ) (x := 0) (1 : ℝ)).add
    (hasDerivAt_pow 2 (0 : ℝ))).mul_const (density u) using 1
  · ring

theorem wedge_phase_line (chi psi : C3) (eps : ℝ) :
    wedge chi (phaseLine psi eps) = phaseLine (wedge chi psi) eps := by
  funext component
  fin_cases component
  all_goals simp [wedge, phaseLine, c3Line, phaseDirection]
  all_goals ring

def globalPsiPhaseStateLine {Site : Type} (state : State Site) (eps : ℝ) : State Site where
  psi site := phaseLine (state.psi site) eps
  chi := state.chi

/-- The complete V3.7 potential is invariant to first order under one common
global Psi phase rotation.  No background or field equation is assumed. -/
theorem potential_global_psi_phase_invariant {Site : Type} [Fintype Site]
    (geometry : C19Lattice Site) (state : State Site) :
    HasDerivAt (fun eps : ℝ =>
      potential geometry (globalPsiPhaseStateLine state eps)) 0 0 := by
  have localDerivative (site : Site) :
      HasDerivAt (fun eps : ℝ =>
        radialWell (density (state.chi site)) +
          density (state.chi site) *
            density (phaseLine (state.psi site) eps) / 2 +
          density (phaseLine (state.psi site) eps) ^ 2 / 4) 0 0 := by
    have hconst := hasDerivAt_const (𝕜 := ℝ) (x := 0)
      (radialWell (density (state.chi site)))
    have hrho := density_global_phase_invariant (state.psi site)
    have hmixed := (HasDerivAt.const_mul
      (density (state.chi site)) hrho).div_const 2
    have hself := (hrho.pow 2).div_const 4
    convert (hconst.add hmixed).add hself using 1
    ring
  have localSum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun site _ => localDerivative site)
  have areaDerivative (edge : C19Edge Site) :
      HasDerivAt (fun eps : ℝ =>
        c19Weight edge.2 / (2 * chi0 ^ 2) * density
          (difference
            (wedge (state.chi edge.1)
              (phaseLine (state.psi edge.1) eps))
            (wedge (state.chi (geometry.neighbor edge.1 edge.2))
              (phaseLine (state.psi (geometry.neighbor edge.1 edge.2)) eps)))) 0 0 := by
    convert area_bond_global_phase_invariant (c19Weight edge.2)
      (wedge (state.chi edge.1) (state.psi edge.1))
      (wedge (state.chi (geometry.neighbor edge.1 edge.2))
        (state.psi (geometry.neighbor edge.1 edge.2))) using 1
    funext eps
    simp only [areaBondEnergy]
    rw [wedge_phase_line, wedge_phase_line]
  have areaSum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun edge _ => areaDerivative edge)
  have springDerivative :
      HasDerivAt (fun _eps : ℝ =>
        ∑ edge : C19Edge Site, c19Weight edge.2 / 2 * density
          (difference (state.chi edge.1)
            (state.chi (geometry.neighbor edge.1 edge.2)))) 0 0 :=
    hasDerivAt_const (𝕜 := ℝ) (x := 0) _
  convert (localSum.add areaSum).add springDerivative using 1
  · funext eps
    rfl
  · simp

/-- Exact local discrete continuity equation.  `projectedEuler` is precisely
the site-local Psi phase row of the already-proved centered Euler equation. -/
theorem local_centered_phase_continuity
    (dt : ℝ) (previous current next : C3) (netInflow : ℝ)
    (projectedEuler :
      imagPair current (secondDifferenceC3 previous current next) =
        dt ^ 2 * netInflow) :
    phaseChargeLink current next - phaseChargeLink previous current =
      dt ^ 2 * netInflow := by
  rw [phase_charge_link_difference, projectedEuler]

/-- Closed-lattice phase inflow vanishes solely by reverse-bond
antisymmetry. -/
theorem closed_lattice_total_phase_inflow_zero {Site : Type} [Fintype Site]
    (geometry : C19Lattice Site) (area : Site → C3) :
    ∑ edge : C19Edge Site,
      phaseInflow (c19Weight edge.2) (area edge.1)
        (area (geometry.neighbor edge.1 edge.2)) = 0 := by
  apply closed_lattice_total_current_zero geometry
  intro edge
  rcases edge with ⟨site, direction⟩
  change phaseInflow (c19Weight (c19Reverse direction))
      (area (geometry.neighbor site direction))
      (area (geometry.neighbor (geometry.neighbor site direction)
        (c19Reverse direction))) =
    -phaseInflow (c19Weight direction) (area site)
      (area (geometry.neighbor site direction))
  rw [c19_reverse_weight, geometry.neighbor_reverse]
  exact phase_inflow_antisymmetric (c19Weight direction)
    (area site) (area (geometry.neighbor site direction))

theorem phase_inflow_at_sum_zero {Site : Type} [Fintype Site]
    (geometry : C19Lattice Site) (state : State Site) :
    ∑ site, phaseInflowAt geometry state site = 0 := by
  rw [show (∑ site, phaseInflowAt geometry state site) =
      ∑ edge : C19Edge Site,
        phaseInflow (c19Weight edge.2)
          (area (state.chi edge.1) (state.psi edge.1))
          (area (state.chi (geometry.neighbor edge.1 edge.2))
            (state.psi (geometry.neighbor edge.1 edge.2))) by
    unfold phaseInflowAt
    rw [← Finset.sum_product' Finset.univ Finset.univ]
    rw [Finset.univ_product_univ]]
  exact closed_lattice_total_phase_inflow_zero geometry
    (fun site => area (state.chi site) (state.psi site))

/-- Summed local centered continuity gives exact conservation of the native
half-step phase charge on every finite closed C19 lattice. -/
theorem global_centered_phase_charge_conserved {Site : Type} [Fintype Site]
    (geometry : C19Lattice Site) (previous current next : State Site)
    (dt : ℝ)
    (localContinuity : ∀ site,
      phaseChargeLink (current.psi site) (next.psi site) -
          phaseChargeLink (previous.psi site) (current.psi site) =
        dt ^ 2 * phaseInflowAt geometry current site) :
    (∑ site, phaseChargeLink (current.psi site) (next.psi site)) =
      ∑ site, phaseChargeLink (previous.psi site) (current.psi site) := by
  have summed := congrArg (fun f : Site → ℝ => ∑ site, f site)
    (funext localContinuity)
  simp only [Finset.sum_sub_distrib] at summed
  rw [← Finset.mul_sum, phase_inflow_at_sum_zero geometry current,
    mul_zero] at summed
  linarith

/-- The conventionally normalized half-step charge is also exactly conserved.
The nonzero-step hypothesis is the only additional requirement introduced by
the `1 / dt` normalization. -/
theorem global_centered_phase_charge_half_step_conserved
    {Site : Type} [Fintype Site]
    (geometry : C19Lattice Site) (previous current next : State Site)
    (dt : ℝ) (_hdt : dt ≠ 0)
    (localContinuity : ∀ site,
      phaseChargeLink (current.psi site) (next.psi site) -
          phaseChargeLink (previous.psi site) (current.psi site) =
        dt ^ 2 * phaseInflowAt geometry current site) :
    (∑ site, phaseChargeHalfStep dt (current.psi site) (next.psi site)) =
      ∑ site, phaseChargeHalfStep dt (previous.psi site) (current.psi site) := by
  have h := global_centered_phase_charge_conserved geometry previous current next dt
    localContinuity
  unfold phaseChargeHalfStep
  rw [← Finset.sum_div, ← Finset.sum_div, h]

end

end LeanDarkEnergy.PsiPhaseCurrent
