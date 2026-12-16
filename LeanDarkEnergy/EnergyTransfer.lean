import LeanDarkEnergy.GeometryAudit
import Mathlib.Tactic.Linarith

/-!
# V3.7 bond-energy transfer primitives

These definitions are the antisymmetric continuous-time power currents for
the two directed C19 bond energies.  They are derived from the unchanged
action.  Region-sum and discrete-time convergence theorems remain later D03
work.
-/

namespace LeanDarkEnergy.EnergyTransfer

open LeanDarkEnergy.V37Substrate
open LeanDarkEnergy.GeometryAudit

noncomputable section

def c3Add (u v : C3) : C3 := fun component => u component + v component

def realPair (u v : C3) : ℝ :=
  ∑ component, (starRingEnd ℂ (u component) * v component).re

/-- Outward power current assigned to the direct chi spring from endpoint i
to endpoint j. -/
def chiBondCurrent (weight : ℝ) (chiI chiJ chiDotI chiDotJ : C3) : ℝ :=
  -weight * realPair (difference chiI chiJ) (c3Add chiDotI chiDotJ)

/-- Outward power current assigned to the exterior-area spring. The area and
area-rate composites are passed explicitly so this definition does not add a
native field. -/
def areaBondCurrent (weight : ℝ) (areaI areaJ areaDotI areaDotJ : C3) : ℝ :=
  -weight / chi0 ^ 2 *
    realPair (difference areaI areaJ) (c3Add areaDotI areaDotJ)

theorem difference_swap (u v : C3) :
    difference v u = fun component => -difference u v component := by
  funext component
  simp [difference]

theorem realPair_neg_left (u v : C3) :
    realPair (fun component => -u component) v = -realPair u v := by
  unfold realPair
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro component _
  simp

theorem chi_bond_current_antisymmetric (weight : ℝ)
    (chiI chiJ chiDotI chiDotJ : C3) :
    chiBondCurrent weight chiJ chiI chiDotJ chiDotI =
      -chiBondCurrent weight chiI chiJ chiDotI chiDotJ := by
  rw [chiBondCurrent, chiBondCurrent, difference_swap]
  rw [show c3Add chiDotJ chiDotI = c3Add chiDotI chiDotJ by
    funext component; simp [c3Add, add_comm]]
  rw [realPair_neg_left]
  ring

theorem area_bond_current_antisymmetric (weight : ℝ)
    (areaI areaJ areaDotI areaDotJ : C3) :
    areaBondCurrent weight areaJ areaI areaDotJ areaDotI =
      -areaBondCurrent weight areaI areaJ areaDotI areaDotJ := by
  rw [areaBondCurrent, areaBondCurrent, difference_swap]
  rw [show c3Add areaDotJ areaDotI = c3Add areaDotI areaDotJ by
    funext component; simp [c3Add, add_comm]]
  rw [realPair_neg_left]
  ring

theorem complete_bond_current_cancels (weight : ℝ)
    (chiI chiJ chiDotI chiDotJ areaI areaJ areaDotI areaDotJ : C3) :
    (chiBondCurrent weight chiI chiJ chiDotI chiDotJ +
      areaBondCurrent weight areaI areaJ areaDotI areaDotJ) +
    (chiBondCurrent weight chiJ chiI chiDotJ chiDotI +
      areaBondCurrent weight areaJ areaI areaDotJ areaDotI) = 0 := by
  rw [chi_bond_current_antisymmetric, area_bond_current_antisymmetric]
  ring

def reverseEdge {Site : Type} (geometry : C19Lattice Site)
    (edge : C19Edge Site) : C19Edge Site :=
  (geometry.neighbor edge.1 edge.2, c19Reverse edge.2)

theorem reverse_edge_involution {Site : Type} (geometry : C19Lattice Site)
    (edge : C19Edge Site) : reverseEdge geometry (reverseEdge geometry edge) = edge := by
  rcases edge with ⟨site, direction⟩
  simp [reverseEdge, geometry.neighbor_reverse, c19_reverse_involution]

def reverseEdgeEquiv {Site : Type} (geometry : C19Lattice Site) :
    C19Edge Site ≃ C19Edge Site where
  toFun := reverseEdge geometry
  invFun := reverseEdge geometry
  left_inv := reverse_edge_involution geometry
  right_inv := reverse_edge_involution geometry

/-- Every antisymmetric directed C19 current has zero total current on a
finite periodic/closed lattice. -/
theorem closed_lattice_total_current_zero {Site : Type} [Fintype Site]
    (geometry : C19Lattice Site) (current : C19Edge Site → ℝ)
    (antisymmetric : ∀ edge,
      current (reverseEdge geometry edge) = -current edge) :
    ∑ edge, current edge = 0 := by
  let reversal := reverseEdgeEquiv geometry
  have reindex : (∑ edge, current edge) =
      ∑ edge, current (reversal edge) := by
    exact (reversal.sum_comp current).symm
  have negated : (∑ edge, current (reversal edge)) =
      -(∑ edge, current edge) := by
    change (∑ edge, current (reverseEdge geometry edge)) = _
    calc
      (∑ edge, current (reverseEdge geometry edge)) =
          ∑ edge, -current edge := by
            apply Finset.sum_congr rfl
            intro edge _
            exact antisymmetric edge
      _ = -(∑ edge, current edge) := by simp
  linarith

/-- Currents on edges whose two endpoints both lie in a declared region
cancel in reverse pairs.  `inside edge` means that the source endpoint of the
directed edge lies in the region; applying it to `reversal edge` tests the
target endpoint. -/
theorem internal_region_current_zero {Edge : Type} [Fintype Edge]
    (reversal : Edge ≃ Edge) (reversal_involution : ∀ edge,
      reversal (reversal edge) = edge)
    (current : Edge → ℝ)
    (antisymmetric : ∀ edge, current (reversal edge) = -current edge)
    (inside : Edge → Prop) [DecidablePred inside] :
    (∑ edge, (if inside edge ∧ inside (reversal edge) then current edge else 0)) = 0 := by
  let internal : Edge → ℝ := fun edge =>
    if inside edge ∧ inside (reversal edge) then current edge else 0
  have internal_antisymmetric : ∀ edge,
      internal (reversal edge) = -internal edge := by
    intro edge
    by_cases source_inside : inside edge <;>
      by_cases target_inside : inside (reversal edge) <;>
      simp [internal, source_inside, target_inside, reversal_involution,
        antisymmetric, and_comm]
  have reindex : (∑ edge, internal edge) =
      ∑ edge, internal (reversal edge) := by
    exact (reversal.sum_comp internal).symm
  have negated : (∑ edge, internal (reversal edge)) =
      -(∑ edge, internal edge) := by
    calc
      (∑ edge, internal (reversal edge)) = ∑ edge, -internal edge := by
        apply Finset.sum_congr rfl
        intro edge _
        exact internal_antisymmetric edge
      _ = -(∑ edge, internal edge) := by simp
  change (∑ edge, internal edge) = 0
  linarith

/-- For an arbitrary finite region, the sum of currents assigned to source
sites in the region equals the outward current on edges whose reverse source
lies outside.  No geometric shape or coordinate-aligned boundary is assumed. -/
theorem finite_region_current_eq_outward_boundary {Edge : Type} [Fintype Edge]
    (reversal : Edge ≃ Edge) (reversal_involution : ∀ edge,
      reversal (reversal edge) = edge)
    (current : Edge → ℝ)
    (antisymmetric : ∀ edge, current (reversal edge) = -current edge)
    (inside : Edge → Prop) [DecidablePred inside] :
    (∑ edge, (if inside edge then current edge else 0)) =
      ∑ edge, (if inside edge ∧ ¬inside (reversal edge) then current edge else 0) := by
  let internal : Edge → ℝ := fun edge =>
    if inside edge ∧ inside (reversal edge) then current edge else 0
  let boundary : Edge → ℝ := fun edge =>
    if inside edge ∧ ¬inside (reversal edge) then current edge else 0
  have split : (∑ edge, (if inside edge then current edge else 0)) =
      (∑ edge, internal edge) + ∑ edge, boundary edge := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro edge _
    by_cases source_inside : inside edge <;>
      by_cases target_inside : inside (reversal edge) <;>
      simp [internal, boundary, source_inside, target_inside]
  have internal_zero : (∑ edge, internal edge) = 0 := by
    exact internal_region_current_zero reversal reversal_involution current
      antisymmetric inside
  rw [split, internal_zero, zero_add]

end

end LeanDarkEnergy.EnergyTransfer
