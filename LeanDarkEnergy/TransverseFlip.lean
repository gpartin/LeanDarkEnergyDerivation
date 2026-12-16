import LeanDarkEnergy.CenteredEnergyCheck

namespace LeanDarkEnergy.Slab
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.QuarterCell
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.RelaxationSplit
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.IntervalCapacity
open LeanDarkEnergy.PreparedSplit LeanDarkEnergy.CapacityBridge
open LeanDarkEnergy.CarrierCapacity LeanDarkEnergy.SlowRelease
open LeanDarkEnergy.FlatZoom LeanDarkEnergy.FaceNeighborhood
open LeanDarkEnergy.FaceFamily LeanDarkEnergy.TransportSplit
open LeanDarkEnergy.PsiPhaseCurrent LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.FiniteHistory LeanDarkEnergy.EdgeEvolution
open LeanDarkEnergy.RelaxationWindow (History)
open Filter Topology
noncomputable section
open LeanDarkEnergy.Regional LeanDarkEnergy.PopulationBound LeanDarkEnergy.Stored
open LeanDarkEnergy.EnergyTransfer LeanDarkEnergy.GeometryAudit
open scoped Classical
open Complex (normSq)

def flip (a : Fin 3) (i : Site) : Site := fun j => i j + if a = j then 2 else 0

def pattern (q : Layer) := ∀ a : Fin 3, a ≠ 0 → ∀ i,
  q.psi (flip a i) = (fun j => -q.psi i j) ∧ q.chi (flip a i) = q.chi i
def prepared (p : Pair) := pattern p.1 ∧ pattern p.2

theorem commute (a : Fin 3) (i : Site) (d : C19Neighbor) :
    grid.neighbor (flip a i) d = flip a (grid.neighbor i d) := by
  funext j
  simp only [grid,periodicC19Geometry,periodicC19Neighbor,flip]
  ring

theorem area_flip (q : Layer) (h : pattern q) (a : Fin 3) (ha : a ≠ 0) (i : Site) :
    crossAreaField q (flip a i) = fun j => -crossAreaField q i j := by
  funext j
  fin_cases j <;> simp [crossAreaField,(h a ha i).1,(h a ha i).2,standardCross] <;> ring

theorem accel_flip (q : Layer) (h : pattern q) (a : Fin 3) (ha : a ≠ 0) (i : Site) :
    psiAcceleration grid q (flip a i) = (fun j => -psiAcceleration grid q i j) ∧
    chiAcceleration grid q (flip a i) = chiAcceleration grid q i := by
  have w : areaResponse grid q (flip a i) = fun j => -areaResponse grid q i j := by
    funext j
    unfold areaResponse c19Response
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [commute,area_flip q h a ha,area_flip q h a ha]
    ring
  have c : chiSpringResponse grid q (flip a i) = chiSpringResponse grid q i := by
    funext j
    simp only [chiSpringResponse,c19Response,commute,fun u => (h a ha u).2]
  have m : density (q.psi (flip a i)) = density (q.psi i) := by
    simp [density,(h a ha i).1]
  constructor <;> funext j <;> fin_cases j <;>
    simp only [psiAcceleration,chiAcceleration,localS,radialCoefficient,w,c,m,(h a ha i).2] <;>
    simp [(h a ha i).1,standardCross,c3Conj,density] <;> ring

theorem advance_sym (u q : Layer) (hu : pattern u) (h : pattern q) :
    pattern (push grid tick u q) := by
  intro a ha i
  obtain ⟨a₁,a₂⟩ := accel_flip q h a ha i
  constructor <;> funext j <;>
    simp only [push,stepVector,(h a ha i).1,(h a ha i).2,(hu a ha i).1,(hu a ha i).2,a₁,a₂]
  ring

theorem forward_sym (p : Pair) (h : prepared p) (n : ℕ) : prepared (runFrom p n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [free_from _ n]
    exact ⟨ih.2,advance_sym _ _ ih.1 ih.2⟩

theorem prior_sym (p : Pair) (h : prepared p) (n : ℕ) : prepared (prior^[n] p) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨advance_sym _ _ ih.2 ih.1,ih.1⟩

theorem phase_flip (a : Fin 3) (ha : a ≠ 0) (i : Site) : phase (flip a i) = -phase i := by
  have r (x : ZMod 4) : root (x+2) = -root x := by
    rw [show x+2=x+1+1 by ring,forward,forward,← mul_assoc,Complex.I_mul_I]
    ring
  fin_cases a <;> simp [phase,flip,r] at *

theorem initial_sym (d : ℝ) : prepared (trace d 0) := by
  constructor <;> intro a ha i <;> constructor <;> funext j <;> fin_cases j <;>
    simp [trace,layers,state,carrierState,transversePsi,phase_flip a ha]

end
end LeanDarkEnergy.Slab
