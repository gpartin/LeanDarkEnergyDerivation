import LeanDarkEnergy.Concentration

/-! P2.3. Both directions of the area interaction on the circular
material subspace. a and h are Cartesian components, not unit-ray amplitudes. -/
namespace LeanDarkEnergy.MaterialLaunch
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.MatchedGuide LeanDarkEnergy.PopulationBound
noncomputable section
variable {S : Type}

def fields (a g h r : S → ℂ) : State S where
  psi i := ![a i,-Complex.I*a i,g i]
  chi i := ![h i,-Complex.I*h i,r i]

def product (a g h r : S → ℂ) (i : S) := r i*a i-h i*g i

theorem native_area (a g h r : S → ℂ) (i : S) :
    crossAreaField (fields a g h r) i =
      ![Complex.I*product a g h r i,product a g h r i,0] := by
  funext j
  fin_cases j <;> simp [crossAreaField,fields,standardCross,product] <;> ring

theorem response (G : C19Lattice S) (a g h r : S → ℂ) (i : S) :
    let l := phaseC19Response G (product a g h r) i
    areaResponse G (fields a g h r) i = ![Complex.I*l,l,0] := by
  funext j
  dsimp only [areaResponse,c19Response]
  simp_rw [native_area]
  fin_cases j <;> simp [phaseC19Response]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem material_rows (G : C19Lattice S) (a g h r : S → ℂ) (i : S) :
    let q := fields a g h r
    let l := phaseC19Response G (product a g h r) i
    let F := restoring (density (q.psi i)) (density (q.chi i))
    (chiAcceleration G q i 0 = -(F:ℂ)*h i +
      2/(chi0:ℂ)^2 * starRingEnd ℂ (g i)*l - 2*phaseC19Response G h i) ∧
    (psiAcceleration G q i 2 = -(localS q i:ℂ)*g i +
      4/(chi0:ℂ)^2 * l * starRingEnd ℂ (h i)) := by
  dsimp only
  constructor
  · rw [chiAcceleration,response]
    simp [chiSpringResponse,c19Response,phaseC19Response,standardCross,fields,c3Conj,
          restoring,radialCoefficient]
    ring
  · rw [psiAcceleration,response]
    simp [fields,c3Conj,standardCross,Complex.conj_I]
    linear_combination (norm := ring) (-2/(chi0:ℂ)^2 *
      phaseC19Response G (product a g h r) i * starRingEnd ℂ (h i)) * Complex.I_sq

theorem zero_seed (G : C19Lattice S) (a g r : S → ℂ) (i : S) :
    chiAcceleration G (fields a g (fun _ => 0) r) i 0 =
      2/(chi0:ℂ)^2 * starRingEnd ℂ (g i) *
      phaseC19Response G (fun j => r j*a j) i := by
  have ht := (material_rows G a g (fun _ => 0) r i).1
  simpa [product,phaseC19Response] using ht

theorem first_signal (G : C19Lattice S) (a g r : S → ℂ) (i : S)
    (dt : ℝ) (ht : dt ≠ 0) :
    let q := fields a g (fun _ => 0) r
    ∀ prev : C3, prev 0 = 0 →
      (stepVector prev (q.chi i) (chiAcceleration G q i) dt 0 ≠ 0 ↔
       g i ≠ 0 ∧ phaseC19Response G (fun j => r j*a j) i ≠ 0) := by
  intro q prev hp
  unfold stepVector q
  rw [zero_seed]
  simp [fields,hp,ht,chi0]

end
end LeanDarkEnergy.MaterialLaunch
