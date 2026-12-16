import LeanDarkEnergy.PopulationBound

/-! P2.3. Both native forces on a complex circularly matched plane.
The axial wave law is derived after substitution. -/
namespace LeanDarkEnergy.MatchedGuide
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.PopulationBound
noncomputable section
variable {S : Type}

def line (z : ℂ) : C3 := ![z,-Complex.I*z,0]
def loaded (a r h : S → ℂ) : State S where
  psi i := line (a i)
  chi i := ![h i,-Complex.I*h i,r i]

theorem densities (a r h : S → ℂ) (i : S) :
    density ((loaded a r h).psi i) = 2*Complex.normSq (a i) ∧
    density ((loaded a r h).chi i) = 2*Complex.normSq (h i) + Complex.normSq (r i) := by
  constructor <;> norm_num [density,loaded,line,Fin.sum_univ_succ,map_mul] <;> ring

theorem matched_area (a r h : S → ℂ) (i : S) :
    crossAreaField (loaded a r h) i =
    ![Complex.I*(r i*a i),r i*a i,0] := by
  funext j
  fin_cases j <;> simp [crossAreaField,loaded,line,standardCross] <;> ring

theorem guide_response (g : C19Lattice S) (a r h : S → ℂ) (i : S) :
    let L := phaseC19Response g (fun j => r j*a j) i
    areaResponse g (loaded a r h) i = ![Complex.I*L,L,0] := by
  funext j
  dsimp only [areaResponse,c19Response]
  simp_rw [matched_area]
  fin_cases j <;> simp [phaseC19Response]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem guide_spring (g : C19Lattice S) (a r h : S → ℂ) (i : S) :
    chiSpringResponse g (loaded a r h) i =
    ![phaseC19Response g h i,-Complex.I*phaseC19Response g h i,phaseC19Response g r i] := by
  funext j
  fin_cases j <;> simp [chiSpringResponse,c19Response,loaded,phaseC19Response]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem transverse_equation (g : C19Lattice S) (a r h : S → ℂ) (i : S) :
    let q := loaded a r h
    chiAcceleration g q i 0 =
      -(restoring (density (q.psi i)) (density (q.chi i)) : ℂ)*h i -
      2*phaseC19Response g h i := by
  dsimp only
  rw [chiAcceleration,guide_response,guide_spring]
  simp [standardCross,loaded,line,c3Conj,restoring,radialCoefficient]

theorem reciprocal_equation (g : C19Lattice S) (a r h : S → ℂ) (i : S) :
    psiAcceleration g (loaded a r h) i 2 =
    4/(chi0:ℂ)^2 * phaseC19Response g (fun j => r j*a j) i * starRingEnd ℂ (h i) := by
  rw [psiAcceleration,guide_response]
  simp [loaded,line,c3Conj,standardCross,Complex.conj_I]
  linear_combination (norm := ring) (-2/(chi0:ℂ)^2 *
    phaseC19Response g (fun j => r j*a j) i * starRingEnd ℂ (h i)) * Complex.I_sq

theorem exact_guide_iff (g : C19Lattice S) (a r h : S → ℂ) (i : S) (hh : h i ≠ 0) :
    let q := loaded a r h
    (chiAcceleration g q i 0 = -2*phaseC19Response g h i ∧
      psiAcceleration g q i 2 = 0) ↔
    (restoring (density (q.psi i)) (density (q.chi i)) = 0 ∧
      phaseC19Response g (fun j => r j*a j) i = 0) := by
  dsimp only
  rw [transverse_equation,reciprocal_equation]
  have h1 (s l : ℂ) : -s*h i - 2*l = -2*l ↔ s = 0 := by
    constructor
    · intro he
      exact (mul_eq_zero.mp (show s*h i = 0 by linear_combination -he)).resolve_right hh
    · intro he
      rw [he]
      ring
  rw [h1]
  simp [hh,chi0]

theorem constant_response (g : C19Lattice S) (z : ℂ) (i : S) :
    phaseC19Response g (fun _ => z) i = 0 := by simp [phaseC19Response]

/-- Constant amplitudes mean a and r are spatially uniform at this layer.
The transverse complex phase can vary. -/
theorem full_forces (g : C19Lattice S) (a r : ℂ) (h : S → ℂ) (i : S)
    (hp : 2*Complex.normSq a = p0)
    (hb : 2*Complex.normSq (h i)+Complex.normSq r = b0) :
    let q := loaded (fun _ => a) (fun _ => r) h
    psiAcceleration g q i = c3Scale (-omegaSq) (line a) ∧
    chiAcceleration g q i = line (-2*phaseC19Response g h i) := by
  have ds := densities (fun _ => a) (fun _ => r) h i
  dsimp only at ds ⊢
  rw [hp,hb] at ds
  have bal := matched.1
  unfold restoring at bal
  constructor
  · funext j
    rw [psiAcceleration,guide_response,constant_response]
    unfold localS
    rw [ds.1,ds.2]
    fin_cases j <;> simp [loaded,standardCross,line,c3Scale,omegaSq]
  · funext j
    rw [chiAcceleration,guide_response,guide_spring,constant_response,constant_response]
    unfold radialCoefficient
    rw [ds.1,ds.2,bal]
    fin_cases j <;> simp [loaded,standardCross,line]
    ring

theorem centered_axial (g : C19Lattice S) (a r : ℂ) (h : S → ℂ) (i : S)
    (hp : 2*Complex.normSq a = p0)
    (hb : 2*Complex.normSq (h i)+Complex.normSq r = b0)
    (k : ℝ) (bloch : ∀ d, h (g.neighbor i d) = axialPhaseMultiplier k d * h i)
    (prev : C3) (dt : ℝ) :
    let q := loaded (fun _ => a) (fun _ => r) h
    stepVector prev (q.chi i) (chiAcceleration g q i) dt 0 =
      2*h i - prev 0 - (dt:ℂ)^2*24*(1-(Real.cos k:ℂ))*h i := by
  dsimp only
  rw [(full_forces g a r h i hp hb).2,
    phase_c19_eigen_of_axial_bloch g h k i bloch]
  simp [stepVector,loaded,line,LeanDarkEnergy.SpectralAudit.c19Symbol,
    LeanDarkEnergy.SpectralAudit.faceSymbol,LeanDarkEnergy.SpectralAudit.edgeSymbol]
  ring

end
end LeanDarkEnergy.MatchedGuide
