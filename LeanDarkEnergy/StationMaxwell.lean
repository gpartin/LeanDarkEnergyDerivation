import LeanDarkEnergy.StationInference

namespace LeanDarkEnergy.Station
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
open LeanDarkEnergy.Slab
open scoped Classical
open Complex (normSq)

def circular (r : ℝ) (u : ℂ) : C3 := ![(r:ℂ), (u.re:ℂ), (u.im:ℂ)]
def beam (r : ℝ) (u : Site → ℂ) : Layer :=
  ⟨fun _ => 0, fun i => circular r (u i)⟩

theorem amplitude (r : ℝ) (z : ℂ) :
    density (circular r z) = r^2 + normSq z := by
  simp [density,circular,Fin.sum_univ_succ,Complex.normSq_apply]
  ring

/-- On the 4-cell periodic x-axis the exact quarter-turn wave has
    six weight units across each plane and zero transverse difference. -/
theorem quarter_spring (r : ℝ) (u : Site → ℂ)
    (hu : ∀ i d, u (grid.neighbor i d) =
      if c19Coord 0 d = 1 then Complex.I*u i
      else if c19Coord 0 d = -1 then -Complex.I*u i else u i)
    (i : Site) :
    chiSpringResponse grid (beam r u) i =
      fun j => 12 * optical (circular r (u i)) j := by
  funext j
  norm_num [chiSpringResponse,c19Response,beam,hu,Fin.sum_univ_succ,c19Weight,c19Coord]
  fin_cases j <;> simp [optical,circular,Complex.mul_re,Complex.mul_im] <;> ring

theorem maxwell_advance (r : ℝ) (u : Site → ℂ) (a b dt : ℝ)
    (bal : ∀ i, r^2 + normSq (u i) = chi0^2)
    (hu : ∀ i d, u (grid.neighbor i d) =
      if c19Coord 0 d = 1 then Complex.I*u i
      else if c19Coord 0 d = -1 then -Complex.I*u i else u i)
    (disp : a = 1-12*dt^2) :
    push grid dt (beam r (fun i => ((a:ℂ)+Complex.I*b)*u i)) (beam r u) =
      beam r (fun i => ((a:ℂ)-Complex.I*b)*u i) := by
  have h (i) : radialCoefficient (beam r u) i = 0 := by
    simp [radialCoefficient,beam,amplitude,bal]
  have ar (i) : areaResponse grid (beam r u) i = 0 := by
    funext j
    simp [areaResponse,c19Response,crossAreaField,standardCross,beam]
  subst a
  have extState {x y : Layer} (hp : x.psi = y.psi) (hc : x.chi = y.chi) : x = y := by
    cases x; cases y; simp_all only
  apply extState
  · funext i j
    simp only [push,stepVector,psiAcceleration,ar]
    fin_cases j <;> simp [standardCross,beam]
  · funext i j
    simp only [push,stepVector,chiAcceleration,ar,h,quarter_spring r u hu]
    fin_cases j <;> simp [standardCross,beam,optical,circular,density,sq,Complex.mul_re,Complex.mul_im] <;> ring

theorem unit_step (a b : ℝ) (h : a^2 + b^2 = 1) (z : ℂ) :
    normSq (((a:ℂ)-Complex.I*b)*z) = normSq z := by
  rw [map_mul]
  have k : normSq ((a:ℂ)-Complex.I*b) = 1 := by
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    nlinarith
  rw [k,one_mul]

end
end LeanDarkEnergy.Station
