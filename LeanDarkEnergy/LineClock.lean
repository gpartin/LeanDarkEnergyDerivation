import LeanDarkEnergy.StationMaxwell

namespace LeanDarkEnergy.Line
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
open LeanDarkEnergy.Station
open scoped Classical
open Complex (normSq)

/-- A counter-rotating material reference. No optical drive is prescribed. -/
def standard (r : ℝ) (a : ℂ) (g : Site → ℂ) : Layer :=
  ⟨fun i => ![g i,a*phase i,0], fun _ => axisChi r⟩

theorem area_standard (r : ℝ) (a : ℂ) (g : Site → ℂ) (i : Site) :
    areaResponse grid (standard r a g) i =
      fun j => 24 * crossAreaField (standard r a g) i j := by
  have p : RelaxationSplit.pattern grid (crossAreaField (standard r a g)) := by
    intro u d
    funext j
    fin_cases j <;> simp [crossAreaField,standard,axisChi,standardCross,hopping]
    ring
  funext j
  unfold areaResponse c19Response
  conv_rhs => rw [← quarter_symbol,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [p i d]
  ring

def loadAt (a G : ℂ) := normSq a + normSq G
def longitudinal (r p : ℝ) := p + r^2
def transverse (r p : ℝ) := p + (409/361)*r^2

theorem clock_stiffness (r : ℝ) (a : ℂ) (g : Site → ℂ) (i : Site) :
    let p := loadAt a (g i)
    let q := standard r a g
    psiAcceleration grid q i 0 = -(longitudinal r p : ℂ)*q.psi i 0 ∧
    psiAcceleration grid q i 1 = -(transverse r p : ℂ)*q.psi i 1 := by
  have b : density ((standard r a g).psi i) = loadAt a (g i) := by
    simp [standard,density,Fin.sum_univ_succ,map_mul,QuarterCell.unit,loadAt,add_comm]
  have c : density ((standard r a g).chi i) = r^2 := density_axisChi r
  dsimp only
  simp only [psiAcceleration,localS,b,c,area_standard]
  constructor <;> simp [standardCross,c3Conj,standard,crossAreaField,axisChi,
    transverse,longitudinal,chi0]
  ring

theorem clock_gap (r p : ℝ) :
    transverse r p - longitudinal r p = (48/361)*r^2 := by
  unfold transverse longitudinal
  ring

theorem both_rise {r s p q : ℝ} (r0 : 0 < r) (h : r < s)
    (e : p-q < s^2-r^2) :
    longitudinal r p < longitudinal s q ∧ transverse r p < transverse s q := by
  unfold transverse longitudinal
  constructor <;> nlinarith

theorem radial_drive (r : ℝ) (a : ℂ) (g : Site → ℂ) (i : Site) :
    chiAcceleration grid (standard r a g) i 0 =
      (((3*(361-r^2)^5/19^8 - (409/361)*normSq a - normSq (g i))*r:ℝ):ℂ) := by
  have b : density ((standard r a g).psi i) = loadAt a (g i) := by
    simp [standard,density,Fin.sum_univ_succ,map_mul,QuarterCell.unit,loadAt,add_comm]
  have c : density ((standard r a g).chi i) = r^2 := density_axisChi r
  have u : starRingEnd ℂ (a*phase i)*(a*phase i) = (normSq a:ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self,map_mul,QuarterCell.unit,mul_one]
  simp only [chiAcceleration,radialCoefficient,b,c,area_standard]
  simp [standardCross,c3Conj,standard,crossAreaField,axisChi,chi0,loadAt,chiSpringResponse,c19Response]
  rw [map_mul] at u
  linear_combination (-48/361*(r:ℂ)) * u

end
end LeanDarkEnergy.Line
