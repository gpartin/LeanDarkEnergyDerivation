import LeanDarkEnergy.LinePhase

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

/-- Exact axial symmetry reduction of the C19 bond sum, with all
    transverse shifts retained. Integer x permits arbitrary pitch. -/
def axial : C19Lattice ℤ where
  neighbor i d := i + c19Coord 0 d
  neighbor_reverse i d := by simp [c19_reverse_coord]

def plane (r : ℝ) (u : ℤ → ℂ) : State ℤ :=
  ⟨fun _ => 0, fun i => Station.circular r (u i)⟩

def carrier (k : ℝ) (z : ℂ) (i : ℤ) := Complex.exp (Complex.I*k*i)*z

theorem shifts (k : ℝ) (z : ℂ) (i : ℤ) (d : C19Neighbor) :
    carrier k z (axial.neighbor i d) =
      if c19Coord 0 d = 1 then Complex.exp (Complex.I*k)*carrier k z i
      else if c19Coord 0 d = -1 then Complex.exp (-(Complex.I*k))*carrier k z i
      else carrier k z i := by
  have h : c19Coord 0 d = 1 ∨ c19Coord 0 d = -1 ∨ c19Coord 0 d = 0 := by
    fin_cases d <;> decide
  rcases h with e|e|e <;> simp [axial,carrier,e,mul_add,Complex.exp_add] <;> ring

theorem axial_spring (r k : ℝ) (z : ℂ) (i : ℤ) :
    chiSpringResponse axial (plane r (carrier k z)) i =
      fun j => 12 * (1 - (Real.cos k:ℂ)) * optical (Station.circular r (carrier k z i)) j := by
  funext j
  norm_num [chiSpringResponse,c19Response,plane,shifts,Fin.sum_univ_succ,c19Weight,c19Coord]
  fin_cases j <;> simp [optical,Station.circular,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im] <;> ring

theorem plane_balance (r k : ℝ) (z : ℂ) (i : ℤ) :
    density ((plane r (carrier k z)).chi i) = r^2 + normSq z := by
  rw [plane,amplitude,carrier,map_mul,Complex.normSq_eq_norm_sq]
  simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem axial_advance (r k a b dt : ℝ) (z : ℂ)
    (bal : r^2 + normSq z = chi0^2)
    (disp : a = 1-12*(1-Real.cos k)*dt^2) :
    push axial dt (plane r (fun i => ((a:ℂ)+Complex.I*b)*carrier k z i)) (plane r (carrier k z)) =
      plane r (fun i => ((a:ℂ)-Complex.I*b)*carrier k z i) := by
  have h (i) : radialCoefficient (plane r (carrier k z)) i = 0 := by
    simp [radialCoefficient,plane_balance,bal]
  have ar (i) : areaResponse axial (plane r (carrier k z)) i = 0 := by
    funext j
    simp [areaResponse,c19Response,crossAreaField,standardCross,plane]
  subst a
  have extState {x y : State ℤ} (hp : x.psi = y.psi) (hc : x.chi = y.chi) : x = y := by
    cases x; cases y; simp_all only
  apply extState
  · funext i j
    simp only [push,stepVector,psiAcceleration,ar]
    fin_cases j <;> simp [standardCross,plane]
  · funext i j
    simp only [push,stepVector,chiAcceleration,ar,h,axial_spring r k z]
    fin_cases j <;> simp [standardCross,plane,optical,Station.circular,density,sq,Complex.mul_re,Complex.mul_im] <;> ring


theorem line_dispersion (dt k : ℝ) (hd : 0 < dt)
    (band : dt*Real.sqrt (24*(1-Real.cos k))/2 ≤ 1) :
    Real.cos (angle dt (24*(1-Real.cos k))) = 1-12*(1-Real.cos k)*dt^2 := by
  have hk : 0 ≤ 24*(1-Real.cos k) := by linarith [Real.cos_le_one k]
  linarith only [dispersion dt _ hd hk band]

end
end LeanDarkEnergy.Line
