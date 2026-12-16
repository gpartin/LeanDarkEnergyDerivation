import LeanDarkEnergy.MatchedBudget

namespace LeanDarkEnergy.Matched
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
open Complex (normSq)

/-- A homogeneous test of the update itself. No transport claim. -/
def uniformPsi (a : ℝ) : Layer :=
  ⟨fun _ => axisChi a,fun _ _ => 0⟩

theorem scalar_step (a b : ℝ) :
    push grid tick (uniformPsi a) (uniformPsi b) =
      uniformPsi (2*b-a-tick^2*b^3) := by
  have u : areaResponse grid (uniformPsi b) = fun _ _ => 0 := by
    funext i j
    simp [areaResponse,c19Response,crossAreaField,uniformPsi]
  have e : localS (uniformPsi b) zeroSite = b^2 := by
    simp [localS,uniformPsi,density_axisChi,show density (fun _ => 0) = 0 by simp [density]]
  have k (i : Site) : localS (uniformPsi b) i = b^2 := e
  unfold push
  congr 1 <;> funext i j <;> fin_cases j <;>
    simp only [stepVector,psiAcceleration,chiAcceleration,k,u] <;>
    simp [chiSpringResponse,c19Response,uniformPsi,standardCross,axisChi]
  ring

theorem scalar_H (a b : ℝ) :
    totalH (uniformPsi a, uniformPsi b) =
    (Fintype.card Site:ℝ) *
      ((32*(2*b-a-tick^2*b^3-a))^2/2 + radialWell 0 + b^4/4) := by
  have k : (vel (uniformPsi a, uniformPsi b)).psiDot =
      fun _ => axisChi (32*(2*b-a-tick^2*b^3-a)) := by
    funext i j
    simp only [vel,nextPair,scalar_step]
    fin_cases j <;> simp [uniformPsi,velocity,c3Scale,difference,axisChi]
  have z : (vel (uniformPsi a, uniformPsi b)).chiDot = fun _ _ => 0 := by
    funext i j
    simp only [vel,nextPair,scalar_step]
    simp [velocity,c3Scale,difference,uniformPsi]
  rw [decomposition,motion,restH,chiOnly,k,z]
  have n : density (fun _ => 0) = 0 := by simp [density]
  have zc (x : C3) : difference x x = fun _ => 0 := by funext j; simp [difference]
  simp [total,wellU,selfU,shared,cost,crossAreaField,NonuniformBudget.load,
    uniformPsi,density_axisChi,n,zc]
  ring

theorem not_invariant :
    ∃ p : Pair, totalH (nextPair p) < totalH p := by
  refine ⟨(uniformPsi (-1),uniformPsi 0),?_⟩
  simp only [nextPair,scalar_step,scalar_H]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  norm_num [tick]
  linarith

/-- Sufficient bounds enclosing the matched controls, with room for drift.
    The energy and charge inequalities are assumptions, never fitted inputs. -/
theorem control_regime (p : Pair) (N : ℕ) (hn : 0 < N)
    (cap : ∀ n < N, totalH (runFrom p n) ≤ 98/1000000)
    (charge : 47/10000000 ≤ |Q p|) (pos : 0 < whole N p) :
    bg N p / whole N p < 14/100 ∧ bg N p / whole N p < 13/19 := by
  have b := pooled_bound p N hn (98/1000000) (by norm_num [radialWell,chi0]) cap pos
  constructor <;> linarith only [b,charge]

end
end LeanDarkEnergy.Matched
