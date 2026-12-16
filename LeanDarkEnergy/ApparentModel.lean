import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import LeanDarkEnergy.ChronoShape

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
namespace Enclose
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

/-- Squared rate of change of the observer's relative scale, as a
    function of scale, in the repository's flat comparison model. -/
def speedSqA (m H a : ℝ) := H^2 * (m/a+(1-m)*a^2)

theorem convertSqA (m H z : ℝ) (h : 0 ≤ z) :
    (1/(1+z))^2 * flatSquare m H z = speedSqA m H (1/(1+z)) := by
  have l : 0 < 1+z := by linarith
  unfold speedSqA flatSquare
  field_simp
  ring

theorem slowerA {m a b : ℝ} (H : ℝ) (hm : 2/3 ≤ m) (hu : m ≤ 1)
    (l : 0 < a) (h : a ≤ b) (u : b ≤ 1) :
    speedSqA m H b ≤ speedSqA m H a := by
  have r : 0 < b := l.trans_le h
  have p : a*b ≤ 1 := by nlinarith
  have q : (a+b)*(a*b) ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left p (show 0 ≤ a+b by linarith)]
  have k : 0 ≤ m-(1-m)*((a+b)*(a*b)) := by
    linarith [mul_le_mul_of_nonneg_left q (sub_nonneg.mpr hu)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg H)
  field_simp
  linarith [mul_nonneg (sub_nonneg.mpr h) k]

theorem finiteBinA {m H l r d : ℝ} (ml : 0 ≤ m)
    (hl : 0 ≤ l) (hd : 0 < d) (bin : flatBin m H l r d) :
    ∃ y, 1/(1+r) ≤ y ∧ y ≤ 1/(1+l) ∧
    ((1/(1+l)-1/(1+r))/d)^2 = speedSqA m H y := by
  obtain ⟨z,a,b,inside,hc,hdiff⟩ := bin
  let f (t : ℝ) := Real.exp (-Real.log (1+z t))
  have same (t : ℝ) (ht : 0 ≤ z t) : f t = 1/(1+z t) := by
    simp [f,Real.exp_neg,Real.exp_log (show 0 < 1+z t by linarith)]
  have c : ContinuousOn f (Set.Icc 0 d) := hc.neg.rexp
  have g (t : ℝ) (ht : t ∈ Set.Ioo 0 d) :
      HasDerivAt f (f t * -Real.sqrt (flatSquare m H (z t))) t :=
    (hdiff t ht).neg.exp
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f _ hd c g
  obtain ⟨i,j⟩ := inside x hx
  have q := hl.trans i
  have p : 0 < 1+z x := by linarith
  have z0 : 0 ≤ z 0 := by rwa [a]
  have zd : 0 ≤ z d := b.symm ▸ q.trans j
  have nonneg : 0 ≤ flatSquare m H (z x) := by
    have k : 1 ≤ (1+z x)^3 := one_le_pow₀ (by linarith)
    unfold flatSquare
    have := sub_nonneg.mpr k
    positivity
  rw [same x q,same d zd,same 0 z0,a,b,sub_zero] at e
  refine ⟨1/(1+z x),one_div_le_one_div_of_le p (by linarith),
    one_div_le_one_div_of_le (by linarith) (by linarith),?_⟩
  rw [← convertSqA m H _ q,show (1/(1+l)-1/(1+r))/d =
      -((1/(1+r)-1/(1+l))/d) by ring,← e,neg_sq,mul_pow,neg_sq,
      Real.sq_sqrt nonneg]

end Enclose

end
end LeanDarkEnergy.Line
