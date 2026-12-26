import LeanDarkEnergy.EnergyChargeBound
import LeanDarkEnergy.MatchedHistories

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

section
attribute [local irreducible] grid totalH restH whole bg Q motion total vel

/-- No constraint on spatial distribution. E may be a common exact energy
    or a strict upper envelope including the entire observed drift. -/
theorem pooled_bound (p : Pair) (N : ℕ) (hn : 0 < N) (E : ℝ)
    (small : E < radialWell (18^2)) (cap : ∀ n < N, totalH (runFrom p n) ≤ E)
    (pos : 0 < whole N p) :
    bg N p / whole N p ≤ 1 - 18*|Q p|/E := by
  have le : whole N p ≤ (N:ℝ)*E := by
    unfold whole sumOver
    simpa using (Finset.sum_le_sum (s:=Finset.range N) (f:=fun i => totalH (runFrom p i))
      (g:=fun _ => E) (fun i hi => cap _ (Finset.mem_range.mp hi)))
  have hE := pos.trans_le le
  have e : 0 < E := pos_of_mul_pos_right hE (by positivity)
  have cost : (N:ℝ)*(18*|Q p|) ≤ whole N p - bg N p := by
    unfold whole bg sumOver
    rw [← Finset.sum_sub_distrib]
    have k (n : ℕ) (h : n ∈ Finset.range N) : 18*|Q p| ≤
        totalH (runFrom p n) - restH (runFrom p n) := by
      have q : Q (runFrom p n) = Q p := by
        unfold Q
        exact congrArg ((64:ℝ)*·) (Clump.conserved grid tick _ (free_from p) n)
      rw [← q]
      exact charge_budget _ 18 (chi_floor _ ((cap _ (Finset.mem_range.mp h)).trans_lt small))
    simpa using (Finset.sum_le_sum (s:=Finset.range N) k)
  rw [div_le_iff₀ pos,sub_mul,one_mul,div_mul_eq_mul_div,le_sub_comm,div_le_iff₀ e]
  linarith only [mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 18*|Q p|),
    mul_le_mul_of_nonneg_right cost e.le]

theorem exact_level (p : Pair) (N : ℕ) (hn : 0 < N) (E : ℝ) (e : 0 < E)
    (small : E < radialWell (18^2)) (flat : ∀ n < N, totalH (runFrom p n) = E)
    (target : 13/19 ≤ bg N p / whole N p) : 57*|Q p| ≤ E := by
  have pos : 0 < whole N p := by
    unfold whole sumOver
    exact Finset.sum_pos (fun n h => by rw [flat n (Finset.mem_range.mp h)]; exact e)
      ⟨0,Finset.mem_range.mpr hn⟩
  have h := target.trans (pooled_bound _ _ hn E small (fun n k => (flat n k).le) pos)
  rw [le_sub_comm,div_le_iff₀ e] at h
  linarith

/-- If any fraction a of the mixed local term is charged to the moving
    sector, its budget has a corresponding lower bound. -/
theorem allocation_floor (p : Pair) (a r : ℝ) (ha : 0 ≤ a) (hr : r^2 ≤ a*18^2)
    (e : totalH p < radialWell (18^2)) :
    r*|Q p| ≤ motion p + a * (NonuniformBudget.load p.2/2) := by
  have one (c : ℝ) (hc : c^2 = r^2) :
      c * Q p ≤ motion p + a * (NonuniformBudget.load p.2/2) := by
    have k : 2*c*Q p ≤ total (vel p).psiDot + a * NonuniformBudget.load p.2 := by
      rw [← centered_Q,Finset.mul_sum,total,NonuniformBudget.load,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      apply (cost_phase _ _ _).trans
      rw [hc,mul_comm (density (p.2.psi i)),← mul_assoc a]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (hr.trans (mul_le_mul_of_nonneg_left (chi_floor p e i) ha)) (positive_density _)) _
    unfold motion
    linarith only [k]
  rcases le_total 0 (Q p) with h | h
  · rw [abs_of_nonneg h]
    exact one r rfl
  rw [abs_of_nonpos h,mul_neg,← neg_mul]
  exact one (-r) (neg_sq _)

end
end
end LeanDarkEnergy.Matched
