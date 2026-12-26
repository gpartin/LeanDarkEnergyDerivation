import LeanDarkEnergy.MatchedEndpoints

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

/-- Charge per native time. -/
def Q (p : Pair) := 64 * Clump.charge p

theorem centered_Q (p : Pair) :
    (∑ i, imagPair (p.2.psi i) ((vel p).psiDot i)) = Q p := by
  have k := Clump.conserved grid tick (runFrom p) (free_from p) 1
  change Clump.charge (nextPair p) = Clump.charge p at k
  have e (i : Site) : imagPair (p.2.psi i) ((vel p).psiDot i) =
      32*(qPsi (nextPair p) i + qPsi p i) := by
    unfold vel velocity c3Scale difference
    rw [imagPair_scale_right]
    unfold qPsi
    change 32*imagPair (p.2.psi i) _ = 32*(imagPair (p.2.psi i) _ + _)
    rw [imagPair_swap (p.2.psi i) (p.1.psi i)]
    unfold imagPair
    simp only [mul_sub,Complex.sub_im,Finset.sum_sub_distrib]
    ring
  simp only [e,← Finset.mul_sum,Finset.sum_add_distrib]
  change 32*(Clump.charge (nextPair p) + Clump.charge p) = _
  rw [k,Q]
  ring

theorem well_bound (p : Pair) (i : Site) :
    radialWell (density (p.2.chi i)) ≤ totalH p := by
  have w : radialWell (density (p.2.chi i)) ≤ wellU p.2 :=
    Finset.single_le_sum (f:=fun j => radialWell (density (p.2.chi j)))
      (fun _ _ => by unfold radialWell; positivity) (Finset.mem_univ i)
  have k : 0 ≤ cost grid p.2.chi := by rw [← split]; exact add_nonneg (nonnegative _ _ _) (nonnegative _ _ _)
  have nn (v : Site → C3) : 0 ≤ total v := Finset.sum_nonneg fun _ _ => positive_density _
  apply le_trans _ (bounds p).2
  unfold motion restH chiOnly
  linarith only [w,k,nn (vel p).psiDot, nn (vel p).chiDot]

section
attribute [local irreducible] grid totalH restH Q

theorem chi_floor (p : Pair) (e : totalH p < radialWell (18^2)) (i : Site) :
    18^2 ≤ density (p.2.chi i) := by
  by_contra! h
  apply (not_le_of_gt ((well_bound p i).trans_lt e))
  have a := pow_le_pow_left₀ (by norm_num [chi0] : (0:ℝ) ≤ chi0^2-18^2)
    (sub_le_sub_left h.le (chi0^2)) 6
  unfold radialWell
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Even.neg_pow (show Even 6 by decide) (18^2-chi0^2:ℝ),
    ← Even.neg_pow (show Even 6 by decide) (density (p.2.chi i)-chi0^2),neg_sub,neg_sub]
  exact a

theorem cost_phase (u v : C3) (r : ℝ) :
    2*r*imagPair u v ≤ density v + r^2*density u := by
  unfold density imagPair
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  simp [Complex.normSq_apply,Complex.mul_im]
  linarith only [sq_nonneg ((v j).im-r*(u j).re),sq_nonneg ((v j).re+r*(u j).im)]

theorem charge_budget (p : Pair) (r : ℝ) (h : ∀ i, r^2 ≤ density (p.2.chi i)) :
    r * |Q p| ≤ totalH p - restH p := by
  have one (c : ℝ) (hc : c^2 = r^2) : c * Q p ≤ totalH p - restH p := by
    have k : 2*c*Q p ≤ total (vel p).psiDot + NonuniformBudget.load p.2 := by
      rw [← centered_Q,Finset.mul_sum,total,NonuniformBudget.load,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      apply (cost_phase _ _ _).trans
      rw [hc,mul_comm (density (p.2.psi i))]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (h i) (positive_density _)) _
    have a : 0 ≤ cost grid (crossAreaField p.2) / (2*chi0^2) := by
      rw [← split]
      exact div_nonneg (add_nonneg (nonnegative _ _ _) (nonnegative _ _ _)) (by positivity)
    have b : 0 ≤ selfU p.2 := Finset.sum_nonneg fun _ _ => by positivity
    rw [decomposition,motion,shared]
    linarith only [a,b,k]
  rcases le_total 0 (Q p) with a | a
  · rw [abs_of_nonneg a]
    exact one r rfl
  rw [abs_of_nonpos a,mul_neg,← neg_mul]
  exact one (-r) (neg_sq _)

theorem exclusion (p : Pair) (e : totalH p < radialWell (18^2))
    (pos : 0 < totalH p) (h : totalH p < 57*|Q p|) :
    restH p / totalH p < 13/19 := by
  rw [div_lt_iff₀ pos]
  linarith only [charge_budget p 18 (chi_floor p e),h]

end
end
end LeanDarkEnergy.Matched
