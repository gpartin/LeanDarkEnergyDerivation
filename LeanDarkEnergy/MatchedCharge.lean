import LeanDarkEnergy.PairedLaunch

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

def cCharge (p : Pair) := ∑ i, qChi p i

theorem spring_cancel (q : Layer) :
    ∑ i, imagPair (q.chi i) (chiSpringResponse grid q i) = 0 := by
  have h := closed_lattice_total_phase_inflow_zero grid q.chi
  rw [Fintype.sum_prod_type] at h
  rw [← mul_zero (-(chi0^2)/2),← h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [chiSpringResponse,Clump.imag_gather,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [imagPair_self,phaseInflow,chi0]
  ring

theorem c_conserved (x : History) (live : Clump.Free grid tick x) (n : ℕ) :
    cCharge (x n) = cCharge (x 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := closed_lattice_total_phase_inflow_zero grid (crossAreaField (x n).2)
    rw [Fintype.sum_prod_type] at h
    have z : ∑ i, influx (x n).2 i = 0 := h
    rw [← ih,← sub_eq_zero,cCharge,cCharge,← Finset.sum_sub_distrib]
    simp only [(fun i => (transfer x tick live n i).2),← Finset.mul_sum,Finset.sum_sub_distrib,
      spring_cancel,z,mul_zero,sub_zero]

theorem charge_start {d : ℝ} {N : ℕ} (hd : Horizon d N) :
    Clump.charge (trace d 0) < 0 := by
  have a := amount_pos _ (center_support hd 0 (Nat.zero_le _))
  suffices Clump.charge (trace d 0) = (-5/16)*total (trace d 0).2.psi by
    rw [this]
    exact mul_neg_of_neg_of_pos (by norm_num) a
  unfold Clump.charge total
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq (j : Fin 3) : (trace d 0).1.psi i j = turn0*(trace d 0).2.psi i j := by
    fin_cases j <;> simp [trace,layers,track,run,state,carrierState,transversePsi,mul_assoc]
  unfold imagPair density
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eq]
  have k : (starRingEnd ℂ) turn0 = 1 - ((5/16:ℝ):ℂ)*Complex.I := by
    rw [show turn0 = 1 + ((5/16:ℝ):ℂ)*Complex.I by unfold turn0; push_cast; rfl,
      map_add,map_one,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  rw [map_mul,k]
  norm_num [Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  ring

theorem charge_continuous (f : ℝ → Pair) (r : smoothPair f) :
    Continuous (fun t => Clump.charge (f t)) := by
  unfold Clump.charge imagPair
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact Complex.continuous_im.comp ((continuous_star.comp (r.1.1 i j)).mul (r.2.1 i j))

end
end LeanDarkEnergy.Matched
