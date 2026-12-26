import LeanDarkEnergy.LongResponse
import LeanDarkEnergy.DensityPair

namespace LeanDarkEnergy.EdgeEvolution
open LeanDarkEnergy.FiniteHistory LeanDarkEnergy.EnergyTransfer
open LeanDarkEnergy.RelaxationWindow (History)
open Filter Topology
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.QuarterCell
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.RelaxationSplit
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.IntervalCapacity
open LeanDarkEnergy.PreparedSplit LeanDarkEnergy.CapacityBridge
open LeanDarkEnergy.CarrierCapacity LeanDarkEnergy.SlowRelease
open LeanDarkEnergy.FlatZoom LeanDarkEnergy.FaceNeighborhood
open LeanDarkEnergy.FaceFamily LeanDarkEnergy.TransportSplit
open LeanDarkEnergy.PsiPhaseCurrent LeanDarkEnergy.BlochCarrierReduction
open Complex (normSq)
noncomputable section

open LeanDarkEnergy.RelaxationWindow (window)

theorem actual_shift (d e : ℝ) (hd : 0 < d) (hu : d ≤ 1/16) (he : 0 < e) (hm : e < 1) :
    let x := perturbed d profilePair e
    qPsi (x 0) zeroSite < qPsi (x 1) zeroSite ∧
    qPsi (x 1) testSite = qPsi (x 0) testSite ∧
    shell false grid (x 0).2.chi = 0 ∧ 0 < shell false grid (x 1).2.chi := by
  let x := perturbed d profilePair e
  have free : Clump.Free grid tick x := fun _ => rfl
  have ht : 0 < tick := by norm_num [tick]
  have hp : 0 < normSq ((seed d):ℂ) := by
    rw [Complex.normSq_ofReal,← sq,seed_sq hd]
    positivity
  have r : 0 < radius d 1 := by unfold radius; linarith
  obtain ⟨p,z⟩ : 0 < influx (x 0).2 zeroSite ∧ influx (x 0).2 testSite = 0 :=
    different (radius d 1) (seed d) e r hp he hm
  have k := (transfer x tick free 0 zeroSite).1
  have l := (transfer x tick free 0 testSite).1
  rw [z,mul_zero] at l
  have ne : influx (x 0).2 zeroSite ≠ influx (x 0).2 (grid.neighbor zeroSite 17) :=
    ne_of_gt (z.trans_lt p)
  exact ⟨sub_pos.mp (k.symm ▸ (mul_pos (sq_pos_of_pos ht) p)),sub_eq_zero.mp l,
    spring_on x tick free ht (axisChi (radius d 1)) (fun _ => by change axisChi (radius d (1+0)) = _; rw [add_zero]) (fun _ => rfl)
      zeroSite 17 (by decide) ne⟩

section
attribute [local irreducible] grid perturbed active total qPsi shell clear

theorem interval (N : ℕ) (hn : 8192 ≤ N) :
    let d := Real.sqrt (1/(2*(N:ℝ)))
    ∀ᶠ e : ℝ in 𝓝[>] 0,
      let x := perturbed d profilePair e
      active N x ∧ total (x 0).2.psi = count*(128*d^5) ∧
      qPsi (x 0) zeroSite < qPsi (x 1) zeroSite ∧
      qPsi (x 1) testSite = qPsi (x 0) testSite ∧
      shell false grid (x 0).2.chi = 0 ∧ 0 < shell false grid (x 1).2.chi ∧
      clear x N := by
  have h := long_gap N hn
  have pos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have small : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [above_near N hn profilePair zero_sum,pos,small] with e k he hu
  obtain ⟨a,b,c,f⟩ := actual_shift _ e h.small h.upper he hu
  exact ⟨k.1,k.2.1,a,b,c,f,k.2.2⟩

end

/-- The measured native response differs from the proposed fraction on
every nonempty subinterval, even after the initial redistribution. -/
theorem subinterval (x : History) (N : ℕ) (ha : active N x) (hc : clear x N)
    (a n : ℕ) (hp : 0 < n) (hn : a+n ≤ N) :
    let R := ∑ j ∈ Finset.range n, well (x (a+j)).2
    0 < R ∧ 7/10 < (inc (x (a+n))-inc (x a))/(2*tick^2*R) := by
  have ht : 0 < tick := by norm_num [tick]
  have wp (j : ℕ) (hj : j < n) : 0 < well (x (a+j)).2 :=
    (ha.2.2.1 (a+j) (by omega)).1.1
  have pos : 0 < ∑ j ∈ Finset.range n, well (x (a+j)).2 :=
    Finset.sum_pos (fun i hi => wp i (Finset.mem_range.mp hi))
      ⟨0,Finset.mem_range.mpr hp⟩
  refine ⟨pos,(lt_div_iff₀ (by positivity)).mpr ?_⟩
  have e := Finset.sum_range_sub (fun i => inc (x (a+i))) n
  simp only [Nat.add_zero,← Nat.add_assoc] at e
  rw [Finset.mul_sum,Finset.mul_sum,← e]
  apply Finset.sum_lt_sum_of_nonempty ⟨0,Finset.mem_range.mpr hp⟩
  intro j hj
  have k := wp j (Finset.mem_range.mp hj)
  exact (lt_div_iff₀ (by positivity : 0 < 2*tick^2*well (x (a+j)).2)).mp
    (hc.1 _ (by have := Finset.mem_range.mp hj; omega))

section
attribute [local irreducible] grid perturbed active qPsi shell clear inc well

theorem not_forced (N : ℕ) (hn : 8192 ≤ N) :
    ∃ x : History, active N x ∧ qPsi (x 0) zeroSite < qPsi (x 1) zeroSite ∧
      shell false grid (x 0).2.chi = 0 ∧ 0 < shell false grid (x 1).2.chi ∧
      ∀ a n : ℕ, 0 < n → a+n ≤ N →
        13/19 < (inc (x (a+n))-inc (x a)) /
          (2*tick^2*(∑ j ∈ Finset.range n, well (x (a+j)).2)) := by
  obtain ⟨e,h,_,p,_,b,c,k⟩ := (interval N hn).exists
  refine ⟨_,h,p,b,c,fun a n hp hl => ?_⟩
  exact lt_trans (by norm_num : (13:ℝ)/19 < 7/10) (subinterval _ N h k a n hp hl).2

end
end
end LeanDarkEnergy.EdgeEvolution
