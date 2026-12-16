import LeanDarkEnergy.SlabMotion
import LeanDarkEnergy.SiteRecovery

namespace LeanDarkEnergy.Slab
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
open scoped Classical
open Complex (normSq)

def viable (N : ℕ) (p : Pair) :=
  admissible N (1/2) p ∧ rises N p ∧ Clump.charge p < 0

theorem viable_open {N : ℕ} (f : ℝ → Pair) (hf : smoothPair f) (a : viable N (f 0)) :
    ∀ᶠ t in 𝓝 (0:ℝ), viable N (f t) :=
  (admissible_open _ _ _ hf a.1).and ((rises_open _ hf a.2.1).and
    ((Matched.charge_continuous f hf).continuousAt.eventually (gt_mem_nhds a.2.2)))

def fraction (q : Layer) := amount q / total q.psi

def resolved (p : Pair) (N : ℕ) := viable N p ∧
  (∀ n < N, edgeNet strip (runFrom p n).2 = 0 ∧ faceNet strip (runFrom p n).2 ≠ 0 ∧
    gapAcross (runFrom p n).2 ≠ 0 ∧
    fraction (runFrom p (n+1)).2 ≠ fraction (runFrom p n).2)

theorem slab_history (N : ℕ) (hn : 128 ≤ N) :
    ∃ p, prepared p ∧ resolved p N := by
  let d := Real.sqrt (1/(2*(N:ℝ)))
  have h : Horizon d N := choose_gap N hn
  have init : viable N (trace d 0) :=
    ⟨reference_ok h _ (by norm_num),base_rise h,Matched.charge_start h⟩
  obtain ⟨p,sym,ok,k⟩ := sustain _ _ init (initial_sym d) viable_open (N+1)
  refine ⟨p,sym,ok,fun n le => ?_⟩
  have a := k n (by omega)
  have b := k (n+1) (by omega)
  have z := cancel _ (forward_sym p sym n).2
  rw [shifts,net,z,add_zero] at a
  rw [shifts] at b
  refine ⟨z,(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp a).1).1,(mul_ne_zero_iff.mp a).2,?_⟩
  have e : (runFrom p (n+1)).1 = (runFrom p n).2 := congrArg Prod.fst (free_from p n)
  have u := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp b).1).2
  rw [shiftMass,e] at u
  exact fun same => u (sub_eq_zero.mpr ((div_eq_div_iff
    (amount_pos _ (ok.1.2 _ le).1).ne' (amount_pos _ (ok.1.2 n le.le).1).ne').mp same))

theorem classification (N : ℕ) (p : Pair) (h : viable N p) (n : ℕ) (hn : n ≤ N)
    (i : Site) :
    let q := (runFrom p n).2
    edges q i < flux q i 0 / 2 ∧
      ∀ t, edges q i < t → t < flux q i 0 / 2 → weakFraction q i t = 13/19 := by
  have a := (h.1.2 n hn).2
  exact ⟨by linarith [(a i).1],fun t => gap_count _ i t a⟩

theorem pointwise_transport {p : Pair} {N : ℕ} (h : resolved p N) (n : ℕ) (hn : n < N) :
    charge strip (runFrom p (n+1)) ≠ charge strip (runFrom p n) := by
  apply sub_ne_zero.mp
  rw [one_step _ _ (free_from p),(h.2 n hn).1,add_zero]
  exact mul_ne_zero (by norm_num [tick]) (h.2 n hn).2.1

theorem regional_rise {p : Pair} {N : ℕ} (h : viable N p)
    (A : Region) (a : A.Nonempty) (n : ℕ) (hn : n < N) :
    level A (runFrom p n).2 < level A (runFrom p (n+1)).2 := by
  unfold level
  apply Finset.sum_lt_sum_of_nonempty a
  intro i _
  exact lt_of_not_ge fun no => (not_le_of_gt (((h.2.1 i).2.2.2 n hn).1))
    (Real.sqrt_le_sqrt no)

end
end LeanDarkEnergy.Slab
