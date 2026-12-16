import LeanDarkEnergy.SlabAnalytic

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

theorem sum_near (p : Pair) (N : ℕ) (hn : 0 < N) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, responseSum p N t ≠ 0 := by
  apply (a_sum p N 0).eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro h
  have hf : AnalyticOnNhd ℝ (responseSum p N) Set.univ := fun t _ => a_sum p N t
  have k := hf.eq_of_eventuallyEq (g := fun _ => 0) (fun _ _ => analyticAt_const) (z₀:=0) h
  have u : aux p 1 = (smallLayer 1,smallLayer 1) := by
    have e (a b : Layer) : Regional.segment a b 1 = b := by
      rcases b with ⟨v,w⟩
      simp [Regional.segment]
    simp [aux,e]
  have a : 0 < responseSum p N 1 := by
    unfold responseSum
    rw [sub_self,u]
    exact Finset.sum_pos (fun i _ => aux_pos i) ⟨0,Finset.mem_range.mpr hn⟩
  exact a.ne' (congrFun k 1)

def different (N : ℕ) (p : Pair) :=
  charge strip (runFrom p N) ≠ charge strip p

theorem change_curve (N : ℕ) (p : Pair) (t : ℝ) (u : t < 1)
    (k : responseSum p N t ≠ 0) : different N (curve p t) := by
  let x := runFrom (curve p t)
  have a : charge strip (x N) - charge strip (x 0) =
      tick * ∑ n ∈ Finset.range N, into (x n).2 := by
    have e := window strip x (free_from _) 0 N
    simp only [integral,zero_add,← mul_add,← Finset.sum_add_distrib,← net] at e
    exact e
  apply sub_ne_zero.mp
  change charge strip (x N) - charge strip (x 0) ≠ 0
  rw [a]
  have eq (n : ℕ) : into (x n).2 =
      ((1-t)^2)^2 * into (((factored (1-t))^[n] (aux p t)).2) := by
    unfold x curve
    rw [scaled_run]
    exact flow_factor _ _
  simp only [eq,← Finset.mul_sum]
  exact mul_ne_zero (by norm_num [tick]) (mul_ne_zero (by have := sub_pos.mpr u; positivity) k)

theorem diff_open {N : ℕ} (f : ℝ → Pair) (hf : smoothPair f) (h : different N (f 0)) :
    ∀ᶠ t in 𝓝 (0:ℝ), different N (f t) := by
  have c (q : ℝ → Pair) (hq : smoothPair q) : Continuous (fun t => charge strip (q t)) := by
    unfold charge qPsi imagPair
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact Complex.continuous_im.comp ((continuous_star.comp (hq.1.1 i j)).mul (hq.2.1 i j))
  have a := ((c _ (forward_curve f hf N)).sub (c _ hf)).continuousAt.eventually_ne
    (sub_ne_zero.mpr h)
  exact a.mono fun _ u => sub_ne_zero.mp u

theorem fixed_window (N : ℕ) (hn : 128 ≤ N) :
    ∃ p, prepared p ∧ resolved p N ∧ different N p ∧
      integral (runFrom p) 0 N (edgeNet strip) = 0 ∧
      integral (runFrom p) 0 N (faceNet strip) ≠ 0 := by
  let d := Real.sqrt (1/(2*(N:ℝ)))
  let b := trace d 0
  have h : Horizon d N := choose_gap N hn
  have init : viable N b :=
    ⟨reference_ok h _ (by norm_num),base_rise h,Matched.charge_start h⟩
  have hf : smoothPair (curve b) := by
    constructor <;> constructor <;> intro i j <;>
      simp only [curve,liftPair,times,aux,Regional.segment] <;> fun_prop
  have a := viable_open (curve b) hf (by rw [start_curve]; exact init : viable N (curve b 0))
  have near := (a.and (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)
  obtain ⟨t,⟨good,u⟩,v⟩ := (near.and (sum_near b N (by omega))).exists
  let P : Pair → Prop := fun p => viable N p ∧ different N p
  have start : P (curve b t) := ⟨good,change_curve _ _ _ u v⟩
  obtain ⟨p,sym,⟨ok,diff⟩,k⟩ := sustain P _ start (curve_sym b (initial_sym d) t)
    (fun f hf r => (viable_open f hf r.1).and (diff_open f hf r.2)) (N+1)
  obtain ⟨zero,transport⟩ := slab_exchange_window p sym 0 N
  refine ⟨p,sym,⟨ok,?_⟩,diff,zero,?_⟩
  · intro n le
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
  · rw [← transport,zero_add]
    exact sub_ne_zero.mpr diff

end
end LeanDarkEnergy.Slab
