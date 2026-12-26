import LeanDarkEnergy.StorageBounds

namespace LeanDarkEnergy.Stored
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
open LeanDarkEnergy.Regional LeanDarkEnergy.PopulationBound
open Complex (normSq)

theorem continuity (f : ℝ → Pair) (r : smoothPair f) :
    Continuous (fun s => motion (f s)) ∧ Continuous (fun s => totalH (f s)) ∧
    Continuous (fun s => restH (f s)) ∧ Continuous (fun s => faceH (f s)) := by
  have a := regular_push grid tick _ _ r.1 r.2
  have p (i : Site) : Continuous (fun s => density ((vel (f s)).psiDot i)) := by
    apply cont_density
    intro j
    exact continuous_const.mul ((a.1 i j).sub (r.1.1 i j))
  have c (i : Site) : Continuous (fun s => density ((vel (f s)).chiDot i)) := by
    apply cont_density
    intro j
    exact continuous_const.mul ((a.2 i j).sub (r.1.2 i j))
  have cm : Continuous (fun s => motion (f s)) :=
    (continuous_finsetSum Finset.univ fun i _ => p i).div_const _
  have cc : Continuous (fun s => total (vel (f s)).chiDot/2) :=
    (continuous_finsetSum Finset.univ fun i _ => c i).div_const _
  have cw : Continuous (fun s => wellU (f s).2) :=
    continuous_finsetSum _ fun i _ =>
      (((cont_density _ (r.2.2 i)).sub continuous_const).pow 6).div_const _
  have cs : Continuous (fun s => selfU (f s).2) :=
    continuous_finsetSum _ fun i _ => ((cont_density _ (r.2.1 i)).pow 2).div_const _
  have cl : Continuous (fun s => NonuniformBudget.load (f s).2) :=
    continuous_finsetSum _ fun i _ =>
      (cont_density _ (r.2.1 i)).mul (cont_density _ (r.2.2 i))
  have cf := cont_drag true _ r.2
  refine ⟨cm,?_,?_,cf.div_const _⟩
  · simp only [totalH,H,kinetic,one_mul,bond_identity]
    exact (cm.add cc).add (((cw.add cs).add (cl.div_const _)).add
      ((cf.add (cont_drag false _ r.2)).div_const _))
  · simp only [restH,chiOnly,← split]
    exact (cc.add cw).add (((cont_shell true _ r.2.2).add (cont_shell false _ r.2.2)).div_const _)

section
attribute [local irreducible] motion totalH restH faceH

theorem open_bounds (f : ℝ → Pair) (r : smoothPair f) (k : strictBudget (f 0)) :
    ∀ᶠ s in 𝓝 (0:ℝ), strictBudget (f s) := by
  obtain ⟨m,h,b,c⟩ := continuity f r
  have c9 : Continuous (fun _ : ℝ => (9 : ℝ)) := continuous_const
  have c28 : Continuous (fun _ : ℝ => (28 : ℝ)) := continuous_const
  have c40 : Continuous (fun _ : ℝ => (40 : ℝ)) := continuous_const
  have c10 : Continuous (fun _ : ℝ => (10 : ℝ)) := continuous_const
  exact (h.continuousAt.eventually (lt_mem_nhds k.1)).and
    (((c9.mul h).continuousAt.eventually_lt
      (c28.mul m).continuousAt k.2.1).and
    (((c40.mul b).continuousAt.eventually_lt h.continuousAt k.2.2.1).and
     ((c10.mul c).continuousAt.eventually_lt h.continuousAt k.2.2.2)))

theorem allocation (p : Pair) (h : strictBudget p)
    (m : ℝ) (hm : motion p ≤ m) :
    6/19 < m/totalH p ∧ (totalH p-m)/totalH p < 13/19 ∧
      restH p/totalH p < 1/40 ∧ faceH p/totalH p < 1/10 := by
  obtain ⟨a,b,c,d⟩ := h
  rw [lt_div_iff₀ a,div_lt_iff₀ a,div_lt_iff₀ a,div_lt_iff₀ a]
  and_intros <;> linarith

theorem pooled (x : History) (I : Finset ℕ) (ne : I.Nonempty)
    (h : ∀ n ∈ I, strictBudget (x n)) (m : ℕ → ℝ) (hm : ∀ n ∈ I, motion (x n) ≤ m n) :
    let t := ∑ n ∈ I, totalH (x n)
    6/19 < (∑ n ∈ I, m n)/t ∧ (∑ n ∈ I, restH (x n))/t < 1/40 ∧
      (∑ n ∈ I, faceH (x n))/t < 1/10 := by
  have a : 0 < ∑ n ∈ I, totalH (x n) := Finset.sum_pos (fun n hn => (h n hn).1) ne
  dsimp only
  rw [lt_div_iff₀ a,div_lt_iff₀ a,div_lt_iff₀ a,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  and_intros <;> apply Finset.sum_lt_sum_of_nonempty ne <;> intro n hn <;>
    obtain ⟨b,c,d,e⟩ := h n hn <;> linarith [hm n hn]

end
end
end LeanDarkEnergy.Stored
