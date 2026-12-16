import LeanDarkEnergy.RegionalLine

namespace LeanDarkEnergy.Regional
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

open LeanDarkEnergy.PopulationBound
def nextPair (p : Pair) : Pair := (p.2, push grid tick p.1 p.2)
def prior (p : Pair) : Pair := (push grid tick p.2 p.1, p.1)
def runFrom (p : Pair) : History := fun n => nextPair^[n] p

def smoothPair (f : ℝ → Pair) :=
  regular (fun e => (f e).1) ∧ regular (fun e => (f e).2)

theorem free_from (p : Pair) : Clump.Free grid tick (runFrom p) := by
  intro n
  exact Function.iterate_succ_apply' nextPair n p

theorem same_run (x : History) (h : Clump.Free grid tick x) : runFrom (x 0) = x := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [free_from,ih,h n]

theorem undo (a b : Layer) : push grid tick (push grid tick a b) b = a := by
  rcases a with ⟨p,c⟩
  unfold push
  congr 1 <;> funext i j <;> simp only [stepVector] <;> ring

theorem back (n : ℕ) (p : Pair) :
    prior^[n] (nextPair^[n] p) = p ∧ nextPair^[n] (prior^[n] p) = p := by
  have h : Function.LeftInverse prior nextPair := by
    intro x
    simp only [prior,nextPair,undo]
  have k : Function.LeftInverse nextPair prior := by
    intro x
    simp only [prior,nextPair,undo]
  exact ⟨h.iterate n p,k.iterate n p⟩

theorem forward_curve (f : ℝ → Pair) (h : smoothPair f) (n : ℕ) :
    smoothPair (fun s => runFrom (f s) n) :=
  Persistence.smooth (fun s => runFrom (f s)) (fun s => free_from (f s)) h.1 h.2 n

theorem backward_curve (f : ℝ → Pair) (h : smoothPair f) (n : ℕ) :
    smoothPair (fun s => prior^[n] (f s)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨regular_push grid tick _ _ ih.2 ih.1,ih.1⟩

theorem movement_open (f : ℝ → Pair) (h : smoothPair f) (k : changing (f 0) ≠ 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), changing (f s) ≠ 0 := by
  have m (q : ℝ → Layer) (u : Finset Site) (r : regular q) :
      Continuous (fun s => ∑ i ∈ u, density ((q s).psi i)) :=
    continuous_finsetSum _ fun i _ => cont_density _ (r.1 i)
  have a : Continuous (fun s => rate (f s).2) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun d _ => cont_flux _ h.2 i d
  have b : Continuous (fun s => changing (f s)) :=
    (a.mul (((m _ group h.2).mul (m _ Finset.univ h.1)).sub
      ((m _ group h.1).mul (m _ Finset.univ h.2)))).mul
        ((cont_density _ (h.2.2 zeroSite)).sub (cont_density _ (h.2.2 plus)))
  exact b.continuousAt.eventually_ne k

/-- Density of finite strings of strict changes, relative to any open constraints.
    The inverse is a proof device for choosing the two initial layers only. -/
theorem keep_moving (P : Pair → Prop) (p : Pair) (hp : P p)
    (stable : ∀ f, smoothPair f → P (f 0) → ∀ᶠ s : ℝ in 𝓝 0, P (f s))
    (m : ℕ) : ∃ q, P q ∧ ∀ n < m, changing (runFrom q n) ≠ 0 := by
  induction m with
  | zero => exact ⟨p,hp,by simp⟩
  | succ m ih =>
    obtain ⟨q,hq,old⟩ := ih
    let r := runFrom q m
    let f := fun s => prior^[m] (path r s)
    have reg : smoothPair (path r) := by
      constructor <;> constructor <;> intro i j <;> simp only [path,segment] <;> fun_prop
    have hf : smoothPair f := backward_curve _ reg m
    have h0 : f 0 = q := by unfold f; rw [path_zero]; exact (back m q).1
    have prev : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i : Fin m, changing (runFrom (f s) i.val) ≠ 0 := by
      rw [Filter.eventually_all]
      intro i
      apply movement_open _ (forward_curve _ hf i.val)
      rw [h0]
      exact old _ i.isLt
    have good := ((stable f hf (h0.symm ▸ hq)).and prev).filter_mono
      (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)
    obtain ⟨s,⟨g,a⟩,k⟩ := (good.and (nearby r)).exists
    refine ⟨f s,g,fun n hn => ?_⟩
    by_cases he : n = m
    · subst n
      change changing (nextPair^[m] (prior^[m] (path r s))) ≠ 0
      rw [(back _ _).2]
      exact k
    exact a ⟨n,by omega⟩

end
end LeanDarkEnergy.Regional
