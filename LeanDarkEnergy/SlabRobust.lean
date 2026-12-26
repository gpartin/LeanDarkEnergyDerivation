import LeanDarkEnergy.SlabNet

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

def whole (p : Pair) : ℝ := Clump.charge p / tick

def totalFlow (N : ℕ) (F : Layer → ℝ) (p : Pair) :=
  integral (runFrom p) 0 N F

theorem flows_cont (N : ℕ) (f : ℝ → Pair) (hf : smoothPair f) :
    Continuous (fun t => totalFlow N (faceNet strip) (f t)) ∧
    Continuous (fun t => totalFlow N (edgeNet strip) (f t)) := by
  have c : Continuous (fun _ : ℝ => tick) := continuous_const
  have face (n : ℕ) : Continuous (fun t : ℝ => faceNet strip (runFrom (f t) n).2) := by
    simp only [faceNet,rim]
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro d _
    by_cases h : grid.neighbor i d ∈ strip <;> by_cases u : d.val < 6 <;>
      simp only [h,u,ite_true,ite_false] <;>
      first | exact continuous_const | exact cont_flux _ (forward_curve f hf n).2 i d
  have edge (n : ℕ) : Continuous (fun t : ℝ => edgeNet strip (runFrom (f t) n).2) := by
    simp only [edgeNet,rim]
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro d _
    by_cases h : grid.neighbor i d ∈ strip <;> by_cases u : d.val < 6 <;>
      simp only [h,u,ite_true,ite_false] <;>
      first | exact continuous_const | exact cont_flux _ (forward_curve f hf n).2 i d
  have eqFace :
      ((fun _ : ℝ => tick) * (fun t => ∑ n ∈ Finset.range N,
          faceNet strip (runFrom (f t) n).2)) =
        (fun t => totalFlow N (faceNet strip) (f t)) := by
    funext t
    simp only [Pi.mul_apply,totalFlow,integral,zero_add]
  have eqEdge :
      ((fun _ : ℝ => tick) * (fun t => ∑ n ∈ Finset.range N,
          edgeNet strip (runFrom (f t) n).2)) =
        (fun t => totalFlow N (edgeNet strip) (f t)) := by
    funext t
    simp only [Pi.mul_apply,totalFlow,integral,zero_add]
  constructor
  · rw [← eqFace]
    exact c.mul (continuous_finsetSum (Finset.range N) (fun n _ => face n))
  · rw [← eqEdge]
    exact c.mul (continuous_finsetSum (Finset.range N) (fun n _ => edge n))


def surplus (N : ℕ) (p : Pair) :=
  |totalFlow N (faceNet strip) p| - |totalFlow N (edgeNet strip) p|

theorem robust_window (N : ℕ) (hn : 128 ≤ N) :
    ∃ p, prepared p ∧ resolved p N ∧ ∃ r : ℝ, 0 < r ∧
      ∀ f : ℝ → Pair, smoothPair f → f 0 = p →
        ∀ᶠ t in 𝓝 (0:ℝ), viable N (f t) ∧
          r * |whole (f t)| < surplus N (f t) ∧
          r * |whole (f t)| < |charge strip (runFrom (f t) N) - charge strip (f t)| := by
  obtain ⟨p,k,h,_,zero,ne⟩ := fixed_window N hn
  have v : 0 < surplus N p := by
    unfold surplus totalFlow
    rw [zero,abs_zero,sub_zero]
    exact abs_pos.mpr ne
  have j : whole p < 0 := div_neg_of_neg_of_pos h.1.2.2 (by norm_num [tick])
  let r := surplus N p / (2 * |whole p|)
  have b := abs_pos.mpr j.ne
  have d : r * |whole p| < surplus N p := by
    unfold r
    field_simp
    linarith
  refine ⟨p,k,h,r,div_pos v (by positivity),?_⟩
  intro f hf e
  have c := flows_cont N f hf
  have lhs : Continuous (fun t => r * |whole (f t)|) :=
    continuous_const.mul ((Matched.charge_continuous f hf).div_const tick).abs
  have rhs : Continuous (fun t => surplus N (f t)) := c.1.abs.sub c.2.abs
  have good : ∀ᶠ t in 𝓝 (0:ℝ), r * |whole (f t)| < surplus N (f t) :=
    lhs.continuousAt.eventually_lt rhs.continuousAt (by simpa only [e] using d)
  filter_upwards [viable_open f hf (by rw [e];exact h.1 : viable N (f 0)),good] with t a ht
  refine ⟨a,ht,ht.trans_le ?_⟩
  have eq := window strip _ (free_from (f t)) 0 N
  rw [zero_add] at eq
  change _ ≤ |charge strip (runFrom (f t) N) - charge strip (runFrom (f t) 0)|
  rw [eq]
  unfold surplus totalFlow
  exact sub_le_iff_le_add.mpr (by simpa using abs_add_le (integral (runFrom (f t)) 0 N (faceNet strip) +
    integral (runFrom (f t)) 0 N (edgeNet strip)) (-integral (runFrom (f t)) 0 N (edgeNet strip)))

end
end LeanDarkEnergy.Slab
