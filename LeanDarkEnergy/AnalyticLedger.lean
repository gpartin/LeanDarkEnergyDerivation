import LeanDarkEnergy.AnalyticEvolution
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

attribute [local fun_prop] analytic_cast analytic_conj

variable {s : ℝ}
theorem a_div {f : ℝ → ℝ} (h : AnalyticAt ℝ f s) (d : ℝ) :
    AnalyticAt ℝ (fun t => f t / d) s := by
  simp only [div_eq_mul_inv]
  exact h.fun_mul analyticAt_const

theorem a_launch (p : Pair) (k s : ℝ) : pairA (launch p k) s := by
  have h : pairA (mid p) s := by
    constructor <;> constructor <;> intro i j <;> simp only [mid] <;> fun_prop
  have rp (i : Site) (j : Fin 3) : AnalyticAt ℝ (fun t => kickP p t i j) s :=
    a_div ((Complex.reCLM.analyticAt _).comp (analyticAt_const.fun_mul ((a_vel _ h).1 i j))) _
  have rc (i : Site) (j : Fin 3) : AnalyticAt ℝ (fun t => kickC p t i j) s :=
    a_div ((Complex.reCLM.analyticAt _).comp (analyticAt_const.fun_mul ((a_vel _ h).2 i j))) _
  refine ⟨?_,h.2⟩
  constructor <;> intro i j
  · apply (h.1.1 i j).fun_sub
    fun_prop
  · apply (h.1.2 i j).fun_add
    fun_prop

theorem a_cost (x : ℝ → Site → C3)
    (hx : ∀ i j, AnalyticAt ℝ (fun t => x t i j) s) :
    AnalyticAt ℝ (fun t => cost grid (x t)) s := by
  unfold cost
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro d _
  apply analyticAt_const.fun_mul
  apply a_density
  intro j
  exact (hx _ j).sub (hx i j)

theorem a_energy (f : ℝ → Pair) (r : pairA f s) :
    AnalyticAt ℝ (fun t => totalH (f t)) s ∧ AnalyticAt ℝ (fun t => restH (f t)) s := by
  have hp (i : Site) := a_density (fun t => (f t).2.psi i) (r.2.1 i)
  have hc (i : Site) := a_density (fun t => (f t).2.chi i) (r.2.2 i)
  have v := a_vel _ r
  have cm : AnalyticAt ℝ (fun t => motion (f t)) s :=
    a_div (Finset.analyticAt_fun_sum _ fun i _ => a_density _ (v.1 i)) _
  have cc : AnalyticAt ℝ (fun t => total (vel (f t)).chiDot/2) s :=
    a_div (Finset.analyticAt_fun_sum _ fun i _ => a_density _ (v.2 i)) _
  have cw : AnalyticAt ℝ (fun t => wellU (f t).2) s :=
    Finset.analyticAt_fun_sum _ fun i _ =>
      a_div (((hc i).sub analyticAt_const).pow 6) _
  have cs : AnalyticAt ℝ (fun t => selfU (f t).2) s :=
    Finset.analyticAt_fun_sum _ fun i _ => a_div ((hp i).pow 2) _
  have cl : AnalyticAt ℝ (fun t => NonuniformBudget.load (f t).2) s :=
    Finset.analyticAt_fun_sum _ fun i _ => (hp i).mul (hc i)
  have ca := a_cost (fun t => crossAreaField (f t).2)
    (fun i => a_cross (fun t => (f t).2.chi i) (fun t => (f t).2.psi i) (r.2.2 i) (r.2.1 i))
  have b : AnalyticAt ℝ (fun t => restH (f t)) s :=
    (cc.add cw).add (a_div (a_cost _ r.2.2) _)
  simp only [decomposition]
  exact ⟨((cm.add cs).add ((a_div cl _).add (a_div ca _))).add b,b⟩

end
end LeanDarkEnergy.Matched
