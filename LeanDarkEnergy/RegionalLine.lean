import Mathlib.Analysis.Analytic.IsolatedZeros
import LeanDarkEnergy.RegionalTransfer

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
def segment (p q : Layer) (s : ℝ) : Layer where
  psi i j := p.psi i j + (s:ℂ)*(q.psi i j - p.psi i j)
  chi i j := p.chi i j + (s:ℂ)*(q.chi i j - p.chi i j)

def path (p : Pair) (s : ℝ) : Pair :=
  (segment p.1 examplePair.1 s, segment p.2 examplePair.2 s)

theorem path_zero (p : Pair) : path p 0 = p := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [path,segment]

theorem path_one (p : Pair) : path p 1 = examplePair := by
  have h (a b : Layer) : segment a b 1 = b := by
    rcases b with ⟨x,y⟩
    simp [segment]
  exact Prod.ext (h _ _) (h _ _)

theorem analytic_density (p q : Layer) (s : ℝ) (i : Site) :
    AnalyticAt ℝ (fun t => density ((segment p q t).psi i)) s ∧
    AnalyticAt ℝ (fun t => density ((segment p q t).chi i)) s := by
  have k (a b : ℂ) : AnalyticAt ℝ (fun t : ℝ => Complex.normSq (a + (t:ℂ)*b)) s := by
    have h : AnalyticAt ℝ (fun t : ℝ => a + (t:ℂ)*b) s :=
      analyticAt_const.add ((Complex.ofRealCLM.analyticAt s).mul analyticAt_const)
    have r := (Complex.reCLM.analyticAt _).comp h
    have j := (Complex.imCLM.analyticAt _).comp h
    simp only [Complex.normSq_apply]
    exact (r.mul r).add (j.mul j)
  constructor <;> apply Finset.analyticAt_fun_sum <;> intro j _ <;> exact k _ _

theorem analytic_rate (p q : Layer) (s : ℝ) :
    AnalyticAt ℝ (fun t => rate (segment p q t)) s := by
  have k (a b : ℂ) : AnalyticAt ℝ (fun t : ℝ => a + (t:ℂ)*b) s :=
    analyticAt_const.add ((Complex.ofRealCLM.analyticAt s).mul analyticAt_const)
  have a (i : Site) (j : Fin 3) :
      AnalyticAt ℝ (fun t => crossAreaField (segment p q t) i j) s := by
    fin_cases j <;> simp only [crossAreaField,standardCross,segment] <;>
      exact ((k _ _).mul (k _ _)).sub ((k _ _).mul (k _ _))
  unfold rate influx flux phaseInflow imagPair
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro d _
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (Complex.imCLM.analyticAt _).comp
    (((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (a i j)).mul
      (a (grid.neighbor i d) j))

theorem analytic_motion (p : Pair) (s : ℝ) :
    AnalyticAt ℝ (fun t => changing (path p t)) s := by
  have m (a b : Layer) (u : Finset Site) :
      AnalyticAt ℝ (fun t => ∑ i ∈ u, density ((segment a b t).psi i)) s :=
    Finset.analyticAt_fun_sum _ fun i _ => (analytic_density a b s i).1
  exact ((analytic_rate p.2 examplePair.2 s).mul
    (((m p.2 examplePair.2 group).mul (m p.1 examplePair.1 Finset.univ)).sub
     ((m p.1 examplePair.1 group).mul (m p.2 examplePair.2 Finset.univ)))).mul
       ((analytic_density p.2 examplePair.2 s zeroSite).2.sub
        (analytic_density p.2 examplePair.2 s plus).2)

theorem nearby (p : Pair) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, changing (path p t) ≠ 0 := by
  apply (analytic_motion p 0).eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro h
  have hf : AnalyticOnNhd ℝ (fun t => changing (path p t)) Set.univ :=
    fun t _ => analytic_motion p t
  have k := hf.eq_of_eventuallyEq (g := fun _ => 0) (fun _ _ => analyticAt_const) (z₀:=0) h
  exact nontrivial_example (by simpa only [path_one] using congrFun k 1)

end
end LeanDarkEnergy.Regional
