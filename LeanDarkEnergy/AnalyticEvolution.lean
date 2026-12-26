import LeanDarkEnergy.SustainedPortion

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

variable {s : ℝ}

def regularA (q : ℝ → Layer) (s : ℝ) :=
  (∀ i j, AnalyticAt ℝ (fun t => (q t).psi i j) s) ∧
  (∀ i j, AnalyticAt ℝ (fun t => (q t).chi i j) s)

def pairA (p : ℝ → Pair) (s : ℝ) :=
  regularA (fun t => (p t).1) s ∧ regularA (fun t => (p t).2) s

theorem smooth_of (p : ℝ → Pair) (h : ∀ s, pairA p s) : smoothPair p := by
  constructor <;> constructor <;> intro i j <;> rw [continuous_iff_continuousAt] <;> intro s
  · exact ((h s).1.1 i j).continuousAt
  · exact ((h s).1.2 i j).continuousAt
  · exact ((h s).2.1 i j).continuousAt
  · exact ((h s).2.2 i j).continuousAt

@[local fun_prop] theorem analytic_cast {f : ℝ → ℝ} (h : AnalyticAt ℝ f s) :
    AnalyticAt ℝ (fun t => (f t : ℂ)) s := (Complex.ofRealCLM.analyticAt _).comp h

@[local fun_prop] theorem analytic_conj {f : ℝ → ℂ} (h : AnalyticAt ℝ f s) :
    AnalyticAt ℝ (fun t => starRingEnd ℂ (f t)) s :=
  (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp h

theorem analytic_sq {f : ℝ → ℂ} (h : AnalyticAt ℝ f s) :
    AnalyticAt ℝ (fun t => normSq (f t)) s := by
  have r := (Complex.reCLM.analyticAt _).comp h
  have j := (Complex.imCLM.analyticAt _).comp h
  simp only [Complex.normSq_apply]
  exact (r.mul r).add (j.mul j)

theorem a_density (x : ℝ → C3) (hx : ∀ j, AnalyticAt ℝ (fun t => x t j) s) :
    AnalyticAt ℝ (fun t => density (x t)) s :=
  Finset.analyticAt_fun_sum _ fun j _ => analytic_sq (hx j)

theorem a_cross (x y : ℝ → C3)
    (hx : ∀ j, AnalyticAt ℝ (fun t => x t j) s)
    (hy : ∀ j, AnalyticAt ℝ (fun t => y t j) s) (j : Fin 3) :
    AnalyticAt ℝ (fun t => standardCross (x t) (y t) j) s := by
  fin_cases j
  · exact ((hx 1).mul (hy 2)).sub ((hx 2).mul (hy 1))
  · exact ((hx 2).mul (hy 0)).sub ((hx 0).mul (hy 2))
  · exact ((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0))

theorem a_response (x : ℝ → Site → C3)
    (hx : ∀ i j, AnalyticAt ℝ (fun t => x t i j) s) (i : Site) (j : Fin 3) :
    AnalyticAt ℝ (fun t => c19Response grid (x t) i j) s := by
  unfold c19Response
  apply Finset.analyticAt_fun_sum
  intro k _
  exact analyticAt_const.fun_mul ((hx i j).sub (hx _ j))

theorem a_push (r q : ℝ → Layer) (hr : regularA r s) (hq : regularA q s) :
    regularA (fun t => push grid tick (r t) (q t)) s := by
  obtain ⟨rp,rc⟩ := hr
  obtain ⟨hp,hc⟩ := hq
  have ha := a_response (fun a => crossAreaField (q a))
    (fun i => a_cross (fun a => (q a).chi i) (fun a => (q a).psi i) (hc i) (hp i))
  have hh := a_response (fun a => (q a).chi) hc
  have hd (i : Site) := a_density (fun a => (q a).psi i) (hp i)
  have hb (i : Site) := a_density (fun a => (q a).chi i) (hc i)
  constructor
  · intro i j
    have ht := a_cross (fun a => areaResponse grid (q a) i) (fun a => c3Conj ((q a).chi i))
      (ha i) (fun k => analytic_conj (hc i k)) j
    simp only [push,stepVector,psiAcceleration,localS]
    fun_prop
  · intro i j
    have ht := a_cross (fun a => c3Conj ((q a).psi i)) (fun a => areaResponse grid (q a) i)
      (fun k => analytic_conj (hp i k)) (ha i) j
    simp only [push,stepVector,chiAcceleration,radialCoefficient,chiSpringResponse]
    fun_prop

theorem evolution (p : ℝ → Pair) (h : pairA p s) (n : ℕ) :
    pairA (fun t => runFrom (p t) n) s := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [runFrom, Function.iterate_succ_apply']
    exact ⟨ih.2,a_push _ _ ih.1 ih.2⟩

theorem a_vel (p : ℝ → Pair) (h : pairA p s) :
    (∀ i j, AnalyticAt ℝ (fun t => (vel (p t)).psiDot i j) s) ∧
    (∀ i j, AnalyticAt ℝ (fun t => (vel (p t)).chiDot i j) s) := by
  have k := a_push _ _ h.1 h.2
  exact ⟨fun i j => analyticAt_const.fun_mul ((k.1 i j).sub (h.1.1 i j)),
    fun i j => analyticAt_const.fun_mul ((k.2 i j).sub (h.1.2 i j))⟩

end
end LeanDarkEnergy.Matched
