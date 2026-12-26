import LeanDarkEnergy.SlabScaling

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

open LeanDarkEnergy.Matched
attribute [local fun_prop] analytic_cast analytic_conj

def aux (p : Pair) (t : ℝ) : Pair :=
  (Regional.segment p.1 (smallLayer 1) t,Regional.segment p.2 (smallLayer 1) t)

def curve (p : Pair) (t : ℝ) := liftPair (1-t) (aux p t)

theorem start_curve (p : Pair) : curve p 0 = p := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [curve,liftPair,times,aux,Regional.segment]

theorem curve_sym (p : Pair) (h : prepared p) (t : ℝ) :
    prepared (curve p t) := by
  have k (u : Layer) (z : pattern u) :
      pattern (times (1-t) (Regional.segment u (smallLayer 1) t)) := by
    intro a ha i
    obtain ⟨j,l⟩ := small_sym 1 a ha i
    constructor <;> funext m <;> simp only [times,Regional.segment,(z a ha i).1,(z a ha i).2,j,l]
    ring
  exact ⟨k _ h.1,k _ h.2⟩

theorem a_scale (q : ℝ → Layer) (s : ℝ) (h : regularA q s) :
    regularA (fun t => times (1-t) (q t)) s := by
  constructor
  · intro i j
    exact (analytic_cast (analyticAt_const.fun_sub (analyticAt_id (𝕜:=ℝ)))).fun_mul (h.1 i j)
  · intro i j
    exact (analytic_cast (analyticAt_const.fun_sub (analyticAt_id (𝕜:=ℝ)))).fun_mul (h.2 i j)

section
attribute [local irreducible] grid areaResponse standardCross density

set_option maxHeartbeats 800000 in
theorem a_factored (f : ℝ → Pair) (s : ℝ) (h : pairA f s) :
    pairA (fun t => factored (1-t) (f t)) s := by
    have old := h.2
    let q := fun t => (f t).2
    let v := fun t => times (1-t) (q t)
    have hv : regularA v s := a_scale q s h.2
    obtain ⟨⟨rp,rc⟩,hp,hc⟩ := h
    have ha (i : Site) (j : Fin 3) :
        AnalyticAt ℝ (fun t => areaResponse grid (v t) i j) s := by
      unfold areaResponse
      exact a_response (fun t => crossAreaField (v t))
        (fun i => a_cross (fun t => (v t).chi i) (fun t => (v t).psi i) (hv.2 i) (hv.1 i)) i j
    have hh := a_response (fun t => (q t).chi) hc
    have hd (i : Site) := a_density (fun t => (v t).psi i) (hv.1 i)
    have hb (i : Site) := a_density (fun t => (v t).chi i) (hv.2 i)
    refine ⟨old,?_,?_⟩
    · intro i j
      have ht := a_cross (fun t => areaResponse grid (v t) i) (fun t => c3Conj ((q t).chi i))
        (ha i) (fun k => analytic_conj (hc i k)) j
      simp only [factored,stepVector,localS]
      unfold v q at hd hb ht
      fun_prop
    · intro i j
      have ht := a_cross (fun t => c3Conj ((q t).psi i)) (fun t => areaResponse grid (v t) i)
        (fun k => analytic_conj (hp i k)) (ha i) j
      simp only [factored,stepVector,radialCoefficient,chiSpringResponse]
      unfold v q at hd hb ht
      unfold q at hh
      fun_prop

end

theorem a_iter (p : Pair) (s : ℝ) (n : ℕ) :
    pairA (fun t => (factored (1-t))^[n] (aux p t)) s := by
  induction n with
  | zero =>
    change pairA (aux p) s
    constructor <;> constructor <;> intro i j <;> simp only [aux,Regional.segment] <;> fun_prop
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact a_factored _ s ih

def responseSum (p : Pair) (N : ℕ) (t : ℝ) :=
  ∑ n ∈ Finset.range N, into (((factored (1-t))^[n] (aux p t)).2)

theorem a_sum (p : Pair) (N : ℕ) (s : ℝ) : AnalyticAt ℝ (responseSum p N) s := by
  unfold responseSum
  apply Finset.analyticAt_fun_sum
  intro n _
  have h := (a_iter p s n).2
  let q := fun t => ((factored (1-t))^[n] (aux p t)).2
  have a (i : Site) := a_cross (fun t => (q t).chi i) (fun t => (q t).psi i) (h.2 i) (h.1 i)
  unfold into influx flux phaseInflow imagPair
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro d _
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (Complex.imCLM.analyticAt _).comp
    ((analytic_conj (a i j)).mul (a (grid.neighbor i d) j))

end
end LeanDarkEnergy.Slab
