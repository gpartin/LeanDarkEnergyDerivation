import LeanDarkEnergy.SlabHistory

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

/- Auxiliary polynomial factorization only. The next identity checks this
   against the exact native push, even at scale zero. -/
def times (s : ℝ) (q : Layer) : Layer :=
  ⟨fun i j => (s:ℂ)*q.psi i j,fun i j => (s:ℂ)*q.chi i j⟩

def liftPair (s : ℝ) (p : Pair) : Pair := (times s p.1,times s p.2)

def factored (s : ℝ) (p : Pair) : Pair :=
  let q := p.2
  let v := times s q
  let ap := fun i j => -(localS v i : ℂ)*q.psi i j - ((2/chi0^2:ℝ):ℂ)*
    standardCross (areaResponse grid v i) (c3Conj (q.chi i)) j
  let ac := fun i j => -((density (v.psi i)+radialCoefficient v i:ℝ):ℂ)*q.chi i j -
    ((2/chi0^2:ℝ):ℂ)*standardCross (c3Conj (q.psi i)) (areaResponse grid v i) j -
    2*chiSpringResponse grid q i j
  (q,⟨fun i => stepVector (p.1.psi i) (q.psi i) (ap i) tick,
      fun i => stepVector (p.1.chi i) (q.chi i) (ac i) tick⟩)

theorem scaled_step (s : ℝ) (p : Pair) :
    nextPair (liftPair s p) = liftPair s (factored s p) := by
  have z (i : Site) (j : Fin 3) : chiSpringResponse grid (times s p.2) i j =
      (s:ℂ)*chiSpringResponse grid p.2 i j := by
    unfold chiSpringResponse c19Response
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp only [times]
    ring
  refine Prod.ext rfl ?_
  change push grid tick (times s p.1) (times s p.2) = times s (factored s p).2
  unfold push
  congr 1 <;> funext i j <;> fin_cases j <;>
    simp only [stepVector,psiAcceleration,chiAcceleration,z,factored] <;>
    simp [times,c3Conj,standardCross] <;> ring

theorem scaled_run (s : ℝ) (p : Pair) (n : ℕ) :
    runFrom (liftPair s p) n = liftPair s ((factored s)^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show runFrom (liftPair s p) (n+1) = nextPair (runFrom (liftPair s p) n) from free_from _ n,
      ih,Function.iterate_succ_apply',scaled_step]

def into (q : Layer) := ∑ i ∈ strip, influx q i

theorem scale_flow (q u : Layer) (s : ℝ)
    (h : ∀ i j, crossAreaField q i j = (s:ℂ)*crossAreaField u i j) :
    into q = s^2 * into u := by
  unfold into influx flux phaseInflow imagPair
  simp only [h]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_left_comm (s^2),Finset.mul_sum _ _ (s^2)]
  apply congrArg (fun z : ℝ => 2*c19Weight d / chi0^2 * z)
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_im,Complex.mul_re]
  ring

theorem flow_factor (q : Layer) (s : ℝ) : into (times s q) = (s^2)^2 * into q := by
  apply scale_flow
  intro i j
  fin_cases j <;> simp [times,crossAreaField,standardCross] <;> ring

def smallLayer (r : ℝ) : Layer :=
  ⟨fun i j => testPair.2.chi i 0 * testPair.2.psi i j, fun _ => axisChi r⟩

theorem small_sym (r : ℝ) : pattern (smallLayer r) := by
  intro a h i
  obtain ⟨u,v⟩ := test_sym.2 a h i
  simp [smallLayer,u,v]

theorem pos_into (r : ℝ) (hr : 0 < r) : 0 < into (smallLayer r) := by
  have j : into (smallLayer r) = r^2 * into testPair.2 := by
    apply scale_flow
    intro i k
    fin_cases k <;> simp [smallLayer,testPair,crossAreaField,standardCross,axisChi]
  rw [j,into,net,cancel _ test_sym.2,add_zero]
  exact mul_pos (by positivity) test_flow

theorem zero_factor (a b : ℝ) :
    factored 0 (smallLayer a,smallLayer b) =
    (smallLayer b,smallLayer (2*b-a+tick^2*1083*b)) := by
  have w : areaResponse grid (times 0 (smallLayer b)) = fun _ _ => 0 := by
    funext i j
    simp [areaResponse,c19Response,crossAreaField,times]
  have z (i : Site) : density ((times 0 (smallLayer b)).psi i) = 0 := by simp [density,times]
  have c (i : Site) : density ((times 0 (smallLayer b)).chi i) = 0 := by simp [density,times]
  have k (i : Site) : radialCoefficient (times 0 (smallLayer b)) i = -1083 := by
    rw [radialCoefficient,c]; norm_num [chi0]
  refine Prod.ext rfl ?_
  simp only [factored,localS,w,z,c,k]
  unfold smallLayer
  congr 1 <;> funext i j <;> fin_cases j <;>
    simp [stepVector,axisChi,standardCross,chiSpringResponse,c19Response] <;> ring

theorem aux_pos (n : ℕ) :
    0 < into (((factored 0)^[n] (smallLayer 1,smallLayer 1)).2) := by
  have k (m : ℕ) : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      (factored 0)^[m] (smallLayer 1,smallLayer 1) = (smallLayer a,smallLayer b) := by
    induction m with
    | zero => exact ⟨1,1,one_pos,le_rfl,rfl⟩
    | succ m ih =>
      obtain ⟨a,b,h,u,e⟩ := ih
      rw [Function.iterate_succ_apply',e,zero_factor]
      exact ⟨b,_,h.trans_le u,by unfold tick; linarith,rfl⟩
  obtain ⟨a,b,h,u,e⟩ := k n
  rw [e]
  exact pos_into b (h.trans_le u)

end
end LeanDarkEnergy.Slab
