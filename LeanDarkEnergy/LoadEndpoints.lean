import LeanDarkEnergy.VariableLoad
import LeanDarkEnergy.StorageContinuity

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

variable {d a : ℝ} {N : ℕ}

def sumOver (N : ℕ) (x : History) (f : Pair → ℝ) :=
  ∑ i ∈ Finset.range N, f (x i)

theorem continuous_layers (d : ℝ) (n : ℕ) : smoothPair (fun a => familyAt d a n) := by
  obtain ⟨z,o,y,v⟩ := continuous_run tick d turn0 n
  have oldChi : Continuous (fun a => ((radius d ((run tick d turn0 a n).y + (run tick d turn0 a n).v)) : ℂ)) := by
    unfold radius
    fun_prop
  have newChi : Continuous (fun a => ((radius d (run tick d turn0 a n).y) : ℂ)) := by
    unfold radius
    fun_prop
  have oldPsi (i : Site) : Continuous (fun a => ((1 : ℝ) : ℂ) * ((run tick d turn0 a n).old * phase i)) :=
    continuous_const.mul (o.mul continuous_const)
  have newPsi (i : Site) : Continuous (fun a => ((1 : ℝ) : ℂ) * ((run tick d turn0 a n).z * phase i)) :=
    continuous_const.mul (z.mul continuous_const)
  constructor <;> constructor <;> intro i j <;> fin_cases j <;>
    simp only [familyAt,layers,state,carrierState,transversePsi,axisChi] <;>
    first | exact continuous_const | exact oldPsi i | exact newPsi i |
      exact oldChi | exact newChi

theorem continuous_sums (d : ℝ) (N : ℕ) :
    Continuous (fun a => sumOver N (familyAt d a) restH) ∧
    Continuous (fun a => sumOver N (familyAt d a) totalH) := by
  constructor
  · exact continuous_finsetSum _ fun n _ => (continuity _ (continuous_layers d n)).2.2.1
  · exact continuous_finsetSum _ fun n _ => (continuity _ (continuous_layers d n)).2.1

theorem zero_pair (p : Pair) (a : ∀ i, p.1.psi i = fun _ => 0)
    (b : ∀ i, p.2.psi i = fun _ => 0) : totalH p = restH p := by
  have g : areaResponse grid p.2 = fun _ _ => 0 := by
    have w (i : Site) : crossAreaField p.2 i = fun _ => 0 := by
      funext j
      fin_cases j <;> simp [crossAreaField,b,standardCross]
    funext i j
    simp [areaResponse,c19Response,w]
  have c : (vel p).psiDot = fun _ _ => 0 := by
    funext i j
    fin_cases j <;> simp [vel,velocity,nextPair,push,stepVector,psiAcceleration,c3Scale,
      difference,a,b,g,standardCross]
  have f : bare p.2 = p.2 := by
    have k : p.2.psi = fun _ _ => 0 := funext b
    simp [bare,← k]
  have j : still (vel p) = vel p := by simp [still,← c]
  have r := background grid p.2 (vel p)
  rw [f,j] at r
  exact r

theorem empty_load (d : ℝ) (N : ℕ) :
    sumOver N (familyAt d 0) totalH = sumOver N (familyAt d 0) restH := by
  have zero (n : ℕ) : (run tick d turn0 0 n).z = 0 ∧ (run tick d turn0 0 n).old = 0 := by
    induction n with
    | zero => simp [run]
    | succ n ih => simp [run,SlowRelease.next,ih.1,ih.2]
  apply Finset.sum_congr rfl
  intro n _
  apply zero_pair <;> intro i <;> funext j <;> fin_cases j <;>
    simp [familyAt,layers,state,carrierState,transversePsi,(zero n).1,(zero n).2]

section
attribute [local irreducible] grid totalH wellU selfU total cost shared vel

theorem sum_pos (h : Horizon d N) (ha : 0 ≤ a) (hu : a ≤ seed d) (hn : 0 < N) :
    0 < sumOver N (familyAt d a) totalH := by
  apply Finset.sum_pos _ ⟨0,Finset.mem_range.mpr hn⟩
  intro i hi
  let p := familyAt d a i
  have hd := h.small
  obtain ⟨l,u⟩ := y_range h ha hu i (Finset.mem_range.mp hi).le
  have gap_pos : 0 < 19-radius d (run tick d turn0 a i).y := by
    unfold radius
    nlinarith
  have rp : 0 < radius d (run tick d turn0 a i).y := by unfold radius; nlinarith [h.upper]
  have pos : 0 < wellU p.2 := by
    unfold wellU
    apply Finset.sum_pos _ ⟨zeroSite,Finset.mem_univ _⟩
    intro j _
    change 0 < radialWell (density (axisChi (radius d (run tick d turn0 a i).y)))
    rw [density_axisChi,radialWell,chi0]
    apply div_pos _ (by norm_num)
    rw [show (6:ℕ) = 2*3 by decide,pow_mul]
    exact pow_pos (sq_pos_of_ne_zero (by nlinarith)) 3
  have nn (v : Site → C3) : 0 ≤ total v := by
    unfold total
    exact Finset.sum_nonneg fun _ _ => positive_density _
  have s : 0 ≤ selfU p.2 := by
    unfold selfU
    exact Finset.sum_nonneg fun _ _ => by positivity
  have k : 0 ≤ cost grid p.2.chi := by rw [← split]; exact add_nonneg (nonnegative _ _ _) (nonnegative _ _ _)
  change 0 < totalH p
  rw [decomposition,restH,chiOnly,motion]
  linarith only [nn (vel p).psiDot,nn (vel p).chiDot,pos,s,k,nonneg_shared grid p.2]

end
end
end LeanDarkEnergy.Stored
