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

def whole (N : ℕ) (p : Pair) := sumOver N (runFrom p) totalH
def bg (N : ℕ) (p : Pair) := sumOver N (runFrom p) restH
def signal (N : ℕ) (a b : Pair) :=
  (bg N a * whole N b - bg N b * whole N a) *
    ((whole N a - bg N a) - (whole N b - bg N b))

theorem nil_vel (p : Pair) (a : ∀ i, p.2.psi i = fun _ => 0)
    (b : ∀ i, p.2.chi i = fun _ => 0) (i : Site) (j : Fin 3) :
    (vel p).psiDot i j = -64*p.1.psi i j ∧ (vel p).chiDot i j = -64*p.1.chi i j := by
  fin_cases j <;> simp [vel,velocity,nextPair,push,stepVector,psiAcceleration,chiAcceleration,
    chiSpringResponse,c19Response,c3Scale,c3Conj,difference,a,b,standardCross] <;> constructor <;> ring

theorem end_data (p : Pair) (k : ℝ) (i : Site) (j : Fin 3) :
    (launch p k 1).1.psi i j = (1+(k:ℂ))*ray (p.2.psi i j) ∧
    (launch p k 1).1.chi i j = (1-(k:ℂ))*ray (p.2.chi i j) := by
  have z := nil_vel (mid p 1) (by simp [mid]) (by simp [mid]) i j
  have u (v : ℂ) : radialPart (ray v) (-64 * ray v) / 64 = -1 := by
    unfold radialPart
    rw [mul_left_comm,mul_comm (starRingEnd ℂ (ray v)),Complex.mul_conj,unit_ray]
    norm_num
  simp only [launch,kickC,kickP,z.1,z.2]
  simp only [mid,sub_self,Complex.ofReal_zero,zero_mul,zero_add,Complex.ofReal_one,one_mul,u]
  simp
  constructor <;> ring

theorem bounds (p : Pair) : 0 ≤ restH p ∧ motion p + restH p ≤ totalH p := by
  have nn (v : Site → C3) : 0 ≤ total v := Finset.sum_nonneg fun _ _ => positive_density _
  have s : 0 ≤ selfU p.2 := Finset.sum_nonneg fun _ _ => by positivity
  have k : 0 ≤ cost grid p.2.chi := by rw [← split]; exact add_nonneg (nonnegative _ _ _) (nonnegative _ _ _)
  have w : 0 ≤ wellU p.2 := Finset.sum_nonneg fun _ _ => by unfold radialWell; positivity
  constructor
  · unfold restH chiOnly
    linarith only [nn (vel p).chiDot,w,k]
  rw [decomposition]
  linarith only [s,nonneg_shared grid p.2]

theorem empty_run (p : Pair) (n : ℕ) :
    let q := runFrom (launch p (-1) 1) n
    (∀ i, q.1.psi i = fun _ => 0) ∧ (∀ i, q.2.psi i = fun _ => 0) := by
  induction n with
  | zero =>
    change (∀ i, (launch p (-1) 1).1.psi i = fun _ => 0) ∧ _
    exact ⟨fun i => funext fun j => by simp [(end_data p (-1) i j).1],
      by simp [runFrom,launch,mid]⟩
  | succ n ih =>
    rw [free_from _ n]
    let q := runFrom (launch p (-1) 1) n
    have g : areaResponse grid q.2 = fun _ _ => 0 := by
      have w (i : Site) : crossAreaField q.2 i = fun _ => 0 := by
        funext j
        fin_cases j <;> simp [crossAreaField,q,ih.2,standardCross]
      funext i j
      simp [areaResponse,c19Response,w]
    refine ⟨ih.2,fun i => ?_⟩
    funext j
    unfold q at g
    fin_cases j <;> simp [push,stepVector,psiAcceleration,ih.1,ih.2,g,standardCross]

section
attribute [local irreducible] grid motion totalH restH wellU total vel cost shared

theorem endpoint (p : Pair) (N : ℕ) (hn : 0 < N) :
    signal N (launch p 1 1) (launch p (-1) 1) ≠ 0 := by
  let a := launch p 1 1
  let b := launch p (-1) 1
  have e : whole N b = bg N b := by
    unfold whole bg sumOver
    exact Finset.sum_congr rfl fun n _ => zero_pair _ (empty_run p n).1 (empty_run p n).2
  have m : 0 < motion a := by
    unfold motion total density
    apply div_pos _ (by norm_num)
    apply Finset.sum_pos _ ⟨zeroSite,Finset.mem_univ _⟩
    intro i _
    apply Finset.sum_pos _ ⟨0,Finset.mem_univ _⟩
    intro j _
    rw [(nil_vel a (by simp [a,launch,mid]) (by simp [a,launch,mid]) i j).1]
    unfold a
    rw [(end_data p 1 i j).1,map_mul,map_mul,unit_ray]
    norm_num [Complex.normSq_apply]
  have pos : 0 < bg N b := by
    unfold bg sumOver
    apply Finset.sum_pos' (fun n _ => (bounds (runFrom b n)).1)
    refine ⟨0,Finset.mem_range.mpr hn,?_⟩
    change 0 < restH b
    have w : 0 < wellU b.2 := by
      unfold wellU
      apply Finset.sum_pos _ ⟨zeroSite,Finset.mem_univ _⟩
      intro i _
      norm_num [b,launch,mid,density,radialWell,chi0]
    have k : 0 ≤ cost grid b.2.chi := by rw [← split]; exact add_nonneg (nonnegative _ _ _) (nonnegative _ _ _)
    have h : 0 ≤ total (vel b).chiDot := by
      unfold total
      exact Finset.sum_nonneg fun _ _ => positive_density _
    unfold restH chiOnly
    linarith only [w,k,h]
  have lt : bg N a < whole N a := by
    unfold whole bg sumOver
    apply Finset.sum_lt_sum
    · intro n _
      have h : 0 ≤ motion (runFrom a n) := by
        unfold motion total
        exact div_nonneg (Finset.sum_nonneg fun _ _ => positive_density _) (by norm_num)
      exact le_trans (le_add_of_nonneg_left h) (bounds _).2
    exact ⟨0,Finset.mem_range.mpr hn,lt_of_lt_of_le (lt_add_of_pos_left _ m) (bounds a).2⟩
  change signal N a b ≠ 0
  unfold signal
  rw [e,sub_self,sub_zero,mul_comm (bg N b)]
  exact mul_ne_zero (sub_ne_zero.mpr (mul_lt_mul_of_pos_right lt pos).ne) (sub_pos.mpr lt).ne'

end
end
end LeanDarkEnergy.Matched
