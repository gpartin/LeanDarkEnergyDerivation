import LeanDarkEnergy.ClumpDynamics

namespace LeanDarkEnergy.Clump
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.GeometryAudit LeanDarkEnergy.EnergyTransfer
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.PopulationBound
open LeanDarkEnergy.BlochCarrierReduction LeanDarkEnergy.PsiPhaseCurrent
open LeanDarkEnergy.IntervalCapacity LeanDarkEnergy.SpatialRelease
open LeanDarkEnergy.CollectiveResponse
noncomputable section
variable {S : Type} [Fintype S]

/-- Absolute component link size. This observable need not be conserved. -/
def magnitude (p : State S × State S) :=
  ∑ i, ∑ j, |(starRingEnd ℂ (p.1.psi i j) * p.2.psi i j).im|

theorem dominates (p : State S × State S) : |charge p| ≤ magnitude p := by
  unfold charge magnitude imagPair
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)

theorem link_bound (g : C19Lattice S) (dt A : ℝ) (x : ℕ → State S × State S)
    (live : Free g dt x) (h : 19*dt*A ≤ |charge (x 0)|) (j : ℕ) :
    19*dt*A ≤ magnitude (x j) := by
  exact h.trans (by rw [← conserved g dt x live j]; exact dominates _)

theorem component (a b : ℂ) (dt : ℝ) :
    40*dt*|(starRingEnd ℂ a*b).im| - 400*dt^2*Complex.normSq a ≤
      Complex.normSq (b-a) := by
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  rcases le_total 0 (a.re*b.im + -a.im*b.re) with h|h
  · rw [abs_of_nonneg h]
    nlinarith only [sq_nonneg (b.re-a.re+20*dt*a.im),sq_nonneg (b.im-a.im-20*dt*a.re)]
  · rw [abs_of_nonpos h]
    nlinarith only [sq_nonneg (b.re-a.re-20*dt*a.im),sq_nonneg (b.im-a.im+20*dt*a.re)]

theorem forward (a b : State S) (dt : ℝ) :
    40*dt*magnitude (a,b) - 400*dt^2*total a.psi ≤ move a.psi b.psi := by
  unfold magnitude total move density
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => component _ _ _

theorem backward (a b : State S) (dt : ℝ) :
    40*dt*magnitude (a,b) - 400*dt^2*total b.psi ≤ move b.psi a.psi := by
  have h : magnitude (a,b) = magnitude (b,a) := by
    unfold magnitude
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [← abs_neg]
    congr 1
    simp [Complex.mul_im]
    ring
  rw [h]
  exact forward b a dt

def LightLoad (q : State S) :=
  350*total q.psi ≤ load q ∧ selfCost q ≤ total q.psi

theorem pointwise (q : State S)
    (hb : ∀ i, 350 ≤ density (q.chi i)) (hp : ∀ i, density (q.psi i) ≤ 1) :
    LightLoad q := by
  unfold LightLoad selfCost total load
  rw [Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hb i) (positive_density _)
  · apply Finset.sum_le_sum
    intro i _
    nlinarith [positive_density (q.psi i), hp i]

theorem load_bound (g : C19Lattice S) (q : State S) (h : LightLoad q) :
    400*total q.psi + selfCost q + demand g q ≤ (751/350)*demand g q := by
  have h0 : 0 ≤ cost g (crossAreaField q)/chi0^2 :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun d _ =>
      mul_nonneg (positive_weight d) (positive_density _)) (sq_nonneg _)
  unfold demand
  linarith [h.1,h.2]

theorem increment (g : C19Lattice S) (dt A : ℝ) (ht : 0 < dt)
    (p : State S × State S) (h : LightLoad p.2)
    (h₀ : 19*dt*A ≤ magnitude p)
    (h₁ : 19*dt*A ≤ magnitude (p.2,push g dt p.1 p.2)) :
    2*dt^2*(760*A-(751/350)*demand g p.2) ≤
      slope (p.2,push g dt p.1 p.2) - slope p := by
  have f := forward p.2 (push g dt p.1 p.2) dt
  have b := backward p.1 p.2 dt
  have w := psi_balance g dt p
  dsimp only at w
  rw [w]
  have h₂ := mul_le_mul_of_nonneg_left (load_bound g p.2 h) (sq_nonneg dt)
  change 19*dt*A ≤ magnitude (p.1,p.2) at h₀
  linarith only [h₂,f,b,mul_le_mul_of_nonneg_left h₀ ht.le,
    mul_le_mul_of_nonneg_left h₁ ht.le]

end
end LeanDarkEnergy.Clump
