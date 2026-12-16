import LeanDarkEnergy.SlowCompatibility

/-! Finite nonlinear work and forced-wave accounting. -/
namespace LeanDarkEnergy.FiniteBudget
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.PopulationBound
open LeanDarkEnergy.EnergyTransfer
noncomputable section

/-- The gyroscopic term in the rotating centered equation does no work. -/
def scaledForce (m s : ℝ) (a b c : C3) : C3 :=
  fun j => (m:ℂ)*(c j-2*b j+a j) + Complex.I*s*(c j-a j)

theorem kinetic_work (m s : ℝ) (a b c : C3) :
    realPair (scaledForce m s a b c) (difference a c) =
    m*density (difference b c) - m*density (difference a b) := by
  unfold realPair density
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [difference,scaledForce,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

/-- Express the lab acceleration in the co-rotating frame and subtract
the centripetal acceleration. No force is changed by this identity. -/
theorem rotate_force (m s : ℝ) (a b c : C3) (j : Fin 3) :
    ((m:ℂ)+Complex.I*s)*c j - 2*b j + ((m:ℂ)-Complex.I*s)*a j +
      2*(1-(m:ℂ))*b j = scaledForce m s a b c j := by
  unfold scaledForce
  ring

variable {S : Type} [Fintype S]
def kineticLink (m : ℝ) (a b : State S) :=
  ∑ i, (m*density (difference (a.psi i) (b.psi i)) + density (difference (a.chi i) (b.chi i)))

def budget (g : C19Lattice S) (m dt : ℝ) (a b : State S) :=
  kineticLink m a b + dt^2*(excess g a + excess g b)

def work (g : C19Lattice S) (m s dt : ℝ) (a b c : State S) :=
  dt^2*(excess g c - excess g a) +
  ∑ i, (realPair (scaledForce m s (a.psi i) (b.psi i) (c.psi i)) (difference (a.psi i) (c.psi i)) +
        realPair (scaledForce 1 0 (a.chi i) (b.chi i) (c.chi i)) (difference (a.chi i) (c.chi i)))

theorem exact_step (g : C19Lattice S) (m s dt : ℝ) (a b c : State S) :
    budget g m dt b c - budget g m dt a b = work g m s dt a b c := by
  unfold budget kineticLink work
  simp_rw [kinetic_work,one_mul]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

theorem cumulative (g : C19Lattice S) (q : ℕ → State S) (m s dt : ℝ) (n : ℕ) :
    budget g m dt (q n) (q (n+1)) ≤ budget g m dt (q 0) (q 1) +
      ∑ j ∈ Finset.range n, max 0 (work g m s dt (q j) (q (j+1)) (q (j+2))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hw := exact_step g m s dt (q n) (q (n+1)) (q (n+2))
    have ht := le_max_right (0:ℝ) (work g m s dt (q n) (q (n+1)) (q (n+2)))
    linarith

theorem pointwise_budget (g : C19Lattice S) (q : ℕ → State S) (m s dt : ℝ) (n : ℕ)
    (hm : 0 ≤ m) (h : ∀ j i, j ≤ n+1 → density ((q j).chi i) ≤ chi0^2/2) (i : S) :
    dt^2*((density ((q (n+1)).chi i)-b0)^2*(1481/1296)) ≤
    4*(budget g m dt (q 0) (q 1) +
      ∑ j ∈ Finset.range n, max 0 (work g m s dt (q j) (q (j+1)) (q (j+2)))) := by
  have ha := pointwise_bound g (q n) (fun k => h n k (by omega)) i
  have hb := pointwise_bound g (q (n+1)) (fun k => h (n+1) k le_rfl) i
  have he : 0 ≤ excess g (q n) := by
    nlinarith [sq_nonneg (density ((q n).chi i)-b0)]
  have hk : 0 ≤ kineticLink m (q n) (q (n+1)) :=
    Finset.sum_nonneg fun k _ => add_nonneg (mul_nonneg hm (positive_density _)) (positive_density _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cumulative g q m s dt n) (by norm_num))
  unfold budget
  linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg dt),mul_nonneg (sq_nonneg dt) he]

/-- Two consecutive zero errors mean the numerical initial layers agree
with the comparison wave. f includes the full nonlinear remainder. -/
def forced (e f : ℕ → ℂ) (z w : ℂ) : Prop :=
  e 0 = 0 ∧ e 1 = 0 ∧ ∀ n, e (n+2) - (z+w)*e (n+1) + e n = f n

def cost (f : ℕ → ℂ) (n : ℕ) := ∑ j ∈ Finset.range n, ‖f j‖

theorem first_order (e f : ℕ → ℂ) (z w : ℂ) (h : forced e f z w)
    (hi : z*w = 1) (hw : ‖w‖ = 1) (n : ℕ) :
    ‖e (n+1)-z*e n‖ ≤ cost f n := by
  induction n with
  | zero => simp [h.1,h.2.1,cost]
  | succ n ih =>
    have step : e (n+2)-z*e (n+1) = w*(e (n+1)-z*e n) + f n := by
      linear_combination h.2.2 n + e n*hi
    change ‖e (n+2)-z*e (n+1)‖ ≤ _
    rw [step]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul,hw,one_mul]
    unfold cost at *
    rw [Finset.sum_range_succ]
    exact add_le_add ih le_rfl

theorem wave_bound (e f : ℕ → ℂ) (z w : ℂ) (h : forced e f z w)
    (hi : z*w = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (n : ℕ) :
    ‖e (n+1)‖ ≤ n*cost f n ∧ ‖z-w‖*‖e (n+1)‖ ≤ 2*cost f n := by
  have sw : forced e f w z := by simpa [forced,add_comm w z] using h
  have hwz : w*z = 1 := by rwa [mul_comm]
  have step (k : ℕ) := first_order e f z w h hi hw k
  constructor
  · induction n with
    | zero => simp [h.2.1]
    | succ n ih =>
      have hc : cost f n ≤ cost f (n+1) := by
        unfold cost
        rw [Finset.sum_range_succ]
        exact le_add_of_nonneg_right (norm_nonneg _)
      have he := norm_sub_norm_le (e (n+2)) (z*e (n+1))
      rw [norm_mul,hz,one_mul] at he
      push_cast
      linarith [step (n+1),mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)]
  · rw [← norm_mul]
    have eq : (z-w)*e (n+1) =
        z*(e (n+1)-w*e n) - w*(e (n+1)-z*e n) := by ring
    rw [eq]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_mul,norm_mul,hz,hw,one_mul,one_mul]
    linarith [step n,first_order e f w z sw hwz hz n]

end
end LeanDarkEnergy.FiniteBudget
