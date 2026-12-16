import LeanDarkEnergy.FaceSelection

/-! P2.1 and the radial ledger of P2.2. The energy shift is a diagnostic,
not a modification of the native potential. -/
namespace LeanDarkEnergy.PopulationBound
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.EnergyTransfer
noncomputable section

def p0 : ℝ := 32*chi0^2/81
def b0 : ℝ := chi0^2/3
def omegaSq : ℝ := p0+b0
def restoring (p b : ℝ) : ℝ := p + 3*(b-chi0^2)^5/chi0^8
def localRot (p b : ℝ) : ℝ := radialWell b + b*p/2 + p^2/4 - omegaSq*p/2

theorem matched : restoring p0 b0 = 0 ∧ omegaSq = 59*chi0^2/81 := by
  norm_num [restoring,p0,b0,omegaSq,chi0]

theorem restoring_order (p b : ℝ) :
    restoring p b < 0 ↔ p < 3*(chi0^2-b)^5/chi0^8 := by
  unfold restoring
  rw [show 3*(b-chi0^2)^5/chi0^8 = -(3*(chi0^2-b)^5/chi0^8) by ring]
  constructor <;> intro h <;> linarith

def margin (s : ℝ) : ℝ :=
  s^4 + 10*s^3/3 + 29*s^2/6 + 217*s/54 + 1481/1296

set_option maxHeartbeats 800000 in
theorem finite_gap (p b : ℝ) :
    4*(localRot p b - localRot p0 b0) =
      (p+b-omegaSq)^2 + (b-b0)^2*margin (1/2-b/chi0^2) := by
  unfold localRot margin radialWell omegaSq p0 b0 chi0
  ring

theorem lower_gap (p b : ℝ) (h : b ≤ chi0^2/2) :
    (p+b-omegaSq)^2 + (b-b0)^2*(1481/1296) ≤
      4*(localRot p b - localRot p0 b0) := by
  rw [finite_gap]
  have hs : 0 ≤ 1/2-b/chi0^2 := by unfold chi0 at *; linarith
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold margin
  exact le_add_of_nonneg_left (by positivity)

theorem radial_curvature (x y : ℝ) :
    x^2 + 2*x*y + 80/27*y^2 = (x+y)^2 + 53/27*y^2 := by ring

variable {S : Type}
def penalty (q : State S) (i : S) : ℝ :=
  (density (q.psi i)+density (q.chi i)-omegaSq)^2 +
    (density (q.chi i)-b0)^2*(1481/1296)

def excess [Fintype S] (g : C19Lattice S) (q : State S) : ℝ :=
  potential g q - ∑ i, (omegaSq*density (q.psi i)/2 + localRot p0 b0)

theorem positive_density (v : C3) : 0 ≤ density v := by
  unfold density
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem positive_weight (d : C19Neighbor) : 0 ≤ c19Weight d := by
  unfold c19Weight
  split <;> norm_num

theorem lattice_gap [Fintype S] (g : C19Lattice S) (q : State S)
    (h : ∀ i, density (q.chi i) ≤ chi0^2/2) :
    (∑ i, penalty q i) ≤ 4 * excess g q := by
  have step : (∑ i, penalty q i) ≤
      4 * (∑ i, (localRot (density (q.psi i)) (density (q.chi i)) - localRot p0 b0)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => lower_gap _ _ (h i)
  refine le_trans step (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold excess potential
  rw [le_sub_iff_add_le, ← Finset.sum_add_distrib]
  apply le_trans _ (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ =>
    mul_nonneg (by have := positive_weight e.2; positivity) (positive_density _)))
  apply le_trans _ (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ =>
    mul_nonneg (by have := positive_weight e.2; unfold chi0; positivity) (positive_density _)))
  apply Finset.sum_le_sum
  intro i _
  unfold localRot
  linarith

/-- Relative kinetic energy may be added freely. This is a pointwise
bound, with no assumption of exact discrete Hamiltonian conservation. -/
theorem pointwise_bound [Fintype S] (g : C19Lattice S) (q : State S)
    (h : ∀ i, density (q.chi i) ≤ chi0^2/2) (i : S) :
    (density (q.chi i)-b0)^2*(1481/1296) ≤ 4*excess g q := by
  classical
  refine le_trans ?_ (lattice_gap g q h)
  have hh : penalty q i ≤ ∑ j, penalty q j :=
    Finset.single_le_sum (f := penalty q) (fun j _ => by unfold penalty; positivity)
      (Finset.mem_univ i)
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) hh

def stepVector (prev now force : C3) (dt : ℝ) : C3 :=
  fun j => 2*now j - prev j + (dt:ℂ)^2 * force j

theorem centered_density (prev now force : C3) (dt : ℝ) :
    let nxt := stepVector prev now force dt
    density nxt - 2*density now + density prev =
      density (difference now nxt) + density (difference now prev) +
      2*dt^2*realPair now force := by
  dsimp only
  unfold density realPair
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [difference,stepVector,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
  ring

theorem falling_requires_inward (prev now force : C3) (dt : ℝ)
    (h : density (stepVector prev now force dt) - density now <
         density now - density prev) : realPair now force < 0 := by
  have e := centered_density prev now force dt
  dsimp only at e
  by_contra! hn
  have hp : 0 ≤ 2*dt^2*realPair now force := by positivity
  linarith [positive_density (difference now (stepVector prev now force dt)),
    positive_density (difference now prev)]

/-- Constant minimum drop is impossible forever, even on a nonuniform
lattice. This does not forbid slower asymptotic decay. -/
theorem finite_budget (b : ℕ → ℝ) (r : ℝ) (N : ℕ) (h : ∀ n < N, b (n+1) ≤ b n - r) :
    b N + N*r ≤ b 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h0 := ih (fun k hk => h k (by omega))
    push_cast
    linarith [h n (by omega)]

theorem no_permanent_drop (q : ℕ → C3) (r : ℝ) (hr : 0 < r) :
    ¬ ∀ n, density (q (n+1)) ≤ density (q n) - r := by
  intro h
  obtain ⟨n,hn⟩ := exists_nat_gt (density (q 0)/r)
  have hb := finite_budget (fun n => density (q n)) r n (fun k _ => h k)
  have hc := (div_lt_iff₀ hr).mp hn
  linarith [positive_density (q n)]

end
end LeanDarkEnergy.PopulationBound
