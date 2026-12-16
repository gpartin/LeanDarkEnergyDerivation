import LeanDarkEnergy.SpatialRelease
import LeanDarkEnergy.NonuniformBudget

/-! Capacity on every prefix of the exact native centered history. -/
namespace LeanDarkEnergy.IntervalCapacity
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.NonuniformBudget
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.PopulationBound LeanDarkEnergy.EnergyTransfer
noncomputable section
variable {S : Type} [Fintype S]

def inc (p : State S × State S) := total p.2.chi - total p.1.chi
def demand (g : C19Lattice S) (q : State S) :=
  load q + cost g (crossAreaField q)/chi0^2

def supply (g : C19Lattice S) (dt : ℝ) (p : State S × State S) :=
  let nxt := stepChi g p.2 p.1.chi dt
  move p.2.chi nxt + move p.2.chi p.1.chi + 2*dt^2*(well p.2 - cost g p.2.chi)

def used (g : C19Lattice S) (dt : ℝ) (q : State S) := 2*dt^2*demand g q

theorem one_step (g : C19Lattice S) (dt : ℝ) (p : State S × State S) :
    inc (p.2,push g dt p.1 p.2) - inc p = supply g dt p - used g dt p.2 := by
  have h := second_change g p.2 p.1.chi dt
  change total (stepChi g p.2 p.1.chi dt) - total p.2.chi -
      (total p.2.chi - total p.1.chi) = _
  unfold supply used demand
  dsimp only at h ⊢
  unfold budget at h
  linarith

def funds (g : C19Lattice S) (dt : ℝ) (q : ℕ → State S × State S) (n : ℕ) :=
  inc (q 0) + ∑ i ∈ Finset.range n, supply g dt (q i)

def spent (g : C19Lattice S) (dt : ℝ) (q : ℕ → State S × State S) (n : ℕ) :=
  ∑ i ∈ Finset.range n, used g dt (q i).2

theorem history (g : C19Lattice S) (dt : ℝ) (q : ℕ → State S × State S)
    (live : ∀ n, q (n+1) = ((q n).2, push g dt (q n).1 (q n).2)) (n : ℕ) :
    inc (q n) = funds g dt q n - spent g dt q n := by
  unfold funds spent
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,live]
    linarith [one_step g dt (q n)]

theorem all_prefixes (g : C19Lattice S) (dt : ℝ) (q : ℕ → State S × State S)
    (live : ∀ n, q (n+1) = ((q n).2, push g dt (q n).1 (q n).2)) (N : ℕ) :
    (∀ n < N, 0 < inc (q (n+1))) ↔
      ∀ n < N, spent g dt q (n+1) < funds g dt q (n+1) := by
  simp only [history g dt q live, sub_pos]

theorem upper_rate (g : C19Lattice S) (dt : ℝ) (q : ℕ → State S × State S)
    (live : ∀ n, q (n+1) = ((q n).2, push g dt (q n).1 (q n).2)) (n : ℕ) (v : ℝ) :
    (0 < inc (q n) ∧ inc (q n) ≤ v) ↔
    funds g dt q n - v ≤ spent g dt q n ∧ spent g dt q n < funds g dt q n := by
  rw [history g dt q live]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-- Prefix mean of total Psi intensity. Assumptions constrain the
live range of chi, not the spatial concentration of Psi. -/
theorem necessary (g : C19Lattice S) (dt : ℝ) (q : ℕ → State S × State S)
    (live : ∀ n, q (n+1) = ((q n).2, push g dt (q n).1 (q n).2))
    (n : ℕ) (b : ℝ) (floor : ∀ j < n, ∀ i, b ≤ density ((q j).2.chi i))
    (rise : 0 < inc (q n)) :
    2*dt^2*b*(∑ j ∈ Finset.range n, total (q j).2.psi) < funds g dt q n := by
  rw [history g dt q live] at rise
  apply lt_of_le_of_lt _ (sub_pos.mp rise)
  unfold spent
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2*dt^2)
  apply le_trans _ (le_add_of_nonneg_right (show 0 ≤ cost g (crossAreaField (q j).2)/chi0^2 from
    div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (positive_weight k) (positive_density _)) (sq_nonneg _)))
  unfold total load
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (floor j (Finset.mem_range.mp hj) i) (positive_density _)

theorem distance (u v : C3) :
    density (difference u v) ≤ 2*density u + 2*density v := by
  unfold density
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp [difference,Complex.normSq_apply]
  nlinarith [sq_nonneg ((u i).re + (v i).re),sq_nonneg ((u i).im + (v i).im)]

theorem graph_bound (g : C19Lattice S) (x : S → C3) : cost g x ≤ 96 * total x := by
  let J := fun e : C19Edge S => c19Weight e.2 *
      (density (x (g.neighbor e.1 e.2)) - density (x e.1))
  have h := closed_lattice_total_current_zero g J (by
    rintro ⟨i,d⟩
    simp [J,reverseEdge,LeanDarkEnergy.GeometryAudit.c19_reverse_weight,g.neighbor_reverse]
    ring)
  rw [Fintype.sum_prod_type] at h
  have hw : ∑ d : C19Neighbor, c19Weight d = 24 := by
    norm_num [Fin.sum_univ_succ,c19Weight]
  unfold cost total
  rw [← add_zero (96*_ : ℝ),← mul_zero (2:ℝ),← h, Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [show 96*density (x i) = ∑ d : C19Neighbor, 4*c19Weight d * density (x i) by
        rw [← Finset.sum_mul,← Finset.mul_sum,hw]; ring,
      Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  dsimp [J]
  linarith [mul_le_mul_of_nonneg_left (distance (x i) (x (g.neighbor i d))) (positive_weight d)]

set_option maxHeartbeats 800000 in
theorem exterior (u v : C3) :
    density (standardCross u v) ≤ density u * density v := by
  let z := ∑ i, starRingEnd ℂ (u i) * v i
  have h : density (standardCross u v) + Complex.normSq z = density u * density v := by
    simp [z,density,standardCross,Fin.sum_univ_succ,Complex.normSq_apply,Complex.mul_im,Complex.mul_re]
    ring
  linarith [Complex.normSq_nonneg z]

theorem demand_bound (g : C19Lattice S) (q : State S) :
    demand g q ≤ (1+96/361)*load q := by
  have h : total (crossAreaField q) ≤ load q := by
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm]
    exact exterior _ _
  have he := graph_bound g (crossAreaField q)
  unfold demand chi0
  linarith

theorem sufficient (g : C19Lattice S) (dt : ℝ) (q : ℕ → State S × State S)
    (live : ∀ n, q (n+1) = ((q n).2, push g dt (q n).1 (q n).2))
    (n : ℕ) (b : ℝ) (cap : ∀ j < n, ∀ i, density ((q j).2.chi i) ≤ b)
    (ok : 2*dt^2*(1+96/361)*b*(∑ j ∈ Finset.range n, total (q j).2.psi) < funds g dt q n) :
    0 < inc (q n) := by
  rw [history g dt q live]
  apply sub_pos.mpr
  apply lt_of_le_of_lt _ ok
  unfold spent
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have h : load (q j).2 ≤ b * total (q j).2.psi := by
    unfold total load
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (cap j (Finset.mem_range.mp hj) i) (positive_density _)
  rw [mul_assoc, mul_assoc]
  unfold used
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (demand_bound g _).trans (mul_le_mul_of_nonneg_left h (by norm_num))

end
end LeanDarkEnergy.IntervalCapacity
