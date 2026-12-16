import LeanDarkEnergy.ClumpLoad

namespace LeanDarkEnergy.Clump
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.GeometryAudit LeanDarkEnergy.EnergyTransfer
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.PopulationBound
open LeanDarkEnergy.BlochCarrierReduction LeanDarkEnergy.PsiPhaseCurrent
open LeanDarkEnergy.IntervalCapacity LeanDarkEnergy.SpatialRelease
open LeanDarkEnergy.CollectiveResponse
noncomputable section
variable {S : Type} [Fintype S]

/-- The late interval is [a,a+n). A can be taken to be total initial Psi density. -/
def Window (x : ℕ → State S × State S) (a n : ℕ) (dt A : ℝ) :=
  (∀ j < n, LightLoad (x (a+j)).2) ∧
  (∀ j ≤ n, 19*dt*A ≤ magnitude (x (a+j)))

theorem from_charge (g : C19Lattice S) (x : ℕ → State S × State S)
    (a n : ℕ) (dt A : ℝ) (live : Free g dt x)
    (hQ : 19*dt*A ≤ |charge (x 0)|)
    (hb : ∀ j < n, ∀ i, 350 ≤ density ((x (a+j)).2.chi i))
    (hp : ∀ j < n, ∀ i, density ((x (a+j)).2.psi i) ≤ 1) :
    Window x a n dt A :=
  ⟨fun j hj => pointwise _ (hb j hj) (hp j hj),fun _ _ => link_bound g dt A x live hQ _⟩

theorem cumulative_bound (g : C19Lattice S) (x : ℕ → State S × State S)
    (a n : ℕ) (dt A : ℝ) (live : Free g dt x) (ht : 0 < dt)
    (h : Window x a n dt A) :
    2*dt^2*(760*A*n-(751/350)*(integrated x (demand g) (a+n)-integrated x (demand g) a))
      ≤ slope (x (a+n)) - slope (x a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih ⟨fun j hj => h.1 j (by omega), fun j hj => h.2 j (by omega)⟩
    have nxt := h.2 (n+1) le_rfl
    rw [← Nat.add_assoc, live] at nxt
    have last := increment g dt A ht (x (a+n)) (h.1 n (by omega)) (h.2 n (by omega)) nxt
    rw [← live (a+n)] at last
    unfold integrated at prev ⊢
    rw [← Nat.add_assoc a n 1,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
    linarith only [prev,last]

def demandSum (g : C19Lattice S) (x : ℕ → State S × State S) (a n : ℕ) :=
  integrated x (demand g) (a+n)-integrated x (demand g) a

/-- The endpoint condition is on the Psi increments alone. -/
theorem floor_cost (g : C19Lattice S) (x : ℕ → State S × State S)
    (a n : ℕ) (dt A : ℝ) (live : Free g dt x) (ht : 0 < dt)
    (h : Window x a n dt A)
    (slow : slope (x (a+n)) - slope (x a) < 2*dt^2*(760-(751/350)*320)*A*n) :
    320*A*n < demandSum g x a n := by
  have H := cumulative_bound g x a n dt A live ht h
  unfold demandSum
  by_contra! bad
  have H' := mul_le_mul_of_nonneg_left bad (sq_nonneg dt)
  linarith only [H,H',slow]

theorem long_window (dt A : ℝ) (n : ℕ) (hA : 0 < A) (hn : 1/32 ≤ n*dt^2) :
    4*A < 2*dt^2*(760-(751/350)*320)*A*n := by
  linarith only [hA,mul_le_mul_of_nonneg_left hn hA.le]

/-- Units include 2 dt^2, so no divisions by a possibly small well. -/
def base (dt : ℝ) (x : ℕ → State S × State S) (k : ℕ) :=
  2*dt^2*integrated x well k

def net (g : C19Lattice S) (dt : ℝ) (x : ℕ → State S × State S) (a n : ℕ) :=
  funds g dt x (a+n)-funds g dt x a - (base dt x (a+n)-base dt x a)

theorem allocation (g : C19Lattice S) (x : ℕ → State S × State S)
    (a n : ℕ) (dt : ℝ) (live : Free g dt x) :
    inc (x (a+n))-inc (x a) =
    base dt x (a+n)-base dt x a + net g dt x a n - 2*dt^2*demandSum g x a n := by
  rw [history g dt x live (a+n),history g dt x live a]
  unfold net demandSum spent used integrated
  simp only [← Finset.mul_sum]
  ring

theorem net_formula (g : C19Lattice S) (x : ℕ → State S × State S)
    (a n : ℕ) (dt : ℝ) :
    net g dt x a n = links g dt x (a+n) - links g dt x a -
    2*dt^2*(integrated x (fun q => cost g q.chi) (a+n) -
      integrated x (fun q => cost g q.chi) a) := by
  unfold net funds supply base integrated links RelaxationSplit.kinematic
  dsimp only
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

end
end LeanDarkEnergy.Clump
