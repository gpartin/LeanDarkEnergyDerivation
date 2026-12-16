import LeanDarkEnergy.FixedDensity

/-! The normalized collective response and its relation to the actual
centered increments. All sums are on the original directed C19 graph. -/
namespace LeanDarkEnergy.CollectiveResponse
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.NonuniformBudget
open LeanDarkEnergy.RelaxationSplit LeanDarkEnergy.IntervalCapacity
open LeanDarkEnergy.SpatialRelease
noncomputable section
variable {S : Type} [Fintype S]

def fraction (g : C19Lattice S) (q : State S) := budget g q / well q

theorem native (g : C19Lattice S) (q : State S) :
    budget g q = well q - resistance g q := by
  rw [radial,center,resistance]
  ring

theorem criterion (g : C19Lattice S) (q : State S) (hw : 0 < well q) :
    fraction g q = 13/19 ↔ 19*resistance g q = 6*well q := by
  rw [fraction,div_eq_iff hw.ne',native]
  constructor <;> intro h <;> linarith

def integrated (q : ℕ → State S × State S) (f : State S → ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, f (q j).2

def links (g : C19Lattice S) (dt : ℝ) (q : ℕ → State S × State S) (n : ℕ) :=
  ∑ j ∈ Finset.range n, kinematic g dt (q j)

theorem evolution (g : C19Lattice S) (dt : ℝ) (q : ℕ → State S × State S)
    (live : ∀ n, q (n+1) = ((q n).2, push g dt (q n).1 (q n).2)) (n : ℕ) :
    inc (q n) - inc (q 0) = links g dt q n + 2*dt^2*
      (integrated q well n - integrated q (resistance g) n) := by
  rw [cumulative g dt q live n]
  unfold integrated links center resistance
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem actual_criterion (g : C19Lattice S) (dt : ℝ) (q : ℕ → State S × State S)
    (live : ∀ n, q (n+1) = ((q n).2, push g dt (q n).1 (q n).2)) (n : ℕ)
    (ht : 0 < dt) (hw : 0 < integrated q well n) :
    (inc (q n)-inc (q 0))/(2*dt^2*integrated q well n) = 13/19 ↔
      19*(2*dt^2*integrated q (resistance g) n - links g dt q n) =
        6*(2*dt^2*integrated q well n) := by
  rw [evolution g dt q live n,div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

theorem prefix_band (g : C19Lattice S) (q : ℕ → State S × State S)
    (n : ℕ) (hn : 0 < n) (a b : ℝ)
    (h : ∀ j < n, 0 < well (q j).2 ∧ a < fraction g (q j).2 ∧ fraction g (q j).2 < b) :
    0 < integrated q well n ∧
    a < integrated q (budget g) n / integrated q well n ∧
    integrated q (budget g) n / integrated q well n < b := by
  have ne : (Finset.range n).Nonempty := ⟨0,Finset.mem_range.mpr hn⟩
  have hw : 0 < integrated q well n :=
    Finset.sum_pos (fun j hj => (h j (Finset.mem_range.mp hj)).1) ne
  refine ⟨hw,(lt_div_iff₀ hw).mpr ?_,(div_lt_iff₀ hw).mpr ?_⟩
  all_goals
    unfold integrated
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum_of_nonempty ne
    intro i hi
    obtain ⟨p,l,u⟩ := h i (Finset.mem_range.mp hi)
  · exact (lt_div_iff₀ p).mp l
  · exact (div_lt_iff₀ p).mp u

open LeanDarkEnergy.PreparedSplit LeanDarkEnergy.QuarterCell

theorem carrier (r : ℝ) (z : ℂ) :
    let q := init r 0 z
    well q = count * r^2 * (3*(361-r^2)^5/19^8) ∧
    budget grid q = count * r^2 * (3*(361-r^2)^5/19^8 - (409/361)*Complex.normSq z) := by
  obtain ⟨hw,hm,hf,he⟩ := ledger r 0 z
  dsimp only
  rw [radial,center,hw,hm,hf,he,restore,areaCost]
  constructor <;> ring

theorem exact_load (r : ℝ) (z : ℂ) (hr : 0 < r) (hd : r^2 < 361) (c : ℝ) :
    fraction grid (init r 0 z) = c ↔
      (409/361)*Complex.normSq z = (1-c)*(3*(361-r^2)^5/19^8) := by
  obtain ⟨hw,hb⟩ := carrier r z
  have hp := count_pos
  have hk : 0 < 361-r^2 := sub_pos.mpr hd
  rw [fraction,hb,hw,div_eq_iff (by positivity)]
  rw [mul_left_comm c, mul_right_inj' (by positivity : count*r^2 ≠ 0)]
  constructor <;> intro h <;> linarith

end
end LeanDarkEnergy.CollectiveResponse
