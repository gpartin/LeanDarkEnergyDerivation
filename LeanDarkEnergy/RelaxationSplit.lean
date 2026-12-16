import LeanDarkEnergy.CapacityBridge
import LeanDarkEnergy.IntervalCapacity
import LeanDarkEnergy.TransportEnergy

/-! Native radial response on a closed lattice. There is one local
term per site. Opposing work and signed recovery have different signs. -/
namespace LeanDarkEnergy.RelaxationSplit
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.NonuniformBudget
open LeanDarkEnergy.BlochCarrierReduction LeanDarkEnergy.TransportSplit
open LeanDarkEnergy.TransportEnergy LeanDarkEnergy.PopulationBound
open LeanDarkEnergy.PsiPhaseCurrent LeanDarkEnergy.EnergyTransfer
open LeanDarkEnergy.SpatialRelease
noncomputable section
variable {S : Type} [Fintype S]

def shell (f : Bool) (g : C19Lattice S) (x : S → C3) :=
  ∑ i, ∑ d, weight f d * density (difference (x i) (x (g.neighbor i d)))

def drag (f : Bool) (g : C19Lattice S) (q : State S) :=
  shell f g (crossAreaField q)/chi0^2 + shell f g q.chi

def center (q : State S) := well q - load q

theorem split (g : C19Lattice S) (x : S → C3) :
    shell true g x + shell false g x = cost g x := by
  unfold shell cost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [← add_mul,split_weight]

theorem nonnegative (f : Bool) (g : C19Lattice S) (x : S → C3) :
    0 ≤ shell f g x := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro d _
  apply mul_nonneg _ (positive_density _)
  unfold weight
  split_ifs
  · exact positive_weight d
  · exact le_rfl

theorem opposes (f : Bool) (g : C19Lattice S) (q : State S) :
    0 ≤ drag f g q :=
  add_nonneg (div_nonneg (nonnegative _ _ _) (sq_nonneg _)) (nonnegative _ _ _)

/-- Each group separately equals the radial projection of the
corresponding force with its sign reversed. -/
theorem bond_work (f : Bool) (g : C19Lattice S) (x : S → C3) :
    2*(∑ i, ∑ d, weight f d * grad (x i) (x (g.neighbor i d))) =
      shell f g x := by
  let J : C19Edge S → ℝ := fun e => weight f e.2 *
    (density (x e.1) - density (x (g.neighbor e.1 e.2)))
  have h := closed_lattice_total_current_zero g J (by
    rintro ⟨i,d⟩
    simp [J,reverseEdge,reverse_weight,g.neighbor_reverse]
    ring)
  rw [Fintype.sum_prod_type] at h
  rw [← sub_eq_zero, ← h]
  unfold shell
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  dsimp [J]
  rw [← polarization]
  ring

theorem radial (g : C19Lattice S) (q : State S) :
    budget g q = center q - drag true g q - drag false g q := by
  unfold budget center drag
  rw [← split,← split]
  ring

theorem step (g : C19Lattice S) (q : State S) (old : S → C3) (dt : ℝ) :
    let nxt := stepChi g q old dt
    total nxt - total q.chi =
      (total q.chi - total old) + move q.chi nxt + move q.chi old +
      2*dt^2*(center q - drag true g q - drag false g q) := by
  rw [← radial]
  have h := second_change g q old dt
  dsimp only at h ⊢
  linarith

def kinematic (g : C19Lattice S) (dt : ℝ) (p : State S × State S) :=
  move p.2.chi (stepChi g p.2 p.1.chi dt) + move p.2.chi p.1.chi

open LeanDarkEnergy.IntervalCapacity in
theorem cumulative (g : C19Lattice S) (dt : ℝ) (q : ℕ → State S × State S)
    (live : ∀ n, q (n+1) = ((q n).2, push g dt (q n).1 (q n).2)) (n : ℕ) :
    inc (q n) = inc (q 0) +
      (∑ j ∈ Finset.range n, kinematic g dt (q j)) + 2*dt^2*
      ((∑ j ∈ Finset.range n, center (q j).2) -
       (∑ j ∈ Finset.range n, drag true g (q j).2) -
       (∑ j ∈ Finset.range n, drag false g (q j).2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    rw [live n]
    have hs := step g (q n).2 (q n).1.chi dt
    dsimp only at hs
    rw [add_assoc (_ - _) (move _ _) (move _ _)] at hs
    change inc ((q n).2,push g dt (q n).1 (q n).2) = inc (q n) +
      kinematic g dt (q n) + 2*dt^2*(center (q n).2 -
      drag true g (q n).2 - drag false g (q n).2) at hs
    rw [hs,ih]
    ring

theorem signed_exclusion (g : C19Lattice S) (q : State S) (pos : 0 < budget g q) :
    13 * budget g q < 19 * (center q - drag false g q) := by
  rw [radial] at pos ⊢
  linarith [opposes true g q]

def resistance (g : C19Lattice S) (q : State S) :=
  load q + drag true g q + drag false g q

theorem resistance_test (g : C19Lattice S) (q : State S) :
    19*(load q + drag false g q) = 13*resistance g q ↔
      6*(load q + drag false g q) = 13*drag true g q := by
  unfold resistance
  constructor <;> intro h <;> linarith

/-- The area cost alone is too small to reach a 6/19 face share. -/
theorem spring_required (g : C19Lattice S) (q : State S)
    (target : 19*(load q + drag false g q) = 13*resistance g q) :
    (6/13-96/361)*load q ≤ shell true g q.chi := by
  have hb := LeanDarkEnergy.IntervalCapacity.demand_bound g q
  unfold LeanDarkEnergy.IntervalCapacity.demand chi0 at hb
  rw [← split] at hb
  have ht := (resistance_test g q).mp target
  have hn := opposes false g q
  unfold drag chi0 at ht hn
  linarith [nonnegative false g (crossAreaField q)]

def pattern (g : C19Lattice S) (x : S → C3) : Prop :=
  ∀ i d, x (g.neighbor i d) = fun j => quarter d * x i j

theorem twisted (f : Bool) (g : C19Lattice S) (x : S → C3)
    (h : pattern g x) : shell f g x = 24 * total x := by
  unfold shell total
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [h i,scaled_difference,← mul_assoc]
  rw [← Finset.sum_mul,group_factor]

omit [Fintype S] in
theorem current_split (g : C19Lattice S) (q : State S)
    (h : pattern g (crossAreaField q)) (i : S) (d : C19Neighbor) :
    phaseInflow (c19Weight d) (crossAreaField q i)
      (crossAreaField q (g.neighbor i d)) =
      2*c19Weight d/chi0^2*((quarter d).im * density (crossAreaField q i)) := by
  rw [h i d,quarter_current]

theorem equal_drag (g : C19Lattice S) (q : State S)
    (h : pattern g (crossAreaField q)) (hp : total (crossAreaField q) = load q)
    (flat : ∀ i j, q.chi i = q.chi j) (f : Bool) :
    drag f g q = (24/361)*load q := by
  have no : shell f g q.chi = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro d _
    rw [flat (g.neighbor i d) i]
    simp [density,difference]
  unfold drag chi0
  rw [no,twisted f g _ h,hp]
  ring

theorem carrier_ratios (g : C19Lattice S) (q : State S)
    (h : pattern g (crossAreaField q)) (hp : total (crossAreaField q) = load q)
    (flat : ∀ i j, q.chi i = q.chi j) (hl : 0 < load q) :
    budget g q = well q - (409/361)*load q ∧
    (load q + drag false g q)/resistance g q = 385/409 ∧
    drag false g q/(drag true g q + drag false g q) = 1/2 ∧
    (load q + drag false g q)/resistance g q ≠ 13/19 := by
  rw [radial]
  unfold center resistance
  rw [equal_drag g q h hp flat true,equal_drag g q h hp flat false]
  have hd : 0 < load q + 24/361*load q + 24/361*load q := by positivity
  have he : 0 < 24/361*load q + 24/361*load q := by positivity
  refine ⟨by ring, (div_eq_iff hd.ne').mpr (by ring), (div_eq_iff he.ne').mpr (by ring), ?_⟩
  rw [(div_eq_iff hd.ne').mpr (show load q + 24/361*load q =
    385/409*(load q+24/361*load q+24/361*load q) by ring)]
  norm_num

end
end LeanDarkEnergy.RelaxationSplit
