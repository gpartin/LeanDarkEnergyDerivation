import LeanDarkEnergy.MaterialLaunch

/-! P1/P2. Distributed occupation on a transverse quarter-turn carrier.
The axial envelopes and the longitudinal chi component remain complex. -/
namespace LeanDarkEnergy.Distributed
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.Concentration
noncomputable section

def twist (d : C19Neighbor) : ℂ :=
  let k := c19Coord 1 d + c19Coord 2 d
  if k = 0 then 1 else if k = 1 then Complex.I else
  if k = -1 then -Complex.I else -1

def axial (l x r : ℂ) (d : C19Neighbor) : ℂ :=
  if c19Coord 0 d = 1 then r else if c19Coord 0 d = -1 then l else x

set_option maxHeartbeats 1700000 in
theorem transverse_symbol (l x r : ℂ) :
    (∑ d : C19Neighbor, (c19Weight d : ℂ) * (x - twist d * axial l x r d)) =
      24*x-2*(l+r) := by
  norm_num [Fin.sum_univ_succ,c19Weight,axial,twist,c19Coord]
  ring

set_option maxHeartbeats 1700000 in
theorem plain_symbol (l x r : ℂ) :
    (∑ d : C19Neighbor, (c19Weight d : ℂ) * (x - axial l x r d)) =
      12*x-6*(l+r) := by
  norm_num [Fin.sum_univ_succ,c19Weight,axial,c19Coord]
  ring

theorem edge_pair (a b h k : ℂ) :
    (link a b + link h (Complex.I*k)) + (link a b + link h (-Complex.I*k)) =
      2*link a b := by
  simp [link,Complex.mul_im]
  ring

def step (prev x c l r : ℂ) (dt s m w gain : ℝ) : ℂ :=
  2*x-prev-(dt:ℂ)^2*((s:ℂ)*x+(gain:ℂ)*((m:ℂ)*(x*c)-2*w*(l+r))*starRingEnd ℂ c)

/-- w=3 on the plain component and 1 on the twisted one.
Charge orientation agrees with the experiments. -/
theorem component_change (prev x c l r : ℂ) (dt s m w gain : ℝ) :
    link (step prev x c l r dt s m w gain) x - link x prev =
      dt^2*(2*gain)*w*(link l (x*c)-link (x*c) r) := by
  simp [link,step,Complex.mul_im,Complex.mul_re,pow_two]
  ring

theorem slab_sum (n : ℕ) (j : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, (j i - j (i+1))) = j 0 - j n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- a and h are component charge changes after summing continuity.
x and y are their corresponding face transfers. -/
theorem split_ledger (a h f e x y : ℝ)
    (ha : a = 3*x) (hh : h = y) (hf : f = x+y) (he : e = 2*x) :
    f = a/3+h ∧ e = 2*a/3 ∧ f+e = a+h ∧ 2*f-e = 2*h := by
  and_intros <;> linarith

theorem face_test (a h : ℝ) :
    |2*a/3| < |a/3+h| ↔ 0 < (3*h-a)*(h+a) := by
  rw [← sq_lt_sq]
  constructor <;> intro h1 <;> nlinarith

theorem unchanged_twist (a f e : ℝ) (hf : f = a/3) (he : e = 2*a/3) :
    |e| = 2*|f| := by
  rw [show e = 2*f by linarith, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem bounded_transfer (q : ℕ → ℝ) (B r : ℝ) (N : ℕ)
    (lo : -B ≤ q 0) (hi : q N ≤ B)
    (gain : ∀ n < N, r ≤ q (n+1)-q n) : N*r ≤ 2*B := by
  have h := LeanDarkEnergy.PopulationBound.finite_budget (fun k => -q k) r N
    (fun k hk => by linarith [gain k hk])
  linarith

/-- Conditional on tracking both first-order loading balances. -/
theorem balance_response (d db da : ℝ)
    (h : da + d + db = 0 ∧ da + d + (80/27)*db + 48/361*d = 0) :
    db = -(48/361)/(80/27-1)*d ∧ (0 < db ↔ d < 0) := by
  have z := (LeanDarkEnergy.PlaneTransfer.release_balance d db da).mp h
  exact ⟨z.1, by constructor <;> intro hh <;> linarith [z.1]⟩

end
end LeanDarkEnergy.Distributed