import LeanDarkEnergy.CarrierObstruction

namespace LeanDarkEnergy.Persistence
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.NonuniformBudget
open LeanDarkEnergy.FaceFamily LeanDarkEnergy.RelaxationWindow
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.QuarterCell
noncomputable section
variable {dt : ℝ} {r : ℕ → ℝ} {z : ℕ → ℂ} {N : ℕ}

/-- Sum the centered lower bounds symmetrically from the middle.
The arbitrary first difference cancels. -/
theorem chord (x : ℕ → ℝ) (C : ℝ) (m : ℕ)
    (h : ∀ i, i+2 ≤ 2*m → C ≤ x (i+2)-2*x (i+1)+x i) :
    (m:ℝ)^2*C ≤ x (2*m)+x 0-2*x m := by
  let y := fun i => x (m+i)+x (m-i)
  have h1 (i : ℕ) (hi : i+2 ≤ m) :
      2*C ≤ y (i+2)-2*y (i+1)+y i := by
    have a := h (m+i) (by omega)
    have b := h (m-(i+2)) (by omega)
    rw [show m-(i+2)+2 = m-i by omega,show m-(i+2)+1 = m-(i+1) by omega] at b
    unfold y
    rw [← Nat.add_assoc m i 2,← Nat.add_assoc m i 1]
    linarith
  have d (i : ℕ) (hi : i < m) : (2*(i:ℝ)+1)*C ≤ y (i+1)-y i := by
    induction i with
    | zero =>
      have b := h (m-1) (by omega)
      rw [show m-1+2 = m+1 by omega,show m-1+1 = m by omega] at b
      simp only [y,Nat.add_zero,Nat.sub_zero]
      push_cast
      linarith
    | succ i ih =>
      push_cast
      linarith [ih (by omega),h1 i hi]
  have s (i : ℕ) (hi : i ≤ m) : (i:ℝ)^2*C ≤ y i - y 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast
      linarith [ih (by omega),d i hi]
  have b := s m le_rfl
  simp only [y,Nat.sub_self,Nat.add_zero,Nat.sub_zero,← two_mul] at b
  exact b

set_option maxRecDepth 4096 in
theorem impossible (tr : Trial dt r N) (hf : Free dt r z) : ¬ Band dt r N := by
  intro hb
  have len := length_bound tr hb
  let a := N-129
  have h (i : ℕ) (hi : i+2 ≤ 2*64) :
      7*dt^2*H r ≤ q z (a+(i+2))-2*q z (a+(i+1))+q z (a+i) := by
    rw [← Nat.add_assoc a i 2,← Nat.add_assoc a i 1]
    exact convex_tail tr hb hf (n := a+i+1) (by unfold a; omega) (by unfold a; omega)
  have middle : 0 ≤ q z (a+64) := Complex.normSq_nonneg _
  have c := chord (fun i => q z (a+i)) _ 64 h
  have left := end_load tr hb hf (n := a+0) (by unfold a; omega) (by unfold a; omega)
  have right := end_load tr hb hf (n := a+2*64) (by unfold a; omega) (by unfold a; omega)
  have hp := (well_size tr).1
  have lo := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/256 by norm_num) tr.fine 2
  norm_num only [Nat.cast_ofNat] at c
  linarith [mul_le_mul_of_nonneg_right lo hp.le]

theorem positive_well (tr : Trial dt r N) (z : ℕ → ℂ) {n : ℕ} (hn : n < N) :
    0 < well (trace r z n).2 := by
  obtain ⟨l,_,h,_⟩ := bounds tr hn
  have a : 0 < r (n+1)^2 := by linarith
  have b : 0 < D (r (n+1)) := by linarith [(well_size tr).1]
  rw [charge]
  exact mul_pos (mul_pos PreparedSplit.count_pos a) b

def within (dt : ℝ) (x : History) (N : ℕ) :=
  ∀ n < N, stepData dt (x n) (x (n+1)) ∈ Set.Icc (67/100) (70/100)

theorem no_band (tr : Trial dt r N) (hf : Free dt r z) :
    ¬ within dt (trace r z) N := by
  intro h
  have ht : 0 < dt := by linarith [tr.fine]
  apply impossible tr hf
  intro n hn
  have wp := positive_well tr z hn
  have p : 0 < 2*dt^2*well (trace r z n).2 := by positivity
  have l := (le_div_iff₀ p).mp (h n hn).1
  have u := (div_le_iff₀ p).mp (h n hn).2
  rw [inc_time,inc_time,charge] at l u
  unfold src
  constructor <;> apply le_of_mul_le_mul_left _ PreparedSplit.count_pos <;> linarith

theorem nonzero (r : ℕ → ℝ) (z : ℕ → ℂ) (n : ℕ)
    (h : faces (trace r z n).2) : z (n+1) ≠ 0 := by
  intro hz
  have k := h.1 0 0 0 (by decide) (by decide)
  simp only [trace,sample,PreparedSplit.flow,hz] at k
  simp at k

theorem no_persistence (tr : Trial dt r N)
    (live : ∀ n, sample r z (n+2) = push grid dt (sample r z n) (sample r z (n+1)))
    (nz : ∀ n, z (n+1) ≠ 0) :
    ¬ (∀ n < N, window dt (trace r z) (n+1) = 13/19) := by
  intro hw
  have ht : 0 < dt := by linarith [tr.fine]
  have hs := (every_prefix _ _ _ ht N (fun _ => positive_well tr z)).mp hw
  apply no_band tr (from_native dt r z live nz)
  intro n hn
  rw [hs n hn]
  constructor <;> norm_num

end
end LeanDarkEnergy.Persistence
