import LeanDarkEnergy.RecoveryBounds

namespace LeanDarkEnergy.Persistence
noncomputable section
variable {dt : ℝ} {r : ℕ → ℝ} {z : ℕ → ℂ} {N : ℕ}

theorem distance (tr : Trial dt r N) (hb : Band dt r N) (a b : ℕ) (ha : a ≤ b)
    (h : b ≤ N) : r (b+1)-r (a+1) ≤ (b-a : ℝ)*(gap r/3840) := by
  have l : 0 < gap r := by unfold gap; linarith [tr.below]
  induction b with
  | zero => have : a = 0 := by omega
            simp [this]
  | succ b ih =>
    rcases ha.eq_or_lt with e|e
    · subst a; simp
    · have u := ih (by omega) (by omega)
      have k := (caps tr hb h).2.2
      unfold change at k
      push_cast
      linarith [mul_le_mul_of_nonneg_right tr.coarse l.le]

theorem length_bound (tr : Trial dt r N) (hb : Band dt r N) : 130 ≤ N := by
  have l : 0 < gap r := by unfold gap; linarith [tr.below]
  by_contra! h
  have k : (N:ℝ) < 130 := by exact_mod_cast h
  have u := distance tr hb 0 N (by omega) le_rfl
  norm_num at u
  linarith [tr.final,mul_lt_mul_of_pos_right k l]

theorem late (tr : Trial dt r N) (hb : Band dt r N) {n : ℕ}
    (hn : n < N) (close : N ≤ n+130) : D (r (n+1)) ≤ 34/100*H r := by
  have l : 0 < gap r := by unfold gap; linarith [tr.below]
  have e : (N:ℝ) ≤ n+130 := by exact_mod_cast close
  have low : r 1+gap r/5 ≤ r (n+1) := by
    linarith [tr.final,distance tr hb n N hn.le le_rfl,mul_le_mul_of_nonneg_right e l.le]
  have a := tr.start
  have b := tr.below
  have c := (tr.prior n hn).2
  unfold gap at low c
  have k : 361-r (n+1)^2 ≤ 805/1000*(361-r 1^2) := by
    nlinarith [mul_nonneg (show 0 ≤ (4/5)*(19-r 1)-(19-r (n+1)) by linarith)
      (show 0 ≤ 19+r (n+1) by linarith),
      mul_nonneg (show 0 ≤ (805/1000)*(19+r 1)-(4/5)*(19+r (n+1)) by linarith)
        (show 0 ≤ 19-r 1 by linarith)]
  have p := pow_le_pow_left₀ (by nlinarith : 0 ≤ 361-r (n+1)^2) k 5
  have m := pow_nonneg (by nlinarith : 0 ≤ 361-r 1^2) 5
  unfold H D
  rw [mul_pow] at p
  linarith

theorem required (tr : Trial dt r N) (hb : Band dt r N) (hf : Free dt r z)
    {n : ℕ} (hn : n < N) :
    30/100*D (r (n+1)) ≤ 409/361*q z n ∧
    409/361*q z n ≤ 33/100*D (r (n+1)) + 15/1000*H r := by
  obtain ⟨l,u⟩ := hb n hn
  have eq := balance dt r z hf n
  have m := (caps tr hb hn.le).2.1
  have k := (caps tr hb hn).2.1
  have a := (bounds tr hn).1
  have hp := (well_size tr).1
  have ht : 0 < dt := by linarith [tr.fine]
  have t : 0 < 2*dt^2*r (n+1)^2 := by
    exact mul_pos (by positivity) (by linarith)
  unfold src at l u
  constructor
  · apply le_of_mul_le_mul_left _ t
    linarith [sq_nonneg (change r n),sq_nonneg (change r (n+1))]
  · apply le_of_mul_le_mul_left _ t
    linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ dt^2*H r by positivity),
      mul_pos (sq_pos_of_pos ht) hp]

theorem start_load (tr : Trial dt r N) (hb : Band dt r N) (hf : Free dt r z) :
    26/100*H r ≤ q z 0 := by
  have h := (required tr hb hf (show 0 < N by have := length_bound tr hb; omega)).1
  change 30/100*H r ≤ _ at h
  linarith [(well_size tr).1]

theorem max_load (tr : Trial dt r N) (hb : Band dt r N) (hf : Free dt r z)
    {n : ℕ} (hn : n < N) : q z n ≤ 32/100*H r := by
  linarith [(required tr hb hf hn).2,(bounds tr hn).2.2.2.1,(well_size tr).1]

theorem end_load (tr : Trial dt r N) (hb : Band dt r N) (hf : Free dt r z)
    {n : ℕ} (hn : n < N) (close : N ≤ n+130) : q z n ≤ 114/1000*H r := by
  linarith [(required tr hb hf hn).2,late tr hb hn close,(well_size tr).1]

end
end LeanDarkEnergy.Persistence
