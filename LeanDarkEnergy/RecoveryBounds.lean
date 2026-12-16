import LeanDarkEnergy.Persistence

namespace LeanDarkEnergy.Persistence
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.FaceFamily
noncomputable section

def gap (r : ℕ → ℝ) := 19-r 1
def H (r : ℕ → ℝ) := D (r 1)
def src (dt : ℝ) (r : ℕ → ℝ) (n : ℕ) := 2*dt^2*r (n+1)^2*D (r (n+1))

/-- Stop at the first quarter recovery. Earlier motion can be nonzero. -/
structure Trial (dt : ℝ) (r : ℕ → ℝ) (N : ℕ) : Prop where
  fine : 1/256 ≤ dt
  coarse : dt ≤ 1/64
  start : 377/20 ≤ r 1
  below : r 1 < 19
  old : 37/2 ≤ r 0
  initial : 0 ≤ time r 0
  slow : time r 0 ^ 2 ≤ 1000*dt^2*H r
  prior : ∀ i < N, r 1 ≤ r (i+1) ∧ r (i+1) < r 1 + gap r/4
  final : r 1 + gap r/4 ≤ r (N+1)
  stop : r (N+1) ≤ 19

def Band (dt : ℝ) (r : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ n < N, 67/100*src dt r n ≤ time r (n+1)-time r n ∧
    time r (n+1)-time r n ≤ 70/100*src dt r n

variable {dt : ℝ} {r : ℕ → ℝ} {N : ℕ}

theorem well_size (tr : Trial dt r N) :
    0 < H r ∧ H r ≤ 12/10000000 ∧ H r ≤ (gap r)^2/20000 := by
  have l := tr.start
  have u := tr.below
  have h : 0 < gap r := by unfold gap; linarith
  have m : gap r ≤ 3/20 := by unfold gap; linarith
  have e : 361-r 1^2 = (19+r 1)*gap r := by unfold gap; ring
  have b : (19+r 1)^5 ≤ 38^5 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have a : (19+r 1)^5*gap r^3 ≤ 38^5*(3/20)^3 :=
    mul_le_mul b (pow_le_pow_left₀ h.le m 3) (by positivity) (by positivity)
  rw [H,D,e,mul_pow]
  have p : 0 < 19+r 1 := by linarith
  have k : 3*((19+r 1)^5*gap r^5)/19^8 ≤ gap r^2/20000 := by
    linarith [mul_le_mul_of_nonneg_right a (sq_nonneg (gap r)),sq_nonneg (gap r)]
  refine ⟨by positivity,?_,k⟩
  linarith [pow_le_pow_left₀ h.le m 2]

theorem bounds (tr : Trial dt r N) {n : ℕ} (hn : n < N) :
    355 ≤ r (n+1)^2 ∧ r (n+1)^2 ≤ 361 ∧
    H r / 5 ≤ D (r (n+1)) ∧ D (r (n+1)) ≤ H r ∧
    400 ≤ B (r (n+1)) ∧ B (r (n+1)) ≤ 409 := by
  obtain ⟨l,u⟩ := tr.prior n hn
  have a := tr.start
  have b := tr.below
  unfold gap at u
  have lo : 355 ≤ r (n+1)^2 := by nlinarith
  have hi : r (n+1)^2 ≤ 361 := by nlinarith
  have e : 3/4*(361-r 1^2) ≤ 361-r (n+1)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 19-r (n+1)-3/4*(19-r 1) by linarith)
      (show 0 ≤ 19+r 1 by linarith)]
  have p := pow_le_pow_left₀ (by nlinarith : 0 ≤ 3/4*(361-r 1^2)) e 5
  have q := pow_le_pow_left₀ (by linarith : 0 ≤ 361-r (n+1)^2)
    (show 361-r (n+1)^2 ≤ 361-r 1^2 by nlinarith) 5
  have m := pow_nonneg (by nlinarith : 0 ≤ 361-r 1^2) 5
  unfold H D B
  exact ⟨lo,hi,by linarith,by linarith,by linarith,by linarith⟩

theorem step_bounds (tr : Trial dt r N) (hb : Band dt r N) {n : ℕ} (hn : n < N) :
    90*dt^2*H r ≤ time r (n+1)-time r n ∧
    time r (n+1)-time r n ≤ 510*dt^2*H r := by
  obtain ⟨l,u,a,b,_⟩ := bounds tr hn
  have hp := (well_size tr).1
  obtain ⟨f,g⟩ := hb n hn
  unfold src at f g
  have lo := mul_le_mul l a (by positivity) (by linarith)
  have hi := mul_le_mul u b (by linarith) (by norm_num)
  constructor <;> linarith [mul_le_mul_of_nonneg_left lo (sq_nonneg dt),
    mul_le_mul_of_nonneg_left hi (sq_nonneg dt),mul_nonneg (sq_nonneg dt) hp.le]

theorem speed (tr : Trial dt r N) (hb : Band dt r N) (n : ℕ) (hn : n ≤ N) :
    90*dt^2*H r*n ≤ time r n ∧
    time r n ^ 2 ≤ dt^2*H r*(1000+1020*(r (n+1)^2-r 1^2)) := by
  have hp := (well_size tr).1
  induction n with
  | zero => simpa [mul_assoc,mul_left_comm,mul_comm] using And.intro tr.initial tr.slow
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨l,u⟩ := step_bounds tr hb hn
    have v : 0 ≤ time r n := le_trans (by positivity) a
    have p : 0 ≤ time r (n+1) := by linarith [mul_nonneg (sq_nonneg dt) hp.le]
    constructor
    · push_cast; linarith
    · have f := mul_le_mul_of_nonneg_right u (add_nonneg p v)
      have k := mul_le_mul_of_nonneg_left l (show 0 ≤ dt^2*H r by positivity)
      have e : time r (n+1) = r (n+2)^2-r (n+1)^2 := rfl
      linarith [congrArg (fun x => dt^2*H r*x) e, sq_nonneg (dt^2*H r)]

theorem caps (tr : Trial dt r N) (hb : Band dt r N) {n : ℕ} (hn : n ≤ N) :
    time r n ^ 2 ≤ 7000*dt^2*H r ∧
    change r n ^ 2 ≤ 52/10*dt^2*H r ∧
    change r n ≤ dt*gap r/60 := by
  have hp := (well_size tr).1
  have ht : 0 < dt := by linarith [tr.fine]
  have h := tr.start
  have a := tr.below
  have b : 0 < gap r := by unfold gap; linarith
  have rad (i : ℕ) (hi : i ≤ N) : r 1 ≤ r (i+1) ∧ r (i+1) ≤ 19 := by
    rcases hi.eq_or_lt with e|e
    · subst i; exact ⟨by linarith [tr.final],tr.stop⟩
    · obtain ⟨p,q⟩ := tr.prior i e
      unfold gap at q
      exact ⟨p,by linarith⟩
  obtain ⟨lo,hi⟩ := rad n hn
  have old : 37/2 ≤ r n := by
    cases n with
    | zero => exact tr.old
    | succ i => linarith [(rad i (by omega)).1]
  have bound : 1000+1020*(r (n+1)^2-r 1^2) ≤ 7000 := by nlinarith
  have k : time r n ^ 2 ≤ 7000*dt^2*H r := by
    linarith [(speed tr hb n hn).2,
      mul_le_mul_of_nonneg_left bound (show 0 ≤ dt^2*H r by positivity)]
  have e : time r n = change r n * (r (n+1)+r n) := by unfold time change; ring
  have m : change r n ^ 2 ≤ 52/10*dt^2*H r := by
    rw [e,mul_pow] at k
    have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 37)
      (show 37 ≤ r (n+1)+r n by linarith) 2
    linarith [mul_le_mul_of_nonneg_left l (sq_nonneg (change r n)),
      mul_nonneg (sq_nonneg dt) hp.le]
  refine ⟨k,m,?_⟩
  have f := mul_le_mul_of_nonneg_left (well_size tr).2.2 (sq_nonneg dt)
  nlinarith [show 0 < dt*gap r by positivity,sq_nonneg (dt*gap r)]

theorem duration (tr : Trial dt r N) (hb : Band dt r N) : (N:ℝ)*H r ≤ 1 := by
  have hp := (well_size tr).1
  have ht : 0 < dt := by linarith [tr.fine]
  have e := (caps tr hb (le_refl N)).1
  by_contra! h
  have l : 90*dt^2 ≤ time r N := by
    linarith [(speed tr hb N le_rfl).1,mul_le_mul_of_nonneg_left h.le (sq_nonneg dt)]
  have u := (well_size tr).2.1
  have d := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/256) tr.fine 2
  linarith [pow_le_pow_left₀ (by positivity) l 2,
    mul_le_mul_of_nonneg_left d (sq_nonneg dt),
    mul_le_mul_of_nonneg_left u (sq_nonneg dt),sq_pos_of_pos ht]

end
end LeanDarkEnergy.Persistence
