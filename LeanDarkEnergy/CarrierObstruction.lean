import LeanDarkEnergy.RequiredLoad

namespace LeanDarkEnergy.Persistence
open LeanDarkEnergy.CarrierCapacity
noncomputable section
variable {dt : ℝ} {r : ℕ → ℝ} {z : ℕ → ℂ} {N : ℕ}

def energy (dt : ℝ) (r : ℕ → ℝ) (z : ℕ → ℂ) (n : ℕ) :=
  E (w dt r z n) (z (n+1)) (z n)

theorem freq (tr : Trial dt r N) (hb : Band dt r N) (hf : Free dt r z)
    {n : ℕ} (hn : n < N) : 400*dt^2 ≤ w dt r z n ∧ w dt r z n ≤ 410*dt^2 ∧
    w dt r z n ≤ 101/1000 := by
  obtain ⟨l,u⟩ := (bounds tr hn).2.2.2.2
  have p : 0 ≤ q z n := Complex.normSq_nonneg _
  have a := max_load tr hb hf hn
  have b := (well_size tr).2.1
  have c := pow_le_pow_left₀ (show 0 ≤ dt by linarith [tr.fine]) tr.coarse 2
  have k : w dt r z n ≤ 410*dt^2 := by
    rw [w,mul_comm (410:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  exact ⟨by rw [w,mul_comm (400:ℝ)]
            exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _),k,by linarith⟩

theorem seed (tr : Trial dt r N) (hb : Band dt r N) (hf : Free dt r z) :
    101*dt^2*H r ≤ energy dt r z 0 := by
  have h := start_load tr hb hf
  have p := (well_size tr).1
  obtain ⟨l,_,u⟩ := freq tr hb hf (show 0 < N by have := length_bound tr hb; omega)
  have e : 389*dt^2 ≤ w dt r z 0 * (1-w dt r z 0/4) := by
    have k := mul_le_mul l (show 974/1000 ≤ 1-w dt r z 0/4 by linarith)
      (by norm_num) (by linarith [sq_nonneg dt])
    linarith [sq_nonneg dt]
  have m := mul_le_mul e h (by positivity) (by linarith [sq_nonneg dt])
  apply le_trans _ (coercive _ _ _)
  change _ ≤ _ * q z 0
  linarith [mul_nonneg (sq_nonneg dt) p.le]

theorem drag_bound (tr : Trial dt r N) (hb : Band dt r N) (hf : Free dt r z)
    {n : ℕ} (hn : n+1 < N) :
    energy dt r z n - energy dt r z (n+1) ≤
      dt^2*(B (r (n+2))-B (r (n+1))+H r)*(32/100*H r) := by
  have t : 0 ≤ time r (n+1) :=
    le_trans (by have := (well_size tr).1; positivity) (speed tr hb _ hn.le).1
  have k : B (r (n+1)) ≤ B (r (n+2)) := by unfold time at t; unfold B; linarith
  have h := (well_size tr).1
  have u := max_load tr hb hf hn
  have l := max_load tr hb hf (show n < N by omega)
  have p : 0 ≤ q z n := Complex.normSq_nonneg _
  have v : 0 ≤ q z (n+1) := Complex.normSq_nonneg _
  have hw : |w dt r z n - w dt r z (n+1)| ≤
      dt^2*(B (r (n+2))-B (r (n+1))+H r) := by
    unfold w
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply abs_le.mpr
    constructor <;> linarith
  have m := mul_le_mul hw (dot_bound (z (n+2)) (z (n+1)) _ u l)
    (abs_nonneg _) ((abs_nonneg _).trans hw)
  rw [← abs_mul] at m
  have e : energy dt r z n = E (w dt r z n) (z (n+2)) (z (n+1)) := by
    rw [hf.psi n,invariant]
    rfl
  rw [e,energy]
  unfold E
  linarith [(le_abs_self _).trans m]

theorem floor_energy (tr : Trial dt r N) (hb : Band dt r N) (hf : Free dt r z)
    {n : ℕ} (hn : n < N) : 97*dt^2*H r ≤ energy dt r z n := by
  have h := (well_size tr).1
  have key : energy dt r z 0 - energy dt r z n ≤
      dt^2*(B (r (n+1))-B (r 1)+n*H r)*(32/100*H r) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      linarith [ih (by omega),drag_bound tr hb hf hn]
  have l := (bounds tr (show 0 < N by omega)).2.2.2.2.1
  have u := (bounds tr hn).2.2.2.2.2
  have e : (n:ℝ)*H r ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) h.le).trans (duration tr hb)
  have b : B (r (n+1))-B (r 1)+n*H r ≤ 10 := by linarith
  linarith [mul_le_mul_of_nonneg_right b (show 0 ≤ dt^2*H r by positivity),
    seed tr hb hf,mul_nonneg (sq_nonneg dt) h.le]

/-- A small, sustained intensity would require positive discrete
curvature at each interior sample. -/
theorem intensity (hf : Free dt r z) (n : ℕ) :
    q z (n+1)-2*q z n+Complex.normSq (z n) =
      2*energy dt r z n - (4*w dt r z n - (w dt r z n)^2)*q z n := by
  unfold q energy E dot
  rw [hf.psi n]
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem convex_tail (tr : Trial dt r N) (hb : Band dt r N) (hf : Free dt r z)
    {n : ℕ} (hn : n < N) (close : N ≤ n+130) :
    7*dt^2*H r ≤ q z (n+1)-2*q z n+Complex.normSq (z n) := by
  have p : 0 ≤ q z n := Complex.normSq_nonneg _
  have f := (freq tr hb hf hn).2.1
  have l := mul_le_mul f (end_load tr hb hf hn close) p (by positivity)
  rw [intensity hf]
  have hp := (well_size tr).1
  linarith [floor_energy tr hb hf hn,mul_nonneg (sq_nonneg (w dt r z n)) p,
    mul_nonneg (sq_nonneg dt) hp.le]

end
end LeanDarkEnergy.Persistence
