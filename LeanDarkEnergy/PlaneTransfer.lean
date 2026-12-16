import LeanDarkEnergy.LoadResponse

/-! P1. Net currents through periodic planes. The arguments are the
two planes of native W, in wedge coordinates. The transverse successor
maps are permutations, with no Fourier or amplitude restriction. -/
namespace LeanDarkEnergy.PlaneTransfer
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.PsiPhaseCurrent
noncomputable section
variable {S : Type} [Fintype S]

theorem square_cost (a b : C3) :
    |2 * imagPair a b| ≤ density a + density b := by
  unfold imagPair density
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro j _
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg ((a j).re+(b j).im),sq_nonneg ((a j).im-(b j).re)]
  · nlinarith [sq_nonneg ((a j).re-(b j).im),sq_nonneg ((a j).im+(b j).re)]

theorem diff_pair (a b c d : C3) :
    imagPair (difference a b) (difference c d) =
      imagPair a c + imagPair b d - imagPair a d - imagPair b c := by
  unfold imagPair
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [difference,Complex.mul_im]
  ring

def J (a b : C3) := phaseInflow 1 a b
def face (a b : S → C3) := ∑ i, phaseInflow 2 (a i) (b i)
def diagonal (s : Equiv.Perm S) (a b : S → C3) :=
  ∑ i, (J (a i) (b (s i)) + J (a i) (b (s.symm i)))
def correction (s : Equiv.Perm S) (a b : S → C3) :=
  ∑ i, J (difference (a i) (a (s i))) (difference (b i) (b (s i)))
def cost (s : Equiv.Perm S) (a b : S → C3) :=
  ∑ i, (density (difference (a i) (a (s i))) +
    density (difference (b i) (b (s i)))) / chi0^2

theorem diagonal_identity (s : Equiv.Perm S) (a b : S → C3) :
    diagonal s a b + correction s a b = face a b := by
  have hs := Equiv.sum_comp s (fun i => J (a i) (b i))
  have ht := Equiv.sum_comp s (fun i => J (a i) (b (s.symm i)))
  simp only [Equiv.symm_apply_apply] at ht
  unfold diagonal correction face
  rw [Finset.sum_add_distrib,← ht]
  have h : (∑ i, phaseInflow 2 (a i) (b i)) =
      (∑ i, J (a i) (b i)) + ∑ i, J (a (s i)) (b (s i)) := by
    rw [hs,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold J phaseInflow
    ring
  rw [h,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold J phaseInflow
  rw [diff_pair]
  ring

theorem correction_bound (s : Equiv.Perm S) (a b : S → C3) :
    |correction s a b| ≤ cost s a b := by
  unfold correction cost
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  unfold J phaseInflow
  rw [mul_one,div_mul_eq_mul_div,abs_div,abs_of_pos (by norm_num [chi0] : 0 < chi0^2)]
  exact div_le_div_of_nonneg_right (square_cost _ _) (sq_nonneg _)

def edge (s t : Equiv.Perm S) (a b : S → C3) := diagonal s a b + diagonal t a b
def budget (s t : Equiv.Perm S) (a b : S → C3) := cost s a b + cost t a b

theorem cut_bound (s t : Equiv.Perm S) (a b : S → C3) :
    |2*face a b - edge s t a b| ≤ budget s t a b := by
  have h : 2*face a b - edge s t a b = correction s a b + correction t a b := by
    unfold edge
    linarith [diagonal_identity s a b, diagonal_identity t a b]
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add (correction_bound s a b) (correction_bound t a b))

theorem dominance_cost (f e v : ℝ) (h : |2*f-e| ≤ v) (hd : |e| < |f|) :
    |f| < v := by
  have ha := abs_add_le (2*f-e) e
  rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ha
  linarith

theorem slab_bound (s t : Equiv.Perm S) (a b c d : S → C3) :
    |2*(face a b-face c d) - (edge s t a b-edge s t c d)| ≤
      budget s t a b + budget s t c d := by
  rw [show 2*(face a b-face c d) - (edge s t a b-edge s t c d) =
    (2*face a b - edge s t a b) - (2*face c d - edge s t c d) by ring]
  exact (abs_sub _ _).trans (add_le_add (cut_bound s t a b) (cut_bound s t c d))

theorem weak_transfer_exclusion (f e v scale flow cost0 : ℝ)
    (h : |2*f-e| ≤ v) (hf : scale*flow ≤ |f|)
    (hv : v ≤ scale^2*cost0) (hs : 0 < scale) (ht : scale*cost0 ≤ flow) :
    |f| ≤ |e| := by
  by_contra! hh
  have hlt := dominance_cost f e v h hh
  nlinarith [mul_le_mul_of_nonneg_left ht hs.le]

def atOffset (s t : Equiv.Perm S) (b : S → C3) (i : S) (d : C19Neighbor) : C3 :=
  if c19Coord 1 d = 1 then b (s i) else
  if c19Coord 1 d = -1 then b (s.symm i) else
  if c19Coord 2 d = 1 then b (t i) else
  if c19Coord 2 d = -1 then b (t.symm i) else b i

set_option maxHeartbeats 1500000 in
theorem native_crossing (s t : Equiv.Perm S) (a b : S → C3) :
    (∑ i, ∑ d : C19Neighbor, if c19Coord 0 d = 1 then
       phaseInflow (c19Weight d) (a i) (atOffset s t b i d) else 0) =
       face a b + edge s t a b := by
  unfold face edge diagonal
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  norm_num [Fin.sum_univ_succ,atOffset,c19Weight,c19Coord,J]
  ring

theorem integrated_bound (N : ℕ) (dt : ℝ) (ht : 0 ≤ dt) (f e v : ℕ → ℝ)
    (h : ∀ n < N, |2*f n-e n| ≤ v n) :
    |2*(dt*∑ n ∈ Finset.range N, f n) - dt*∑ n ∈ Finset.range N, e n| ≤
      dt*∑ n ∈ Finset.range N, v n := by
  rw [mul_left_comm (2:ℝ) dt,← mul_sub,abs_mul,abs_of_nonneg ht]
  apply mul_le_mul_of_nonneg_left _ ht
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  exact Finset.sum_le_sum fun n hn => h n (Finset.mem_range.mp hn)

theorem total_exclusion (f e v : ℝ) (h : |2*f-e| ≤ v)
    (hq : 2*v ≤ |f+e|) : |f| ≤ |e| := by
  by_contra! hh
  linarith [dominance_cost f e v h hh,abs_add_le f e]

theorem release_balance (d db da : ℝ) :
    (da + d + db = 0 ∧ da + d + (80/27)*db + 48/361*d = 0) ↔
    (db = -(48/361)/(80/27-1)*d ∧ da = -d-db) := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

end
end LeanDarkEnergy.PlaneTransfer
