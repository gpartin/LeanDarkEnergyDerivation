import LeanDarkEnergy.RegionalRecovery

namespace LeanDarkEnergy.Regional
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.QuarterCell
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.RelaxationSplit
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.IntervalCapacity
open LeanDarkEnergy.PreparedSplit LeanDarkEnergy.CapacityBridge
open LeanDarkEnergy.CarrierCapacity LeanDarkEnergy.SlowRelease
open LeanDarkEnergy.FlatZoom LeanDarkEnergy.FaceNeighborhood
open LeanDarkEnergy.FaceFamily LeanDarkEnergy.TransportSplit
open LeanDarkEnergy.PsiPhaseCurrent LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.FiniteHistory LeanDarkEnergy.EdgeEvolution
open LeanDarkEnergy.RelaxationWindow (History)
open Filter Topology
noncomputable section

def weakFraction (q : Layer) (i : Site) (t : ℝ) :=
  ((if |phaseInflow 1 (crossAreaField q i) (crossAreaField q i)| < t then (1:ℝ) else 0) +
    ∑ d : C19Neighbor, if |flux q i d| < t then (1:ℝ) else 0) /
      (1 + (Fintype.card C19Neighbor : ℝ))

def faceAmount (q : Layer) (i : Site) :=
  ∑ d : C19Neighbor, if d.val < 6 then |flux q i d| else 0

theorem magnitude_bound (q : Layer) (i : Site) :
    0 ≤ edges q i ∧ flux q i 0 ≤ faceAmount q i := by
  constructor
  · apply Finset.sum_nonneg
    intro j _
    split <;> positivity
  · have a : |flux q i 0| ≤ faceAmount q i := by
      unfold faceAmount
      simpa using Finset.single_le_sum
        (f := fun d : C19Neighbor => if d.val < 6 then |flux q i d| else 0)
        (fun d (_ : d ∈ Finset.univ) => by split <;> positivity)
        (Finset.mem_univ (0 : C19Neighbor))
    exact (le_abs_self _).trans a

/-- A whole open gap of cutoffs gives the same count. The denominator is
    the number of directions plus the self comparison. -/
theorem gap_count (q : Layer) (i : Site) (t : ℝ) (h : limited (1/2) q)
    (lo : edges q i < t) (hi : t < flux q i 0 / 2) :
    weakFraction q i t = 13/19 := by
  have ht := (magnitude_bound q i).1.trans_lt lo
  have eq (d : C19Neighbor) : (if |flux q i d| < t then (1:ℝ) else 0) =
      if d.val < 6 then 0 else 1 := by
    by_cases hd : d.val < 6
    · rw [ite_eq_right (not_lt.mpr (hi.trans ((h i).2 d hd)).le),ite_eq_left hd]
    have l : |flux q i d| ≤ edges q i := by
      unfold edges
      simpa only [ite_eq_left (not_lt.mp hd)] using Finset.single_le_sum
        (f := fun j : C19Neighbor => if 6 ≤ j.val then |flux q i j| else 0)
        (fun j (_ : j ∈ Finset.univ) => by split <;> positivity)
        (Finset.mem_univ d)
    rw [ite_eq_left (l.trans_lt lo),ite_eq_right hd]
  unfold weakFraction
  simp only [self_current_zero,abs_zero,ite_eq_left ht,eq]
  norm_num [C19Neighbor,Fin.sum_univ_succ]

theorem carried_share (q : Layer) (eps : ℝ) (he : 0 < eps) (h : limited eps q) (i : Site) :
    edges q i / (edges q i + faceAmount q i) < eps / (1 + eps) := by
  obtain ⟨a,b⟩ := magnitude_bound q i
  have c := (h i).1.trans_le (mul_le_mul_of_nonneg_left b he.le)
  have p := pos_of_mul_pos_right (a.trans_lt c) he.le
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem distribution (N : ℕ) (hn : 128 ≤ N) (eps : ℝ) (he : 0 < eps) (hu : eps ≤ 1/2) :
    ∃ x : History, active N x ∧ ∀ n < N,
      storeQ (x (n+1)) ≠ storeQ (x n) ∧ share (x (n+1)).2 ≠ share (x n).2 ∧
      contrast (x n).2 ≠ 0 ∧
      (∀ i, (x n).2.psi i ≠ (fun _ => 0) ∧
        edges (x n).2 i / (edges (x n).2 i + faceAmount (x n).2 i) < eps / (1+eps) ∧
        edges (x n).2 i < flux (x n).2 i 0 / 2 ∧
        ∀ t, edges (x n).2 i < t → t < flux (x n).2 i 0 / 2 →
          weakFraction (x n).2 i t = 13/19) := by
  obtain ⟨x,a,k,m⟩ := sustained N hn eps he
  refine ⟨x,a,fun n hn => ?_⟩
  obtain ⟨u,v,w,_⟩ := m n hn
  have l := k n hn.le
  have b : limited (1/2) (x n).2 := by
    intro i
    have r := (magnitude_bound (x n).2 i).1
    have p := pos_of_mul_pos_right (r.trans_lt (l i).1) he.le
    exact ⟨(l i).1.trans_le (mul_le_mul_of_nonneg_right hu p.le),(l i).2⟩
  refine ⟨u,v,w,fun i => ⟨(no_empty_center _ (a.2.2.1 n hn).1 i).1,?_,?_,
     fun t lo hi => gap_count _ i t b lo hi⟩⟩
  · exact carried_share _ _ he l i
  · linarith only [(b i).1]

end
end LeanDarkEnergy.Regional
