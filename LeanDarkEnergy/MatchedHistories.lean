import LeanDarkEnergy.MatchedSignal
import LeanDarkEnergy.MatchedCharge

namespace LeanDarkEnergy.Matched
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
open LeanDarkEnergy.Regional LeanDarkEnergy.PopulationBound LeanDarkEnergy.Stored
open Complex (normSq)

def domain (N : ℕ) (eps : ℝ) (p : Pair) :=
  admissible N eps p ∧ Clump.charge p < 0 ∧ ∀ n < N, strictBudget (runFrom p n)

def mobile (N : ℕ) (eps : ℝ) (p : Pair) :=
  domain N eps p ∧ ∀ n < N+1, changing (runFrom p n) ≠ 0

variable {N : ℕ} {eps : ℝ}

theorem domain_open (f : ℝ → Pair) (hf : smoothPair f) (a : domain N eps (f 0)) :
    ∀ᶠ t in 𝓝 (0:ℝ), domain N eps (f t) := by
  have all : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j : Fin N, strictBudget (runFrom (f t) j.val) := by
    rw [Filter.eventually_all]
    intro j
    exact open_bounds _ (forward_curve f hf j.val) (a.2.2 j.val j.isLt)
  have q : ∀ᶠ t in 𝓝 (0:ℝ), Clump.charge (f t) < 0 :=
    (charge_continuous f hf).continuousAt.eventually (gt_mem_nhds a.2.1)
  exact ((admissible_open N eps f hf a.1).and (q.and all)).mono
    fun _ z => ⟨z.1,z.2.1,fun n h => z.2.2 ⟨n,h⟩⟩

theorem mobile_open (f : ℝ → Pair) (hf : smoothPair f) (a : mobile N eps (f 0)) :
    ∀ᶠ t in 𝓝 (0:ℝ), mobile N eps (f t) := by
  have all : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j : Fin (N+1), changing (runFrom (f t) j.val) ≠ 0 := by
    rw [Filter.eventually_all]
    intro j
    exact movement_open _ (forward_curve f hf j.val) (a.2 j.val j.isLt)
  exact ((domain_open f hf a.1).and all).mono fun _ z => ⟨z.1,fun n h => z.2 ⟨n,h⟩⟩

theorem moving (p : Pair) (h : mobile N eps p) (n : ℕ) (le : n < N) :
    let x := runFrom p
    storeQ (x (n+1)) ≠ storeQ (x n) ∧ share (x (n+1)).2 ≠ share (x n).2 ∧
      contrast (x n).2 ≠ 0 ∧ rate (x n).2 = ∑ i ∈ group, ∑ d : C19Neighbor,
        if d.val < 6 then flux (x n).2 i d else 0 := by
  let x := runFrom p
  have live : Clump.Free grid tick x := free_from _
  have a : changing (x n) ≠ 0 := h.2 n (by omega)
  have b : changing (x (n+1)) ≠ 0 := h.2 _ (by omega)
  unfold changing at a b
  have r := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp a).1).1
  have t := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp b).1).2
  refine ⟨sub_ne_zero.mp ?_,?_,(mul_ne_zero_iff.mp a).2,boundary _⟩
  · rw [balance x live n]
    exact mul_ne_zero (by norm_num [tick]) r
  have u : (x (n+1)).1 = (x n).2 := congrArg Prod.fst (live n)
  unfold share
  rw [← u]
  apply fraction_change _ t
  · rw [u]
    exact (amount_pos _ (h.1.1.2 n le.le).1).ne'
  · exact (amount_pos _ (h.1.1.2 _ le).1).ne'

section
attribute [local irreducible] grid totalH restH motion whole bg

theorem interval_budget (p : Pair) (hn : 0 < N) (h : mobile N eps p) :
    0 < whole N p ∧ bg N p / whole N p < 1/40 := by
  have ne : (Finset.range N).Nonempty := ⟨0,Finset.mem_range.mpr hn⟩
  have k (n : ℕ) (l : n ∈ Finset.range N) := h.1.2.2 n (Finset.mem_range.mp l)
  unfold whole bg sumOver
  exact ⟨Finset.sum_pos (fun n l => (k n l).1) ne,
    (pooled (runFrom p) _ ne k (fun n => motion (runFrom p n)) (fun _ _ => le_rfl)).2.1⟩

theorem matched (N : ℕ) (hn : 8192 ≤ N) (eps : ℝ) (he : 0 < eps) :
    ∃ a b, mobile N eps a ∧ mobile N eps b ∧ a.2 = b.2 ∧
      0 < totalH a ∧ totalH a = totalH b ∧
      (∀ i, qPsi a i = qPsi b i ∧ qChi a i = qChi b i) ∧
      (∀ n, Clump.charge (runFrom a n) = Clump.charge a ∧
            Clump.charge (runFrom b n) = Clump.charge a ∧
            cCharge (runFrom a n) = cCharge a ∧ cCharge (runFrom b n) = cCharge a) ∧
      bg N a / whole N a ≠ bg N b / whole N b ∧
      (whole N a - bg N a) / (N * totalH a) ≠ (whole N b - bg N b) / (N * totalH b) := by
  let d := Real.sqrt (1/(2*(N:ℝ)))
  have hd : LongRun d N := long_gap N hn
  have ok : domain N eps (trace d 0) := by
    refine ⟨reference_ok hd.toHorizon eps he,charge_start hd.toHorizon,?_⟩
    rw [same_run _ (native_step hd.toHorizon)]
    exact central_bounds hd
  obtain ⟨q,h,k⟩ := keep_moving _ _ ok domain_open (N+1)
  have hn' : 0 < N := by omega
  obtain ⟨a,b,ha,hb,cur,e,l,z⟩ :=
    separate N hn' (mobile N eps) q ⟨h,k⟩ mobile_open
  have pos : 0 < totalH a := (ha.1.2.2 0 hn').1
  obtain ⟨x,y⟩ := mul_ne_zero_iff.mp z
  refine ⟨a,b,ha,hb,cur,pos,e,l,fun n => ?_,?_,?_⟩
  · have pa : Clump.charge b = Clump.charge a :=
      Finset.sum_congr rfl fun i _ => (l i).1.symm
    have ca : cCharge b = cCharge a := Finset.sum_congr rfl fun i _ => (l i).2.symm
    exact ⟨Clump.conserved _ _ _ (free_from a) n,(Clump.conserved _ _ _ (free_from b) n).trans pa,
      c_conserved _ (free_from a) n,(c_conserved _ (free_from b) n).trans ca⟩
  · intro same
    exact x (sub_eq_zero.mpr ((div_eq_div_iff (interval_budget _ hn' ha).1.ne'
      (interval_budget _ hn' hb).1.ne').mp same))
  rw [← e]
  intro same
  have nz : (N:ℝ)*totalH a ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn'.ne') pos.ne'
  exact y (sub_eq_zero.mpr (mul_right_cancel₀ nz ((div_eq_div_iff nz nz).mp same)))

end
end
end LeanDarkEnergy.Matched
