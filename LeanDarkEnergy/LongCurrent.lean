import LeanDarkEnergy.EdgeResponse

/-! Quantitative comparison on the existing target-independent finite family. -/
namespace LeanDarkEnergy.EdgeEvolution
open LeanDarkEnergy.FiniteHistory LeanDarkEnergy.EnergyTransfer
open LeanDarkEnergy.RelaxationWindow (History)
open Filter Topology
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.QuarterCell
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.RelaxationSplit
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.IntervalCapacity
open LeanDarkEnergy.PreparedSplit LeanDarkEnergy.CapacityBridge
open LeanDarkEnergy.CarrierCapacity LeanDarkEnergy.SlowRelease
open LeanDarkEnergy.FlatZoom LeanDarkEnergy.FaceNeighborhood
open LeanDarkEnergy.FaceFamily LeanDarkEnergy.TransportSplit
open LeanDarkEnergy.PsiPhaseCurrent LeanDarkEnergy.BlochCarrierReduction
open Complex (normSq)
noncomputable section

variable {d : ℝ} {N : ℕ}

structure LongRun (d : ℝ) (N : ℕ)  : Prop extends Horizon d N where
  tiny : d ≤ 1/128
  span : 2*(N:ℝ)*d^2 = 1

theorem long_gap (N : ℕ) (hn : 8192 ≤ N) :
    LongRun (Real.sqrt (1/(2*(N:ℝ)))) N := by
  have lo : (8192:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 1/(2*(N:ℝ)) by positivity)
  refine ⟨choose_gap N (by omega),?_,?_⟩
  · have k : (1:ℝ)/(2*(N:ℝ)) ≤ (1/128)^2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    nlinarith
  · rw [e]
    field_simp

theorem shortfall (h : LongRun d N) (n : ℕ) (hn : n ≤ N) :
    93/100 ≤ (track d n).y ∧ 405 ≤ b d (track d n).y ∧
    b d (track d n).y ≤ 409 ∧ n*P d ≤ 1 := by
  have hd := h.small
  have hu := h.tiny
  have le : (n:ℝ) ≤ N := by exact_mod_cast hn
  have sp : 0 ≤ scale tick d := by unfold scale; positivity
  have k := mul_le_mul (mul_le_mul_of_nonneg_left le sp)
    (add_le_add_left le 1) (by positivity) (by positivity)
  have e : scale tick d*N*(N+1) = (6*19^2/64^2)*(1/4+d^2/2) := by
    unfold scale tick
    linear_combination (6*19^2/64^2)*(2*N*d^2+1+2*d^2)/4 * h.span
  have lr := (controlled h.toHorizon n hn).1
  have l : 93/100 ≤ (track d n).y := by linarith [pow_le_pow_left₀ hd.le hu 2]
  have u := (range_y h.toHorizon n hn).2
  refine ⟨l,?_,(bounds d _ hd h.upper (by linarith) u).2,?_⟩
  · have a : 255/256 ≤ 1-d*(track d n).y/2 := by nlinarith
    unfold b
    nlinarith
  · apply (mul_le_mul_of_nonneg_right le (show 0 ≤ P d by unfold P; positivity)).trans
    rw [P,show (N:ℝ)*(350*d^5)=175*d^3 by linear_combination 175*d^3*h.span]
    linarith [pow_le_pow_left₀ hd.le hu 3]

def liveE (d : ℝ) (n : ℕ) :=
  E (W tick d (track d n)) (track d n).z (track d n).old

theorem energy_path (h : LongRun d N) (n : ℕ) (hn : n ≤ N) :
    liveE d n ≤ liveE d 0 + tick^2*P d*(b d (track d n).y-b d (track d 0).y+n*P d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have le : n ≤ N := by omega
    let q := track d n
    let t := track d (n+1)
    have hd := h.small
    have bp : b d q.y ≤ b d t.y := by
      have u : q.y ≤ 1 := (range_y h.toHorizon n le).2
      have v : 0 ≤ t.v := le_trans (by unfold scale; positivity)
        (controlled h.toHorizon (n+1) hn).2.2.1
      have ty : t.y = q.y-t.v := rfl
      unfold b
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply pow_le_pow_left₀ (by nlinarith [h.tiny])
      nlinarith
    have hx : normSq q.z ≤ P d := (two_sided h.toHorizon n le).2
    have hy : normSq t.z ≤ P d := (two_sided h.toHorizon (n+1) hn).2
    have k := perturb tick d q t bp hx hy
    have w : phaseStep tick d q = 2-W tick d q := by
      unfold phaseStep W b BalancedCarrier.carrierFrequencySq radius chi0
      ring
    have inv : E (W tick d q) t.z q.z = liveE d n := by
      change E _ (((phaseStep tick d q):ℂ)*q.z-q.old) q.z = _
      rw [w]
      exact invariant _ _ _
    rw [inv] at k
    change liveE d (n+1) ≤ liveE d n + tick^2 * P d * (b d t.y-b d q.y+P d) at k
    push_cast
    unfold t q at k
    linarith only [k,ih le]

theorem energy_upper (h : LongRun d N) (n : ℕ) (hn : n ≤ N) :
    liveE d n ≤ 26*d^5 := by
  have hd := h.small
  obtain ⟨_,_,bu,np⟩ := shortfall h n hn
  obtain ⟨_,l,u,_⟩ := shortfall h 0 (Nat.zero_le N)
  have hp : P d ≤ 1 := by unfold P; linarith [pow_le_pow_left₀ hd.le h.tiny 5]
  have k : W tick d (track d 0) ≤ tick^2*410 := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hz : normSq (track d 0).z ≤ P d := (two_sided h.toHorizon 0 (Nat.zero_le N)).2
    linarith
  have init : liveE d 0 ≤ (tick^2*410+25/256)*(128*d^5) := by
    change E (W tick d (track d 0)) ((seed d):ℂ) (turn0*seed d) ≤ _
    rw [start_energy,seed_sq hd]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have j := mul_le_mul_of_nonneg_left
    (show b d (track d n).y-b d (track d 0).y+n*P d ≤ 5 by linarith)
    (by unfold P; positivity : 0 ≤ tick^2*P d)
  have k' := energy_path h n hn
  simp only [tick,P] at init j k'
  linarith only [init,j,k',pow_pos hd 5]

theorem squeeze (t p : ℝ) (ht : 0 < t)
    (e : (40*t)^2 + 95/1000*p^2 ≤ p*(26*t)) : p < 190*t := by
  by_contra! k
  nlinarith only [e,mul_nonneg ht.le (sub_nonneg.mpr k),
    sq_nonneg (p-190*t),sq_pos_of_pos ht]

theorem intensity (h : LongRun d N) (n : ℕ) (hn : n ≤ N) :
    normSq (track d n).z < 190*d^5 := by
  have hd := h.small
  let q := track d n
  let w := W tick d q
  obtain ⟨_,l,u,_⟩ := shortfall h n hn
  have hp : normSq q.z ≤ 1 := by
    apply (two_sided h.toHorizon n hn).2.trans
    linarith [pow_le_pow_left₀ hd.le h.tiny 5]
  have low : 405/4096 ≤ w := by
    change 405/4096 ≤ tick^2*(b d (track d n).y + normSq (track d n).z)
    unfold tick
    linarith [Complex.normSq_nonneg (track d n).z]
  have up : w ≤ 410/4096 := by
    change tick^2*(b d (track d n).y + normSq q.z) ≤ _
    unfold tick
    linarith
  have coef : 95/1000 ≤ w*(1-w/4) := by
    have hmul := mul_le_mul low (show 97/100 ≤ 1-w/4 by linarith)
      (by norm_num) (by linarith)
    linarith
  have aux (z v : ℂ) : normSq z * E w z v - (Concentration.link z v)^2 =
      (dot z v - (1-w/2)*normSq z)^2 + w*(1-w/4)*(normSq z)^2 := by
    simp only [E,Concentration.link,dot,Complex.normSq_apply,Complex.mul_im,
      Complex.conj_im,Complex.conj_re]
    ring
  have e := aux q.z q.old
  have hc : Concentration.link q.z q.old = 40*d^5 := by
    rw [show Concentration.link q.z q.old = _ from current tick d turn0 (seed d) n,
      spin,seed_sq hd]
    ring
  rw [hc] at e
  apply squeeze _ _ (pow_pos hd 5)
  apply le_trans _ (mul_le_mul_of_nonneg_left (energy_upper h n hn) (Complex.normSq_nonneg _))
  change (40*d^5)^2 + 95/1000*normSq q.z^2 ≤ normSq q.z * E w q.z q.old
  linarith only [e,mul_le_mul_of_nonneg_right coef (sq_nonneg (normSq q.z)),
    sq_nonneg (dot q.z q.old-(1-w/2)*normSq q.z)]

end
end LeanDarkEnergy.EdgeEvolution
