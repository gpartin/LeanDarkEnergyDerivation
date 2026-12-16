import LeanDarkEnergy.RobustInterval

/-! P1. Spatial correlation that matters even when edge flow vanishes. -/
namespace LeanDarkEnergy.FiniteHistory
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

open LeanDarkEnergy.EnergyTransfer

def corr (f : Bool) (v : Site → C3) :=
  ∑ i, ∑ d, weight f d*realPair (v i) (v (grid.neighbor i d))

theorem shell_corr (f : Bool) (v : Site → C3) :
    shell f grid v = 24*total v - 2*corr f v := by
  have step (x y : C3) : grad x y = density x - realPair x y := by
    unfold grad density realPair
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [difference,Complex.mul_re,Complex.normSq_apply]
    ring
  have hw : ∑ d, weight f d = 12 := by
    cases f <;> norm_num [weight,Fin.sum_univ_succ,c19Weight]
  rw [← bond_work]
  simp only [step,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw]
  unfold total corr
  rw [← Finset.mul_sum]
  ring

def envelope (a : Site → ℝ) (i : Site) := (a i:ℂ)*phase i
def shapedState (r : ℝ) (z : ℂ) (a : Site → ℝ) := state (envelope a) z r

theorem product (r : ℝ) (z : ℂ) (a : Site → ℝ) (i : Site) (d : C19Neighbor) :
    let v := crossAreaField (shapedState r z a)
    let j := grid.neighbor i d
    ∑ k, starRingEnd ℂ (v i k)*v j k =
      ((r^2*normSq z*a i*a j : ℝ):ℂ)*quarter d := by
  dsimp only
  have c (t : ℂ) : starRingEnd ℂ t*t = (normSq t:ℂ) := by
    rw [mul_comm,Complex.mul_conj]
  have k : starRingEnd ℂ (phase i)*phase i = 1 := by rw [c,unit]; simp
  simp [crossAreaField,shapedState,state,carrierState,axisChi,transversePsi,
    standardCross,envelope,Fin.sum_univ_succ,hopping]
  rw [← c z]
  linear_combination (r:ℂ)^2*(starRingEnd ℂ z*z)*a i*a (grid.neighbor i d)*quarter d * k

theorem quadratures (r : ℝ) (z : ℂ) (a : Site → ℝ) (i : Site) (d : C19Neighbor) :
    let q := shapedState r z a
    let v := crossAreaField q
    let j := grid.neighbor i d
    let m := r^2*normSq z*a i*a j
    realPair (v i) (v j) = m*(quarter d).re ∧
    flux q i d = 2*c19Weight d/chi0^2*(m*(quarter d).im) := by
  dsimp only
  unfold realPair flux phaseInflow imagPair
  rw [← Complex.re_sum,← Complex.im_sum,product]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,and_self]

theorem split_profile (r : ℝ) (z : ℂ) (a : Site → ℝ) :
    let q := shapedState r z a
    corr true (crossAreaField q) = 0 ∧
    (∀ i (d : C19Neighbor), 6 ≤ d.val → flux q i d = 0) := by
  dsimp only
  constructor
  · apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro d _
    rw [(quadratures r z a i d).1]
    by_cases hd : d.val < 6
    · have k : (quarter d).re = 0 := by
        fin_cases d <;> norm_num [quarter,turn,c19Coord] at *
      rw [k,mul_zero,mul_zero]
    · simp [weight,hd]
  · intro i d hd
    rw [(quadratures r z a i d).2,edge_quarter_real d hd]
    ring

theorem profile_budget (r : ℝ) (z : ℂ) (a : Site → ℝ) :
    let q := shapedState r z a
    budget grid q = well q - (409/361)*NonuniformBudget.load q +
      (2/361)*corr false (crossAreaField q) := by
  let q := shapedState r z a
  have h (i) : q.chi i = axisChi r := rfl
  have v : total (crossAreaField q) = NonuniformBudget.load q := by
    unfold total NonuniformBudget.load
    apply Finset.sum_congr rfl
    intro i _
    rw [crossAreaField,h,Clump.transverse r _ (by rfl)]
    congr 1
    simp [axisChi,density,Fin.sum_univ_succ,Complex.normSq_apply]
    ring
  have c : cost grid q.chi = 0 := by
    simp [cost,h,density,difference]
  change budget grid q = _
  rw [budget,c,← split,shell_corr,shell_corr,v,(split_profile r z a).1]
  unfold chi0
  ring

/-- Signed gradient. The signs are the real parts of the prepared phase
increments. The bond weights in the governing action remain positive. -/
def variation (a : Site → ℝ) :=
  ∑ i, ∑ d, weight false d * (quarter d).re * (a i - a (grid.neighbor i d))^2

set_option maxHeartbeats 1600000 in
theorem edge_sum :
    ∑ d, weight false d * (quarter d).re = 0 := by
  norm_num [Fin.sum_univ_succ,weight,quarter,turn,c19Coord,c19Weight,
    Complex.mul_re,Complex.mul_im]

theorem signed_variation (r : ℝ) (z : ℂ) (a : Site → ℝ) :
    2*corr false (crossAreaField (shapedState r z a)) =
       -(r^2*normSq z)*variation a := by
  let m := fun d => weight false d * (quarter d).re
  have vanish : ∑ i, ∑ d, m d * (a i ^ 2 + a (grid.neighbor i d) ^ 2) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,Finset.sum_add_distrib]
    have hx (d) : (∑ i, a (grid.neighbor i d)^2) = ∑ i, a i ^ 2 :=
      TransportEnergy.recenter grid d (fun i => a i^2)
    simp_rw [hx]
    rw [← Finset.sum_mul,show (∑ d, m d) = 0 from edge_sum,zero_mul]
  rw [← sub_eq_zero,← mul_zero (r^2*normSq z),← vanish]
  unfold corr variation
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  rw [(quadratures r z a i d).1]
  unfold m
  ring

theorem shape_correction (r : ℝ) (z : ℂ) (a : Site → ℝ) :
    let q := shapedState r z a
    budget grid q = well q - (409/361)*NonuniformBudget.load q -
      r^2*normSq z/361*variation a := by
  dsimp only
  rw [profile_budget]
  linarith only [signed_variation r z a]

end
end LeanDarkEnergy.FiniteHistory
