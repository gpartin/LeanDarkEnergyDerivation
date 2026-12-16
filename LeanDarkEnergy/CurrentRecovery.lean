import LeanDarkEnergy.FiniteLoad

/-! Simultaneous load, flow and recovery on a single freely evolving state. -/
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

open LeanDarkEnergy.Persistence (rms)
variable {d : ℝ} {N : ℕ}

def trace (d : ℝ) (n : ℕ) := layers phase d (track d n)
def gap (d : ℝ) := 19*d/2
def strength (d : ℝ) (n : ℕ) :=
  faceRate (radius d (track d n).y) (track d n).z

theorem native_step (h : Horizon d N) (n : ℕ) :
    trace d (n+1) = ((trace d n).2,push grid tick (trace d n).1 (trace d n).2) := by
  have hd := h.small
  exact (PreparedSplit.history tick d hd turn0 (by rw [spin]; norm_num)
    (seed d) (by unfold seed; positivity) n).1

theorem well_factor (d y : ℝ) :
    3*(361-(radius d y)^2)^5/19^8 = 3*19^2*d^5*(y-d*y^2/4)^5 := by
  rw [show 361-(radius d y)^2 = 19^2*d*(y-d*y^2/4) by unfold radius; ring]
  ring

theorem strength_bound (h : Horizon d N) (n : ℕ) (hn : n ≤ N) :
    let q := (trace d n).2
    0 < well q ∧ well q/20 < 409/4*count*strength d n ∧
    409/4*count*strength d n < 5/6*well q := by
  have hd := h.small
  let y := (track d n).y
  obtain ⟨l,u⟩ : 7/8 ≤ y ∧ y ≤ 1 := range_y h n hn
  obtain ⟨hr,lo⟩ := SlowWindow.floor d y hd h.upper l u
  have hi : (y-d*y^2/4)^5 ≤ 1 := by
    have t : 0 ≤ y-d*y^2/4 := by
      have hu := mul_le_of_le_one_right hd.le (show y^2 ≤ 1 by nlinarith)
      linarith [h.upper]
    exact (pow_le_pow_left₀ t (show y-d*y^2/4 ≤ 1 by
      linarith [mul_nonneg hd.le (sq_nonneg y)]) 5).trans (by norm_num)
  have rr : 0 < radius d y := by unfold radius; linarith
  have k := count_pos
  have pos : 0 < count*(radius d y)^2 := by positivity
  have pv := pow_pos hd 5
  have f := mul_lt_mul_of_pos_left lo pv
  have g := mul_le_mul_of_nonneg_left hi pv.le
  obtain ⟨b,c⟩ := two_sided h n hn
  let z := (track d n).z
  have e : well (trace d n).2 =
      count*(radius d y)^2*(3*19^2*d^5*(y-d*y^2/4)^5) := by
    change well (state phase z (radius d y)) = _
    rw [identify,(CollectiveResponse.carrier _ _).1,well_factor]
  have a : 409/4*count*strength d n = count*(radius d y)^2*(409/361*normSq z) := by
    unfold strength faceRate y z
    ring
  dsimp only
  rw [e,a,mul_div_assoc (count*(radius d y)^2) _ 20,mul_left_comm (5/6 : ℝ)]
  refine ⟨mul_pos pos ?_,mul_lt_mul_of_pos_left ?_ pos,?_⟩
  · linarith only [f,pv]
  · unfold z
    linarith only [g,pv,b]
  · apply mul_lt_mul_of_pos_left _ pos
    unfold z
    linarith only [f,pv,c]

theorem face_work (h : Horizon d N) (n : ℕ) (hn : n ≤ N) :
    let q := (trace d n).2
    faces q ∧ 0 < strength d n ∧
    (∀ i ax (j : C19Neighbor), j.val < 6 → c19Coord ax j = 1 → flux q i j = strength d n) ∧
    drag false grid q = 6*count*strength d n ∧
    drag true grid q = 6*count*strength d n ∧
    budget grid q = well q - 409/4*count*strength d n := by
  dsimp only
  obtain ⟨hw,hb,_⟩ := strength_bound h n hn
  have k := count_pos
  have hp : 0 < strength d n := pos_of_mul_pos_right (by linarith : 0 < 409/4*count*strength d n)
    (by positivity)
  have hc := current_cost (radius d (track d n).y) (track d n).z
  refine ⟨⟨?_,?_⟩,hp,fun i ax j hj hax => oriented _ _ i ax j hj hax,
    hc.2.2.1,hc.2.1,hc.2.2.2⟩
  · intro i ax j hj hax
    exact hp.trans_eq (oriented _ _ i ax j hj hax).symm
  · exact fun i j hj => silent _ _ i j hj

end
end LeanDarkEnergy.FiniteHistory
