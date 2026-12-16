import LeanDarkEnergy.EdgeTransfer

/-! Two opposite initial density perturbations. Their net change is zero. -/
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

def zeroSite : Site := fun _ => 0
def testSite : Site := grid.neighbor zeroSite 17
def plus : Site := grid.neighbor zeroSite 0
def minus : Site := grid.neighbor zeroSite 1
def profilePair (i : Site) : ℝ :=
  (if i = plus then 1 else 0) - (if i = minus then 1 else 0)
def shape (e : ℝ) (i : Site) := Real.sqrt (1+e*profilePair i)

theorem zero_sum : ∑ i, profilePair i = 0 := by
  simp [profilePair,Finset.sum_sub_distrib]

theorem distinct : plus ≠ minus := by
  intro h
  have k := congrFun h 0
  change (1 : ZMod 4) = 3 at k
  exact (by decide : (1:ZMod 4) ≠ 3) k

theorem base_value : profilePair zeroSite = 0 := by
  have k : zeroSite ≠ plus := by
    intro h
    exact (by decide : (0:ZMod 4) ≠ 1) (congrFun h 0)
  have l : zeroSite ≠ minus := by
    intro h
    exact (by decide : (0:ZMod 4) ≠ 3) (congrFun h 0)
  simp [profilePair,k,l]

theorem base_neighbors (d : C19Neighbor) (hd : d.val < 6) :
    profilePair (grid.neighbor zeroSite d) =
      if d.val = 0 then 1 else if d.val = 1 then -1 else 0 := by
  have a : ∀ t : C19Neighbor, 2 ≤ t.val → t.val < 6 →
      (grid.neighbor zeroSite t) 0 = (0:ZMod 4) := by decide
  by_cases k : d.val = 0
  · have : d = 0 := Fin.ext k
    subst d
    simp [profilePair,← show plus = grid.neighbor zeroSite 0 from rfl,distinct]
  by_cases l : d.val = 1
  · have : d = 1 := Fin.ext l
    subst d
    simp [profilePair,← show minus = grid.neighbor zeroSite 1 from rfl,Ne.symm distinct]
  have c := a d (by omega) hd
  have p : grid.neighbor zeroSite d ≠ plus := by
    intro h
    exact (by decide : (0:ZMod 4) ≠ 1) (c.symm.trans (congrFun h 0))
  have m : grid.neighbor zeroSite d ≠ minus := by
    intro h
    exact (by decide : (0:ZMod 4) ≠ 3) (c.symm.trans (congrFun h 0))
  simp [profilePair,p,m,k,l]

theorem far_neighbors (d : C19Neighbor) (hd : d.val < 6) :
    profilePair (grid.neighbor testSite d) = 0 := by
  have k : ∀ t : C19Neighbor, t.val < 6 →
      (grid.neighbor testSite t) 1 ≠ (0:ZMod 4) ∨
      (grid.neighbor testSite t) 2 ≠ (0:ZMod 4) := by decide
  have p : grid.neighbor testSite d ≠ plus := by
    intro h
    rcases k d hd with u|u
    · exact u (congrFun h 1)
    · exact u (congrFun h 2)
  have m : grid.neighbor testSite d ≠ minus := by
    intro h
    rcases k d hd with u|u
    · exact u (congrFun h 1)
    · exact u (congrFun h 2)
  simp [profilePair,p,m]

theorem faces_sum (r : ℝ) (z : ℂ) (a : Site → ℝ) (i : Site) :
    influx (shapedState r z a) i =
    faceRate r z*a i*(a (grid.neighbor i 0)-a (grid.neighbor i 1)+
      a (grid.neighbor i 2)-a (grid.neighbor i 3)+
      a (grid.neighbor i 4)-a (grid.neighbor i 5)) := by
  let f := fun d => flux (shapedState r z a) i d
  have key (d : C19Neighbor) : f d =
      if d.val < 6 then faceRate r z * a i * a (grid.neighbor i d) *
        (if d.val % 2 = 0 then 1 else -1) else 0 := by
    by_cases hd : d.val < 6
    · have h : (quarter d).im = if d.val % 2 = 0 then 1 else -1 := by
        fin_cases d <;> norm_num [quarter,turn,c19Coord] at *
      unfold f
      rw [(quadratures r z a i d).2,h,ite_eq_left hd,GeometryAudit.face_neighbor_weight d hd]
      unfold faceRate chi0
      ring
    · rw [ite_eq_right hd]
      exact (split_profile r z a).2 i d (by omega)
  change ∑ d, f d = _
  simp_rw [key]
  norm_num [Fin.sum_univ_succ]
  ring

theorem different (r : ℝ) (z : ℂ) (e : ℝ) (hr : 0 < r)
    (hz : 0 < normSq z) (he : 0 < e) (hu : e < 1) :
    let q := shapedState r z (shape e)
    0 < influx q zeroSite ∧ influx q testSite = 0 := by
  dsimp only
  rw [faces_sum,faces_sum]
  have c : 0 < faceRate r z := by unfold faceRate; positivity
  have l : Real.sqrt (1-e) < Real.sqrt (1+e) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  unfold shape
  rw [base_value,base_neighbors _ (by decide),base_neighbors _ (by decide),
      base_neighbors _ (by decide),base_neighbors _ (by decide),
      base_neighbors _ (by decide),base_neighbors _ (by decide),
      far_neighbors _ (by decide),far_neighbors _ (by decide),
      far_neighbors _ (by decide),far_neighbors _ (by decide),
      far_neighbors _ (by decide),far_neighbors _ (by decide)]
  norm_num [← sub_eq_add_neg]
  exact mul_pos c (sub_pos.mpr l)

end
end LeanDarkEnergy.EdgeEvolution
