import LeanDarkEnergy.SlabCancellation

namespace LeanDarkEnergy.Slab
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
open LeanDarkEnergy.EnergyTransfer LeanDarkEnergy.GeometryAudit
open scoped Classical
open Complex (normSq)

def outer := grid.neighbor zeroSite 1
def lateral (i : Site) := root (i 1) * root (i 2)
def testPair : Pair :=
  (⟨fun i => transversePsi 1 (if i ∈ strip then 0 else lateral i), fun _ => axisChi 1⟩,
   ⟨fun i => transversePsi 1 (if i ∈ strip then lateral i else Complex.I * lateral i),
    fun i => axisChi (if i ∈ strip then 1 else 2)⟩)

theorem left_in : zeroSite ∈ strip := by simp [strip,zeroSite]
theorem right_out : outer ∉ strip := by rw [outer,member]; decide

theorem lateral_norm (i : Site) : normSq (lateral i) = 1 := by
  simp [lateral,map_mul,root_norm]

theorem test_sym : prepared testPair := by
  have r (x : ZMod 4) : root (x+2) = -root x := by
    rw [show x+2=x+1+1 by ring,forward,forward,← mul_assoc,Complex.I_mul_I]
    ring
  have h (a : Fin 3) (ha : a ≠ 0) (i : Site) : lateral (flip a i) = -lateral i := by
    fin_cases a <;> simp [lateral,flip,r] at *
  have k (a : Fin 3) (ha : a ≠ 0) (i : Site) : flip a i ∈ strip ↔ i ∈ strip := by
    simp [strip,flip,ha]
  constructor <;> intro a ha i <;> constructor <;> funext j <;> fin_cases j <;>
    simp [testPair,transversePsi,h a ha,k a ha] <;> split <;> simp

theorem lateral_same (i : Site) (hi : i ∈ strip) (d : C19Neighbor) (hd : d.val < 6)
    (ho : grid.neighbor i d ∉ strip) : lateral (grid.neighbor i d) = lateral i := by
  have a : c19Coord 0 d ≠ 0 := by
    intro hz
    apply ho
    rw [member,hz]
    simpa [strip] using hi
  have g : ∀ j : C19Neighbor, j.val < 6 → c19Coord 0 j ≠ 0 →
      c19Coord 1 j = 0 ∧ c19Coord 2 j = 0 := by decide
  simp [lateral,grid,periodicC19Geometry,periodicC19Neighbor,(g _ hd a).1,(g _ hd a).2]

theorem test_flow : 0 < faceNet strip testPair.2 := by
  have u (i : Site) (hi : i ∈ strip) (d : C19Neighbor) (hd : d.val < 6)
      (ho : grid.neighbor i d ∉ strip) : 0 < flux testPair.2 i d := by
    have m := lateral_norm i
    rw [Complex.normSq_apply] at m
    norm_num [flux,testPair,hi,ho,phaseInflow,imagPair,crossAreaField,axisChi,
      transversePsi,standardCross,Fin.sum_univ_succ,face_neighbor_weight d hd,chi0,
      lateral_same i hi d hd ho,Complex.mul_im,Complex.mul_re]
    linarith
  unfold faceNet rim
  apply Finset.sum_pos'
  · intro i hi
    apply Finset.sum_nonneg
    intro d _
    dsimp only
    split_ifs <;> first | exact le_rfl | exact (u i hi d ‹_› ‹_›).le
  refine ⟨zeroSite,left_in,Finset.sum_pos' ?_ ⟨1,Finset.mem_univ _,?_⟩⟩
  · intro d _
    dsimp only
    split_ifs <;> first | exact le_rfl | exact (u _ left_in d ‹_› ‹_›).le
  · have ho : grid.neighbor zeroSite 1 ∉ strip := right_out
    dsimp only
    rw [ite_eq_right ho,ite_eq_left (by decide)]
    exact u _ left_in _ (by decide) right_out

def amount (q : Layer) := ∑ i ∈ strip, density (q.psi i)
def shiftMass (p : Pair) := amount p.2 * total p.1.psi - amount p.1 * total p.2.psi
def gapAcross (q : Layer) := density (q.chi zeroSite) - density (q.chi outer)
def shifts (p : Pair) := (∑ i ∈ strip, influx p.2 i)*shiftMass p*gapAcross p.2

theorem test_changes : shifts testPair ≠ 0 := by
  have x : amount testPair.1 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [testPair,transversePsi,hi,density,Fin.sum_univ_succ]
  have y : 0 < amount testPair.2 :=
    Finset.sum_pos' (fun _ _ => positive_density _) ⟨zeroSite,left_in,by
      norm_num [testPair,transversePsi,left_in,density,Fin.sum_univ_succ,lateral_norm]⟩
  have z : 0 < total testPair.1.psi :=
    Finset.sum_pos' (fun _ _ => positive_density _) ⟨outer,Finset.mem_univ _,by
      norm_num [testPair,transversePsi,right_out,density,Fin.sum_univ_succ,lateral_norm]⟩
  have g : gapAcross testPair.2 ≠ 0 := by
    norm_num [gapAcross,testPair,left_in,right_out,density_axisChi]
  rw [shifts,net,cancel _ test_sym.2,shiftMass,x,zero_mul,sub_zero,add_zero]
  exact mul_ne_zero (mul_pos test_flow (mul_pos y z)).ne' g

end
end LeanDarkEnergy.Slab
