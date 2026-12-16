import LeanDarkEnergy.SlabBalance
import LeanDarkEnergy.TransverseFlip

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

theorem member (i : Site) (d : C19Neighbor) :
    grid.neighbor i d ∈ strip ↔
    i 0 + (c19Coord 0 d : ZMod 4) = 0 ∨ i 0 + (c19Coord 0 d : ZMod 4) = 1 := by
  simp [strip,grid,periodicC19Geometry,periodicC19Neighbor]

theorem opposite (q : Layer) (h : pattern q) (i : Site)
    (a : Fin 3) (ha : a ≠ 0) (d e : C19Neighbor)
    (he : grid.neighbor i e = flip a (grid.neighbor i d))
    (hw : c19Weight e = c19Weight d) : flux q i e = -flux q i d := by
  rw [flux,flux,he,area_flip q h a ha,hw]
  simp only [phaseInflow,imagPair,mul_neg,Complex.neg_im,Finset.sum_neg_distrib]

theorem cancel_at (q : Layer) (h : pattern q) (i : Site) (hi : i ∈ strip) :
    (∑ d : C19Neighbor, if grid.neighbor i d ∈ strip then 0 else
      if d.val < 6 then 0 else flux q i d) = 0 := by
  have rel (d e : C19Neighbor) (a : Fin 3) (ha : a ≠ 0)
      (hw : c19Weight e = c19Weight d)
      (he : ∀ j : Fin 3, (c19Coord j e : ZMod 4) =
        (c19Coord j d : ZMod 4) + (if a = j then 2 else 0)) :
      flux q i e = -flux q i d := by
    apply opposite _ h _ a ha _ _ _ hw
    funext j
    simp only [grid,periodicC19Geometry,periodicC19Neighbor,flip,he j,add_assoc]
  have h1 := rel 6 7 1 (by decide) (by norm_num [c19Weight]) (by decide)
  have h2 := rel 8 9 1 (by decide) (by norm_num [c19Weight]) (by decide)
  have h3 := rel 10 11 2 (by decide) (by norm_num [c19Weight]) (by decide)
  have h4 := rel 12 13 2 (by decide) (by norm_num [c19Weight]) (by decide)
  simp only [strip,Finset.mem_filter] at hi
  norm_num [Fin.sum_univ_succ,member,c19Coord,hi.2,h1,h2,h3,h4]
  split_ifs <;> ring

theorem cancel (q : Layer) (h : pattern q) : edgeNet strip q = 0 :=
  Finset.sum_eq_zero fun i hi => cancel_at q h i hi

theorem slab_exchange_window (p : Pair) (h : prepared p) (l m : ℕ) :
    let x := runFrom p
    integral x l m (edgeNet strip) = 0 ∧
    charge strip (x (l+m)) - charge strip (x l) = integral x l m (faceNet strip) := by
  dsimp only
  have z : integral (runFrom p) l m (edgeNet strip) = 0 := by
    unfold integral
    rw [Finset.sum_eq_zero (fun i _ => cancel _ (forward_sym p h (l+i)).2),mul_zero]
  rw [window _ _ (free_from p),z,add_zero]
  exact ⟨rfl,rfl⟩

end
end LeanDarkEnergy.Slab
