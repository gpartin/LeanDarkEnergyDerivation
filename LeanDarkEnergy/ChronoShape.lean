import Mathlib.Analysis.Calculus.Deriv.MeanValue
import LeanDarkEnergy.ChronoRate

namespace LeanDarkEnergy.Line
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
open LeanDarkEnergy.Slab
open LeanDarkEnergy.Station
open scoped Classical
open Complex (normSq)

/-- Observer-side comparator only, on a finite interval running
    backwards from lower to higher redshift. The unknown clock scale H
    is shared. This definition has no role in the lattice update. -/
def flatBin (m H a b u : ℝ) : Prop :=
  ∃ z : ℝ → ℝ, z 0 = a ∧ z u = b ∧
    (∀ t ∈ Set.Ioo 0 u, a ≤ z t ∧ z t ≤ b) ∧
    ContinuousOn (fun t => Real.log (1 + z t)) (Set.Icc 0 u) ∧
    ∀ t ∈ Set.Ioo 0 u, HasDerivAt (fun x => Real.log (1 + z x))
      (Real.sqrt (flatSquare m H (z t))) t

theorem bin_witness {m H a b u : ℝ} (ha : 0 ≤ a) (hb : a < b) (hu : 0 < u)
    (h : flatBin m H a b u) :
    ∃ z, a ≤ z ∧ z ≤ b ∧ avgRate a b u = Real.sqrt (flatSquare m H z) := by
  obtain ⟨z,e,f,range,hc,hd⟩ := h
  obtain ⟨t,ht,k⟩ := exists_hasDerivAt_eq_slope (fun x => Real.log (1 + z x))
    (fun x => Real.sqrt (flatSquare m H (z x))) hu hc hd
  refine ⟨z t,(range t ht).1,(range t ht).2,?_⟩
  rw [k,avgRate,Real.log_div (by linarith : 1+b ≠ 0) (by linarith : 1+a ≠ 0),f,e,sub_zero]

theorem flat_order {m H a b c d u v : ℝ}
    (hm : 0 ≤ m) (ha : 0 ≤ a) (ab : a < b) (bc : b ≤ c) (cd : c < d)
    (hu : 0 < u) (hv : 0 < v) (p : flatBin m H a b u) (q : flatBin m H c d v) :
    avgRate a b u ≤ avgRate c d v := by
  obtain ⟨x,hx,xi,e⟩ := bin_witness ha ab hu p
  obtain ⟨y,hy,_,f⟩ := bin_witness (by linarith) cd hv q
  rw [e,f]
  exact Real.sqrt_le_sqrt (flat_direction m H x y hm (by linarith) (by linarith))

/-- Explicit sensitivity box for the first two versus the last two
    intervals. The empirical inclusion of the continuum observations
    in this box is a separate obligation. -/
def testedBox (b c d u v : ℝ) :=
  361/1000000 ≤ b ∧ b ≤ 402/1000000 ∧
  874/1000000 ≤ c ∧ c ≤ 915/1000000 ∧
  1127/1000000 ≤ d ∧ d ≤ 1168/1000000 ∧
  435 ≤ u ∧ u ≤ 500 ∧ 435 ≤ v ∧ v ≤ 500

theorem box_decline {b c d u v : ℝ} (s : testedBox b c d u v) :
    avgRate c d v < avgRate 0 b u := by
  obtain ⟨bl,bh,cl,ch,dl,dh,ul,uh,vl,vh⟩ := s
  apply wrong_order 0 b c d u v (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have x := mul_le_mul_of_nonneg_right (show d-c ≤ 294/1000000 by linarith)
    (show 0 ≤ u by linarith)
  have y := mul_le_mul_of_nonneg_right bl (show 0 ≤ v by linarith)
  linarith

theorem box_excludes_flat {b c d u v : ℝ} (s : testedBox b c d u v) (m H : ℝ)
    (hm : 0 ≤ m) (p : flatBin m H 0 b u) (q : flatBin m H c d v) : False := by
  have r := box_decline s
  obtain ⟨bl,bh,cl,ch,dl,dh,ul,uh,vl,vh⟩ := s
  exact (not_lt_of_ge (flat_order hm le_rfl (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) p q)) r

end
end LeanDarkEnergy.Line
