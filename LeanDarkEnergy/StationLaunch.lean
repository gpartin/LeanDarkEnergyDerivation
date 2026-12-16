import LeanDarkEnergy.StationBalance

namespace LeanDarkEnergy.Station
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
open scoped Classical
open Complex (normSq)

def inject (p a : Layer) (s : ℝ) : Layer where
  psi i j := p.psi i j + (s:ℂ)*a.psi i j
  chi i j := p.chi i j + (s:ℂ)*a.chi i j

def prepare (p a : Pair) (s : ℝ) : Pair := (inject p.1 a.1 s,inject p.2 a.2 s)

def apparatus (clock : Site → ℂ) (wave : Site → ℂ) : Layer where
  psi i := ![clock i,0,0]
  chi i := ![0,((wave i).re:ℂ),((wave i).im:ℂ)]

theorem optical_seed (q : Layer) (clock wave : Site → ℂ) (s : ℝ) (i : Site) :
    detector (inject q (apparatus clock wave) s) i =
    (beat (q.psi i) + (s:ℂ) * q.psi i 1 * star (clock i),
     helix (q.chi i) + (s:ℂ)*wave i) := by
  simp [detector,port,beat,helix,inject,apparatus,Complex.mul_re]
  constructor
  · ring
  · apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

/-- The apparatus lives in the two initial layers. No source occurs in the recurrence. -/
theorem on_same_history (N : ℕ) (hn : 128 ≤ N) :
    ∃ p, prepared p ∧ resolved p N ∧ ∀ a : Pair, ∃ s : ℝ, 0 < s ∧
    let q := prepare p a s
    Clump.Free grid tick (runFrom q) ∧ viable N q ∧ 0 < surplus N q ∧
    different N q ∧
    ∀ n ≤ N, ∀ i : Site, ∃ t : ℝ,
      weakFraction (runFrom q n).2 i t = 13/19 := by
  obtain ⟨p,h,k,r,hr,v⟩ := robust_window N hn
  refine ⟨p,h,k,fun a => ?_⟩
  have sm : smoothPair (prepare p a) := by
    constructor <;> constructor <;> intro i j <;> simp only [prepare,inject] <;> fun_prop
  have start : prepare p a 0 = p := by
    rcases p with ⟨⟨_,_⟩,⟨_,_⟩⟩
    simp [prepare,inject]
  have e := (v _ sm start).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  obtain ⟨s,⟨good,u,w⟩,pos⟩ := (e.and self_mem_nhdsWithin).exists
  have b := mul_nonneg hr.le (abs_nonneg (whole (prepare p a s)))
  refine ⟨s,pos,free_from _,good,b.trans_lt u,sub_ne_zero.mp (abs_pos.mp (b.trans_lt w)),?_⟩
  intro n le i
  obtain ⟨l,cl⟩ := classification _ _ good n le i
  obtain ⟨t,j,f⟩ := exists_between l
  exact ⟨t,cl t j f⟩

end
end LeanDarkEnergy.Station
