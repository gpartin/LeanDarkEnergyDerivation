import LeanDarkEnergy.ClumpLaunch

/-! P1. Signed work on arbitrary histories, then a current measurement on
the live quarter-phase branch. No assignment of a fraction to sites. -/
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

section
variable {S : Type} [Fintype S]

def nonface (g : C19Lattice S) (q : State S) := center q - drag false g q

theorem signed (g : C19Lattice S) (q : State S) :
    nonface g q = budget g q + drag true g q := by
  rw [nonface,radial]
  ring

theorem nonface_bound (g : C19Lattice S) (q : State S) (h : 0 < budget g q) :
    1 ≤ nonface g q / budget g q := by
  rw [le_div_iff₀ h,signed]
  linarith [opposes true g q]

/-- Keep both temporal links separate from the spatial work. -/
theorem ledger_step (g : C19Lattice S) (dt : ℝ) (p : State S × State S) :
    inc (p.2,push g dt p.1 p.2) - inc p =
      kinematic g dt p + 2*dt^2*(nonface g p.2 - drag true g p.2) := by
  rw [signed,add_sub_cancel_right,one_step]
  unfold supply used demand budget kinematic
  dsimp only
  ring

theorem signed_interval (g : C19Lattice S) (x : ℕ → State S × State S) (n : ℕ)
    (h : 0 < CollectiveResponse.integrated x (budget g) n) :
    1 ≤ CollectiveResponse.integrated x (nonface g) n /
      CollectiveResponse.integrated x (budget g) n := by
  rw [le_div_iff₀ h,one_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [signed]
  exact le_add_of_nonneg_right (opposes true g _)

end

def faceRate (r : ℝ) (z : ℂ) := 4/361*(r^2*normSq z)

theorem oriented (r : ℝ) (z : ℂ) (i : Site) (ax : Fin 3) (d : C19Neighbor)
    (hd : d.val < 6) (ha : c19Coord ax d = 1) :
    flux (state phase z r) i d = faceRate r z := by
  rw [identify,flux,flow,positive_face_quarter ax d hd ha,
    GeometryAudit.face_neighbor_weight d hd]
  norm_num [faceRate,chi0]

theorem silent (r : ℝ) (z : ℂ) (i : Site) (d : C19Neighbor) (hd : 6 ≤ d.val) :
    flux (state phase z r) i d = 0 := by
  rw [identify,flux,flow,edge_quarter_real d hd]
  ring

theorem through_cut (r : ℝ) (z : ℂ) (s : Finset Site) (ax : Fin 3) (d : C19Neighbor)
    (hd : d.val < 6) (ha : c19Coord ax d = 1) :
    ∑ i ∈ s, flux (state phase z r) i d = s.card * faceRate r z := by
  simp_rw [fun i => oriented r z i ax d hd ha]
  rw [Finset.sum_const,nsmul_eq_mul]

theorem current_cost (r : ℝ) (z : ℂ) :
    let q := state phase z r
    NonuniformBudget.load q = 361/4 * count * faceRate r z ∧
    drag true grid q = 6 * count * faceRate r z ∧
    drag false grid q = 6 * count * faceRate r z ∧
    budget grid q = well q - 409/4 * count * faceRate r z := by
  dsimp only
  rw [identify,radial,center]
  obtain ⟨_,hm,hf,he⟩ := ledger r 0 z
  rw [hm,hf,he]
  unfold faceRate areaCost
  and_intros <;> ring

section
attribute [local irreducible] grid well inc push kinematic budget nonface drag

theorem recovers_iff (r : ℝ) (z : ℂ) (dt : ℝ) (p : State Site × State Site)
    (hp : p.2 = state phase z r) :
    inc (p.2,push grid dt p.1 p.2) > 0 ↔
      2*dt^2*(409/4*count*faceRate r z) <
      inc p + kinematic grid dt p + 2*dt^2*well p.2 := by
  have h := ledger_step grid dt p
  rw [signed,add_sub_cancel_right,hp,(current_cost r z).2.2.2] at h
  rw [hp]
  constructor <;> intro k <;> linarith

end
end
end LeanDarkEnergy.FiniteHistory
