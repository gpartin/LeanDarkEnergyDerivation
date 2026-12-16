import LeanDarkEnergy.StationLaunch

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

/-- Ordered local readings only. The receiver neither knows the lattice time
    nor the distance to any emitter. Signs select the declared helicity. -/
structure Sample where
  clock : ℝ
  line : ℝ
  energy : ℝ

variable {S : Type}
def sample (g : C19Lattice S) (i : S) (o q n : State S) : Sample where
  clock := delta (beat (q.psi i)) (beat (n.psi i))
  line := delta (helix (n.chi i)) (helix (q.chi i))
  energy := ∑ d, if c19Coord 0 d = 1 then localPower g o q n i d else 0

def record (g : C19Lattice S) (i : S) (x : ℕ → State S × State S) (n : ℕ) :=
  sample g i (x n).1 (x n).2 (x (n+1)).2

theorem free_record (g : C19Lattice S) (i : S) (dt : ℝ) (x : ℕ → State S × State S)
    (h : Clump.Free g dt x) (n : ℕ) :
    record g i x n = sample g i (x n).1 (x n).2 (push g dt (x n).1 (x n).2) := by
  unfold record
  rw [h n]

def collect (r : ℕ → Sample) (a b : ℕ) : Sample where
  clock := ∑ n ∈ Finset.Ico a b, (r n).clock
  line := ∑ n ∈ Finset.Ico a b, (r n).line
  energy := ∑ n ∈ Finset.Ico a b, (r n).energy

def clear (r : ℕ → Sample) (a b : ℕ) :=
  a < b ∧ (∀ n ∈ Finset.Ico a b, 0 < (r n).clock ∧ (r n).clock < Real.pi/2 ∧
    0 < (r n).line ∧ (r n).line < Real.pi/2) ∧ 0 < (collect r a b).energy

def valid (a : Sample) := 0 < a.clock ∧ 0 < a.line ∧ 0 < a.energy

theorem resolved_window (r : ℕ → Sample) (a b : ℕ) (h : clear r a b) :
    valid (collect r a b) := by
  have ne : (Finset.Ico a b).Nonempty := ⟨a,Finset.mem_Ico.mpr ⟨le_rfl,h.1⟩⟩
  exact ⟨Finset.sum_pos (fun i l => (h.2.1 i l).1) ne,
    Finset.sum_pos (fun i l => (h.2.1 i l).2.2.1) ne,h.2.2⟩

def frequency (a : Sample) := a.line/a.clock
def power (a : Sample) := a.energy/a.clock
def redshift (a b : Sample) := frequency a / frequency b - 1
def distance (a b : Sample) := Real.sqrt (power a / power b)

theorem positive_color (a b : Sample) (ha : valid a) (hb : valid b) :
    0 < redshift a b ↔ b.line * a.clock < a.line * b.clock := by
  have p : 0 < frequency b := div_pos hb.2.1 hb.1
  unfold redshift
  rw [sub_pos,lt_div_iff₀ p,one_mul]
  unfold frequency
  exact div_lt_div_iff₀ hb.1 ha.1

theorem independent (a b : Sample) (p q : ℝ) :
    redshift {a with energy:=p} {b with energy:=q} = redshift a b ∧
    distance {a with line:=p} {b with line:=q} = distance a b := ⟨rfl,rfl⟩

theorem measured_distance_sq (a b : Sample) (ha : valid a) (hb : valid b) :
    distance a b ^ 2 = (a.energy*b.clock)/(b.energy*a.clock) := by
  have p := div_pos (div_pos ha.2.2 ha.1) (div_pos hb.2.2 hb.1)
  unfold distance power
  rw [Real.sq_sqrt p.le]
  have v := ha.1
  have w := hb.1
  have u := hb.2.2
  field_simp

theorem equal_luminosity (a b : Sample) (hb : valid b)
    (L da db : ℝ) (u : 0 < da) (v : 0 < db)
    (ea : power a * da^2 = L) (eb : power b * db^2 = L) :
    distance a b = db/da := by
  have k : power a / power b = (db/da)^2 := by
    have pos : 0 < power b := div_pos hb.2.2 hb.1
    rw [div_pow,div_eq_div_iff pos.ne' (show da^2 ≠ 0 by positivity)]
    linarith only [ea,eb]
  unfold distance
  rw [k,Real.sqrt_sq (div_pos v u).le]

end
end LeanDarkEnergy.Station
