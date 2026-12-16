import LeanDarkEnergy.LineBudget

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

/-- Two distinct transverse observables computed from the same native chi. -/
def tagPort (q : C3) := (q 1 + Complex.I * q 2)/2
def linePort (q : C3) := (q 1 - Complex.I * q 2)/2

theorem separate_channels (r s t : ℂ) :
    let q : C3 := ![r,s+t,Complex.I*s-Complex.I*t]
    tagPort q = t ∧ linePort q = s := by
  simp [tagPort,linePort,mul_sub,← mul_assoc]
  ring

/-- Source timestamps and the two bracketing arrival markers. -/
structure Stamp where
  sent0 : ℝ
  sent1 : ℝ
  heard0 : ℝ
  heard1 : ℝ

def Stamp.clear (s : Stamp) (t : ℝ) :=
  s.sent0 < s.sent1 ∧ s.heard0 < t ∧ t < s.heard1

def stampAge (s : Stamp) (t : ℝ) :=
  s.sent0 + (t-s.heard0)/(s.heard1-s.heard0)*(s.sent1-s.sent0)

theorem bracket_age (s : Stamp) (t : ℝ) (h : s.clear t) :
    s.sent0 < stampAge s t ∧ stampAge s t < s.sent1 := by
  obtain ⟨a,b,c⟩ := h
  have d := sub_pos.mpr (lt_trans b c)
  have l := div_pos (sub_pos.mpr b) d
  have u : (t-s.heard0)/(s.heard1-s.heard0) < 1 := by
    rw [div_lt_iff₀ d]
    linarith
  unfold stampAge
  constructor
  · exact lt_add_of_pos_right _ (mul_pos l (sub_pos.mpr a))
  · linarith only [mul_lt_mul_of_pos_right u (sub_pos.mpr a)]

theorem separate_origins (s : Stamp) (t a b : ℝ) :
    stampAge ⟨s.sent0+a,s.sent1+a,s.heard0+b,s.heard1+b⟩ (t+b) =
    stampAge s t + a := by
  simp [stampAge]
  ring

theorem affine_exact (s : Stamp) (t m c : ℝ)
    (h : s.clear t) (a : s.sent0 = m*s.heard0 + c)
    (b : s.sent1 = m*s.heard1 + c) :
    stampAge s t = m*t+c := by
  have e := sub_pos.mpr (lt_trans h.2.1 h.2.2)
  rw [stampAge,a,b]
  field_simp
  ring

/-- Frequency totals see neither the tag gaps nor the time-of-flight. -/
structure Spectral where
  turns : ℝ
  ticks : ℝ

def Spectral.rate (u : Spectral) := u.turns/u.ticks
def pairRead (s : Stamp) (t : ℝ) (ref obs : Spectral) :=
  (stampAge s t,ref.rate/obs.rate-1)

theorem age_independent (s : Stamp) (t : ℝ) (a b c d : Spectral) :
    (pairRead s t a b).1 = (pairRead s t c d).1 := rfl

theorem color_independent (s u : Stamp) (t v : ℝ) (a b : Spectral) :
    (pairRead s t a b).2 = (pairRead u v a b).2 := rfl

end
end LeanDarkEnergy.Line
