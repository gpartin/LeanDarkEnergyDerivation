import LeanDarkEnergy.PulseConclusion

/-! v1.0.0. Separate pulse observations, a fixed preparation and a selected fit.
There is no dependency on the later material-receiver experiments. -/
namespace LeanDarkEnergy.Station.CircularSector.Pulse.VersionOne
open LeanDarkEnergy.Line LeanDarkEnergy.Line.Enclose.Rules
noncomputable section

def nearLoss (P : Block) := deficit (nowAt P 64) (nowAt P 34)
def farLoss (P : Block) := deficit (nowAt P 64) (nowAt P 4)
def recent (P : Block) := nearLoss P / age P 34 64
def earlier (P : Block) := (farLoss P - nearLoss P) / age P 4 34

/-- No target fraction or expansion model enters this predicate. -/
def Observations (p : ℝ) : Prop :=
  let P := world p
  Realization P p ∧
  age P 4 34 = Real.pi / 2 ∧ age P 34 64 = Real.pi / 2 ∧
  0 < redshift (nowAt P 64) (nowAt P 34) ∧
  redshift (nowAt P 64) (nowAt P 34) < redshift (nowAt P 64) (nowAt P 4) ∧
  0 < nearLoss P ∧ nearLoss P < farLoss P ∧ farLoss P ≤ 1/10

theorem observedFamily {p : ℝ} (hp : p ∈ domain) : Observations p := by
  obtain ⟨d,e,u,v⟩ := timing hp
  have core : Realization (world p) p :=
    ⟨free _,fun _ _ => curl _ _,farTrip hp,nearTrip hp,reference hp,
      sameLine hp,recoverAlong (farTrip hp),recoverAlong (nearTrip hp),signTest hp,
      synced p,d,e,excess hp⟩
  obtain ⟨vr,vn,vf,x,y⟩ := readings hp
  obtain ⟨a,b,c⟩ := colors hp
  rw [← x] at a b
  rw [← y] at b c
  have pr := div_pos vr.2.1 vr.1
  have pn := div_pos vn.2.1 vn.1
  have pf := div_pos vf.2.1 vf.1
  have rn := (div_lt_one pr).mp (sub_pos.mp a)
  have fn : frequency (nowAt (world p) 4) < frequency (nowAt (world p) 34) := by
    apply (div_lt_div_iff_of_pos_right pr).mp
    exact (sub_lt_sub_iff_left (1:ℝ)).mp b
  exact ⟨core,u,v,sub_pos.mpr ((one_lt_div pn).mpr rn),
    sub_lt_sub_right (div_lt_div_of_pos_left pr pf fn) _,a,b,c.trans (by norm_num)⟩

/-- The endpoint rate inequality gives a target-independent quantitative example. -/
theorem fixedExample :
    let P := world (1/16)
    Observations (1/16) ∧ 0 < earlier P ∧
    20 * earlier P ≤ 19 * recent P ∧ earlier P < recent P := by
  have h : (1/16:ℝ) ∈ domain := by constructor <;> norm_num
  obtain ⟨_,_,_,a,b⟩ := readings h
  obtain ⟨_,_,u,v⟩ := timing h
  refine ⟨observedFamily h,?_⟩
  unfold earlier recent nearLoss farLoss
  rw [a,b,u,v,← mul_div_assoc,← mul_div_assoc]
  have d : 0 < Real.pi/2 := by positivity
  have j := (colors h).2.1
  exact ⟨div_pos (sub_pos.mpr j) d,div_le_div_of_nonneg_right rateEnds.2 d.le,
    div_lt_div_of_pos_right (by linarith [rateEnds.2,(colors h).1]) d⟩

theorem control :
    Observations (1/3) ∧ recent (world (1/3)) ≤ earlier (world (1/3)) := by
  have h : (1/3:ℝ) ∈ domain := by constructor <;> norm_num
  obtain ⟨_,_,_,a,b⟩ := readings h
  obtain ⟨_,_,u,v⟩ := timing h
  refine ⟨observedFamily h,?_⟩
  unfold earlier recent nearLoss farLoss
  rw [a,b,u,v]
  exact div_le_div_of_nonneg_right rateEnds.1 (by positivity)

/-- This is a different existential preparation selected for the requested fit. -/
theorem selectedFit :
    ∃ p ∈ domain, Observations p ∧ inference (world p) := by
  obtain ⟨p,h,_,f⟩ := remoteConclusion
  exact ⟨p,h,observedFamily h,f⟩

end
end LeanDarkEnergy.Station.CircularSector.Pulse.VersionOne
