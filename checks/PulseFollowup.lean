import LeanDarkEnergy.PulsePickup
import LeanDarkEnergy.PulseForward
import checks.RemoteRedTeam

namespace LeanDarkEnergy.Station.CircularSector.Pulse
open Set
noncomputable section

/-- No supplied reception values. All three shares, the two decoded shifts
and the selected fit refer to a single prepared history per target. -/
theorem commonSharesAnyTarget (m : ℝ) (hm : m ∈ Icc (0 : ℝ) (1/3)) :
    ∃ p ∈ domain, Realization (world p) p ∧ RedTeam.inferenceAt m (world p) ∧
      (let Q := run (world p) 4
       Forward.splitAt Q 64 ∧ Forward.splitAt Q 34 ∧ Forward.splitAt Q 4 ∧
       0 < Pickup.inferredShift Q 34 ∧ Pickup.inferredShift Q 34 < Pickup.inferredShift Q 4) := by
  obtain ⟨p, h, r, t⟩ := RedTeam.anyTarget m hm
  obtain ⟨a,b,c⟩ := Forward.stations h
  exact ⟨p,h,r,t,a,b,c,Pickup.ordered h⟩

#print axioms Pickup.sameWorld
#print axioms Pickup.readMeter
#print axioms Pickup.ordered
#print axioms Forward.matter
#print axioms Forward.silentEdges
#print axioms Forward.sameSharesOppositeRates
#print axioms commonSharesAnyTarget
end
end LeanDarkEnergy.Station.CircularSector.Pulse
