import LeanDarkEnergy.VersionOne
import Lean.Util.FoldConsts

#guard_msgs in
assert_not_imported
  LeanDarkEnergy.LineData
  LeanDarkEnergy.MaterialData
  LeanDarkEnergy.FixedData
  LeanDarkEnergy.ChronoData
  LeanDarkEnergy.FrozenData
  LeanDarkEnergy.WitnessRecords
  LeanDarkEnergy.PacketRead
  LeanDarkEnergy.ObserverFit
  LeanDarkEnergy.Current
  LeanDarkEnergy.LaunchMachine
  LeanDarkEnergy.ReceiverInstrument
  LeanDarkEnergy.DistantVerdict

namespace LeanDarkEnergy.Station.CircularSector.Pulse.VersionOne
#print Observations
#check fixedExample
#check control
#print inference
#print comparison
#check selectedFit
#print axioms observedFamily
#print axioms fixedExample
#print axioms control
#print axioms selectedFit

open Lean
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    if m.toString.startsWith "LeanDarkEnergy." then logInfo m!"v1 module {m}"
  for root in [``fixedExample, ``control, ``selectedFit] do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throwError "Missing {n}"
      let more := c.type.getUsedConstants ++
        ((c.value? true).map (fun e => e.getUsedConstants)).getD #[]
      for x in more do
        if x.toString.contains "LeanDarkEnergy" then todo := x :: todo
    for n in [``LeanDarkEnergy.BlochCarrierReduction.psiAcceleration,
              ``LeanDarkEnergy.BlochCarrierReduction.chiAcceleration] do
      unless seen.contains n do throwError "{root} missing {n}"
    for n in [``selectLoad, ``LeanDarkEnergy.Line.Enclose.Rules.fitsBoth] do
      unless seen.contains n == (root == ``selectedFit) do
        throwError "{root} unexpected fit dependency status for {n}"
    logInfo m!"v1 checked {root} with {seen.toList.length} local dependencies including root"

end LeanDarkEnergy.Station.CircularSector.Pulse.VersionOne
