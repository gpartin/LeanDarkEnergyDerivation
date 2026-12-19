import ActionBridge.Receiver
import checks.PulseFollowup

/-! Verify the finite V1 pulse and the populated receiver as distinct results.
The old obstruction remains part of the proof boundary. -/
#check LeanEinstein.Stage1.equations_of_motion
#check LeanDarkEnergy.Station.CircularSector.closed
#print axioms LeanDarkEnergy.Station.CircularSector.Pulse.Pickup.readMeter
#print axioms LeanDarkEnergy.Station.CircularSector.Pulse.Pickup.ordered
#print axioms LeanDarkEnergy.Station.FacePickup.samePickup
#print axioms LeanDarkEnergy.Station.FacePickup.combined
#print axioms LeanDarkEnergy.Station.FacePickup.noDecoder

open Lean Elab Command in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let required := [`C19Core.Compatibility.V37, `C19Core.Compatibility.VariationalTools,
    `C19Core.Stationarity, `LeanDarkEnergy.PulsePickup, `LeanDarkEnergy.FacePickup,
    `LeanDarkEnergy.FaceTest, `LeanDarkEnergy.PulseForward, `checks.PulseFollowup,
    `checks.RemoteRedTeam, `ActionBridge.Equivalence, `ActionBridge.Receiver]
  let localModules := env.header.moduleNames.filter fun m =>
    m.toString.startsWith "LeanDarkEnergy."
  if localModules.size != 157 then
    throwError "Expected 153 V1 modules and four measurement modules, found {localModules.size}"
  for modName in required do
    let idx := env.header.moduleNames.idxOf modName
    if idx >= env.header.moduleNames.size then throwError "Missing module {modName}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty module {modName}"
    for name in names do
      let some info := env.find? name | throwError "Missing declaration {name}"
      if let .axiomInfo _ := info then throwError "Custom axiom {name}"
      for ax in ← Lean.collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unexpected dependency {ax} in {name}"
    logInfo m!"Checked {modName} ({names.size} declarations)"
  logInfo "EXTENSION_MODULES_PASS"
