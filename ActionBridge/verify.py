"""Verify the V1 release and its separate, rules-only measurement extensions."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PIN = "6e13055f085dd4d867eaabdab9ec70e44fb68b7c"
OUT = ROOT / ".lake" / "action-bridge"
CORE_FILES = ("C19Core/Compatibility/V37", "C19Core/Compatibility/VariationalTools",
              "C19Core/Stationarity")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_v1():
    """Do not rewrite the original mixed-line-ending release or its receipt."""
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split(maxsplit=1)
        if name in seen:
            raise ValueError(f"Duplicate V1 file: {name}")
        seen.add(name)
        historical = {"lean-toolchain", "lakefile.toml", "lake-manifest.json"}
        ported = {
            "LeanDarkEnergy/PulseRead.lean": "66c3c03461c8e7e903aa1587a74968b89008c5f71613fa261c9f3b88dc400551",
            "LeanDarkEnergy/PulseClock.lean": "b812de0e53e175b488820c186342fabacb8f01565733f3b0aa59c69c70935c17",
            "LeanDarkEnergy/LoadedLine.lean": "b9e019d9af8d51755681f0ba7a48505048347fbad26b0c70dddb41e0a196c387",
            "LeanDarkEnergy/SpatialRelease.lean": "fa50a0f2b7957f56bf55fa74fd98986e691711901bbca2aa504b042e60a9f0f2",
            "LeanDarkEnergy/CapacityBridge.lean": "99b7d8c4c45a90f57694538033f6ecf8fdf22b8f3399607f350641d93c35f5fc",
            "LeanDarkEnergy/PreparedSplit.lean": "17b4155631770d5bce067a9e6cc8d01461abfff3d37bbeb0719ecd5f99c8098d",
            "LeanDarkEnergy/FaceFamily.lean": "45a6ff3f3f2fcb195bff8a458f4de0bb6c2fcf4c0ea351ee107343059848b933",
            "LeanDarkEnergy/SlowWindow.lean": "1fef76a9212c49f1a1ab46321ed5f6e7b45ed248b07af1517d47abd15ceaf06a",
            "LeanDarkEnergy/FaceNeighborhood.lean": "6ead02d3dbc18ec0282f748e7a6b11bbb61bd7245bc94275beafc4e4a1e5147b",
            "LeanDarkEnergy/Attainable.lean": "c905a6b130e23888004e6acf0c4edea291a76ad20d595500580baf393d87e82a",
            "LeanDarkEnergy/SignedRecovery.lean": "77c5a0bc643458e0f072b5cee72a9a99b4b824828ea7bd9d1acb0c52464d6789",
            "LeanDarkEnergy/RobustInterval.lean": "dba99e060dcf659e3d0c426f5aa36c898bcdd361e0f53fbde23692f6f85a70f8",
            "LeanDarkEnergy/LongResponse.lean": "8a502a0555f64fa313b92bbad712bac77e8549788ebfc969c15d6d00a238ef2d",
            "LeanDarkEnergy/RedistributingHistory.lean": "eee9b34188c64226c2da80bb4d49f579fd05e697f82d50a4dfab70de7afa9ec8",
            "LeanDarkEnergy/EdgeShares.lean": "f73d827261d5b5d838b9dcf9c7918551b8cda6f84e034cd37accfb88d6a17139",
            "LeanDarkEnergy/StorageContinuity.lean": "545324daf487540c224b2f0ee6f3536be14b8541197caf74b63d60cddba74146",
            "LeanDarkEnergy/MovingBudget.lean": "93aef8c00579ee122eb70095e5a909ef998a1590dd87724cc1f5fd2216ca22d8",
            "LeanDarkEnergy/LoadEndpoints.lean": "a7cdf2c5492f0fc99bc8cb01a0c104cd24956f13eef96fba44020f7335915a94",
            "LeanDarkEnergy/AnalyticEvolution.lean": "1247b56fd2f52298539d8acc067a96fe6cfe3a85fa37139be343f59cb9295f36",
            "LeanDarkEnergy/MatchedEndpoints.lean": "72d5e6cc93951dabcfcad8445727d4d56433b04eea0f5a14e6cca4936e3737c7",
            "LeanDarkEnergy/EnergyChargeBound.lean": "7bfbdf35aa6f7bd85771924816ba26e42a4e849ac01716602f4f26f1da37f6fa",
            "LeanDarkEnergy/MatchedHistories.lean": "7136832d1c3a7fbee3d67f027b7d0205d131d9f83930b5a27cd6d3d43236bcff",
            "LeanDarkEnergy/MatchedBudget.lean": "4de09844cdfe86fcc691ff87695e35dc7f06d63c01188d36b1d6233f95b1f1dd",
            "LeanDarkEnergy/SlabAnalytic.lean": "4b6c2c9dd2a55ca6a35951c3af2e5c6377a8d510151d294624fe0adada5fa5e9",
            "LeanDarkEnergy/SlabRobust.lean": "e933f0564b67ee73ed459dfc1c853be991af8c4a76049db397aa64a6e8653dee",
            "LeanDarkEnergy/ObserverRules.lean": "220d18332765549b4554857036c5494e4bc9a2d61c7c8f6f71b862d6949050eb",
            "LeanDarkEnergy/ObserverFamily.lean": "697707e57c9e2a994f4856fd1b6765a3714411e067710967c6631de81d20655b",
            "LeanDarkEnergy/ObserverInterface.lean": "c9899fa5c6000207292a9061fd0d481bac318a6fc7798c32021b0f3b5cc3a6f9",
            "LeanDarkEnergy/RisingCarrier.lean": "646e5fa942b93a537aae10cab9bf9921c501340de75e3b043cec9bcdc3778264",
            "LeanDarkEnergy/LocalWitness.lean": "614b9375eb034cecce19b12ac2a4cae4f7abc6e06d3c16c441c9084fca6a0784",
            "LeanDarkEnergy/PulseRates.lean": "2f45e74cf77f3a4a1e099583aade9375c8d594620fb7aa6b720638a32f3c824e",
            "checks/RemoteRedTeam.lean": "53d0e4c730236a44ebe26ec79338aeba0b095b68d80798907c135f008aa07bab",
        }
        if name in historical:
            path = ROOT / "historical" / "v1-lock" / name
        elif name in ported:
            path = ROOT / "historical" / "v1-source" / (name + ".txt")
            active = (ROOT / name).read_bytes().replace(b"\r\n", b"\n")
            if sha256(active).hexdigest() != ported[name]:
                raise ValueError(f"Active port content mismatch: {name}")
        else:
            path = ROOT / name
        data = path.read_bytes()
        if digest not in {sha256(data).hexdigest(), sha256(data.replace(b"\r\n", b"\n")).hexdigest()}:
            raise ValueError(f"V1 content mismatch: {name}")
    if len(seen) != 163:
        raise ValueError("Incomplete V1 receipt")
    print("V1_RECEIPT_PASS", len(seen), flush=True)


def check_current_lock():
    """Pin the active proof port to the exact C19 shared lane, independent of V1."""
    if (ROOT / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.37.0":
        raise ValueError("Active Lean version drift")
    active = json.loads((ROOT / "lake-manifest.json").read_text())
    expected = {
        "mathlib": "b19a33db3379b26e9dd8e640ee93c4f0548fca0a",
        "plausible": "a8bf4891aaf66ddc65658bd750547a9bf92d24e9",
        "LeanSearchClient": "bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c",
        "importGraph": "f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4",
        "proofwidgets": "b73b2425e20b658d63cd5ae2ed30be6348834470",
        "aesop": "ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2",
        "Qq": "18f91fdfbd847b5caa9f53cab0431d61a070bb7e",
        "batteries": "18769424d1fbdc9c879be31a1c59d2f3aa5622b1",
        "Cli": "34f029c3662d55f9d83b8231c636030769aaa555",
    }
    actual = {d["name"]: d["rev"] for d in active["packages"]}
    if actual != expected or len(active["packages"]) != len(expected):
        raise ValueError("Active dependency lock drift")
    if expected["mathlib"] not in (ROOT / "lakefile.toml").read_text():
        raise ValueError("Lakefile Mathlib pin drift")
    print("C19_SHARED_LOCK_PASS", flush=True)


def core_sources(path):
    if not path.is_dir():
        raise SystemExit("Set C19CORE_PATH to a C19Core checkout containing " + PIN)
    for name in CORE_FILES:
        data = subprocess.check_output(["git", "-C", str(path), "show", PIN + ":" + name + ".lean"])
        target = OUT / (name + ".lean")
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_bytes(data)


def check_reports(text, expected):
    reports = re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", text)
    if {name for name, _ in reports} != set(expected) or len(reports) != len(expected):
        raise ValueError(f"Missing, duplicate or unexpected axiom reports, expected {expected}")
    for name, axioms in reports:
        if {a.strip() for a in axioms.split(",")} - ALLOWED:
            raise ValueError("Unexpected dependency of " + name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, default=os.environ.get(
        "C19CORE_PATH", ROOT.parent.parent / "Core" / "C19Core"))
    parser.add_argument("--packages", type=Path, help="Existing Lake dependency overrides")
    args = parser.parse_args()
    check_v1()
    check_current_lock()
    core_sources(args.core.resolve())
    lake = ["lake"]
    if args.packages:
        lake.append("--packages=" + str(args.packages.resolve()))
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, env=env, text=True)
    expected = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if "version " + expected + "," not in version:
        raise SystemExit("Use the pinned owner toolchain")
    print(version.strip(), "C19Core", PIN, flush=True)
    subprocess.run([*lake, "build", "LeanDarkEnergy.FaceTest", "LeanDarkEnergy.PulseForward",
                    "VersionOneAudit"],
                   cwd=ROOT, env=env, check=True)
    # Resolve the paths through Lake, including shared package locations.
    lib = subprocess.check_output([*lake, "env", sys.executable, "-c",
        "import os;print(os.environ['LEAN_PATH'])"], cwd=ROOT, env=env, text=True).strip()
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, env=env, text=True)
    lean = Path(prefix.strip()) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    env["LEAN_PATH"] = os.pathsep.join(str((ROOT / d).resolve()) for d in lib.split(os.pathsep) if d)

    def run(src, *, out=None, cwd=ROOT):
        cmd = [lean, "-s131072", "-DmaxHeartbeats=2000000", "-DmaxRecDepth=4096"]
        if out:
            out.parent.mkdir(exist_ok=True, parents=True)
            cmd.extend(["-o", out])
        result = subprocess.run([*cmd, src], cwd=cwd, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, encoding="utf-8")
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        return result.stdout

    v1 = json.loads((ROOT / "verification.json").read_text(encoding="utf-8"))
    check_reports(run("VersionOneAudit.lean"), v1["theorems"])
    check_reports(run("checks/RemoteRedTeam.lean", out=OUT / "checks/RemoteRedTeam.olean"),
                  v1["adversarial"])
    print("V1_AUDITS_PASS", flush=True)
    env["LEAN_PATH"] = str(OUT) + os.pathsep + env["LEAN_PATH"]
    pulse = "LeanDarkEnergy.Station.CircularSector.Pulse."
    check_reports(run("checks/PulseFollowup.lean", out=OUT / "checks/PulseFollowup.olean"),
                  [pulse + name for name in ("Pickup.sameWorld", "Pickup.readMeter", "Pickup.ordered",
                   "Forward.matter", "Forward.silentEdges", "Forward.sameSharesOppositeRates",
                   "commonSharesAnyTarget")])
    print("PULSE_CONTROLS_PASS", flush=True)
    for name in CORE_FILES:
        run(OUT / (name + ".lean"), out=OUT / (name + ".olean"), cwd=OUT)
    for module, namespace, names in (
        ("Equivalence", "LeanDarkEnergy.ActionBridge", ("stationary_iff", "axial_iff", "populated_iff")),
        ("Receiver", "LeanDarkEnergy.Station.FacePickup.Receiver",
         ("recovered", "calibrated", "material_measurement", "witnesses")),
    ):
        text = run(f"ActionBridge/{module}.lean", out=OUT / "ActionBridge" / (module + ".olean"))
        check_reports(text, [namespace + "." + name for name in names])
    audit = run("ActionBridge/Audit.lean")
    check_reports(audit, [
        "LeanDarkEnergy.Station.CircularSector.Pulse.Pickup.readMeter",
        "LeanDarkEnergy.Station.CircularSector.Pulse.Pickup.ordered",
        "LeanDarkEnergy.Station.FacePickup.samePickup",
        "LeanDarkEnergy.Station.FacePickup.combined",
        "LeanDarkEnergy.Station.FacePickup.noDecoder",
    ])
    if "EXTENSION_MODULES_PASS" not in audit:
        raise ValueError("Missing compiled declaration audit")
    print("ACTION_BRIDGE_PASS")


if __name__ == "__main__":
    main()
