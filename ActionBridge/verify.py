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
PIN = "08d4e14fc0b26857a08f631224cb58794a5abeae"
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
        data = (ROOT / name).read_bytes()
        if digest not in {sha256(data).hexdigest(), sha256(data.replace(b"\r\n", b"\n")).hexdigest()}:
            raise ValueError(f"V1 content mismatch: {name}")
    if len(seen) != 163:
        raise ValueError("Incomplete V1 receipt")
    print("V1_RECEIPT_PASS", len(seen), flush=True)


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
        cmd = [lean, "-s131072"]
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
