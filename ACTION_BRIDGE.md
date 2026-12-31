# Dark Energy after V1

The original V1 research preprint is available in [papers/C19Pulse-v1.pdf](papers/C19Pulse-v1.pdf) and on Zenodo ([DOI: 10.5281/zenodo.25306923](https://doi.org/10.5281/zenodo.25306923), version 1.0.0). The companion results below postdate that preprint. See [paper citation and license](papers/README.md). The revised v1.1.0 preprint now reports these companion results ([PDF](papers/C19Pulse-v1.1.0.pdf), [version DOI](https://doi.org/10.5281/zenodo.25644365), [all versions](https://doi.org/10.5281/zenodo.25306922)).

The [V1 release](README.md) and its 163-file checksum list are unchanged.
This companion adds the action comparison, two material measurements and
their counterexamples. It uses the same v40.5 fields, coefficients and
centered update. The V1 examples and the populated measurement below
use different initial fields.

## What was proved

| Result | Scope |
| --- | --- |
| [Action to update](ActionBridge/Equivalence.lean) | For nonzero step and a finite C19 geometry with reverse bonds, stationarity in both fields is equivalent to the actual update. The line proof matches each local neighborhood to a finite one. It requires no finite total energy on the infinite line. |
| [Original pulse pickup](LeanDarkEnergy/PulsePickup.lean) | An additional downstream material sample, an initially blank site and the incident calibration recover the V1 phase readings. The two inferred shifts are positive and ordered on that prepared family. |
| [Populated control](LeanDarkEnergy/FacePickup.lean) and [indistinguishable records](LeanDarkEnergy/FaceTest.lean) | At two layers the original measurements cannot determine the frequency. Two allowed preparations give the same inputs and different rates. |
| [Later material measurement](ActionBridge/Receiver.lean) | At fixed loading, a later sample recovers the earlier phase and frequency on the admitted arc. The original ambiguity remains for instruments without this sample. |
| [Forward transport](LeanDarkEnergy/PulseForward.lean) and [joint counterexample](checks/PulseFollowup.lean) | At the three V1 stations the forward power shares are 1/3 and 2/3. The same shares and ordered shifts are compatible with any selected fit in [0, 1/3]. This measurement does not select 6/19. |

### Action and receiver assumptions

The starting equations and constants are recorded in [verification.json](verification.json)
and the [framework authority](authority/LFM_CURRENT_FRAMEWORK_V40_5.md).
`sameAction` identifies the two-step actions after repacking the fields.
`stationary_iff` varies all real coordinates of both complex fields, with
both endpoints of every directed bond. `axial_iff` uses a side-three
neighborhood at each center. `populated_iff` applies the existing circular
sector to the earlier layers while allowing the next field to vary freely.

The populated preparation fixes p = 1/16, RÂ² = 722/5 and |u|Â² = 10/9,
with Re(u) > 0 and Im(u) < 0. Both indistinguishable examples lie in this
arc. The first two layers specify the preparation. The action determines
the following two layers. The receiver uses the material beat on layers
0 and 1, the initial material reference and a transverse material sample
on layer 3. It reports the frequency of the **first interval** two
updates after that interval ends. A common unit phase rotation of the
samples preserves the result. This recovers a site phase. The
[opposite-sign electric difference](checks/RemoteRedTeam.lean) remains
a distinct observable.

A sustained traveling modulation and comparably calibrated distant
observations on that same occupied history remain open. No measured
cosmological fraction, infinite expansion or identification of a unique
optical observable follows from these theorems.

## Reproduce

Use Git, Python 3.10 or later, elan and the committed Lean 4.37.0
toolchain. Mathlib is pinned to `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`,
the coordinated C19 workspace migration lock. The V1 release remains immutable; its original
toolchain and package locks are preserved in [historical/v1-lock](historical/v1-lock).
From the root of this repository with a separate full C19Core checkout,
run

```sh
lake exe cache get
python -X utf8 ActionBridge/verify.py --core ../C19Core
```

If needed, first obtain that sibling checkout with
`git clone https://github.com/gpartin/C19Core.git ../C19Core`.
In the standard C19Workspace layout, omit `--core`. The verifier also
accepts `C19CORE_PATH`. It reads three Git blobs from
[C19Core 6e13055](https://github.com/gpartin/C19Core/tree/6e13055f085dd4d867eaabdab9ec70e44fb68b7c)
and compiles them under the owner's toolchain in `.lake/action-bridge`.
The current working files of C19Core and its newer compiled artifacts
are never used. No private research checkout is required.

The verifier checks V1 file integrity, builds the required modules,
reruns the V1 dependency and adversarial audits, checks the additional
counterexample, and compiles both bridge modules. It checks named
axiom reports and [inspects compiled declarations](ActionBridge/Audit.lean)
in the extension, controls and three imported C19Core modules. The allowed
foundations are `propext`, `Classical.choice` and `Quot.sound`. Look for
`ACTION_BRIDGE_PASS` and a zero exit code. The original V1 default Lake
target remains unchanged. No simulation, archived trajectory or generated
measurement enters the check.

## Provenance

The seven proof and counterexample sources come from local research
snapshot `77497291e285f7259ccb70577dc3e1e5558395e9`. All are included
here. The comparison uses the 153 original Lean modules from the
[public V1 source](https://github.com/gpartin/LeanDarkEnergyDerivation/tree/3d8390f412671f0a80a2278c828ec1a9b50ed3ad).
The original checksums cover V1 only. The verifier accepts either the
recorded bytes or a checkout whose CRLF-to-LF conversion matches the
recorded hash. It never rewrites V1 files or checksums.
