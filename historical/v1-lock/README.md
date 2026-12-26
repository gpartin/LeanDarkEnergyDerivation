# Immutable V1 environment

The three files in this directory are the original V1 files whose byte hashes
are recorded in the root SHA256SUMS. The original full V1 snapshot is commit
3d8390f412671f0a80a2278c828ec1a9b50ed3ad. The live root pins the active C19
shared Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 lane.
The original V1 proof source is retained (any ported file is archived in
historical/v1-source); README, verification.json and SHA256SUMS remain
unchanged; ActionBridge/verify.py checks those files against the original receipt
using the archived copies of these three environment files. To reproduce the original
release, use its immutable Git revision instead of editing the active root.
