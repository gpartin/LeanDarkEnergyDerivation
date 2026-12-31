# Current C19 toolchain

The active Dark Energy migration uses Lean 4.37.0 and Mathlib
`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, matching the coordinated C19 workspace migration lock.
The root historical V1 README and verification.json describe the original
release, not the active environment. Its three original lock files, plus the
unchanged SHA256SUMS, are retained in historical/v1-lock. The immutable original
source revision is 3d8390f412671f0a80a2278c828ec1a9b50ed3ad.

In C19Workspace use the shared package override and run
`python Workspace/c19.py verify LeanDarkEnergyDerivation` after linking.
For independent CI, ActionBridge/verify.py checks the original source receipt
and current lock, then builds VersionOneAudit and the action bridge and checks
the stated axioms and controls. No historical scientific claims are changed
by this environment migration.

Port compatibility: Lean 4.36 reaches the default 200,000-heartbeat limit
in NativeRows.native_limits. The active build and audit set a finite
2,000,000-heartbeat elaboration budget; this changes no statements, assumptions,
axioms, tactics, or proof source.

One proof-source compatibility port is SpatialRelease.cont_cross.
Its unchanged statement is discharged by explicit case-by-case continuity of
products and subtraction, rather than relying on fun_prop to simplify a Fin
pattern match. The exact original source is archived in historical/v1-source
with the original V1 receipt, and the active port has its own checksum.

CapacityBridge.neighborhood retains its statement and assumptions. A private
generic lemma now proves eventual lower/upper bounds for an ordinary continuous
real function, using its value at zero and positivity, before applying that
lemma to the original large expression. This avoids expensive elaborator
reduction of the concrete definitions. Its historical source is archived
under historical/v1-source and its active digest is checked independently.

PreparedSplit.prepared and witness retain their precise original statements.
A private generic positive-budget step lemma and scoped local transparency
control avoid unfolding concrete lattice expressions during elaboration.
The active build and audit use finite recursion depth 4096. The original
PreparedSplit source is archived with its V1 checksum and the port has
its own normalized digest. The proof is still checked by the Lean kernel.

FaceFamily.nearby retains the original statement. Explicitly typed continuity
proofs for the numerator and denominator replace tactic inference that unfolded
real numbers into their Cauchy construction. Its original source is archived
with its V1 receipt; the active port has an independent checksum.

SlowWindow.recovery and five_thousand retain their original statements.
Scoped local transparency control and the explicitly typed history condition
avoid unnecessary unfolding in the lower-bound application. Its original
source is archived with its V1 receipt and active normalized digest.

FaceNeighborhood.cont_inc retains the original statement. The two finite-site
sums are given explicit continuity types before applying subtraction, avoiding
unnecessary unfolding of Finset.sum. Its original source and active digest
are independently checked.

Attainable.uniform, interval and exact_share retain their original statements.
A private generic positive-neighborhood lemma uses the same tube argument on
abstract continuous functions, and scoped local transparency plus explicitly
typed nonnegative increment evidence prevent needless concrete unfolding.
The original source is archived with its V1 receipt and active digest.

SignedRecovery.recovers_iff has its original statement and proof. Scoped
local transparency control prevents elaboration from expanding the concrete
lattice history terms. Its exact original source and active digest are checked.

RobustInterval.regular_support keeps its original theorem and proof. Scoped
local transparency prevents the linter from needlessly unfolding concrete
grid and work expressions; the linter remains enabled. The exact original
source receipt and the active digest are checked.

LongResponse.reserve_near, above and above_near keep their original statements.
Scoped transparency control and explicitly typed history and positivity proofs
prevent unnecessary concrete unfolding. The exact original source and active
digest are independently verified.

RedistributingHistory.interval and not_forced keep their original statements
and proof bodies. Separate local transparency scopes prevent elaborator and
linter over-expansion of concrete histories. Original bytes and active digest
are independently checked.

EdgeShares.split_near, shares and three_tests retain their exact statements. Scoped transparency plus typed continuity, initial conditions and subinterval bounds prevent unnecessary unfolding. The original source and active digest are independently verified.

StorageContinuity.open_bounds, allocation and pooled retain their exact statements. Scoped transparency and explicit scalar constants and positive finite-sum typing avoid unnecessary unfolding. Original bytes and active digest remain independently verified.

MovingBudget.all_assignments retains its exact statement. Scoped transparency and an explicit positivity proof prevent elaboration from unfolding concrete energy terms. Original bytes and active digest are checked independently.

Use explicit typed continuity and finite-sum positivity with local opacity to preserve Lean 4.36 proof elaboration.

Use explicit analytic multiplication and subtraction for the three cross-product components, preserving the original theorem.

Use local opacity and explicit finite sums for matched endpoint positivity, preserving the original theorem.

Scope opacity to the charge-energy bound proofs to avoid excessive reduction of the concrete lattice, without changing statements.

Scope opacity to matched histories and use the established positivity hypotheses for a nonzero denominator.

Scope local opacity for pooled budget and allocation proofs, explicitly unfold the conserved charge as needed.

Keep the original finite heartbeat budget with scoped opacity and a typed analytic area-response proof.

Use typed finite-region continuity and explicit pointwise products, retaining original theorem statement.

Use typed real-valued continuity and pointwise product map without changing the original statements.

Scope local proof elaboration opacity and explicitly unfold definitions for continuity and fit; statements unchanged.

Use explicit numerator sum equality and local definition opacity; retain original observer theorem statements.

Scope heavy definition opacity and explicitly type phase and positivity proofs to preserve detector and ordered bounds under Lean 4.36.

Scope heavy definitions and explicitly unfold the gap and phase constants to preserve LocalWitness compatibility under Lean 4.36.

Use locally opaque heavy definitions and explicit unfolding to preserve selectLoad continuity under Lean 4.36.

PulseForward (post-V1 extension): scope local opacity and type exact proof steps for Lean 4.36, retaining all theorem statements. The original is preserved in git at ea9d0435423a70d1fa642bb425d77bd6ae002e72:LeanDarkEnergy/PulseForward.lean (SHA256 c418cb1d1472c25af5a83ffb86df88ce758519b342b5decbb6300e1ee3daea1d). Active tested SHA256 4b789f909576b2eb0ec5c32383992fee0142827bf11370f3d09d6990a87b3f4a. Neither file is part of the original 163-file V1 receipt.

FaceTest (post-V1 extension): scope local opacity and type exact proof steps for Lean 4.36, retaining all theorem statements. The original is preserved in git at ea9d0435423a70d1fa642bb425d77bd6ae002e72:LeanDarkEnergy/FaceTest.lean (SHA256 1fffae49aa66f8f964f885fc71c15d0df83663af968859085d30bf4dfc562197). Lean 4.36 tested SHA256 ddbfa8abd57f24eb223feeb3d3d71388c93d149e19ab4eaad165bbf9485e1534. Neither file is part of the original 163-file V1 receipt.

RemoteRedTeam.targetLoad uses scoped opacity and explicit continuity unfoldings, retaining original theorem and all seven original adversarial audit results. The archived original receipt and active digest are checked independently.


Lean 4.37 migration: backport the accepted pulse proof API rename from
Complex.arg_real_mul to Complex.arg_ofReal_mul with the reordered arguments.
Apply the same compatibility change to LoadedLine, LocalWitness and
RemoteRedTeam. All mathematical statements are unchanged. Preserve the 163
V1 hashes, archive only the original receipt-verified source bytes of newly
ported V1 modules, and independently check current active digests. The three
C19Core source blobs compiled by the ActionBridge remain byte-identical to
those at 08d4e14fc0b26857a08f631224cb58794a5abeae; the active verifier now
reads them at the coordinated Core candidate commit. No historical lock or
publication artifact is rewritten. Hosted CI must verify this candidate.

Lean 4.37 module migration: the existing LeanDarkEnergy library opts out of
Lake's new module-system adoption diagnostics using allowNonModules = true.
This retains legacy imports and avoids repeated diagnostics from transitive
import traversal; Lean elaboration, all axiom checks and the historical V1
receipts remain unchanged.
