# LFM current governing framework v40.5

<!-- LFM-REPOSITORY-AUTHORITY-V40.5-20261210 -->

Repository-wide v40.5 selects the **LeanEinstein FlatV37/V3.7 directed C19
area-plus-spring action**. This is the same action selected by the Paper 45
v40.5 release. The public source is LeanEinsteinDerivation commit
`0461f772027a5b649c927b3c752bef2b288c8270` on branch
`research/dirac-einstein-shared`. The machine-readable
[framework lock](framework_lock_v40_5.json) records its identity.

This owner-directed promotion supersedes v40.3 for new unlabeled work across
`C:/Papers`. It does not rewrite v40.3 source bytes, proofs, or evidence, and
it does not silently transfer results proved for a different action. Historical
v40.3, v40.2, v40.1, v39.0.2, v38, and V13 records retain their original
scopes.

## Native fields, constants, and C19 geometry

Every periodic cubic-lattice site carries

```text
Psi_i in C^3
chi_i in C^3
```

and their time companions. C19 has six face neighbors of weight 2 and twelve
edge neighbors of weight 1. The action sums all 18 directed neighbors at every
site, so each undirected bond occurs in both orientations.

```text
chi0 = 19
B = 1
kappa = chi0/B = 19
```

## Canonical reciprocal action

Define

```text
rhoPsi_i = Psi_i^dagger Psi_i
rhoChi_i = chi_i^dagger chi_i
W_i = chi_i cross Psi_i
```

The action and continuous-time Hamiltonian are

```text
L = T - U
H = T + U

T = 1/2 sum_i ||d_t Psi_i||^2
  + 1/2 sum_i ||d_t chi_i||^2

Ulocal = sum_i [
    (rhoChi_i-chi0^2)^6/(4 chi0^8)
  + 1/2 rhoChi_i rhoPsi_i
  + 1/4 rhoPsi_i^2
]

Uarea = sum_i sum_(n in N19)
        w_n ||W_(i+n)-W_i||^2/(2 chi0^2)

UchiSpring = sum_i sum_(n in N19)
             w_n ||chi_(i+n)-chi_i||^2/2

U = Ulocal + Uarea + UchiSpring
```

The direct full-vector C19 `chi` spring is part of canonical v40.5. It is the
native conservative spatial channel that allows a local `chi` dent to send
deformation energy into neighboring C19 shells. It is not damping: total
action energy remains conserved in continuous time.

Relative to v40.3, v40.5 makes exactly two action-level changes:

1. the quartic density well is replaced by the flat sixth-power density well;
2. the direct full-vector C19 `chi` spring is added.

The sixth-power density well is twelfth order in the components of `chi`. It
is not the older scalar flat-octic potential.

## Canonical governing equations

Define

```text
S_i = rhoPsi_i + rhoChi_i
G_i = sum_(n in N19) w_n [W_i-W_(i+n)]
H_i = sum_(n in N19) w_n [chi_i-chi_(i+n)]
```

Then

```text
d2 Psi_i/dt2 = -S_i Psi_i
                -(2/chi0^2)[G_i cross conj(chi_i)]

d2 chi_i/dt2 = -[rhoPsi_i
                  +3(rhoChi_i-chi0^2)^5/chi0^8] chi_i
                -(2/chi0^2)[conj(Psi_i) cross G_i]
                -2 H_i
```

The star/conjugation is componentwise. Both bond-force factors of two follow
from the directed enumeration. An undirected implementation must use the
equivalent normalization rather than copying the directed factor.

## Synchronous centered update

For `q=(Psi,chi)` and the acceleration obtained from the same action,

```text
q_i^(m+1) = 2 q_i^m - q_i^(m-1) + dt^2 a_i(q^m)
```

Read only committed current and previous layers, gather all required C19
neighbors, write private next buffers, and commit both fields simultaneously.
In-place updates, held backgrounds, runtime projections, independent force
laws, and post-step corrections do not belong to v40.5.

## Formal scope and derived free electron sector

Lean's active `FlatClock.startingAction` aliases `LeanDirac.FlatV37.action`.
The tracked source proves the finite position-energy variation, including both
endpoints of every directed bond, the arbitrary-middle-layer discrete
variation, and equivalence between stationarity and both centered momentum
equations. In the LeanEinstein ledger this finite-action stage is
`EINSTEIN-001: PASS`; the sourced nonlinear Einstein equation remains open.

The later public same-action bridge closes the former v40.3-to-v40.5 free-
sector ambiguity. `C19Fields` checks equality of the complete V3.7
action with the action used by the pinned public `LeanDiracDerivation` before
linearization, then derives the free positive-frequency zero-current rest mode
from the V3.7 action. The public LeanDirac chain proves the action-to-free-
Dirac theorem and free-particle consequences with native mass `m=19`, rest gap
`38`, C19 speed `sqrt(12)`, and native reduced-Compton length
`sqrt(12)/19` lattice-coordinate units.

This result is the **derived free electron sector**. It does not select an
absolute SI energy unit or predict `0.511 MeV`; it also does not by itself
close nonlinear localization, charge, magnetic moment, unrestricted live-chi
transport, exchange/statistics, Maxwell closure, gravity, Einstein closure,
or experimental identification. Any electron-mass SI anchor must be labeled
as an external one-point calibration.

## Primary source witnesses

- `LeanEinstein/FlatClockAction.lean`
- `LeanEinstein/FlatClockFoundation.lean`
- `LeanEinstein/FlatClockShared.lean`
- `LeanEinstein/ChiSpatialVariation.lean`
- `LeanDiracDerivation` public main commit
  `b9a928a71746a23a154c91f3211110e12fe18a22`
- `C19Fields` public main commit
  `04d1a57326b30c368095cc8e95f18757ae48890e`
- `LeanDirac/ScaleIdentifiability.lean`
- `LeanEinstein/Stage2/ThreeSectors.lean`

Paper 45's publication copy is
`ZENODO_LFM-PAPER-045/final/LFM_CURRENT_FRAMEWORK_V40_5.md`.
