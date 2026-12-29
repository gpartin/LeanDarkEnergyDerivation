# C19Fields v1.0.0

## Finite phase shifts and apparent acceleration in a prepared v40.5 lattice

**Result.** A single prepared, freely evolving v40.5 history gives two ordered positive shifts of a specified pulse phase relative to material clocks. In a fixed example the earlier mean rate is at most 95% of the recent mean rate. At a different preparation the ordering can disappear. These conclusions require no target matter fraction.

The same family can reproduce a flat two-component fit of 6/19 matter and 13/19 constant component after selecting a preparation for that target. The fit is a compatibility example. The physical redshift of a sustained Maxwell wave remains unresolved.

[Main Lean statements](LeanDarkEnergy/VersionOne.lean) · [Dependency checks](VersionOneAudit.lean) · [Adversarial proofs](checks/RemoteRedTeam.lean)

### Three steps in the argument

1. **Evolve one prepared state.** Start with the two v40.5 accelerations below. Use the [closed axial sector](LeanDarkEnergy/CircularSector.lean), synchronous update with Δt² = 1/12, and [synchronized initial data](LeanDarkEnergy/PulseWorld.lean). The free history contains two traveling pulses and a reference. Each receiver is silent in its respective launch window before the marked arrival. The proof follows a phase mark and derives the positive radial-well contribution and reciprocal material loading. It assumes the prepared geometry and timing. No external driving, replay or simulation enters the proof.
2. **Read the field phases.** A local line reading is the change in transverse χ phase over a single sampling interval divided by the corresponding Ψ beat phase advance. A separate material clock confirms two equal elapsed intervals of π/2. A shared orientation, synchronization and comparison of separated records are assumed. [Trip](LeanDarkEnergy/PulseTrip.lean) establishes arrival and timing. [Measured](LeanDarkEnergy/PulseRead.lean) includes forward energy flow and a rise in χ density. The optical variable is accessible to the mathematical observer by definition. A Ψ-only receiver reproducing that reading is outside v1.
3. **Compare the two intervals.** Write F₀, Fₙ and F𝒻 for reference, near and far phase readings. Define x = 1 − Fₙ/F₀ and y = 1 − F𝒻/F₀. The apparent redshift convention is z = F₀/F − 1. The recent and earlier mean changes of the inferred scale are x/d and (y−x)/e, where d = e = π/2. This is a finite comparison of two averages. It establishes neither a second derivative at every time nor indefinite expansion.

### What Lean verifies

| Theorem | What is fixed | Conclusion |
|---|---|---|
| observedFamily | Any common preparation amplitude p in [1/16, 1/3] | The two shifts are positive and ordered. The deficits obey 0 < x < y ≤ 1/10. |
| fixedExample | p = 1/16 | Both means are positive and 20 earlier ≤ 19 recent. |
| control | p = 1/3 | The same phase ordering holds while recent ≤ earlier. |
| selectedFit | A preparation selected using the requested 6/19 | Exactly one matter fraction in [0,1] fits those data in the stated comparison. Its complement is 13/19. |

The fixed example uses one endpoint of the existing proof interval. It does not claim an independent observational forecast or the 6/19 fit at that endpoint. Changing p changes the prepared experiment. The field equations are unchanged.

### Governing equations and calculation

At each site Ψ and χ are complex three-vectors. Dfᵢ = Σₙ wₙ(fᵢ − fᵢ₊ₙ) with six face neighbors of weight 2 and twelve edge neighbors of weight 1. Define ρq = q†q, S = ρΨ + ρχ and W = χ × Ψ. Here * is componentwise conjugation, χ₀ = κ = 19 and B = 1.

```text
Ψ_tt = −S Ψ − (2/361) (DW × χ*)
χ_tt = −[ρΨ + 3(ρχ − 361)⁵/19⁸] χ − (2/361) (Ψ* × DW) − 2 Dχ
q_next = 2 q_now − q_previous + Δt² acceleration(q_now)
```

The formal chain starts at the [accelerations](LeanDarkEnergy/BlochCarrierReduction.lean) and [update](LeanDarkEnergy/SpatialRelease.lean). It does not rederive the action variations. In this particular circular reduction, [the pulse formula](LeanDarkEnergy/PulseRates.lean) is

```text
δ = 361/12500
A = 25δ
D(p) = (3 + 24/361)p²/12
v(N,p) = A + Nδ − D(p)
phase(v) = arctan(A/v)
F(N)/F₀ = phase(v(N,p)) / (π/4)
```

Here D(p) denotes the endpoint load, separate from the stencil operator above. The prepared paths use N = 2 and 4. These labels specify the construction. The observer compares phase and beat readings. The axial [Maxwell relations](LeanDarkEnergy/PulsePath.lean) retain a native source term. The special time step and short pulses provide no guarantee of stability in other sectors.

### Why the fractions remain a separate claim

The flat comparison uses the [elapsed-time integral](LeanDarkEnergy/ObserverRules.lean) on the proved deficit range,

```text
I(m,a,b) = ∫[a,b] √((1−u)/(m + (1−m)(1−u)³)) du
I(m,0,x) = H d
I(m,x,y) = H e
```

[selectLoad](LeanDarkEnergy/PulseRates.lean) supplies the target m = 6/19 before choosing p by continuity. [remoteConclusion](LeanDarkEnergy/PulseConclusion.lean) proves compatibility and uniqueness for the resulting readings. The complementary fraction follows from flatness. The [adversarial proof](checks/RemoteRedTeam.lean) shows that every m from 0 through 1/3 can be realized with a suitable preparation. It also proves that using the temporal electric difference in the same brief window reverses the sign. The physical reading cannot be chosen solely because it yields a desired result.

### Verification and scope

The source bundle includes the pinned toolchain and Mathlib manifest, the imported local Lean sources, license, v40.5 framework references and SHA-256 checksums. Run from the unpacked project root with Lean and Lake available. The first build needs access to the pinned dependencies.

```text
lake build LeanDarkEnergy.VersionOne
lake env lean VersionOneAudit.lean
lake env lean checks/RemoteRedTeam.lean
```

The audit checks both native accelerations in the local proof dependencies. It checks that selectLoad and fitsBoth occur only in the fitted case among the three examples. The allowed foundations are propext, Classical.choice and Quot.sound. Rerun the adversarial proof alongside the main audit.

This guide is the v1 proof map and status. The original ledger and later detector research remain preserved in the working repository. Sustained spectral measurements, arbitrary-distance physical redshift, continuum cosmology, field selection of Ω and survey agreement are outside the v1 claim.

> [Support independent mathematical research](https://emergentphysicslab.com/sponsor)
