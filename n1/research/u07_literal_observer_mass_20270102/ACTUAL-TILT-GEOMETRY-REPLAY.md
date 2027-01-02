# Strict finite actual tilt geometry and continuity

ActualTiltGeometry.lean binds the actual finite Config, Wilson H,
massless half-overlap (on its original admitted collar), gaugeDensity
and Haar probability to the actual positive bare-face roster of the
MovingObserver source. The clipped polarity extension is continuous
on the full compact source, and agrees with the original on the
admitted collar. The weight gaugeDensity uses both original cutoff
bumps pointwise in [0,1] and the actual dominated integral. Their
product is bounded by one, so the actual finite Haar probability
provides the integrable dominating constant, not a hypothetical
local compactness instance on the wrong matrix topology.
The weighted ordered constant-word coefficient is continuous.
The actual original fundamental face chord squared equals twice
the real deficit; the threshold predicate uses nonnegative tau,
literal finite face amplitude is Borel, positive, and bounded with
the original coefficient 99/100. Its actual deterministic
`literalFaceRoster` is the safe coordinate-box **superset** of the
original Euclidean ball face roster, not equality with the latter.
The exact Euclidean ball receiver will be checked separately in
ActualTiltBall.lean. This finite source lemma does not assume
positivity of the massive vacuum (the physical sea construction
will carry that original premise), nor a massless inverse.

* Lean 4.32.0 Linux x86_64 Release, compiler commit
  8c9756b28d64dab099da31a4c09229a9e6a2ef35, executable SHA256
  e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550.
* Mathlib commit 81a5d257c8e410db227a6665ed08f64fea08e997, manifest
  SHA256 357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826.
* ActualTiltGeometry.lean Git blob
  9f8e67ba4e7c90a7f2e67595b9a38bdb55766b2c, SHA256
  c96e31018f21ec23df2c8e3f2c2669c9ef6236f5883cfff19ba90a8544b1a74d.
* Exact strict ActualTiltSource dependency source
  c4b44ee898fa66d14631628880be9e7030051e22, object SHA256
  160b38e2fc696baa4fc58077679dfb286e3cfdda4f67762c660ba481421e4f45.
* Strict replay --trust=0 -j1 -DwarningAsError=true exit0;
  object SHA256 5fe610b33007483995d0732540aa76967b36c7f06f8c8e414cb177e5a910d540.
  CHECK-ACTUAL-TILT-GEOMETRY-LEAN.log Git blob
  8a974a6ee50e27f2a07eb5479007da6a9717a5ef, SHA256
  f39a02fb77941d68b6a465b8fd5ce51598980c55e13b3c1b7ad93664e5dbab1e.
  All 12 named reports use only propext, Classical.choice, Quot.sound;
  no warning, sorryAx or extra axiom. Prior failed attempts were not
  credited.

With the pinned Mathlib and strict prior ActualTiltSource and its
actual donor objects on the Lean path, from repository root:

    lean --root=. --trust=0 -j1 -DwarningAsError=true \
      n1/research/u07_literal_observer_mass_20270102/ActualTiltGeometry.lean

The integrated positive massive sea, exact Euclidean-ball roster,
actual one-sea source moment, full native history source and U07 gate
are separate obligations. No score transition is claimed.
