# Local Lean replay

The [XuGap package](../mass_gap_formal_20261227/README.md) is the
project used by [CriticalHeights](../overlap_adjoint_20261205/CriticalHeights/README.md)
on this route. Its `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json` were byte-identical at the scientific input
`47db564ac7205541c90d4ffd1342910fe930c3be` and the integration base
`ac6e821ab2c30dc09481a6d3f04a9b1437a22a94`.

## Reproduce

From the repository root, with the pinned dependencies and the Mathlib
objects for the imports available, run

~~~sh
cd n1/research/mass_gap_formal_20261227
lake env python3 -I -B -W error ../mass_gap_u08_harmonic_pencil_20261230/verify.py
~~~

For a cold Mathlib cache, the focused cache command in the same project is

~~~sh
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get \
  $(sed -n 's/^import \(Mathlib\..*\)$/\1/p' ../mass_gap_u08_harmonic_pencil_20261230/*.lean | LC_ALL=C sort -u)
~~~

[The verifier](verify.py) copies only the three sources into a new
temporary package, runs `lean -j1 --trust=0 -DwarningAsError=true`
with that root and a new object destination per file, then imports the
three outputs together and repeats the public axiom audit. It checks
the complete report sequence. This is a focused replay using the pinned
Mathlib cache. It does not run the full XuGap score verifier.

## Scope of the kernel checks

* [HarmonicPencil](HarmonicPencil.lean) proves elimination from a
  normalised or homogeneous witness, the transverse quaternion identity,
  factorisation, the singular-value witness and the existence of the
  full interval above every admissible imaginary vector. The cutoff and
  its derivative bounds are in [the written example](sharpness.md).
* [Geometry](Geometry.lean) proves the sublevel bound in squared radius
  along a ray and the two localisation estimates directly from derivatives
  on segments. The segment inequalities use the mean value theorem with
  a coarser remainder constant. They suffice with third-derivative error
  at most $1/4$, allowed by the smallness choices in Lemma R.
* [Source](Source.lean) proves the height and cancellation inequalities,
  the local vacuum floor from a volume exception and pointwise comparison,
  the marked integral bound on a finite box and its integration over
  residuals. It assumes the indicated measure, volume, positivity and
  integrability inputs.

The volume proofs, the implicit graphs and their smoothing, and the
operator and density inputs in [the physical application](physical.md)
are outside the Lean claims.

## Execution record, 30 December 2026 UTC

Lean commit `6caaee842e9495688c1567e78c0e68dbb96942aa`, Lake 5.0.0,
Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, manifest SHA-256
`ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936`.
A separate local copy of the three pinned project files was used.
The final command there was

~~~sh
lake env python3 -I -B -W error "$packet/verify.py"
~~~

Here `packet` is the absolute path to this directory. Exit code 0.
All nine dependency checkouts were checked against the manifest revisions.
During preparation the cache lacked two required imports and development
builds exposed a rewrite-order mistake, a coercion error and an extra
tactic after a solved goal. Those were corrected before the recorded run.
An earlier replay using local path overrides for the same package revisions
gave byte-identical output. The final run used ordinary Lake resolution.

Below is the output through the individual reports. The joint import
exited 0 and repeated those same reports in the same order. Full stdout
SHA-256 including the repeated lines and final newline is
`8e79a1df5a77f4bc3671ec7e114f586ee849aabdeab22d920bec35bbc4b05d74`.

~~~text
Lean (version 4.19.0, arm64-apple-darwin23.6.0, commit 6caaee842e94, Release)
2468b49b3ba3eb2b6e7b2b9a7abedb93beff84247ded7a529c7049d7335ae2d5 HarmonicPencil.lean
HarmonicPencil.lean exit 0
'HarmonicPencil.eliminate' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.schur_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.small_schur' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.pure_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.transverse_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.sheet_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.test_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.sheet_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.tube' depends on axioms: [propext, Classical.choice, Quot.sound]
eb2c4fdf33de5246179314df3fba0bce3825cf1aaf81f793e5dc8828552c1b9a Geometry.lean
Geometry.lean exit 0
'HarmonicPencil.polar_width' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.square_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.cubic_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.square_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.cubic_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.cubic_localisation' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.square_localisation' depends on axioms: [propext, Classical.choice, Quot.sound]
9e52c2fa5199c4f7824334f09a8bcf7f45672bea69f4e0cf6dd66a8f7e872755 Source.lean
Source.lean exit 0
'HarmonicPencil.massive_height' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.critical_height' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.low_pf_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.paired_source' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.vacuum_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.fiber_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'HarmonicPencil.sum_fibers' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The joint import and final check reported

~~~text
Joint.lean exit 0
PASS 3 fresh modules, 23 individual and 23 joint standard-axiom reports
~~~
