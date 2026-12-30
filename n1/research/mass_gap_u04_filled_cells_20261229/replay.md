# Replaying the all-cell calculation

Use Lean 4.19.0 and the Mathlib revision of
[the XuGap project](../mass_gap_formal_20261227/lake-manifest.json).
Build or restore its Mathlib dependencies first. Work in this
directory with the pinned commits available to Git.

```sh
python3 -I -B -W error verify.py --git --sources-only
python3 -I -B -W error check_roots.py
python3 -I -B -W error check_packing.py
python3 -I -B -W error check_origins.py
python3 -I -B -W error verify.py --git --jobs 2
```

For a shallow checkout, fetch `pull/1713/head`, `pull/1741/head` and
`refs/heads/work/lattice-gap-dag-20261229` with their history from
this repository. The exact commits are in the manifest. The
[verifier](verify.py) uses a new temporary package, reads all the
inputs in [the manifest](inputs.json) and runs `lean -j1 --trust=0`.
It requires the named axiom reports and allows only `propext`,
`Classical.choice` and `Quot.sound`. Each of the five final clients
imports every new module. The repeated checks use four blocks of 40
and one block of 23. The first command checks sources only.

| Source | Modules | Named reports |
|---|---:|---:|
| Finite U01 | 19 | 227 |
| Two verbatim selections of the draft | 2 | 57 |
| Word, coefficient, product and smear lemmas from #1741 | 5 | 32 |
| Filled-cell declarations and division proof from the DAG | 1 | 18 |
| Local proofs, including 123 theorems | 45 | 183 |
| Joint clients | 5 | 183 repeated |
| Total | 77 | 700 |

The [selector](slices.py) reads the pinned draft via Git and
matches the inputs of the five imported modules. It keeps all of
Fields after the initial import, the test-space definitions from
GoT, the lattice part of Limit, the ordered-test condition, and
the corresponding trajectory and selection declarations from
Final and Nodes. Constituent Mathlib imports are specified in the
selector. The audit does not build the entire draft or downstream
GoT project. All five modules from #1741 are read by Git object
ID and checked against both their commit and SHA-256. No generated
copy of those proofs is needed in this directory. The selector also
extracts the DAG definitions and its `filledCells` division proof
without changing the bodies. The underlying lattice draft files used
here are byte-identical at that DAG commit.

## Independent arithmetic controls

[Root check](check_roots.py) uses integers and fractions. It
checks 72,339 comparisons, including torus offsets, separate
maxima, choices of the next root depending on previous hits,
suppression of repeated labels, geometric truncations, an early
segment and restoration of a fixed radius. Its exponent tests use
binary logarithmic coordinates so the comparisons are exact.

[Packing check](check_packing.py) compares two evaluations on
120 examples with signed source variables and noncommuting
two-by-two integer actions. One evaluation propagates exterior
coefficients degree by degree and retains a disjoint packing. The
other orders each selected subset explicitly, computes the sign by
inversions, and divides by the number of exponential orders. The
9,087 checks include comparisons for every coefficient and for
three radii. All 120 top words are nonzero. The controls distinguish
forbidden flag overlaps, sign removal, and omission of the factorial.

[Origin check](check_origins.py) adds 104,505 exact comparisons
of closed-cell intersections, periodic representatives and offsets,
including 135 tight one-dimensional counts and 1,920 examples of a
valid support crossing the shifted wall. The three programs perform
185,931 checks.

These finite tests exercise the algebra of the estimate. They do
not certify the required marked representation on physical links.

[Scope](README.md) · [Proof guide](proof.md) · [Remaining inputs](bridge.md)
