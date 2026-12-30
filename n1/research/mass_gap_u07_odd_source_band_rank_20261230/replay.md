# Replaying the two band estimates

Run from this directory in a full checkout with
[the input commit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/b8ac99d48e9cba0fea5f0105074b51cdc3df001c)
in Git, Lean 4.19.0 at `6caaee842e94`, and the
[pinned dependencies](../mass_gap_formal_20261227/lake-manifest.json)
built under the adjacent XuGap project. The two scripts use
the Python standard library.

```sh
python3 -I -B -W error -u check_exact.py
python3 -I -B -W error -u verify.py --sources-only
python3 -I -B -W error -u verify.py --jobs 2 --out /workspace/scratch/qr-formal-1
```

Use a new output directory. Omitting `--out` uses temporary
storage. The [verifier](verify.py) checks the indicated Git blobs
against the working files, applies the
[moving observer source checks](../overlap_adjoint_20261205/MovingObserver/verify.py),
and stages the exact import closure. This includes the needed
parts of the
[conditioned observer](../mass_gap_u07_conditioned_observer_20261229/README.md)
and [vacuum rank](../mass_gap_u07_complete_source_rank_20261229/README.md)
work. Imported bytes have a separate fingerprint.

## Lean checks

The 107 inherited modules have 783 declaration reports.
The 39 local modules add 125 theorems, 42 definitions and
four structures. [Failure](Failure.lean) imports the complete
146-module graph. The check compiles each file with
`lean -j1 --trust=0` and queries every listed declaration
both in its own module and through a fresh import of the
public entry. The two report maps must agree exactly.
Allowed axioms are `propext`, `Quot.sound` and
`Classical.choice`. There is one allowed tactic suggestion
at the start of the inherited `XuGap.ActualU2GWAlgebra` log.

| SHA-256 input or result | Digest |
| --- | --- |
| 347 cited paths and Git IDs | `81af91ddf9a54abb894a92b214cc4839be4dbcb896101021f0ce930c939a00f3` |
| Imported module bytes | `92e91ade92f6ad545bb812fe3a4a2cb1381651d9e9d95fff26d0b502dc2728d0` |
| Full manifest | `3b89d30a354390d49860ad3bbc30c5311ad85ef54d5f8ab5256616ebc310398c` |
| All 954 reports | `299a57aa3a14e202bf8610de8ab7d8b553077fe19888b02c78b7c14b0da1b4e7` |

The clean run passed. A separate audit rehashed staged
sources, checked object coverage and reread the individual
and combined reports.

### What is formal

* [Interlace](Interlace.lean) verifies the signed four-entry
  identity and its sum under the stated partner identities.
  [Chirality](Chirality.lean) treats the adjoint of the
  centered massive propagator.
* [Original](Original.lean), [Draw](Draw.lean) and
  [Sectors](Sectors.lean) handle the original spectral cut,
  the old-row defect and the physical split. The
  [trace](Trace.lean) and [transfer](Transfer.lean) bounds
  are deterministic matrix statements.
* [Physical](Physical.lean) lists the hypotheses on a finite
  measure. [Estimate](Estimate.lean) and [Events](Events.lean)
  price a trace approximation or a rank shortage. The
  [normalization](Normalize.lean) and [rates](Rates.lean)
  lemmas keep the numerical errors explicit.
* [Receiver](Receiver.lean) proves the two reading conclusions
  outside the trace approximation event under a comparison
  with the observer. [Failure](Failure.lean) adds the
  exceptional mass from that comparison. It takes the
  approximation price as a premise, so one can use either
  of the estimates with it.

The identification of the rows with the ordered source,
the estimates from the multiscale construction, the choice
of the growing probe arrays and the resulting asymptotics
are written arguments. In particular the Lean results on
`Physical` do not construct that structure from the
continuum assumptions or prove that the magnified odd
measure has positive limiting mass.

## Exact finite checks

[check_exact.py](check_exact.py) passed **13,633 checks in
69 groups**. It verifies the SHA-256 of the
[conditioned rational fixture](../mass_gap_u07_conditioned_observer_20261229/check_exact.py)
before loading it. That fixture checks the earlier
[complete-pair library](../mass_gap_u07_complete_source_rank_20261229/check_exact.py).
The tests use rational real and imaginary parts. They do not
sample a gauge distribution.

* The 576 four-entry cases exercise the sign, opposite
  chiralities and the transpose on the second diagonal
  block. Dropping the transpose gives a wrong answer in
  480 cases. Both signs occur. The summed formulas and the
  tagged variance are separate checks.
* Cases with old constraints test the rank of the
  subtraction, the need for both ranges and the two
  prices for the low interval. These include an empty
  constraint, nonzero projected residuals and vanishing
  extensions. The high and middle tests retain the
  **original** spectral endpoints.
* There are 240 checks each of trace approximation, the
  rank factorization and the lower reading on the selected
  subspace. The spectral tests include equality at the cut,
  exact singular values and both chiralities. The inverse
  estimate and the stable-rank floor have 96 checks each.
  Another 320 tuples check the strict exponent margins,
  including why one cannot close the endpoints in the
  power estimates.

These tests are finite checks of the algebra and of
specific failure modes. They cannot certify the asymptotic
inputs or supply a gap for the limiting Hamiltonian.
