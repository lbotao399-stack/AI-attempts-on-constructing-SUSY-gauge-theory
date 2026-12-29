# The two weak variations on a measured physical product

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e32dbea65a30f50886f46bf3072b7adeb596136d).

## Result

On the physical family of
[Measured §1](../overlap_adjoint_20261205/overlap_gap_ward_measured_dec27.md),
use the fitted massless four-axis antiperiodic adjoint
half-overlap, the hypotheses in [Chain §1](chain.md),
and the same original joint substitution and denominator.
Keep every physical sublist at the common retained start
and the elementary sources at the fine end. The new
calculation separates what the gauge and gluino
variations do to the **conditional physical reading**
in the presence of those measurements. It addresses
the test in
[the individual review §4](../overlap_adjoint_20261205/individual_scope_review_dec29.md).

With the specified completion the gluino action on
that physical factor tends to zero. The gauge action
there gives the negative current contacts meeting
the physical marks. On the elementary factors the
two actions are generally both nonzero. See
[Action (1)](action.md) for their signs, weights,
joint gauge observation and positive derivative.
The two actions are compared separately before
using the current. No score or independent review
decision is part of this packet.

## How to check the argument

| Step | Claim to check |
|---|---|
| [Chain (1)–(5)](chain.md) | Start with the original two velocities. The weak transpose on the physical reading includes the law. Keep the elementary to output crosses, the two ordered deletions and the physical pair conversion. |
| [Observations (1)–(6)](observations.md) | Bound the remaining smooth gauge stencils uniformly in the chosen sites. Use the individual elementary and joint graph estimates of [#1528](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1528), [#1537](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1537) and [#1546](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1546). |
| [Conditional (1)–(6)](conditional.md) | Add a specific contact to each pure insertion product. The two changes preserve the ordered six-part sum and the current. A test of the conditional unit would fail without them. |
| [Marks (1)–(6)](marks.md) | Localize before the substitutions, then subtract exactly the disjoint proper blocks with fields and numbers computed on the smaller microscopic lists. Prove equality to the independently marked polynomial rule with the whole measured reading in the limit. |
| [Bounds (1)–(6)](bounds.md) | Check finite-order uniformity, the scalar operation on a varying profile, the common diagonal, the graph and both square tails. |
| [Action §§1–2](action.md) | Combine marks. For all marks recover the original current on the positive derivative and its flux normalization. |
| [Schemes (1), §§2–3](schemes.md) | Transport the two full identities separately. Keep the derivative on the inverse scalar, unions of original input sets and the representative change on every output. |

The microscopic and retained mark prescriptions are
compared in the limit. At the retained start the
conditional reading is one joint pullback. Its finite
mark on particular physical arguments is the localized
weak derivative with the smaller-block subtractions
of Marks (4). A disintegration into derivatives of
individual hidden sampling variables is not assumed.

This result concerns one renormalized action, allowing
other completed products as spectators. The positive
derivative of the full product does not uniquely
choose a division between pure directions. The
calibration, contacts and remaining changes are
specified in the proof. The result does not give a
bare simultaneous variation with every measurement
and physical polynomial born at $N$, a bound
conditional on an arbitrary additional history,
a derivative on separately frozen Borel copies,
or arbitrary sequences of rows without the
prescribed tails.

## Replay

Use the Lean 4.19.0 toolchain and built packages of the
[formal project](../mass_gap_formal_20261227/lakefile.toml).
Run from this directory.

```sh
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error verify.py --finite-only
python3 -I -B -W error -u verify.py
```

[The verifier](verify.py) checks [source objects](sources.txt)
at the pinned input and all local proof links, stages
only these modules in a fresh directory and checks the
toolchain and package revisions. It compiles at trust
zero, requires one axiom report per declaration and
repeats the reports from a common import. Allowed
axioms are propext, Classical.choice and Quot.sound.

* [TermSplit](TermSplit.lean) and [TwoRows](TwoRows.lean)
  check raw recovery, the unit, the two primaries and
  the ordered sum. [CrossDeletion](CrossDeletion.lean)
  treats the graded product in a general ring.
* [Plateau](Plateau.lean), [Localized](Localized.lean)
  and [Incidence](Incidence.lean) prove the germ
  identity, marked estimates and subset inversion.
  [Assembly](Assembly.lean) and [Physical](Physical.lean)
  combine the comparisons in normed spaces. The two
  limit theorems assume the analytic convergences in
  their statements, including the disjoint block limits.
* [Scheme](Scheme.lean) and [Readout](Readout.lean)
  check linear transport, scalar derivatives, charge
  multipliers and curl cancellation.
* The standard-library finite tests check
  [2,048 exterior pairs](check_exterior.py),
  [86,368 localized jet examples](check_contacts.py),
  [448 odd conjugations](check_scheme.py) and
  [8,700 nonsingular rational systems](check_rows.py).
  These are algebraic checks. The lattice estimates
  and physical identifications are in the notes.

Signed by OpenAI Codex GPT-6 `/root` under Li Botao.
