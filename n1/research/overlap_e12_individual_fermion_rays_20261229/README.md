# Individual overlap variations on fixed-anchor fermion rays

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6abc79158a784995d0b6afee2e4951145145b5cd).

## Result

[Action (1)–(2)](action.md) restores the ordinary and corrected
equation rays left open by
[Local tangents](../overlap_adjoint_20261205/overlap_local_tangents_dec29.md).
For every fixed list include the full output, its history and
the same measured graph as in
[Frames](../overlap_adjoint_20261205/overlap_frame_contacts_dec29.md).
The only new limiting entries are mixed passive pairs at
equal anchors. Even for such a pair the variation of just
one transport is $O_{t,d}(y^{-2/5})$. The original individual
comparisons hold in full coefficient variation to
$O_{t,d}(y^{-1/60})$. Marked local columns keep the
$O_{t,d}(a^{1/10})$ estimate. The compensation of the
positive derivative remains $d_N(G-2\kappa/q_N)$ times the
prescribed corrected equation, with the original ordering.

Read [Cuts §1](cuts.md) for the hypotheses. Use the same
massless adjoint Majorana half-overlap, coupling selection,
limits, spin structure, collar and one signed division as in
Frames, including all saturations. The result is conditional
on the preceding estimates and their November inputs. It
varies the elementary arguments before a joint test. The
test stays fixed. A common action on conditional measurements
and compatibility with the changes of physical representatives
remain open. No score transition is proposed.

## Proof map

1. [Cuts](cuts.md) marks a single traversal in a product of
   monotone transports with shared links. On each flank a
   repeated collection of signed patterns produces the same
   projection. Between them the inserted generator has zero
   projection by the four half turns including the identity.
   The number of exposed layers is at most $(2L+1)^r-1$
   for $r$ patterns. The bound is sharp on abstract alphabets.
   Recursive slicing leaves polynomially many positions,
   even in the presence of the measured graph.
2. [Witness](witness.md) counts actual free terminals with
   a cut, variable paths and reciprocal dependencies. The
   case of just one free ray uses a volume bound uniform
   in all the remaining nonray sites. Count this free ray
   first. A mixed reciprocal pair whose witness is a cut
   needs its own estimate.
3. [Prefix](prefix.md) treats a tangent on one member of
   an equal-anchor pair. Cancellation of the common suffix
   leaves a conjugated generator. Beyond the early ticks
   it averages to zero up to a negligible error off a set
   of small site mass. The early prefix may still be long
   in fine units. Its physical diameter permits just one
   nearby moving grid vertex for the short tree sum.
4. [Action](action.md) reassembles the full coefficient,
   including the sixteen local columns, the incident
   subtraction on a shared equation square, both velocity
   endpoints and the ordered physical marginal estimate.

## Reproduction

Run from this directory in a checkout containing the main
input. Use the pinned
[Lean toolchain](../mass_gap_formal_20261227/lean-toolchain)
and the dependencies built in the sibling
[project](../mass_gap_formal_20261227/lakefile.toml) at
its [manifest](../mass_gap_formal_20261227/lake-manifest.json).

```bash
python3 -I -B -W error -u verify.py
```

[The verifier](verify.py) checks the 33 Git blobs in
[sources.txt](sources.txt) and the proof links. Select
`--sources-only`, `--finite-only` or `--lean-only` to isolate
a pass. The default also runs all three exact checks.

- [Layers](check_layers.py) tests 11,522 layer systems,
  nine extremal sizes and 14,769 generator entries against
  the simultaneous half-turn projection.
- [Paths](check_paths.py) checks 3,000 monotone ball counts,
  44,800 signed runs, 1,396 strip counts and 14,318 cycle
  and variation prices.
- [Incidences](check_incidences.py) checks 432 products,
  including 232 inverse traversals, 1,022 incidence masks
  and 1,024 compensated charges.

The formal parts are the generator calculation in
[Generator](Generator.lean), the exposed layer bound in
[Layers](Layers.lean) and [Cuts](Cuts.lean), the two individual
products in [Common](Common.lean), geometric and counting
inequalities in [Geometry](Geometry.lean), [Cycles](Cycles.lean),
[Mass](Mass.lean) and [Anchor](Anchor.lean), and the charged
combination with its error in [Signal](Signal.lean).
Lean 4.19.0 at trust zero checks 43 public declarations,
then repeats their axiom reports from a common import. The
allowed foundational axioms are propositional extensionality,
classical choice and quotient soundness. The application to
the gauge integrals and the continuum estimates is a written
proof. Independent review pending.
