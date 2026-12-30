# Scope and application checks

[Overview](README.md) · [Replay](replay.md)

The comparison is at a finite regulator and with the actual original
denominator. The kernel calculation starts from the joint site, bond
and tree weights of a `CompleteRawStep` and the actual $SU(2)$ bond
density. It uses the original cyclic law for a repair draw. It
requires the following data at the stage where they are invoked.

| Input | What the proof uses | Where it enters |
|---|---|---|
| Raw step | The conditional sums in the given step, nonnegative factors, measurable held evaluations and predictor, nonnegative action parameter | [Policy](ForwardKernel.lean) |
| Repair | Every cycle length is at least two, with the specified finite sets, marks, Haar frames and priorities | [Repair identification](ForwardMatch.lean) |
| Signed test | A bounded, jointly measurable read **after** substitution of the raw output and the instructions | [Integral identity](ForwardPhysical.lean) |
| Retained list | A finite ordered family of measurable, bounded components and chiral signs | [Event bound](ForwardEnvelope.lean) |
| Projected comparison | The actual input variation estimate on that list and retained record, plus conditional factor agreement at the prefixes used | [Primitive check](ForwardPrimitives.lean) |
| Flag cost | A measurable exceptional set in the retained record and its full reference reading | [Cost](ForwardCost.lean) |
| Gauge covariance | Endpoint-compatible paths, rotated links, unchanged choices and scalar weights on the compared records | [Frame law](ForwardGauge.lean) |

### Same-history examples

If every factor of a later raw step reads only the present raw
links and its own new assignments, retain those links and pull
the same factors back to the prefix. `ReadsThrough` holds by
substitution. The same record suffices for any bounded scalar
function of it and the new samples. The statement allows these
functions to vary with the cutoff. Their supremum enters the bound.

If a later read also uses an earlier repair priority, include it in
the retained record or prove a reduction on its complement of a flag.
For example if a selected tree depends on a forgotten field only
on a measurable set of ambiguous retained inputs, take that set as
the flag and check the primitive identities on its complement.
The exceptional term must then be estimated under the full reference
reading. A high-probability assertion about the vacuum alone cannot
pay this term for an arbitrary list.

A fresh instruction can be sampled once and used at every occurrence
in a word. For two incident edges a shared frame cancels at the
common site. Redrawing the frame at each edge does not implement that
word. A repeated read of a sign also has square one even when its
mean is zero. These distinctions are checked in [the finite
controls](check_history.py).

### Limits of the result

This supplies a forward sampling and comparison argument. It does
not bound manufactured regular or forced coefficients, give the
scale-uniform source and seed estimates, or prove the variation
input for a new projected word. In particular an unbounded valence
inverse needs a separate estimate, and sharp spectral flags that
depend on discarded fine data require a separate retained-law
argument. The positive envelope bounds absolute readings on fixed
events. It is not a formula for replacing a signed contact by a new
expectation on an independent sample.

The analytic construction, cutoff and period limits, reflection
positivity, reconstructed fields, sector, supersymmetry and the
unconditional gap require their own proofs. No grade or review
decision is proposed by these files.
