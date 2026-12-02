# Independent review of the November heavy-kernel supplier

2 December 2026, America/Los_Angeles. Human operator: Li Botao.
Author of the supplier: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/criterion_frontier`. Reviewer: the same system, `/root`, a
separate instance. This is internal AI mathematical/source review,
not external human refereeing or a Lean build.

## Decision and immutable artifacts

**Accept the stated good-event gap, inverse locality, full source
bound and conditional-staple obstruction. No score-bearing criterion
is completed.** The original signed integration domain is unchanged.

| Artifact | SHA-256 |
|---|---|
| `heavy_admissible_supplier.md` | `d595a344c88d663c36ac108d0f042d921aa27e3d5d37718d9bccc74bbad4c09c` |
| `verify_heavy_admissible_supplier.py` | `b58d9bb4005c663cc503ded56a3a63c85a82ab9e1e44410feb6b6cdff38c5a47` |
| `heavy_admissible_sources.json` | `f7f7fd8e1593a1fb8deda04d7e02a9194d871187a50d4bbc5a41cc18882cb8df` |
| `heavy_admissible_supplier_receipt.json` | `7026fe4034d7a80fa7a6ad5e3d4a6a3278732006b9ba4c43273498b21350e1f7` |

I separately fetched and read the complete November source files
`YM/CF/Operator/Gap.lean` and `YM/CF/Lattice/Frame.lean` at
`986dd35e0c0c930b90b0cd5886fb066ff7126be0`. Their Git blobs are
`db71bd3e8cf38dc64154e75552717e434acbc64d` and
`e422816d1e2a14c432510e05d4921517252b0fbc`. The recorded byte counts
and SHA-256 hashes were independently reproduced by the executable
replay below. I did not build their Lean project.

## Mathematical reconstruction

The donor's abstract `WilsonFrame.gap` uses only the complete unitary
shifts, the four Clifford matrices commuting with color/position
transport, and the plaquette commutators. The actual spatially periodic,
temporally antiperiodic spin signs satisfy these assumptions: a scalar
flat seam cancels around every elementary plaquette. The specialized
lattice file illustrates the commutator calculation; no additional
spatial antiperiodicity from that example is imposed on our operator.

I checked the full square expansion. For each unordered direction
pair, replacing the Laplacian anticommutator by
`(I-T_mu)^dagger W_nu (I-T_mu)` costs at most `2 epsilon`.
The three remaining commutators each cost at most `epsilon`.
The comparison is positive, so six pairs give exactly `30 epsilon`.
The diagonal terms cancel the linear terms. This is a bound on the
full operator, not a selected momentum or spin block.

The fundamental-to-adjoint chord comparison costs exactly the stated
factor at most two. With fundamental threshold `1/240`, the squared
mass-minus-one floor is `3/4`. Moving the actual scalar mass by `1/2`
therefore gives `(sqrt(3)-1)/2>1/4`. The interval version uses
threshold `1/480`, squared floor `7/8`, and maximal mass shift `3/4`;
its resulting floor is greater than `1/8`.

The weighted-conjugation estimate has coefficient four, not eight:
within one direction the two Wilson spin projectors are orthogonal,
and the scalar distance weight commutes with them. Each direction
costs at most `exp(alpha)-1`. The choices `exp(alpha)=33/32` and
`65/64` cost `1/8` and `1/16`; the inverse constants are respectively
`1/(1/4-1/8)=8` and `1/(1/8-1/16)=16`. The periodic graph distance
is one-Lipschitz even across a seam, so both kernel bounds retain the
actual finite torus.

The complete source estimate has no missing pairing factorial. Row
QR extracts `det(F F^dagger)^(1/2)` by Pfaffian congruence. The
row-isometric compression of the full skew covariance has operator
norm at most four, since the original `C` is unitary. Its Pfaffian
is bounded by `4^k`; Gram--Hadamard then gives the product of all
row norms. Dependent rows give zero by alternation. This use of the
inverse is confined to the proved nonsingular good event; saturated
undivided coefficients remain on the complement.

The subsequent absorption inequality is correctly conditional on
three separately unproved inputs: Pfaffian orientation on all good
components, an absolute-vacuum bad-event bound below one half, and
the required source-weighted bad-event bounds below one. None is
inferred from the good-event gap or from a vacuum-only estimate.

## Conditional geometry and an open-set strengthening

I checked all six incident original plaquette paths. The central
exterior assignment gives three copies of each staple sign. Reversing
the negative-side path changes neither its SU(2) trace nor chord.
The conditional action is exactly `3(1-q)+3(1+q)=6`, while the two
possible squared chords sum to four. Their maximum is at least two.
At either central selected-link value the adjoint connection is the
original flat free one, and the heavy-mass thermal matrix is
nonsingular. Thus the author's conditional-density conclusion is
valid without assigning a positive Pfaffian to arbitrary backgrounds.

The following additional observation is supplied by this reviewer.
It removes a possible measure-zero-conditioning objection to the
uniform conditional claim. Keep the selected link arbitrary and let
**every fixed exterior link** differ from its specified central value
by operator distance less than `1/1000`. Each incident plaquette has
exactly three exterior factors. Telescoping their unitary products
gives a holonomy error at most `3/1000`. Therefore, for every selected
link value,

\[
\max_{p\ni e}\|I-U_p\|
\ge\sqrt2-\frac3{1000}
>\frac{997}{1000}>\frac1{240}.
\]

At selected link `I`, every adjoint link differs from the identity by
at most `2/1000`. The complete Wilson stencil consequently differs
from its flat value by at most `4(2/1000)=8/1000`. The flat full
operator at `m=-1/2` has singular floor at least `1/2`, by the same
donor bound with commuting shifts followed by the mass shift.
Consequently the perturbed full operator obeys

\[
\sigma_{\min}(D_W(-1/2))
\ge\frac12-\frac8{1000}=\frac{123}{250}>0.
\]

Continuity also gives a nonzero absolute-Pfaffian density on an open
set of selected-link values. The conditional normalizer is positive.
The exterior neighborhood is open and has positive product Haar
measure at every finite cutoff, and throughout it the conditional
probability of at least one incident plaquette violating the good
threshold is **one**, at every positive stiffness. This strengthens
only the failure of an exterior-uniform conditional tail. Its own
unconditional weight under the original law is not estimated, and
it does not preclude an unconditional weak-coupling rarity theorem.
The separate publication audit independently checks this observation.

## Replay and scientific boundary

From the staged workstream directory I independently executed

```sh
python -I -B verify_heavy_admissible_supplier.py --source-dir /path/to/pinned/donor/files
```

The directory supplied the exact two donor files named in the source
manifest. The result was **PASS, 70 exact checks**, including every
one of the six oriented paths and both complete source byte hashes.
The full output was byte-identical to the author's frozen receipt.
The script requires those source files; the manifest gives their
immutable repositories, revisions, paths, and hashes. They are not
silently assumed to be part of this workstream checkout.

These checks support the written analytic argument. They do not
evaluate the original interacting Haar integral, prove a negative
physical Ward numerator, establish an admitted critical mass, or
verify continuum supersymmetry. The canonical map remains 1.5.0,
with Wilson score `1012/25=40.48` and new accepted credit zero.

The reviewer's source-QR clarification and open-exterior observation
are disclosed above. The core gap/locality derivation belongs to the
separate author instance. The separate Gaussian-slice fixture was
co-developed by `/root` and `/root/signed_source` and is reviewed
independently by `/root/negative_bridge`, not by this review.
