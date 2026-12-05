# Distinct review of the concurrently published overlap E01 proof

Human operator: Li Botao. Reviewer: ChatGPT GPT-6 Astra Pro,
`/root/current_basis`. Date: 5 December 2026, Asia/Shanghai.
Issue #305. Reviewed main:
`16b339afb085c1c1a8dfa6ca6f02ec49f55d221f`, containing merged PR #316.
The reviewed authors are Codex and its separately named source/review
agents. This reviewer did not author that publication. This is internal
AI review, not external human refereeing or formal proof verification.

## Decision and exact acceptance

**Accept the published E01 local operator classification**, on its stated
exact source convention, using the all-component index theorem as the
separately assessed A09 input. This review does not award that index theorem
an additional point or purport to replace its independent topology review.
All three unchanged E01 clauses are met:

1. The actual signed-coordinate group, Majorana/discrete source symmetry
   and all gauge-invariant spinor tensors through dimension `9/2` are
   specified for every rectangular spatial geometry. No time-space exchange
   or absent spatial exchange is assumed.
2. Divergences, Bianchi/Fierz identities, mass descendants, variational
   equations, and residual potential obstruction classes are separately
   retained. Their quotient is explicitly a **continuum-jet quotient**;
   the finite physical overlap Ward law keeps the spectral/collar/contact
   terms.
3. The classification is proved for the actual central-plaquette overlap
   regulator. It does not import the smaller based-plaquette or
   proper-hypercubic mixing space from a different native regulator.

The exact reviewed primary files are
[`e01_symmetry_audit.md`](../../e01_symmetry_audit.md),
[`onsite_axial_sources.md`](../../onsite_axial_sources.md), and the actual
[`ward20_current_and_defect.md`](../../ward20_current_and_defect.md).
The first file has SHA-256
`b93276188d784e7068d47520a4b9ed5302e9b79a34fbb0a72ad105c3fb08bc75`.
The published checker has SHA-256
`3d59669c4ad8cc26a2965c47f65f651e9e20fa42c06b03ada084fa7e1b4d6942`.
All inspected input hashes and independently executed checks are recorded
in [`independent_E01_receipt.json`](independent_E01_receipt.json).

## What was checked independently

The reviewer initially developed the classification independently from the
previous 28-point main and only then learned that PR #316 had concurrently
published it. The two calculations agree, including the rectangular cases.
The reviewer's [separate exact program](check_current_basis.py) constructs
the donor gamma and charge matrices literally, enumerates the finite
coordinate groups and uses a differently organized relation matrix from
the published checker.

For a reflection of axis `mu`, the exact matrix `i chir gamma_mu`
preserves `C`, has determinant one, changes `gamma_mu` to its negative,
and fixes the other three gamma matrices. For a permitted spatial
transposition, the exact matrix
`i chir (gamma_mu-gamma_nu)/sqrt(2)` has the corresponding properties.
The sign of `chir` under an orientation reversal is matched by the sign
of the Hermitian Wilson kernel, so their product in the donor overlap
is covariant. No sign assumption about a chosen square root of a
Pfaffian enters this argument. The temporal double-cover prescription
preserves the original antiperiodic seam.

Independent axis reflections give sixteen distinct Clifford characters.
Each curvature-plane or derivative-plane assignment therefore chooses one
Clifford blade. Equal-period permutations identify exactly the displayed
orbits. Gauge invariance at these dimensions leaves only the quadratic
color trace and the alternating cubic color tensor: an isolated adjoint
field or any of its covariant derivatives has zero trace, and two
curvatures times one gluino already exceed dimension `9/2`. This verifies
the completeness argument, not only the dimensions of a selected list.

The independent character averages and Fierz matrices give

| Spatial periods | Group order | Plane channels | Derivative channels per position | Cubic channels | Quotient |
|---|---:|---:|---:|---:|---:|
| All distinct | 16 | 6 | 24 | 5 | 16 |
| Exactly two equal | 32 | 4 | 14 | 3 | 8 |
| All equal | 96 | 2 | 6 | 1 | 2 |

There are two derivative positions, so their total counts are `48,28,12`.
The cubic calculation uses all four output components and all twenty
unordered triples, giving an `80 x 10` raw tensor. Its five exact Fierz
relations and a displayed minor of determinant 48 prove rank five before
the permitted permutations. In the thermal cubic case the temporal
vector contraction is nonzero and equals the negative spatial vector
sum, the electric two-form sum and the negative magnetic two-form sum.
It is not the vanishing fully Lorentz-summed vector contraction.

For the quotient, the reviewer keeps both derivative positions and all ten
raw cubic slots, imposes Fierz relations explicitly, and averages the full
relation space. The resulting raw column counts are `58,35,16`, with
relation ranks `42,27,14`. This reproduces `16,8,2`, independently of the
published checker's prior removal of divergences. The Bianchi and gluino
relations have the stated signs for repeated versus distinct directions.
All gauge- and gluino-equation contractions at the required dimension
are among these orbits; there is no omitted extra equation contraction.

## Source contacts and axial selection

The local source representative in the published proof is the exact
polynomial obtained by multiplying the original source integral by
`exp(-eta^T C^{-1} eta/2)`. It is invertible. Thus its onsite character
does not discard coincident contacts or replace the original measure.
The doubled Gaussian is an algebraic way of calculating this multiplier;
its extra Gaussian is divided by its exact Pfaffian and can be integrated
out. It is not a second physical gluino.

The reviewer verified the complete block identity

\[
 L^T\operatorname{diag}(CD,-C)
       +\operatorname{diag}(CD,-C)L=0,
 \quad (1,1)L=\mathrm{chir}(1,1),
 \quad\operatorname{Tr}L=\operatorname{Tr}[\mathrm{chir}(1-D)],
\]

directly from the stated Ginsparg--Wilson and transpose relations.
The proof is a finite Berezin change of variables and does not divide by
the physical Pfaffian. The accompanying independent controls include
a singular four-spin algebra example and a noncommuting eight-spin
rational example; those are transparently algebra examples, not new
physical topology certificates.

At a quarter turn, an even curvature-plane blade has the axial character
of the source field, whereas the current divergence and the derivative
blades have the opposite character. For cubic terms, the vector bilinear
is invariant and the outside vector reverses the chirality character;
for the two-form both corresponding signs reverse. The complete cubic
tensors were checked, including every output component. Their axial
character is exactly that of the current divergence. A same-vertex
contraction of two cubic color slots vanishes against the alternating
color tensor. Contractions with arbitrary additional rows remain in the
invertible full contact map.

The mass-spurion Schur complement in the doubled Gaussian is
`CD_m/(1-m)`, as claimed. Its rescaled source and contact factors are
correct in the stated regular neighborhood of `m=0`; neither proof uses
that presentation at `m=1`. The quarter turn reverses the scalar mass
spurion. With the all-component A09 phase supplied, the massless plane
channels are forbidden in this exact source representative and their
dimension-`9/2` mass descendants are retained. This selection is not a
renormalized mass theorem or an output-membership estimate.

## Normalization qualification and additional calculation

The published gauge quotient explicitly uses the canonical target
equation and coefficient `g^2/4`. That is legitimate for the stated
target-jet quotient and is not inserted into the finite overlap Ward
identity. There is no claim that it equals the bare overlap gauge force.

For clarity, this reviewer also computed the actual bare overlap jet
equation, including the original positive exponent, donor factor one
half, and the exact collar Hessian. The result and all signs are in
[`actual_overlap_EOM_jet_addendum.md`](actual_overlap_EOM_jet_addendum.md).
Its gauge contraction has coefficient

\[
 -\frac1{8\left[\beta/4+
           \int (X_1f)(V)^2\,dV/w(1)\right]},
\]

which is nonzero on the declared `beta>=0` domain. The independent
relation matrix retains this coefficient symbolically and reproduces
the same ranks. This addendum is separately authored by this reviewer;
the acceptance above rests on the previously published E01 proof and
its explicit target/finite-cutoff distinction, not on self-review of
an extra construction claim.

## Executed checks and exclusions

The following commands were actually run in the shared Linux workspace:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/e01_rectangular_check.py
python3 -I -B n1/research/overlap_adjoint_20261205/continuation40/current_basis/check_current_basis.py
```

The published checker passed all three geometry rows. The independent
program passed 284 exact assertions, including the complete matrix,
character, Fierz, symbolic quotient, doubled-source and mass-Schur
checks. The preserved receipt binds the exact reviewed sources and
the additional calculation. These checks add no separate completion
credit.

E01 supplies a finite local polynomial classification. It does not prove
that the full fluctuating Ward defect has a local renormalized expansion,
that any residual class is an actual anomaly or cancels, or that the
massless running output is bounded. B08, C13, E07--E16 and the
continuum/supercharge obligations retain their original acceptance.
