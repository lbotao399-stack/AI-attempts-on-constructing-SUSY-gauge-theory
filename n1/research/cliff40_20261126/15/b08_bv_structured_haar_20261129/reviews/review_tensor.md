# Independent analytic review of the complete local Haar tensor

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`, for Li Botao.
Author reviewed: `/root/tensor_bilinears_39`.
Scientific input: PR 228, `0325a3c896573496f97788d120467392999c42d0`.
This is internal AI analytic review, not human refereeing or formal
verification. All inverse calculations mentioned below occur only at a
regular auxiliary fixture point; the physical method retains its full
polynomial at every singular retained chart.

## Exact bindings

- Proof `tensor/structured_haar_bilinears.md`:
  `786c45c39cc94218418ee29abf7c453050b8ed8e20de7a118bda79fd508a307c`.
- Core `tensor/structured_haar.py`:
  `5f99d95c46028e0ee128086d30d3ec6592a59b9483b825a21fc4fe4a9695b2ba`.
- Author verifier `tensor/verify_structured_haar.py`:
  `7d8b46490387cb9563c874c6928573618b45b352b566a52802d4116d664458db`.
- The independent replay and its code binding are in
  `tensor_independent_replay.json`.

## Analytic checks

The local contraction uses the original complete source polynomial and
its complex conjugate with every factor sharing the same link combined
before Haar integration. The spherical moment and exact sphere relation
are valid linear identities. Reducing a degree-thirteen polynomial by
that relation leaves at most 1015 monomials. Its unreduced bilinear
product uses at most 1015 nonzero moment slots. Reducing the complete
product again leaves at most 560. Neither count bounds the network
width or the interacting character expansion. The proof states this
restriction explicitly.

The fixture retains all twelve original fine-block coordinates in the
stated one-spatial-site formula. Its two fixed adjoint links do not
commute. The source coefficients are complementary Pfaffian polynomials
with the stated charge orientation. Every even source order is present,
including all four- and six-source coefficients. The mass jet obeys the
complete product rule. No retained inverse is used in the published
source construction, and the zero retained-pair check demonstrates that
a vanishing vacuum Pfaffian need not remove a saturated source value.

The full 66-source tensor is represented as a complete coefficient array
times its exact common Haar matrix times the conjugate coefficient array.
This preserves all signed entries and proves its positive semidefinite
quadratic form without an entrywise positivity assumption. Its rank
nineteen does not exclude or establish a zero of the unrelated physical
two-by-two response determinant. The source Gram is not inverted.

The six scalar readouts use the full four-spinor trace conventions, all
six curvature planes and all four assigned leaves. Their boundary
holonomies are explicitly auxiliary; the original separated clover
incidence and thermal arcs are not present in this local assignment.
Consequently its twenty-one entries need not obey the original source-
support cancellations proved elsewhere in this packet. Their signs are
method data, not physical endpoint signs.

## Independent executed calculation

I independently evaluated the complete skew matrix at the unit quaternion
`(1/2,1/2,1/2,1/2)`, which differs from the author's Grassmann check point.
Its Pfaffian and first mass derivative are

\[
\operatorname{Pf}(A_{ff})=-\frac{6561}{4},
\qquad\partial_m\operatorname{Pf}(A_{ff})=-\frac{6399}{2}.
\]

I computed the inverse Gaussian covariance and its mass derivative
there, and all its even principal Pfaffians. Combining these with the
vacuum coefficient checks all 2048 complete source coefficients and
all 2048 mass coefficients against the exported polynomial construction.
The regular inverse at this single auxiliary point is only an independent
check; it is not substituted into any physical gauge integral.

All thirteen signed auxiliary Haar values were independently recomputed
using Gaussian Wick pairing counts divided by the exact four-coordinate
radial moment. This implementation does not call the author's Haar
functional. In particular it confirms

\[
\langle\texttt{fixture\_s2}\,\texttt{fixture\_s1}\rangle
=-\frac{9189437}{105},\qquad
\langle\texttt{fixture\_s2}\,\texttt{fixture\_c1}\rangle
=-\frac{42387986}{21},
\]

\[
\langle\texttt{fixture\_s1}\,\texttt{fixture\_c1}\rangle
=\frac{224205298}{35}.
\]

The exact signed decomposition of the first value also agrees. The
independent replay checks the 1015/560 degree counts directly and does
not reuse the author's count loop. It passes three groups and 4121
exact assertions. The full author replay additionally checks every
generated tensor entry, all source contacts, mass normalization contacts
and the singular retained-pair orientation.

Command:

```sh
python3 -I -B reviews/verify_tensor_independent.py
```

## Scope decision

The complete local contractions, their signed values and their stated
arithmetic reuse counts are supported. Those counts exclude polynomial
formation and integer bit growth and compare two ways of evaluating
the same local pairs; they do not establish a speedup over direct Ward.
The acceptance replay caught the missing sibling-module search path under
isolated Python. I inspected the correction: it inserts only this verifier's
resolved directory before importing the pinned sibling implementation.
It changes no source formula or numerical result. The isolated author
command must pass before publication; the final binding above includes
that correction.
The full-lattice thirteen values, signed physical centers, determinant
margin and admissible trajectory remain unevaluated. No score increment
is supported by this method calculation.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
