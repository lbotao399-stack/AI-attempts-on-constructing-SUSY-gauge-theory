# Independent review of the complete marked-sign amplitude contraction

29 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/signed_acceptance`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root/staple_tensor_extension`.
Input PR #232: `836b6f54e8a21c5478d0f681924a3e88bb29420b`.

**Decision: pass for the exact amplitude identities, full covariance
subtraction and strict first-diagonal improvement.** No actual signed
center, original-current relative margin, origin exclusion or numerator
endpoint is supplied. This review adds no primary scientific group.

The reviewed proof is
[complete_marked_source_amplitudes.md](../contraction/complete_marked_source_amplitudes.md).
Its final bytes, verifier, receipt, registry and eight inherited source
files are bound in the companion review JSON. The reviewer independently
read the analytic argument and verifier and executed the default
read-only replay. Both declared primary groups and all eight input
checks passed. No author file was changed.

## 1. Complete source support and finite sums

Each selected temporal link begins at a spatial site whose coordinate
sum is zero modulo three. Since three divides the original period,
this condition is compatible with every periodic boundary. Adjacent
temporal edges of a temporal plaquette cannot both be selected. The
same original source therefore contains at most one selected sink
sign and at most one selected probe sign. The complete adjoint Wilson
matrix, all its Pfaffian coefficients, and every mass insertion are
unchanged by these signs.

The four sink cuts contain `4N^3/3` selected temporal edges. The two
probe edges occur at the original spatial origin at times `N-1` and
zero. These sets are disjoint on the admitted domain. Including the
empty sink and probe labels gives exactly `4N^3+3` possible source
groups. This is a decomposition of every complete original source
polynomial on its actual finite sign orbit. It neither assigns source
coefficients nor changes a Pfaffian on a singular chart.

For a group containing an edge sign, its corresponding full star
contraction is `(w_h(1)-w_h(-1))/2`; an edge absent from that group
contributes `(w_h(1)+w_h(-1))/2`. Multiplying these factors over all
selected links proves equation (3) of the manuscript, including the
empty group and the partition. The same calculation holds with each
finite character star in its original position. The source remains
inside the marked average.

## 2. The surviving Wilson sine and cosine

The two-slice spatial-link change flips exactly `12N^3` temporal
plaquettes. Of these, `8N^3` lie in selected sink stars and `4N^3`
are unselected. No vacuum or probe star is flipped. Under this
change the complete first and second electric source polynomials
both reverse sign.

When the sink label is empty, exchanging the two full exponential
weights leaves the odd difference in the remaining unselected
plaquettes. A nonempty sink label contributes one additional odd
star sum and changes that remaining difference into a sum. These
are precisely the hyperbolic sine and cosine in equation (6).
The proof retains all groups in both cases, as well as the original
`e^(-6 beta)` in every selected star. The outside factor accounts
for exactly the other `4N^4` plaquettes, leaving the full original
constant `e^(-6N^4 beta)`.

The finite counterpart uses the complete difference and sum of the
two retained plaquette products in equation (8). Neither its source
coefficients nor these products are replaced by unweighted Haar
moments. Positive even star factors do not fix either physical
signed response.

## 3. All source-square terms in the covariance identity

All selected center changes commute with the two-slice change. The
full selected-sign average is the marked average of the earlier
vacuum-and-pair average. Expanding the two real output products,
using normalized Haar invariance and this tower identity, gives
exactly equation (11). Its integrand is a complete two-output
covariance. Hence the removed matrix is positive semidefinite.

In particular the source cannot be pulled outside a marked sign
average. Both ordered full/finite mixed products survive. On a
diagonal their sum has coefficient minus two; off the diagonal both
source orders are retained. Equation (10) is a bound for the error
of the integrated centers, by Cauchy on normalized Haar. Its
improvement is not an assertion that the actual integrated error
has a specified nonzero value.

## 4. Independent check of strictness at every original mass

The imported nonvanishing statement is correctly used at its actual
scope: the entire unweighted source polynomial `widehat tau_1(U,m)`
is not identically zero at each admitted mass. It does not say that
the physical integral of that polynomial is nonzero. The imported
proof uses a separate probe-slice sign change and the strict
electric--electric derivative selfresponse to exclude a polynomial
identity; the present calculation retains the full original probe.

Choose two distinct selected sink edges. No allowed source group
contains both. If the complete polynomial were odd under both
signs, every nonzero finite sign coefficient would have to contain
both, which is impossible. Thus at least one selected sink sign
has a nonzero even part of this actual source. This argument does
not rely on assigning independent numerical values to the grouped
coefficients.

For that selected edge the staple vector is independent of its own
link. Its nonzero locus is dense: the vector is real analytic and
has length `6 beta` at identity links. The nonzero even source
polynomial is also real analytic. The two conditions can therefore
be met simultaneously by fixing the other original links.

At those fixed links, every vacuum mean and every other weight factor
is independent of the selected link. The exact odd difference of
the earlier error amplitude is equation (12), with the displayed
factor one quarter. Its two exponential coefficients have sum
equal to the positive sum of the remaining Wilson weights times
the nonzero even source polynomial. Thus those two coefficients
cannot both vanish. The entire finite-character part is a
polynomial of degree at most `6J+13` in that link.

Choose a great circle containing the staple direction and a point
where that even polynomial is nonzero. On its complex circle
coordinate, every coefficient becomes a finite Laurent polynomial
and the two full weights are exponentials of plus and minus
`|v|(z+z^(-1))/2`. An identity on the real circle extends to the
punctured complex plane. Positive real `z` tending to infinity
forces the first Laurent coefficient to vanish; negative real `z`+tending to negative infinity forces the second to vanish. This
contradicts their nonzero sum. This continuation tests an identity
of the original real analytic source and does not change the Haar
integration contour.

The earlier error amplitude is consequently nonconstant on at
least one marked sign orbit. Its conditional variance is positive
on an open set. Full support of Haar then proves the strict first
diagonal inequality (14). At each fixed period, continuity and
compactness give a positive minimum over the original mass window.
No numerical value, uniform cutoff rate or strict positivity of
the whole removed matrix follows, and none is claimed.

## 5. Executed verification and unchanged physical requirements

The default replay passed two primary groups. Its period-36 geometry
contains all `186627` source parity groups and all `186624`
unselected flipped plaquettes. The corresponding ordered source
group products number `34829637129`; they are retained by the exact
factorized formula, not evaluated as physical Pfaffian coefficients.
The symbolic four-factor calculation exhausts the distinct parity
patterns of the tensor identity. It is a method check and is
identified as such, rather than a smaller physical lattice.

All six original readouts and the physical partition retain their
exact integrals. The sign sums in each of the two physical histories
are performed independently; the actual paired current divisor is
unchanged. For a force or Ward source with enlarged support, the
whole additional polynomial must be grouped before averaging, as
the manuscript explicitly requires. The two finite electric
character boundaries and both original endpoint orderings remain.

Acceptance does not establish an actual physical origin exclusion,
a numerator sign bracket, a determinant margin on the possible-zero
set, or an admissible small-ratio sequence. The reviewed score
remains `1011/25`, with zero completion credit and unchanged Ward,
ledger and original acceptance criteria.

The reviewer authors the separate normalization component of this
packet. That component is excluded from this independent review
and must receive its own distinct review.
