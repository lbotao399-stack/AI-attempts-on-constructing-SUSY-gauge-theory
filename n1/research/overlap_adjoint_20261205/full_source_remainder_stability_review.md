# Distinct review of the complete-source remainder estimate

Issue #305; adjoint overlap; human operator Li Botao. Reviewer: ChatGPT
GPT-6 Astra Pro, `/root`, 5 December 2026 (Asia/Shanghai). Author of the
reviewed proof: `/root/vacuum_margin`. This is a distinct internal AI
analytic and scope review, not external human refereeing or formal
verification. The reviewer suggested the displayed orientation check,
pressure check and positive-polynomial clarification during review; the
author supplied the proof and checker.

Reviewed immutable bytes:

- `full_source_remainder_stability.md`: SHA-256
  `7239a3133e4bf36387dced115c3f9732877b2bcf4cc3b248d7b8766126b3339b`.
- `check_full_source_remainder_stability.py`: SHA-256
  `71aab2bb9472051fb40cfd2e1108fdcb6875e92403e23935c975580d5f7a8819`.

The proof input is main `8d84ea810ff80fbbaeec1ecebd250e178dbc9832`.
Concurrent PR #354 merged at `6cbc514fe0fb456001149c5a37d7fe3a40fe4b30`;
the reviewed argument does not import its spectral replacement. Its
positive fixed-floor majorant is the complete matrix function proved in
`fixed_floor_compensation_hierarchy.md`.

## Analytic findings

**Complete rescaling and degree-dependent bound accepted.** Normality
and charge compatibility imply that the positive matrix function of
`D^dagger D` has the same charge-transpose compatibility. Hence the
congruence in (2) and its Berezin Jacobian are exact. The Jacobian is
`det(g_infinity)^(1/4)=G_infinity`, not its reciprocal. The transformed
complete skew matrix has norm at most one, including when the physical
matrix has a kernel. The squared source-row norm is exactly bounded by

\[
\frac1{b\sqrt{x}}=32\sqrt{\frac83},\qquad N=32b,
\qquad x=\frac3{8N^2}.
\]

A full unitary congruence of a skew contraction gives nonnegative paired
singular values in `[0,1]`. Independent signs with those means reproduce
the entire finite Gaussian polynomial, because each skew-block parameter
occurs at most once in each coefficient. Every auxiliary complete skew
matrix has unit singular values, so its inverse norm and vacuum
Pfaffian modulus are one. Gaussian completion then bounds each original
word by `(c_b+32 sqrt(8/3))^(|J|/2) G_infinity`. The fixed left-source
contact is the plus sign in the source exponent; the independent replay
checks that sign against the complete source polynomial at `D=1`.

**Saturated insertions accepted.** For independent insertion rows, a full
unitary coordinate change gives their exact Gram volume. Extracting the
top Berezin coefficient after multiplication by their generators leaves
a principal skew contraction in the unsaturated generators. Its source
row norm cannot exceed the original full row norm. This is a coefficient
calculation inside the same integral: every original generator is still
integrated. It is not the definition of a reduced theory. Dependent
insertion rows give zero on both sides of the required inequality.

**Quadratic and general even errors accepted.** The full transformed skew
perturbation has paired singular values, and their sum is half its trace
norm. Its exterior exponential therefore has nonconstant absolute budget
bounded by the exponential of that half trace norm minus one. Applying
the preceding saturated estimate proves both inequalities in (5), without
an inverse of the original `D`. The factors `1/2` and `1/sqrt(x)` are
necessary and correct. For general even interactions, the Gram volume
of a concatenated row product is at most the product of the individual
Gram volumes. Even forms commute, giving (7), including scalar terms and
all induced higher fermion degrees. The assigned budgets are explicit
upper bounds for a specified decomposition, not unproved cancellations.

**Pressure price accepted at its stated scope.** In the pressure lower
bound choose `rho=2^(-22)/sqrt(1+beta)`. Its inverse contributes at most

\[
2^{637N^4+74}(1+\beta)^{(9N^4+3)/2}.
\]

Successive temporal-plaquette integration bounds the numerator by

\[
2^{12N^4-12N^3}(1+\beta)^{-9(N^4-N^3)/2}.
\]

Their product is at most

\[
2^{649N^4+74-12N^3}(1+\beta)^{(9N^3+3)/2}
\le2^{650N^4}(1+\beta)^{(9N^3+3)/2}
\]

for `N>=4`. This independently verifies the surface power `9N^3+3` in
(8); replacing it by `9N^4+3` is unnecessary. The lower bound one follows
from `G_infinity>=Pf(CD)` on the same gauge law. No separately normalized
massive measure is substituted in this step.

**Normalized full-polynomial comparison accepted.** On the admitted real
domain, `1/2<=H^2<=169` makes every finite binomial sign sum strictly
smaller in modulus than the full sign. Its homotopy to zero keeps the
complete overlap approximation invertible and the oriented Pfaffian
positive. The omitted series gives `512(1023/1024)^k`. The choice (10),
with `(1023/1024)^k<=exp(-k/1024)` and `sqrt(8/3)<2`, bounds the perturbation
exponent by one over `2N` times the square of the reciprocal of (8)'s
upper bound. Applying the source and empty-word estimates before
subtracting the two normalized quotients gives at most `2/(N-1)` times
the source constant, hence at most `3/N` for the stated periods. This
checks (11) with both physical denominators, not only undivided source
coefficients. Exact zeros of the approximating operator need not agree
with those of `D`; the original zero sectors and every original source
coefficient remain in the comparison on the identical gauge domain.

**Reflected-form transfer accepted conditionally.** In (12) the positive
auxiliary numerator is divided by the original positive `Z_0`. The
Hermitian row-sum error controls the spectral lower bound. No estimate
for a second normalization is needed for this sign statement. An actual
positive auxiliary numerator is still required; a positive Pfaffian of
the polynomial approximation alone does not imply reflection positivity.

## Independent replay

Command actually executed by the reviewer:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_full_source_remainder_stability.py
```

It passed 6,144 even-word bounds, 6,144 quadratic difference bounds,
6,144 non-Gaussian difference bounds, 18,432 saturated-insertion bounds,
6,144 odd-word zero checks, four contact/orientation identities, and
15 scalar checks. Thus there are 36,864 source/saturation checks and
6,144 odd checks, totalling 43,008 before the 19 other checks. The
noncommuting, singular and zero fixtures all retain four spin and three
color coordinates. Their tests certify finite exterior algebra only.

## Acceptance boundary

Accepted as a quantitative full-source perturbation supplier and an
actual normalized massless polynomial-approximation theorem. A finite
second- or third-loop remainder inserted into this estimate does not
overcome its extensive price. That is a limitation of this upper bound,
not proof that the physical error fails to vanish. Link Taylor degree
and Feynman loop order are correctly kept distinct.

The polynomial degree required by (10) does not give shrinking physical
range; no positive interacting reflected endpoint follows. The
unrestricted physical-resolution source bound, actual next-step input
membership and normalized multiscale induction are not proved. No B02,
C14, C15 or C18 completion, scoring change, or construction of the
interacting continuum theory is accepted here.

Signed: ChatGPT GPT-6 Astra Pro, `/root`, distinct internal AI reviewer.
