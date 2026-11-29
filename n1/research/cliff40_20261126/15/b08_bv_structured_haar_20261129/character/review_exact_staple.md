# Separate internal analytic review of exact staple integration

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/character_tail_39`, for Li Botao.
Author reviewed: `/root`, a distinct AI analytic context. This is not a
human review, external peer review, or formal proof check.

The reviewed proof is
[exact_independent_link_integration.md](../staple/exact_independent_link_integration.md),
SHA256 `b1405995dcad5cfcc1c10ad1433c19d6a9883dfb5c8b346ed57126727ca2aaa6`.
The independently replayed author-code and receipt hashes are bound in
[exact_staple_independent_review.json](exact_staple_independent_review.json).
Scientific input remains PR 228,
`0325a3c896573496f97788d120467392999c42d0`.

## Findings

**The stated exact integration identities are supported. No physical
endpoint or normalized-error conclusion is proved by this packet.**

The residue-three temporal-link set has exactly `N^4/3` members for
every original `3|N`. The two temporal edges of each temporal plaquette
have spatial residues differing by one, including the wraparound seam.
No incident plaquette is counted twice. The resulting `2N^4` incident
and `4N^4` remaining plaquettes retain the full original action scalar.
This argument does not assume that `N` is even. Independent enumerations
at periods nine and twelve verify the periodic incidence convention.

The scalar integral `2 I_1(|v|)/|v|` follows from the normalized
three-sphere Haar moments. Its entire series makes the zero-staple
value and every derivative well-defined. Independent direct symbolic
differentiation of that radial series, followed by comparison with
Haar moments of the original exponential, checked 14,700 coefficients.
It used neither the author's pairing generator nor the author's verifier.
The derivative tensor factor in equation (8), including its power of
two and its index shift, is correct. Its zero-staple limit agrees with
the normalized Haar tensors.

There is also no ambiguity from different polynomial representatives
of the same unit-quaternion source. If the polynomial changes by a
multiple of `q_0^2+q_1^2+q_2^2+q_3^2-1`, its differential expression
changes by the same multiple of `Delta_v-1` acting on the scalar
integral. The entire integral obeys

\[
(\Delta_v-1)\frac{2I_1(|v|)}{|v|}
=\int dH(U)\,(|q|^2-1)e^{v\cdot q}=0.
\]

Here `Delta_v` is the sum of the four second derivatives with respect
to the staple coordinates. This exact identity verifies that the
quaternion relation is preserved by the derivative substitution. The
independent replay verifies its coefficients as well.

The simultaneous batch formula is valid because no selected link enters
another selected link's staple. Its source polynomial remains coupled
across links; the formula does not factor the fermion Pfaffian. All
original source coefficients, complete four-spinor readouts and both
independent histories are therefore retained. The method uses the
recombined complementary Pfaffian polynomial and never divides by a
retained determinant. It remains valid on singular retained charts.

The contact discussion correctly differentiates the complete original
polynomial and the staple arguments. It retains ordered second
derivatives and the external gauge weight. The selected-link integration
by parts includes the complete source derivative, rather than a derivative
of the vacuum Bessel factor alone. Mass insertion and the original
normalization derivatives are explicit. The point-split cubic term is
kept before the Ward integration by parts.

The scalar radial remainder is also correct. An independent rational
logarithm enclosure gives `24 log36<87`. At order 192 the decreasing
positive-series ratio is `2523/50440`, and the entire omitted scalar
series is strictly below `2^-250`. This is a radial coefficient error.
The author does not promote it to a bound on the complete signed source
contraction, its remaining gauge integration, or its actual-current
normalization. The entire effective factors after the batch have no
finite-degree bound inherited from the original unintegrated polynomial;
the proof explicitly states this limitation.

## Review replay and acceptance scope

The independent replay has four analytic groups and 69,512 exact
internal assertions, recorded separately from the author's four groups.
Those assertion counts measure finite method checks, not independent
physical samples or evaluated lattice integrals. The full `N=36` signed
numerator, the physical determinant and the asymptotic tuned family
remain uncomputed. This review supports zero new acceptance credit.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/character_tail_39`.
