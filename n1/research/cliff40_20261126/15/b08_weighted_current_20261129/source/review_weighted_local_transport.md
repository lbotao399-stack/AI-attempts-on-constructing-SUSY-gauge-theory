# Distinct review of the complete local weighted transport theorem

29 November 2026 UTC. Human owner: Li Botao (`lbotao399-stack`).
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/weighted_source`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root/moment_control`.
Original Wilson--Majorana B08.3; task `cliff40-15`, Issue 149,
PR 166. Immutable scientific input
`b9166c73bd3c4f1504f9ae9967b56086e67c199f`.

Reviewed file: `../moments/weighted_local_transport.md`.
Reviewed SHA-256:
`65a0242e51c8d5eeb4525891a670496aa7488c97cabc2350aa5f2d807e242e8c`.
Reviewed UTF-8 length: 15146 bytes.

**Decision:** the displayed local norm comparison, retained
density-weighted commutator estimates, and their stated normalized
complete-current consequences pass this independent analytic review.
They do not prove a current-relative quadratic-form inequality by T,
the complete Ward-source comparison, a physical sign, or new credit.

## 1. Local envelope, equations (2)--(11)

The complete density tangent bounds the Loewner variation of the
entire Fock density. Its individual-link adjoint center invariance
permits the endpoint sign choice with original generator length at
most pi. This sign choice is made only for the fermion-density
comparison; the Wilson potential retains its full original link.

The frozen-density expression (4) is a positive scalar mixture of
the original Wilson factors. At its global maximizer every tangent
derivative vanishes. Along every SU(2) geodesic each of the four
incident spatial plaquettes has exactly a cosine and sine term.
The mean sine coefficient vanishes by stationarity and the mean
cosine coefficient is at most `4 beta`. Since `cos(theta)-1<=0`,
Jensen gives exactly `exp[-4 beta(1-cos(theta))]` as a lower
factor, with the inequality in the required direction.

The kernel-section test includes every representation. Its norm
is one because the diagonal of the original positive Wilson kernel
is one. Applying K_e^(1/2) to the K_e^(1/2) section produces the
original K_e kernel, whose squared modulus supplies the remaining
`2 beta` in `lambda_0(6 beta)`. The change of variables in the
full positive radial integral gives

\[
\lambda_0(6\beta)\ge6^{-3/2}\lambda_0(\beta).
\]

Thus equations (3) and (11) have the correct power of lambda_0
and no missing normalization of Haar measure. Previously omitted
link coordinates can be kept as parameters throughout the same
argument. Taking their full supremum then justifies iterated
omission without changing the density or excluding any mode.

## 2. Weighted commutators, equations (12)--(20)

Integrating the stated endpoint-vanishing derivative proves the
exact equality in (12); its singular derivative at the upper
endpoint is integrable. The positive Wilson kernel and
`||U-V||^2=2(1-tr_2(UV^{-1})/2)` then give (13) by the
two Schur integrals, both with the same lambda_0 factor.

The operator square-root inequality used in (14) follows from
operator monotonicity in both directions and the commuting scalar
shift of one positive operator. It assumes no positivity of the
pointwise square-root kernel. Combining it with the full
omitted-factor norm proves (15) with its density weight intact.

For an ordered unitary word, the pointwise difference telescopes
through all its matrix factors, including every repeated link.
Only distinct links contribute omitted kinetic factors. Therefore
the stated four-factor and eight-factor constants in (16)--(17)
are valid upper bounds even when links repeat.

The full four-leaf square has 64 ordered terms of coefficient
modulus 1/64. The auxiliary two-dimensional trace costs a factor
two before squaring, so the constant in (19) is `4 times 8=32`.
The intensive spatial sum in (20) costs `4 times 3=12` before
squaring, hence `144 times 32=4608`. The accompanying quadratic
fermion part is explicitly retained as an unresolved additional
part of the full contact; the scalar calculation does not replace
that contact.

## 3. Actual columns and precise scope, equations (21)--(23)

The full form identity between the density-weighted commutator
and the retained T^(1/2) transport is valid on the common
polynomial domain. The proved bounded norm extends the composition
to the complete Hilbert--Schmidt column. The original powers
`(t-4)/2` and `(N-t-4)/2`, its complete `TT_chi T` insertion,
and the exact auxiliary factor two remain in (21). Equation (22)
uses the whole displayed scalar coefficient without absorbing its
normalization into a replacement source.

The denominator is exactly `||T||_kin N^3 Z_N c_2(t)`, with
the stated auxiliary factor where appropriate. The report correctly
does not replace the extra operator norm by a T-weighted physical
quadratic form. It also does not remove a thermal half-step or
claim that a bare higher kinetic moment has been established.
Its beta-family limits follow uniformly on the full signed mass
cap from the explicit constants and `beta=4 log N`.
The frozen revision explicitly requires `beta>=4` when applying
the inherited actual-current supplier; its local operator estimates
continue to hold for every `beta>0`. This domain distinction has
been checked against the supplier and is accepted.

No interacting integral, endpoint numerator sign, admissible mass,
or acceptance-score increment is certified by this review.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/weighted_source`.
