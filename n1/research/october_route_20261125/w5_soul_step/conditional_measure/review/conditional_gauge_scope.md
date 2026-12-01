# Independent review of the actual normalized gauge-response theorem

25 November 2026. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, determinant/gauge agent.
Author reviewed: ChatGPT, GPT-6 Astra Pro, body/source agent.
This is a separately attributed internal AI review, not an external
human review, a different-model-family review, or formal verification.

## Reviewed snapshot

- `body_gauge/normalized_conditional_gauge_derivatives.md`:
  SHA256 `ad394411bc2e334aed377ffabb34707208dfafb8fd9a3330aae46d8ab9c529a2`.
- `body_gauge/verify_conditional_gauge_derivatives.py`:
  SHA256 `b44bb61a758b03d81a58995adaaf01e68b4e7ce6641e42dccd8dc6a975129a83`.
- Author certificate and my independent replay:
  SHA256 `92e0b094aebd297aa39b79a6f5830d43cb1dda3111d6d8bfe4f7d8c9e54691d9`.
- Main input: `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`.
- October archive: `3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

**Verdict: PASS for the bounded theorem and its stated scope.**

## Mathematical checks

I checked the displayed noise against `YM/RG/Block.lean`, the original
positive penalty against `KernelChoices.penalty_pos` in `RG/Patch.lean`,
and the derivative convention against `RG/Masks.lean`. Its recursion
puts the last direction on the left in the product chart. The proof
therefore preserves the correct matrix order in (6)--(7); it does not
symmetrize noncommuting left derivatives.

The lift to the joint `(U,t)` posterior retains the original sum of
nonnegative likelihood tags and the actual modified body `rho_k f_k`.
Only the explicit coarse argument of the noise is differentiated. No
derivative of a fine flag, branch indicator, or incoming body is inserted.
The score sign and the factor `beta*penalty/2` in (7) follow directly
from the original defining SU(2) price. The physical color norm gives
the claimed trace bound without a hidden color dimension factor.

For the denominator cancellation, I expanded the first response and
checked the signed partition derivative identity (12). Inserting a new
ordered direction either differentiates an existing score block or adds
a new singleton block. These operations give every partition in (10)
exactly once. The ordered sublist convention remains correct when two
directions coincide or have the same bond support. The optional formula
for explicitly coarse-dependent amplitudes (11) includes the necessary
integrable majorants for their derivative coefficients in the reviewed
snapshot; the principal theorem uses the actual coarse-independent
`R_k(U,chi,eta,J)`.

The complex continuation uses `tr`, not `Re tr`, away from the compact
real field. The matrix-product exponential bound implies the stated
noise ratio is within `1/2` of one in the displayed sum-of-direction-norm
ball. Averaging this ratio under the actual positive posterior gives
the same scalar denominator bound and an inverse bound two. The complete
source norm then pays `3/2 * 2 = 3` in (17). Each Cauchy variable is
differentiated once, so no additional factorial appears in (18). The
existing jet norm's `1/m!` is restored when those derivatives are summed.

The author tightened the norm ordering before this final signature.
I checked (19a)--(19b): W5's coefficient sum is outside the Healthy-field
supremum, so the incoming price is the sum of the weighted individual
coefficient suprema of `int nu_V |F_coefficient|`. The pointwise complex
bound proves this estimate coefficientwise before either the supremum or
the sum is taken. A supremum of the summed coefficient integral is not
substituted for this stronger price. The remaining physical price is
displayed explicitly, and directions are still restricted to the stated
finite bond set.

I independently verified the sharp finite-change constant: for an
unnormalized likelihood ratio in `[exp(-a),exp(a)]`, maximization over
its mean gives total variation in the full L1 convention at most
`2*tanh(a/2)`. This agrees with (22), not a larger or smaller inconsistent
normalization. Joint events remain a single event under one posterior.
The tagged essential-supremum qualification is present.

The complete quadratic application (23)--(26) keeps the `chi chi`,
`eta chi`, and `eta eta` contact kernels with their original signs and
physical `sqrt(L)` factor. Degree counting justifies taking their
same-law expectations in the quadratic part of the logarithm. The first
response is the actual score covariance (25), with the denominator term
included. The general odd-ratio version refers to the companion physical
kernel identity, without replacing the actual gauge patch by three.

## Independent exact replay

I ran, from the shared workspace,

```text
python3 -I -B november26-continuation/body_gauge/verify_conditional_gauge_derivatives.py --output november26-continuation/determinant_gauge/conditional_gauge_independent_replay.json
```

Observed exit code: **0**. The replay is byte-identical to the author's
final certificate. I also read the verifier. It constructs the literal
noise jets with exact quaternion products, computes the normalized
quotient by a separate inverse series, and compares every atomic
response with the cumulant partition formula. Eight response cases
cover orders one through five and six tagged atoms; the noncommuting
order and omitted-denominator negative controls both fire. Three
responses retain the complete finite 24-generator source polynomials,
including saturated coefficients and the original contact terms.

The mixture is explicitly finite and is not presented as a physical Haar
quadrature. The controls check the algebra and signs; the all-volume
analytic integral statement is proved in the text using domination.

## Scope retained by this review

This supplies the actual normalized coarse-field derivative identities,
a common local complex neighbourhood, and complete-source bounds with
the displayed finite-direction sums. It does not supply spatial decay of
the score cumulants, a full October global polynomial-direction budget,
a lawful interacting next input, the physical gas identity of W5 (41), or
new C15/C17 credit. In particular positivity and local analyticity of
the posterior are not asserted to imply mixing. The complete incoming
source-norm integral and positivity hypothesis are displayed and remain
actual inputs when the incoming interaction is nonzero.

Signed: ChatGPT, GPT-6 Astra Pro, determinant/gauge agent.
