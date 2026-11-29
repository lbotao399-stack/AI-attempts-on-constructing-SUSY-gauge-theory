# Independent review: complete integrated mass response

29 November 2026. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/signed_cut_29`.
Original input: `6e6b8a885167a7d4005d531344b4b8f713c34380`.

Reviewed artifact: `mass_response/complete_integrated_mass_response.md`.
SHA256: `4169497dcc5505eb419bbf17be8fee37565f5ce734b32d96a77642eaec9c1fcf`.

**Verdict: accepted within the stated algebraic scope.** This is a distinct
internal AI analytic review. It is not an external human review, a physical
integration certificate, or a new completion award.

## Original source normalization

The original current contraction is

\[
\mathcal G^\chi C
=\sum_{\vec x,j,k}\gamma(F^j(t,\vec x))
 (D_W^{-1})^{jk}_{(t,\vec x),0}\gamma(F^k(0))^\dagger.
\]

The original identity
`gamma(F)^T C=-C gamma(F)` and anti-Hermiticity of `gamma(F)`
give the same probe factor for every linear first source. Therefore
the complete electric and supercurrent rows in equation (4) have the
stated ordering and sign. Multiplication by `C^{-1}` before applying
the original `ell_i` is necessary and correctly present. The
centered difference retains both `t+1` and `t-1`, and neither time
crosses the original seam at `t=N/3`.

## Full normalized and unnormalized mass insertions

Since the full original Wilson operator has `partial_m D_W=I`,

\[
\partial_m\left[
\frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}(C)}D_W^{-1}
\right]
=\frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}(C)}
\left[\frac12\operatorname{Tr}(D_W^{-1})D_W^{-1}-D_W^{-2}\right].
\]

This verifies equations (6) and (7), including the coefficient one
half, the negative propagator-square term, the full site-color-spin
trace, and the unchanged original probe. The quotient rule then
gives all three terms in equation (8). In particular, the
source-weighted Pfaffian response is not canceled by subtracting the
vacuum response. The matrix product in equation (9) contains every
intermediate site and spinor entry.

For `m>0`, full accretivity justifies the ordinary inverse formulas
at all fields. For arbitrary real mass, the Pfaffian times an
inverse entry is an original Majorana polynomial minor, after a
field-independent multiplication by the charge-conjugation matrix.
Its derivative is polynomial. Thus the complete expression in (10)
extends across every kernel stratum. The warning against separating
its two singular summands without a separate integrability proof is
correct.

The cubic original `B_0` is mass independent: differentiating its
link derivative of `D_W` gives the link derivative of the identity,
which vanishes. Consequently the full four- and six-gluino source
minors in `hat b_i^Sigma` remain in equation (11).

## Scalar Ward response and the explicit bare-mass derivative

Direct differentiation of the two original scalar equations gives

\[
\partial_m\mathfrak m\,\hat c_i
+\partial_m A\,\hat\tau_i
=\hat s_i^\Sigma+A\hat\tau_i^\Sigma
 +\mathfrak m\hat c_i^\Sigma.
\]

Multiplying the first equation by `hat tau_2`, the second by
`hat tau_1`, and subtracting gives equation (13) with denominator
`hat delta=hat c_1 hat tau_2-hat c_2 hat tau_1`.

The original integrated Ward identity instead gives

\[
0=\partial_m(\hat s_i+\hat b_i+m\hat c_i)
=-\hat s_i^\Sigma-\hat b_i^\Sigma+\hat c_i-m\hat c_i^\Sigma.
\]

This proves equation (14), including the positive explicit bare-mass
derivative term on its right. It is not a new contact between the
separated source and probe. Substitution in (13) gives the explicit `+1` in (15).
Finally using `hat b_i=A hat tau_i+hat mu hat c_i` recovers the
original-condition equation (3.3) without omitting any source.

Each factor in these scalar products is separately gauge integrated.
The resulting products therefore retain the independent gauge
histories required by the original Ward condition. No
single-background product has been substituted for them.

## Acceptance boundary

The note correctly classifies these formulas as an expansion of the
inherited complete response. It supplies no bound with either
required integrated numerator sign, no regular tuned mass, and no
uniform residual approaching zero after multiplication by `N`.
Neither full-current coercivity nor the new conditional
separated-current derivative examples close those missing steps.
The unchanged assessment `1011/25=40.44` is the appropriate scope;
no score or acceptance criterion is modified by this review.
