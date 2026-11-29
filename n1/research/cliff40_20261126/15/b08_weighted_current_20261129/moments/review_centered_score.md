# Distinct mathematical review: sharper centered-score form

29 November 2026 UTC. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/moment_control`. Human operator: Li Botao.
Scientific input `b9166c73bd3c4f1504f9ae9967b56086e67c199f`.

Reviewed file: `../source/sharper_centered_score_form.md`.
Frozen SHA-256:
`424ddb7b4bdc24715698c7c76505fa0eb806d4bd68676529f6950fa37e186e2a`.
Author of the reviewed proof: `/root/weighted_source`.

## Result

The all-representation inequality and its displayed actual-current
first-moment application are mathematically supported. This is a
separate review of a new estimate, not independent human review or
a change to the acceptance ledger.

## Scalar proof checked

The Bessel integral uses exponent `k-1/2`, with `k>=1`.
Its normalized first moment is exactly `I_(k+1)/I_k`; differentiating
gives the strictly positive variance. Integration by parts has the
exact factor `2k+1` and vanishing endpoints. The ratio of the two
`cosh` weights increases on the complete positive half interval,
which makes the expectation of `u^2` increase. Thus the first
derivative inequality is

\[
\beta\frac{d}{d\beta}\frac{I_{k+1}}{I_k}
\le\frac{I_{k+1}}{I_k}.
\]

For the change of variable `y=beta(1-u)`, the unnormalized density
is exactly proportional to
`y^(k-1/2)(2-y/beta)^(k-1/2) exp(-y)` on the full interval
`(0,2 beta)`. Its likelihood ratio at the two beta values has
the logarithmic derivative recorded in equation (8), with the
positive sign shown there. The support added at the larger beta
lies above the entire earlier support. Both contributions increase
the mean of y. This proves the second inequality

\[
\beta\frac{d}{d\beta}\frac{I_{k+1}}{I_k}
\le1-\frac{I_{k+1}}{I_k}.
\]

The scalar derivative in equation (11) is correct:
`(log(u)+1-u)/(u^2(log(u))^2)<=0`. The two branches meet at
`u=1/2` with value `1/log 2`. Summation over `k=1,...,n`
telescopes exactly and includes `n=0` as equality. Hence

\[
0\le\beta\partial_\beta\log\frac{\lambda_n}{\lambda_0}
\le\frac{1}{\log2}\log\frac{\lambda_0}{\lambda_n}
\quad(n\ge0,\ \beta>0)
\]

holds for the complete representation sequence. No finite list
of Bessel values is used to justify it.

## Operator and physical normalization checked

The Wilson convolution is diagonal in the complete representation
sequence; the centered scalar prefactors cancel exactly. Positive
spectral calculus therefore gives equation (14) on its closed form
domain with all degeneracies retained.

The pointwise full-density upper bound gives equation (17), and
operator monotonicity gives equation (18) with the original full
scale. The Jensen exponent in equation (20) is exactly `t-4`.
Its complete source and thermal powers agree with the immutable
normalization supplier, equation (19) of
`actual_current_logarithmic_normalization.md`. That supplier was
checked directly, including its `2^45` constant. Translation and
cubic invariance apply to the entire four-spinor column, so the
division by `3N^3` in equation (21) is legitimate.

The supplier and its current-relative use in equations (20)--(23)
retain `beta>=4`, as stated before and in equation (15). The
scalar and operator score inequalities (13)--(14) remain valid
for every `beta>0`. This separation of domains is correct.

The resulting current-relative bound in equations (22)--(23),
including the substitution `beta=4 log N`, is correct. It is a
positive first-score form, not a squared score or a bound on the
one-gluino-density columns appearing inside the full electric
remainder. The final scope restrictions in the reviewed file are
necessary and accurately stated. No endpoint sign, mass tuning,
scaled Ward-mass limit or score increment follows from this review.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/moment_control`.
