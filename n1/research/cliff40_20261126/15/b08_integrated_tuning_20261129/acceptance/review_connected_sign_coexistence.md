# Independent analytic review of conditional coexistence

29 November 2026 UTC. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/acceptance_30`. Human operator: Li Botao.

Reviewed file: `../existence/connected_sign_coexistence.md`.
Reviewed length: 18,439 bytes. Reviewed SHA256:
`47973da4b73b158f40c9f9c6f62f0e7cdb08a03ec972a9a494c7e243571f4ba7`.
Immutable scientific input:
`926790a20b0a4c34694dc5d56a027a00891b66a7`.

**Decision:** the conditional theorem and its conditional coupling
selection corollary are valid as stated. No actual integrated endpoint
sign, admissible tuned family, or completion increment follows until
the explicit physical sign hypothesis is proved. This is a distinct
internal AI analytic review, not an external human review.

## 1. Independent input verification

I independently retrieved the following four exact files at the declared
input and checked their contents against their Git blob identities:

| Imported result | Git blob |
|---|---|
| Complete original numerator calibration | `7045cdbdfecc4a2fb134032bbe202d44d89764ef` |
| Complete original determinant anchor | `78763b28c179c38dea01e473f99fcab8df8c4a31` |
| All-period complete reference determinant | `c239929abce5b30522320ee2889c30b3a3b1fab8` |
| Uniform fixed-period compact limit | `8e02e5bcfed5d3b941a5ea8b4121582cc4758ed5` |

The numerator and determinant have the stated fixed degrees, with
strictly positive leading coefficients at every real `beta>=4`.
The reference determinant is strictly positive on the whole original
mass cap for every required fixed period. Uniform convergence of the
complete readouts on that compact cap therefore gives an actual
determinant-free full cap at sufficiently large beta for each fixed
period. No period-uniform threshold follows. The proof states this
distinction correctly.

## 2. Greatest common divisor and coefficient poles

The monic greatest common divisor is taken over the field of ratios of
analytic parameter functions, rather than recomputed at each parameter.
This is essential: the original resultant may vanish identically.

I checked the pole-removal argument. Near any possible coefficient pole,
the leading coefficient of the actual numerator stays bounded away
from zero, while its other coefficients remain bounded. The ordinary
monic root bound therefore bounds all roots of the actual numerator.
Away from the isolated provisional poles, each root of the monic
common divisor is among those numerator roots. Its fixed-degree
coefficients, being finite elementary symmetric sums, are bounded.
A ratio of analytic functions cannot have a genuine pole while staying
bounded on a punctured real interval. Thus every such pole is removable.

Long division by the resulting monic analytic divisor introduces no
further parameter division. Both quotient polynomials have analytic
coefficients; their remainders vanish identically. Their leading
coefficients equal the original nonzero leading coefficients, so no
real degree drop is silently excluded. This resolves the normalization
and degree-drop concern raised during review.

## 3. Endpoint parity and the reduced resultant

At the determinant-free full bracket seed, the common divisor has no
zero in the bracket. Its endpoint product is positive. The two
strict physical endpoint signs prevent either divisor endpoint from
vanishing anywhere on the connected parameter interval. Continuity
therefore preserves the positive product, including at all removed
coefficient singularities.

Consequently the reduced numerator has opposite endpoint signs and
an interior real zero. The reduced numerator and denominator are
coprime over the analytic fraction field, so their analytic resultant
is not identically zero. Its real zeros form a discrete set. This
argument excludes no persistent common factor of the original
numerator and determinant; it removes such a factor algebraically
while retaining the original physical quotient wherever defined.

At each parameter outside the reduced resultant zero set, the reduced
denominator is nonzero at the reduced numerator zero. If the original
common divisor also vanishes there, the original regular masses
approaching that zero satisfy

\[
\frac{P}{\widehat\delta}
=
\frac{P/\gcd_m(P,\widehat\delta)}
     {\widehat\delta/\gcd_m(P,\widehat\delta)}
\longrightarrow0.
\]

Such original regular masses exist arbitrarily close because the
original determinant is a nonzero polynomial with finitely many
real zeros. The common-zero mass itself remains inadmissible.
This is exactly the controlled-residual alternative allowed by the
unchanged original acceptance; it does not require bounded mixing.

## 4. One coupling constant and all required periods

For each period the exceptional beta values are countable. Their
images under `beta -> 4 log(N)/beta` and the union over the required
periods are countable. Under the proof's explicit assumption of one
nonempty open allowed interval of constants, a single constant can
avoid this whole union. For that constant the conditional conclusion
permits actual regular masses with

\[
|\mathfrak m_N(m_N)|<N^{-2},\qquad
N|\mathfrak m_N(m_N)|<N^{-1}\longrightarrow0.
\]

The finite prefix requires only regular cap masses, already supplied
by the inherited determinant polynomial. The residual tail limit
does not impose exact roots at that finite prefix.

This argument neither specifies a numerical constant nor proves
that an independently prescribed constant avoids the exceptions.
It also does not solve a separately prescribed output-coupling
equation. The proof states all these limitations.

## 5. Essential hypotheses and adversarial controls

The connected sign interval is stronger than signs only at a
prescribed running parameter. It is an optional sufficient route,
not a revision of the original acceptance clauses.

The first polynomial control correctly gives an exceptional parameter
at which the complete regular quotient is `m+2 epsilon>=epsilon`.
Thus the discrete exception cannot simply be omitted.

I supplied and checked the second exact polynomial control. Its
endpoint values are

\[
P(-\varepsilon,\beta)
=\varepsilon^4(\beta-3)(\beta-11)<0,
\qquad
P(\varepsilon,\beta)
=\frac32\varepsilon^4(\beta-7)^2.
\]

At the seed `beta=9`, the denominator is nonzero on the full cap
and the quotient is `m`. At the target `beta=5`, the same strict
endpoint signs hold but the quotient is
`m-2 epsilon<=-epsilon`. The reduced resultant is never zero;
the failed hypothesis is connected strict signs across `beta=7`.
Neither control is claimed to realize Wilson source integrals.

## 6. Acceptance disposition

The result supplies a rigorous conditional coexistence bridge for
the original integrated polynomials, retaining the original separated
cut, Pfaffian orientation, full source insertions and independent
gauge histories. The full-cap seed and polynomial calibration are
imported. The actual connected physical endpoint signs remain open.

No original B08.3 sign or tuning leaf is discharged by this conditional
result. The accepted score remains `1011/25=40.44`; no ledger change
or additional acceptance requirement is justified.
