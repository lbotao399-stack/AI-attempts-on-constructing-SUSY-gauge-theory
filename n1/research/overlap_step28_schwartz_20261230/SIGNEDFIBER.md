# What survives the actual massless Berezin integral

[Integrated rows](INTEGRATEDWARD.md) · [Vacuum Schur limit](VACUUMSCHUR.md) · [Tree disintegration](TREEHAAR.md) · [Vacuum conventions](CONTACTS.md) · [Pushdown](PUSHDOWN.md) · [Construction](CONSTRUCTION.md) · [Verification](VERIFY.md)

There are two results here. The first is a joint limit on a prescribed
coarse curve. The second is an exact disintegration **over all coarse
fields** at finite parameters. The second result does not interchange
the limit in the first with the outer integral.

## Signed conditional reading

Use the definitions in `ChargeLimit.Thermal.Signed`. Fix a positive
period $N$, the article cutoff $c$ and the antiperiodic cut
`opposite N`. Write $V$ for all coarse links and $D(V)$ for the
actual massless overlap. Put

$$
 Q(V)=C D(V),\qquad
 G(V)=\exp(\tfrac12\lambda^T Q(V)\lambda),\qquad
 Z_f(V)=\mathcal B(G(V)),
$$

where $\mathcal B$ is `Paper.berezinOn`. The conditional response
uses the same `Push.F` as the original marked action. With $U$
integrated over the product fiber, let

$$
 R_{\beta,V}(O,B)=
 \frac{\int w_{\beta,c}(U)\mathcal B(G(V)(O(U) B))\,dU_{|V}}
      {\int w_{\beta,c}(U)\mathcal B(G(V))\,dU_{|V}}.
$$

The order $O B$ matters. $B$ is a coarse external Grassmann
insertion. The exact denominator is
$D_{\beta,c}(V) Z_f(V)$ where $D_{\beta,c}$ is the integrated
Wilson density. `partition_ne` proves that it is nonzero for every
real $\beta$ throughout a neighborhood along any of the
[coarse curves](INTEGRATED.md). This uses `Paper.gluino_free` and
the nonzero common orientation `Paper.massIntegral`.
No assumption of a positive complex Berezin integral is made.

Take $O_\beta$ to be `Tree.response`, including the specified
subtraction of the quadratic insertion, with any fixed $v,w$.
Let $P(t)$ be a $C^2$ coarse curve through one with tangent $A$.
Assume only that every complex linear coefficient of $B(P(t))$
is continuous at zero. Write $S(A)=2vY-wX$ as in
[the two integrated rows](INTEGRATEDWARD.md).
`Signed.equations` proves

$$
 \lim_{\beta\to\infty,\ t\to0,\ t\ne0}
 \frac{R_{\beta,P(t)}(O_\beta,B(P(t)))}{t}
 =
 \lim_{\beta\to\infty}
 \frac d{dt}\bigg|_{0} R_{\beta,P(t)}(O_\beta,B(P(t)))
 =
 \frac{\mathcal B(G(1)(S(A) B(1)))}{Z_f(1)} .
$$

The finite derivatives exist at every positive $\beta$. The value
at $t=0$ is zero. `Signed.fitted` specializes this to the actual
fitted parameters at each fixed regulator label.
`SignedSpin`, `SignedSchedule` and `SignedResponse` establish
bounded measurability of the weighted observable. `SignedPush` and
`SignedRatio` identify the two integrals exactly. `SignedGaussian`
and `SignedMoving` expand a moving linear reading in a finite
basis. No topology on the infinite-volume Grassmann algebra is
required.

### Physical tests of the coefficient and sign

For any complex test vector $u$, take one external letter

$$
 B_u(V)=\sum_{p,q} u_p Q(V)_{pq}\lambda_q .
$$

The sign follows from the article's right derivative convention.
`SignedPair` proves by Berezin integration by parts that a letter
$\lambda_p$ followed by $B_u(V)$ has normalized reading $u_p$
when the vacuum is nonzero. `amputated` and `frozen` realize
`Dispersion.probe u` by $B_u(P(t))$ and the fixed $B_u(1)$
respectively. `projected` gives the exact two channel readings for
each finite antiperiodic momentum and both chiralities.

The sign test needs even less. For **every** $N>1$,
`Signed.sign_test` uses the explicit stripe curve and finds a site
such that for every output spin there is a single bare generator
$B=\lambda_q$ with nonzero limiting original reading $y$. The
corresponding response with $v=1,w=0$ has reading $2y$. The
opposite prediction $-2y$ is excluded also for all sufficiently
large finite-temperature derivatives and on a punctured joint
neighborhood of the actual signed values. The detecting component
$q$ can depend on the output spin. No macroscopic separation is
claimed for this test.

## Global identity including massless zeros

At any fixed $\beta\ne0$ take $B_u(V)$ as above, and $O_\beta$
as in the conditional result. Write $p_u$ for `Dispersion.probe u`,
and $E_{\beta,V}$ for the [conditional Wilson
average](CONDITIONAL.md). Define the real density

$$
 \rho_\beta(V)=D_{\beta,c}(V)\,
 \operatorname{Re}\operatorname{gluinoIntegral}(\mathrm{cut},V,0,0).
$$

`Signed.expectation_eq` gives the exact identity on the original
article law

$$
 \mathrm{Paper.expectation}_{\beta,c}
   \left[O_\beta(U) B_u(\mathrm{fermionLinks}(U))\right]
 =
 \frac{\int \rho_\beta(V)\,E_{\beta,V}[p_u(O_\beta)]\,dV}
      {\int \rho_\beta(V)\,dV}.
$$

* `SignedLaw` proves nonnegativity, integrability and strict positivity
  of the integrated normalizer. Its proof identifies the orientation
  on the support and handles zero gauge density separately.
* `undivided_response` proves the insertion identity **without**
  dividing by $Z_f$. It uses only regularity on nonzero Wilson
  weight. The identity therefore holds even on the zero set of the
  massless Pfaffian.
* `SignedScalar` and `SignedGlobal` reduce the numerator and prove
  integrability on both fine and coarse fields. `weighted_integrable`
  checks the final normalized integrand. This is stronger than an
  equality between totalized integrals that could both be zero
  because of nonintegrability.

This last identity is for the specified one-letter external field.
Other unamputated products can receive contributions from sectors
where the vacuum vanishes. The nonzero sign witness concerns the
conditional measurement. A nonzero expectation after averaging the
whole coarse orbit does not follow. Neither the joint limit nor the
finite identity supplies the required separated continuum estimates.
