# A finite matrix formula for both Schur corrections

[Construction](CONSTRUCTION.md) · [Hessian determinant](DETERMINANT.md) · [Six limits](EXCHANGE.md) · [Verification](VERIFY.md)

At the same fixed $N$, with the same path and cutoff hypotheses as
in [the exchange theorem](EXCHANGE.md), write $H(t)$ for the real
free Hessian **after translating by the moving rooted minimum**.
Let $Q(t)$ be the product of the original cutoff factors there.
Primes denote total derivatives along the path, evaluated at zero.
The matrix $H$ without an argument means $H(0)$.

[`Fluctuation.formula`](ChargeLimit/TraceFormula.lean) specializes
all six limits to the following two real numbers

$$
\begin{aligned}
 v &= \tfrac14\operatorname{tr}
 \left(H^{-1}H''-(H^{-1}H')^2\right)
 -\tfrac12(\log Q)'',\\
 v_{\rm f}&=v-\tfrac12(\log p)''.
\end{aligned}
$$

[`explicit_rays`](ChargeLimit/TraceFormula.lean) needs just
`Paper.IsCutoff c` and a real coarse velocity $A$ for the canonical
path. These are the coefficients of the first correction scaled by
$\beta/4$. The gauge factor $1/4$ before the trace is the product
of $1/2$ from the Gaussian determinant and $1/2$ from passing from
a second derivative to a quadratic coefficient.

## Checks behind the formula

* The real matrix is indexed by [a free edge and a colour](ChargeLimit/GaussBasis.lean).
  The proof of [Jacobi's formula](ChargeLimit/TraceJacobi.lean)
  differentiates the finite signed permutation sum. Column replacement
  and Cramer's identity give $\operatorname{tr}(\operatorname{adj}(H)H')$.
* [`Has.inv`](ChargeLimit/TraceInverse.lean) proves differentiability
  using cofactors, then differentiates $H^{-1}H=I$ where $\det H\ne0$.
  [`LogDet.jacobi`](ChargeLimit/TraceSecond.lean) follows by the
  product rule. Matrix products retain their order throughout.
* [`partial_second`](ChargeLimit/TracePartial.lean) identifies the fiber
  Hessian with the transverse block of the joint derivative.
  [`Rooted.matrix_smooth`](ChargeLimit/TraceField.lean) and
  [`Rooted.loop`](ChargeLimit/TraceAmplitude.lean) prove smoothness for
  the actual translated family. [Positivity](DETERMINANT.md) makes
  the logarithms meaningful at the vacuum.
* [`LogDet.vanishing` and `value`](ChargeLimit/TraceValue.lean) use
  the finite two-sided secant limit to prove zero first derivative
  and identify its value with half the second derivative. This avoids
  any assumption of evenness of the path.

The trace here is finite dimensional. Its identification does not
compute a continuum beta function or control growth with the period.
