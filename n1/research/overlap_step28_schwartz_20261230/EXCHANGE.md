# First correction to the actual Schur response

[Construction](CONSTRUCTION.md) · [Uniform remainder](MOVING.md) · [One-step determinant](DETERMINANT.md) · [Signed response](VACUUMSCHUR.md) · [Verification](VERIFY.md)

Fix a period $N$, an admissible cutoff $c$ and a coarse velocity $A$.
Let $P(t)=\mathrm{Tree.lift}(A,t)$, or use any coarse path satisfying
`Tree.Tangent P A`, the finite-temperature `Thermal.Model.Smooth P`
and smoothness at zero of the matrix entries. Write $R_\beta$ for
the actual integrated Wilson cost, $S$ for the global uncut minimum,
$C_\beta$ for the coefficient of $t^2$ in $R_\beta(P(t))$ and
$C_\infty=\mathrm{Tree.effective}(A)/4$. Use $B$ and $p$ from the
[determinant formula](DETERMINANT.md). In all formulas $t\to0$
is two-sided with $t\ne0$.

[`Fluctuation.rays` and `second_order`](ChargeLimit/JetBoth.lean) prove
existence and equality of three limits

$$
\begin{aligned}
 v&=\lim_{\beta\to\infty}\frac\beta4(C_\beta-C_\infty)\\
  &=\lim_{t\to0}\frac{B(P(t))-B(1)}{t^2}\\
  &=\lim_{\beta\to\infty,\ t\to0}
     \frac{\beta}{4t^2}\bigl[R_\beta(P(t))-S(P(t))\bigr].
\end{aligned}
$$

The same three limits for the signed massless density, with
$B_{\mathrm f}=B-\log p$, equal
$v-\tfrac12(\log p(P(t)))''|_{t=0}$.
[`JetMassless`](ChargeLimit/JetMassless.lean) checks each subtraction
with the chosen Berezin orientation. The joint limit imposes no relation
between $\beta$ and $t$. Its subtraction is the full $S(P(t))$.
Replacing it by the quadratic term could amplify higher orders by $\beta$.

## Why the interchange is valid

* [`JetCenter`](ChargeLimit/JetCenter.lean) identifies the globally
  chosen rooted minimum with the stationary section near the origin,
  then differentiates that section. [`JetSlots`](ChargeLimit/JetSlots.lean)
  checks every edge of the translated field. Tree edges and the
  reserved last edges are unchanged. The remaining links are multiplied
  on the left by their minimizing values.
* [`JetActual`](ChargeLimit/JetActual.lean) constructs smooth ambient
  representatives, including for the original cutoff product.
  [`JetCentered`](ChargeLimit/JetCentered.lean) supplies a lower bound
  on the entire fiber and an exact identity with the scaled partition.
  Thus the [uniform Taylor estimate](MOVING.md) applies.
* The finite-temperature coefficient and the minimum coefficient
  already exist separately. Passing to the exponential shows that the
  integral itself has a finite second secant limit. Its linear term
  therefore vanishes. [`JetSecant`](ChargeLimit/JetSecant.lean) obtains
  an error $\le M|t|$ for the integral secant, with the same radius and
  constant for all sufficiently large $\beta$.
* For any tolerance choose one small nonzero $t$. Pointwise Laplace
  convergence at that $t$ puts the coefficients in a common small ball
  eventually. Completeness and the same modulus give both iterated
  limits and the joint limit. The [logarithm step](ChargeLimit/JetLogExchange.lean)
  uses positivity at the base point and the continuous divided
  difference of $\log(1+x)$, defined also at $x=0$.
* The [conversion to actual costs](ChargeLimit/JetCorrection.lean)
  cancels the common Haar and Gaussian constants. It retains the
  determinant and the cutoff evaluated along the moving classical field.

These are fixed-period conclusions. They do not supply estimates uniform
in $N$ on this correction or a continuum renormalization flow.
