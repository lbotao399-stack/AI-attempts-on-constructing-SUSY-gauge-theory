# Sign and normalization after the actual Wilson integral

[Insertion estimate](INSERTION.md) · [Signed vacuum](SIGNEDFIBER.md) · [Spin row](CONDITIONAL.md) · [On minimizing paths](SCORE.md) · [Chiral measurements](DISPERSION.md) · [Definitions](ADAPTER.md) · [Verification](VERIFY.md)

## What is measured

Let $E_{\beta,V}$ denote the normalized conditional Wilson integral
in [the spin calculation](CONDITIONAL.md). All limits below are at
fixed positive period and any original cutoff. Use a $C^2$ coarse
curve $P(t)$ through one with arbitrary tangent $A$, measured in
$T_a=-i\sigma_a/2$. For every listed row $f_\beta$ and every fixed
complex linear reading $\varphi$, the result gives **both** the
joint limit of $E_{\beta,P(t)}\varphi(f_\beta)/t$ and the
low-temperature limit of the derivative at zero. All finite
positive-temperature derivatives exist.

Let $J(A)$ be `Tree.inducedForce`, the negative of half the
polarized Schur form against a link needle. Write $Y$ for its
symmetric site average, $G$ for `Tree.field`, and
$X=\mathrm{spin}(G,D(1))$. In expressions involving rows,
$Y$ includes the map `Adapter.row`. Keep the ordering of the
Grassmann factors in the Lean definitions.

| Theorem in `Thermal.Model` | Integrand | Limit |
| --- | --- | --- |
| `single` | $4/\beta$ times the positive original turn, either endpoint | $J(A)$ |
| `ward` | `Adapter.ward` | $Y$ |
| `literal` | `Adapter.literal` | $2Y$ |
| `schedule` | `Adapter.schedule` | $\varphi(Y)$ |
| `equations` | `Tree.response` with coefficients $v,w$ | $\varphi(2vY-wX)$ |
| `fitted` | same with `Push.linkFactor` and `Push.spinFactor` | $\varphi(\lambda(4X-qY))$ |

`Tree.response` is explicitly
$(4/\beta)(\mathrm{Equation.response}-v\,\mathrm{Adapter.correction})$.
The separate quadratic form term is subtracted in that definition.
The statement concerns that specified observable. It does not
discard a term from a signed Ward identity. The fitted row uses
$v=-\lambda q/2$, $w=-4\lambda$, at any fixed regulator label.

`Thermal.Projection.equations` tests the integrated response with
every allowed finite antiperiodic mode and both chiral projectors.
The two terms are the centered `Channel.gauge` and `Channel.fermion`
readings on the same product test. Their coefficients are $2v$ and
$-w$, with the four-plaquette average still present in $G$.
The [coarse quarter](CLOVERTREE.md) applies to $G$, giving the
usual $-w/4$ for the leading coarse spin coefficient.
`Model.estimates` proves the difference bounds on actual limits of
finite-temperature derivatives. In counting norms the source error
relative to twice the symmetric Maxwell stencil is at most
$1048640\|\mathcal L^2 A\|$, and the error of the clover multiplied
by four relative to the centered coarse curl is at most
$2048\|\mathcal L dA\|$. The two constants are period independent.
The estimate on passage to the integrated limit is at fixed period.

## A nonzero check on the sign

`Model.sign_exact` proves that the integrated literal reading is
twice the integrated positive Ward reading for every parameter.
`Model.sign_test` excludes a vacuous sign comparison. At every
$N>1$ it uses the explicit `Tree.stripeField` and supplies a site,
direction and nonzero $y$ giving $y,2y$ in the two limits. For all
sufficiently large $\beta$ the finite-temperature derivatives
already violate the opposite sign. The actual values also violate
that sign throughout a punctured joint neighborhood. In particular,
the generator conversion $i\sigma_a=-2T_a$ alone misses the minus
on the response. The two signs multiply as in [the definition
audit](ADAPTER.md).

## Proof at cutoff zeros and away from them

Write $q$ in this paragraph for the full cutoff product and $a$ for
the action, so $w=e^{\beta(m-a)}q$. Let $\partial$ be either old
positive turn. At **every** background and $\beta\ne0$,
`IntegratedIdentity` and `IntegratedSplit` prove

$$
 w\,\frac4\beta \partial\log w =
 e^{\beta(m-a)}
 \left(-4q\,\partial a+\frac4\beta\partial q\right).
$$

At a cutoff zero the differentiable nonnegative product has a local
minimum along the turn. Both undivided sides vanish. The convention
for the logarithm at its zero therefore cannot enter the integral.
The two numerator marks are smooth and separately satisfy four-color
cancellation. `IntegratedBulk` recovers the first mark's cold derivative
by subtracting the temperature-one identity from twice the
temperature-two identity. The cutoff derivative cancels exactly
there. `IntegratedLink` uses [the insertion theorem](INSERTION.md)
on both marks before taking the joint limit. This controls the
second term even for arbitrarily small nonzero $t$.

`IntegratedAverage` combines the two turns. `IntegratedRows` and
`IntegratedFitted` assemble the unprojected equations.
`IntegratedProjection`, `IntegratedSign` and `IntegratedBounds` give
the tests and quantitative consequences. This calculation holds
coarse links fixed throughout the integral. It gives no uniform
rate of convergence in volume and no continuum Ward estimate.
