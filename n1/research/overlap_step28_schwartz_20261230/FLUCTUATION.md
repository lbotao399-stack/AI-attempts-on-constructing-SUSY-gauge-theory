# The first finite-temperature correction at a fixed boundary

[Construction](CONSTRUCTION.md) · [Determinant evaluation](DETERMINANT.md) · [Compact Laplace formula](GAUSSIAN.md) · [Uniform leading cost](COLD.md) · [Signed marginal](SIGNEDFIBER.md) · [Verification](VERIFY.md)

## Actual normalization

Fix an article cutoff $c$, a period $N$ and a coarse group field $V$.
Let $G_V$ be the free links of a rooted **classical** global minimizer.
[`Fluctuation.intrinsic`](ChargeLimit/FluctCenter.lean) proves independence
of its choice on the controlled domain. In the translated fiber use

$$
 A_V(x)=\mathrm{Force.action}(\mathrm{fill}(V,G_V x)),\qquad
 Q_V(x)=w_{0,c}(\mathrm{fill}(V,G_V x)).
$$

Thus $Q_V$ is the product of the original cutoff factors. Let
$S(V)=4A_V(1)=\mathrm{Optimum.minimum}(V)$ and put
$C(V)=Q_V(1)\,\mathcal G(A_V)$ with $\mathcal G$ the full real
[Hessian Gaussian integral](GAUSSIAN.md). The Hessian here is taken
in translated **free** coordinates. The unreduced gauge Hessian
would include gauge directions.

[`integrated`](ChargeLimit/FluctCorrection.lean) chooses a positive
bound on the total squared coarse chord before choosing $N$. For
each fixed $N$ there is a common $J_N>0$ such that, at each
fixed boundary within that bound, $C(V)>0$ and

$$
 (\sqrt\beta)^{135 N^4}\,
 e^{\beta(S(V)/4-|\mathrm{faces}|)} D_{\beta,c}(V)
 \longrightarrow J_N C(V).
$$

The $|\mathrm{faces}|$ term is required by the positive-exponent
convention for the original paper weight. The dimension is three
times the [free-link count](TREEHAAR.md). The
[translated energy](ChargeLimit/FluctSmooth.lean) is smooth and
the [global gap and positive cutoff](ChargeLimit/FluctPhase.lean)
verify all hypotheses of the Laplace theorem. Its
[application](ChargeLimit/FluctIntegral.lean) keeps the original
normalized Haar measure.

## What cancels in a ratio

For $R_\beta(V)=(4/\beta)(\log D_\beta(1)-\log D_\beta(V))$,
[`first_order`](ChargeLimit/FluctCorrection.lean) gives

$$
 \beta\bigl(R_\beta(V)-S(V)\bigr)
 \longrightarrow 4\bigl(\log C(1)-\log C(V)\bigr).
$$

The common Jacobian, dimension power and face constant cancel.
[`difference`](ChargeLimit/FluctLog.lean) performs the cancellation
before passing to the limit.

The [actual massless factor](ChargeLimit/FluctGluino.lean) is
$p(V)=\operatorname{Re}\mathrm{gluinoIntegral}(\mathrm{opposite}\ N,V,0,0)$.
With $D_\beta$ replaced by $D_\beta p$ in $R_\beta$,
[`massless`](ChargeLimit/FluctSigned.lean) proves the same formula
with $C$ replaced by $Cp$ on a neighborhood of the identity at
each fixed period. The change in the correction is exactly
$4(\log p(1)-\log p(V))$. This uses the positive mass orientation.

Both statements hold pointwise at fixed boundary. No conclusion
about differentiation of the remainder, a uniform neighborhood of
fermionic positivity, a multi-step flow or its beta function follows
from these limits.
