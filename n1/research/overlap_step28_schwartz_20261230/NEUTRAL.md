# The zero-index part of the centered comparison

[Guide](README.md) · [Scalar coefficients](SCALAR.md) · [Odd orders](SUSCEPTIBILITY.md) · [Index resolution](SECTORS.md) · [Centered equations](SEPARATED.md) · [Audit](VERIFY.md)

The two-point probes used for current calibration have one external
strength. Their comparison error costs only the zero-index part of
the second scalar moment. The needed coefficient is measurable by
a **literal opposite-chirality pair** with the usual subtractions,
including all coincidences. We prove a volume lower bound for this
pair. The upper bound needed for the limit remains a separate input.

## The reading

At finite cutoff assume the [index window](ChargeLimit/IndexWindow.lean).
Write $m=6N^4$ and put

\[
 H_u=\tfrac12\sum_{x\in\Lambda_N}\mathcal B_u(x),\qquad
 R=\langle H_+ H_-\rangle_0 .
\]

Use both original, unmixed bilinears from `Paper.latticeField`.
The sum has no mesh factors. For the [additive source](SCALAR.md)
denote its $j$th weighted coefficient by $p_j(U)$, so
$M_j=\int p_j/Z_0$. Let $Q$ be the lattice index with the
antiperiodic cut. Then

\[
 J=\frac{1}{Z_0}\int \mathbf1_{\{Q=0\}}p_2(U)\,dU
   =\frac{m(m-1)}{2}+R,\qquad 0\le J\le M_2 .
\]

The [restriction](ChargeLimit/NeutralKept.lean) is a polynomial
insertion at the integrand. [Its integrability](ChargeLimit/NeutralMeasure.lean)
and [the identity with the literal measurement](ChargeLimit/NeutralPair.lean)
use only the ordinary, strictly positive integrated vacuum $Z_0$.
In particular $R$ is real.

To see the contact signs, write $S=S_++S_-$ in uncontracted
variables and use $W_1$ for the centered-to-literal map.
[Each $W_1S_u=H_u$](ChargeLimit/NeutralChiral.lean).
The [only nonzero entries of $C$](ChargeLimit/NeutralSlots.lean)
pair equal chiralities, so
[even on a common site](ChargeLimit/NeutralFactor.lean)
$W_1(S_+S_-)=H_+H_-$. On index zero, the terms $W_1(S_\pm^2)$
vanish by charge selection. Away from index zero, the vacuum and
$W_1(S_+S_-)$ vanish. Applying this [at the integrand](ChargeLimit/NeutralFilter.lean)
to $W_1(S^2)=S^2-2(m-1)S+m(m-1)$ gives the displayed identity.
The same proof gives $p_1=m p_0$ pointwise.

## A nonzero extensive term

For $N\ge3$ and **every** real coupling,

\[
 R\ \ge\ \frac{3}{98}N^4 .
\]

Here is the reason the constant survives the two subtractions.
Put $r=3N^4/98$. The [squared-mass pressure bound](ChargeLimit/MassPressure.lean)
at mass $z/(1+z)$, with $z>0$, gives

\[
 \sum_i p_i z^i\ \ge\
 (1+z)^m e^{r z^2/(1+z)^2}p_0
 \ \ge\ (1+m z+(\tbinom m2+r)z^2)p_0 .
\]

The [second step](ChargeLimit/NeutralLift.lean) uses $m\ge2$.
The [positive polynomial tail](ChargeLimit/NeutralQuadratic.lean)
above degree two costs $z^3\sum_i p_i$ for $z\le1$. Compare the
quadratic terms using $p_1=m p_0$ and take $z$ down to zero
at fixed background. Since $p_0$ vanishes off index zero we get
$\mathbf1_{\{Q=0\}}p_2\ge(\binom m2+r)p_0$ everywhere. Only then
[integrate and normalize](ChargeLimit/NeutralPressure.lean).

On a scaling sequence with the window eventually,
[`Neutral.equivalent`](ChargeLimit/NeutralEquivalent.lean)
proves that $R$ is slow precisely when $J$ is slow. Either
implies slow growth of the volume, since $m\le196R$ eventually.
Here a sequence is slow if its product with $e^{-\epsilon/a}$
tends to zero for every $\epsilon>0$.

## Error estimate and the fitted test

With $C=\sqrt{1+R}$, all insertions with a one-pair
[price](SCALAR.md) $b$ satisfy
[`Curvature.normalized`](ChargeLimit/CurvatureNormalized.lean),

\[
 |\langle Y\rangle_0|\le C b .
\]

The [spectral calculation](CURVATURE.md) gives this constant from
the centered response and proves that the undivided insertion
vanishes wherever the vacuum does. There is also a direct
[degree-two bound](ChargeLimit/NeutralBound.lean) with constant
$8(1+m+J)$, obtained by restricting the scalar envelope to index zero.

A graded mixture of strengths has Grassmann degree at most one.
Taking the derivative in a cross contraction removes a generator.
Even the link error, after appending two letters, therefore has
[degree at most two](ChargeLimit/NeutralRows.lean). Also the
[external comparison price](ChargeLimit/NeutralPrice.lean)
grows only as $1/t$, so the whole link error costs at most
$t^{-2}$ times its unit-price bound.

Consequently in the [two finite estimates](SEPARATED.md) for
$k=1$, with external label a strength and graded mixing, we may
[replace both scalar costs by $C$](ChargeLimit/NeutralEstimate.lean).
The [odd projections](ChargeLimit/NeutralProjected.lean)
use the same constant with unrestricted chiral mixing.

For a probe $p$ with external label $l$ and output spin $\alpha$,
write $s$ for the first clover normalization, $r_\alpha$ for the
fitted current ratio and $B_1$ for the unit-price external row.
The [joint test](ChargeLimit/NeutralFitted.lean) requires slow
growth for each probe of the product

\[
 C\,B_1(Z,l)\,\frac{|s|}{1+|r_\alpha|}.
\]

It suffices to [check separately](ChargeLimit/NeutralInputs.lean)
$|R|$, $B_1$ and $|s|/(1+|r_\alpha|)$. The
[uniform estimate](ChargeLimit/NeutralUniform.lean) includes
the divisor in the error, preserving convergence on bounded
Schwartz sets with common compact support in the chamber.

With valid transport and the eventual window,
[`Neutral.compare`](ChargeLimit/NeutralOrders.lean)
then identifies the centered test with the actual coarse
`Push.Estimate`. [`Neutral.orders`](ChargeLimit/NeutralOrders.lean)
gives the all-orders equivalence under the same additional
calibration, limit, common-ratio, active-probe and coefficient
conditions as [the earlier comparison](SEPARATED.md).
No upper bound on $R$ or cancellation of the internal breaking
is inferred from the extensive lower bound.
