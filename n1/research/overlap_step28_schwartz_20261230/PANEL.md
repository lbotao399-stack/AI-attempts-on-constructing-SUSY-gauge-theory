# A uniform cubic estimate for the nonlinear log determinant

[Linearization](LINEARTRACE.md) · [Bilinear estimate](GAUGEBOUND.md) · [Verification](VERIFY.md)

Keep the ordered real coordinates and free-link matrix $B(X)$ from
[the reduction](LINEARTRACE.md). All statements below concern finite
matrices. Use $\|X\|_\infty$ for the largest absolute coordinate and
$\|X\|_2^2=\sum_i X_i^2$ with no volume division. Set $F(X)=\log\det B(X)$.

There exist $r,C>0$ independent of the period such that, for
$\|X\|_\infty\le r$, $B(X)$ is invertible and
[`FreeHessian.log_cubic`](ChargeLimit/PanelRemainder.lean) gives

$$
 \left| F(X)-F(0)-\tfrac12 D^2F(0)[X,X]\right|
 \le C\|X\|_\infty\|X\|_2^2 .
$$

In particular there is no small-total-mass hypothesis on this fine
background. The linear term vanishes by [global spin flips](ChargeLimit/VertexStationary.lean).
All bounds in the proof are supplied by compactness on a fixed
plaquette, the incidence estimates, and the [true free inverse](FREEINVERSE.md).

## Inversion and differentiation

A plaquette touches at most twelve free coordinates. A fixed row
sees six plaquettes. With $M$ as in [`uniform_ball`](ChargeLimit/PanelCompact.lean),
[`drift`](ChargeLimit/PanelDrift.lean) bounds the maximum absolute row
sum of $B(X)-B(0)$ by $72M\|X\|_\infty$.
Write $a=4L.\mathrm{total}$ for the vacuum inverse bound. Choose
$r=\min(1,(2a\cdot72M)^{-1})$. Then
[`inverse_ball`](ChargeLimit/PanelRadius.lean) bounds **both** absolute
row and column sums of $B(X)^{-1}$ by $2a$. The
[stability argument](ChargeLimit/PanelStable.lean) proves injectivity
before using an inverse, then tests it on sign vectors.

Write $B=B(tX)$, $R=B^{-1}$, $T=RB'$ on the full segment. The Lean
[trace differentiation](ChargeLimit/PanelJacobi.lean) yields

$$
 F'''(tX)[X,X,X]=
 \operatorname{tr}(RB''')-3\operatorname{tr}(TRB'')+
 2\operatorname{tr}(T^3).
$$

The third matrix derivative has total absolute mass bounded by
$144\cdot6 P\|X\|_\infty\|X\|_2^2$ for a
[single-plaquette constant](ChargeLimit/PanelMasks.lean) $P$.
The first derivative has maximum absolute row and column sums
at most $72M\|X\|_\infty$.
[The trace estimate](ChargeLimit/PanelThird.lean) uses
$|\operatorname{tr}(T^3)|\le b\|T\|_F^2$ when both sums for $T$
are at most $b$. Combining the three estimates gives
[`third_bound`](ChargeLimit/PanelCubic.lean).
[Successive interval estimates](ChargeLimit/PanelSegment.lean)
give the remainder at $t=1$.

The third derivative in the proof is the ordinary derivative
along the segment. The determinant is the real free-coordinate
Gaussian Hessian determinant. This estimate leaves the separate
fermion Pfaffian and the finite-temperature remainder untouched.
