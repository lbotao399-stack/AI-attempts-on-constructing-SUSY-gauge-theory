# Remove the second derivative of the minimizing section

[Trace formula](TRACEFORMULA.md) · [True free inverse](FREEINVERSE.md) · [Stationary section](STATIONARY.md) · [Verification](VERIFY.md)

Use $U(X)$ for the fine field in ordered real coordinates and
$T(u)$ for the free links in the same chart, with identity at every
reserved edge. Introduce the matrix and potential

$$
 B(X)=D_u^2\,\mathrm{Force.action}(U(X)T(u))\big|_{u=0},
 \qquad F(X)=\log\det B(X).
$$

At zero $B(0)=H$, the real Gaussian Hessian. For a coarse velocity
$A$, let $Z$ be the fine real field encoding `Forest.optimum N A`.
Set $B_j=(d/dt)^j B(tZ)|_{t=0}$. Then
[`FreeHessian.reduction`](ChargeLimit/VertexReduction.lean) proves

$$
 \mathrm{Fluctuation.shell}(\mathrm{Tree.lift}(A))
 =\tfrac14\operatorname{tr}\left(H^{-1} B_2-(H^{-1}B_1)^2\right).
$$

The original trace contains derivatives along a nonlinear minimizing
section. The right-hand side uses a straight line determined by a
linear solve. This identity concerns the trace combination. It does
not identify each second matrix derivative separately.

* [`panel_sum`](ChargeLimit/VertexEntries.lean) expresses every
  matrix element using the second derivative of one fixed
  two-box plaquette function. This proves smoothness of $F$ at zero
  using strict positivity of the free Hessian there.
* [Conjugation by $i\sigma_a$](ChargeLimit/VertexSign.lean) acts
  by an exact sign change on the other two real coordinates of each
  link. The translated Hessian transforms by diagonal sign congruence
  and [its determinant is unchanged](ChargeLimit/VertexInvariant.lean).
  The four transforms, including the identity, sum to zero on
  fine real fields. Consequently [`stationary`](ChargeLimit/VertexStationary.lean)
  gives $DF(0)=0$ on **all** fine directions.
* The true rooted minimizing path [has velocity $Z$](ChargeLimit/VertexTrack.lean).
  The quadratic secant of $F$ along that path now agrees with the
  one along $tZ$. The possible acceleration term is killed by
  $DF(0)=0$ before the twice differentiated determinant formula is used.
