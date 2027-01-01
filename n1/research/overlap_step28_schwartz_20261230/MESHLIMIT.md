# The periodic determinant at the first external lattice momentum

[Full matrices](BACKGROUND.md) · [Brillouin integral](BRILLOUIN.md) · [AP finite part](APFINITE.md) · [Measurement](PREDICTION.md)

Fix \(i\ne j\), \(q=2\pi/N\), and \(m>0\) independent of \(N\).
Use mass \(\mu=qm\) in both periodic matrices. Denote the [mixed
derivative](ChargeLimit/GXLoop.lean) at external momentum \(dq e_j\)
by \(I_N(d)\). We use a **zero-momentum subtraction**. In particular
the formula retains any finite-volume holonomy term at \(d=0\) with
its indicated minus sign. Put
\[
 H_N=\tfrac18\left(\tfrac12[I_N(1)+I_N(-1)]-I_N(0)\right),
 \qquad {\cal J}_N=\frac{8H_N}{N^4q^2}.
\]
Let \(C_N=N^4(2\sin(q/2))^2/8\) be the [Wilson cost](WAVES.md)
and \(B_N\) the [constrained cost](DIRECT.md). Theorems
[asymptotic](ChargeLimit/GMTheorem.lean) and
[gauge_limit, schur_limit](ChargeLimit/GMCost.lean) prove, for
**each** of \({\cal J}_N,H_N/C_N,H_N/B_N\), the expansion
\[
 \beta_g\log N+c_g+d_{ij}(m)-\beta_g\log(2\pi m)+o(1),
 \qquad \beta_g=-\frac{11}{3\pi^2}.
\]
Here \(c_g\) is `VectorLoop.finitePart i j`. The
[exact cost identity](ChargeLimit/GMCost.lean) divides \({\cal J}_N\)
by \(\operatorname{sinc}^2(\pi/N)\) for Wilson units. The
[Schur correction](ChargeLimit/FSSchur.lean) also tends to zero
after multiplication by \(\log N\).

## What the finite correction measures

Use \(F(r,m,x,s)=\) `VectorLoop.total i j r m x s`. Define
\[
 D(r,m,x)=\tfrac12(F(r,m,x,1)+F(r,m,x,-1))-F(r,m,x,0),
 \quad P(r,m,x)=\tfrac12\partial_s^2F(r,m,x,0).
\]
Then
\[
 d_{ij}(m)=\frac1{(2\pi)^4}\int_{\mathbb R^4}
       [D(0,m,\lfloor x\rfloor)-P(0,m,x)]\,d^4x.
\]
The floor is componentwise. [remainder_int](ChargeLimit/GMCenter.lean)
proves absolute convergence of the **difference**. [comparison](ChargeLimit/GMTheorem.lean)
gives \({\cal J}_N-J(1/\mu)\to d_{ij}(m)\) for the full Brillouin
integral \(J\). In particular \(m=1/(2\pi)\) sets \(1/\mu=N\).

* [Reading](ChargeLimit/GMReading.lean) and [integral](ChargeLimit/GMIntegral.lean)
  give an exact difference of two integrals in grid units. The first
  uses \(D(q,m,\lfloor x\rfloor)\) on the union of unit cells at
  periodic labels. The second uses \(P(q,m,x)\) on \(qx\in[-\pi,\pi]^4\).
* [Origin](ChargeLimit/GMOrigin.lean) and [inner bounds](ChargeLimit/GMInner.lean)
  keep the finite shift at small momenta, including the zero mode.
  The positive rescaled mass makes their radial limits regular.
* At large \(\rho=|x|\), use the [same radius](ChargeLimit/GMCommon.lean)
  for \(x\) and \(\lfloor x\rfloor\). The scaled mass is \(m/\rho\),
  radial parameter \(q\rho\) and shift \(1/\rho\).
  A [uniform Taylor estimate](ChargeLimit/GMTaylor.lean)
  and the variation of \(P\) give an [integrable bound](ChargeLimit/GMFar.lean)
  \(K/\rho^5\) on the common domain. Each separate term is bounded
  by \(K/\rho^4\) in its own domain.
* The domains differ only for \(\rho>N/4\). With \(x=Ny\), the
  [rescaled excess](ChargeLimit/GMEdgeBound.lean) is dominated by
  \(256K\) on a fixed compact cube and [vanishes almost everywhere](ChargeLimit/GMEdge.lean)
  in the limit. [discrepancy](ChargeLimit/GMLimit.lean) combines the
  two dominated convergence arguments for both parities of \(N\).

## Same-period combinations

[coupled_limit and measured_limit](ChargeLimit/GMCoupled.lean)
give the same expansion for two specified sums.

* \(H_N/C_N\) plus `Screening.screening` for any sequence of AP seams.
* \(H_N/B_N\) plus the actual signed-minus-gauge density reading
  `BoxLaw.matterShift` for eventually nonzero \(t_N\) with
  \(|t_N|N^3\to0\).

The slope is \(-3/\pi^2\) and the constant is the gauge constant above
plus `FiniteScreen.finitePart i j`. For two independent sequences
of periods \(M,N\to\infty\) with \(M/N\to a>0\), the
[difference](ChargeLimit/GMSteps.lean) tends to \((-3/\pi^2)\log a\).
These sums use the specified regulated reference for the gauge term.
Replacing it by an iterated interacting gauge integral is an additional
comparison problem.
