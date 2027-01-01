# The finite part of massless screening

[AP cells](ANNULUS.md) · [Soft subtraction](SOFTAP.md) · [Integrated response](INTEGRATEDLOG.md) · [Verification](VERIFY.md)

For each \(i\ne j\), let \(S_N\) denote the [screening observable](SCREENING.md)
in Wilson units with the actual massless overlap operator and the first
nonzero momentum \(2\pi/N\). Along **every** diverging sequence of
positive integer periods and for arbitrary choices of the AP seam,
[`FiniteScreen.constant`](ChargeLimit/FSConstant.lean) proves
\[
 S_N-\frac{2}{3\pi^2}\log N\longrightarrow f_{ij}.
\]
The same constant works for the signed-minus-gauge response
\(D_N(0)\) of the two integrated densities. This is
[`partner`](ChargeLimit/FSPartner.lean), with admissible cutoffs and
positive bare inverse couplings allowed to vary independently with \(N\).
If \(M,N\to\infty\) and \(M/N\to a>0\), both \(S_M-S_N\) and
\(D_M(0)-D_N(0)\) tend to \(2\log a/(3\pi^2)\). This includes rounded
ratios, changes of parity and the limit \(a=1\).

## Explicit, absolutely convergent formula

Keep \(D,q,H\) and \(X(x)\) from [the soft subtraction](SOFTAP.md).
Write \(U=(-1/2,1/2)^4\), \(u=y/|y|\) and \(A=4\pi^2/3\). Then
\[
\begin{split}
 I_s &= \int_{\mathbb R^4}
       [D(0,X(x))-\mathbf1_{|x|\ge1} H_{ij}(x)]\,dx,\\
 I_h &= \int_U
       \left[\frac{q(2\pi|y|,u)-q(0,u)}{|y|^4}
                +\mathbf1_{|y|>1/4} H_{ij}(y)\right]dy,\\
 f_{ij}&=-\frac{I_s+I_h+A\log 4}{2\pi^4}.
\end{split}
\]
The brackets are part of the integrands. The terms inside them
need not be separately integrable. The choice at \(y=0\) is immaterial.

1. [`reassemble`](ChargeLimit/FSAssemble.lean) is exact at each \(N\ge4\).
   In \(h^2\mathcal L+A\log N\), with \(h=2\pi/N\), the two integrals
   above are replaced by sampled integrals. The common annulus
   \(1\le|x|\le N/4\) costs \(-A\log N+A\log 4\).
   [FSRemove](ChargeLimit/FSRemove.lean) retains the entire outer region.
2. For \(I_s\) keep the half-integers fixed. For \(I_h\) set \(x=Ny\),
   sample the curvature difference at \(X(Ny)/N\), and use the original
   boxes scaled by \(1/N\). The outer indicator term is integrated
   without sampling. [FSCover](ChargeLimit/FSCover.lean) proves eventual
   membership in the interior and exclusion outside the closed cube.
   [FSCube](ChargeLimit/FSCube.lean) proves the boundary null.
3. [`high_bound`](ChargeLimit/FSHighBound.lean) dominates the sampled
   physical integrand by \(C|y|^{-3}\) on a fixed compact set.
   [FSHighLimit](ChargeLimit/FSHighLimit.lean) gives absolute integrability
   and convergence. On the other scale [FSLowLimit](ChargeLimit/FSLowLimit.lean)
   uses fifth-power decay at infinity.
4. [FSNormalization](ChargeLimit/FSNormalization.lean) proves that
   \((1-\operatorname{sinc}^2(\pi/N))\log N\to0\), so the exact Wilson
   denominator changes neither the slope nor the finite part.

## A comparison at matched scales

[`combined` and `step`](ChargeLimit/FSCombined.lean) also treat the sum
\(T_N=J(N)+S_N\), where \(J\) is the [vector and ghost reference](BRILLOUIN.md).
They prove
\[
 T_N+\frac{3}{\pi^2}\log N\to c^{\rm vec}_{ij}+f_{ij},\qquad
 T_M-T_N\to-\frac{3}{\pi^2}\log a .
\]
The regulators in this comparison are explicit. The gauge term uses
mass \(1/N\) and momentum Taylor coefficients in an integral. The
Majorana term uses a massless AP sum and an actual finite difference.
Identifying this comparison with a common interacting flow requires
additional estimates. No absolute summability of adjacent errors,
iteration of the blocking, or continuum limit is asserted here.
