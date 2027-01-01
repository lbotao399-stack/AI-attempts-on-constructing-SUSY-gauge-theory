# First harmonic without any zero-momentum subtraction

[Real paths](REALWAVE.md) · [Mesh comparison](MESHLIMIT.md) · [Massless AP finite part](APFINITE.md)

Take \(i\ne j\), \(q=2\pi/N\), \(m>0\) fixed, and \(\mu=qm\).
Let \(W_N=[t^2]\,(E_{\cos}+E_{\sin})\) be the [two real periodic
background determinants](ChargeLimit/GRObservable.lean) at mass
\(\mu\). Write \(\mathcal L_{ij}\) for the massless AP log Pfaffian
coefficient and \(C_N=N^4(2\sin(q/2))^2/8\). With
\(c_{ij}(m)\) the gauge constant in [MESHLIMIT](MESHLIMIT.md),
the [Wilson](ChargeLimit/GHWilson.lean) and
[joint](ChargeLimit/GHMain.lean) results give
\[
 \frac{W_N}{C_N}=-\frac{11}{3\pi^2}\log N+c_{ij}(m)+b_i(m)+o(1),
 \qquad
 \frac{W_N-\mathcal L_{ij}}{C_N}=-\frac3{\pi^2}\log N+
 c_{ij}(m)+b_i(m)+f_{ij}+o(1).
\]
Here \(f_{ij}\) is the AP finite part. Theorem `unit_mass` sets
\(\mu=1/N\). Both formulas include the complete response to the
constant profile through the additional finite term \(b_i(m)\).
[GHStep](ChargeLimit/GHStep.lean) proves the fixed-period-ratio
limits for every positive limiting ratio. The same joint constant
and slope hold with \(W_N/B_N\) plus the [observed matter shift](PREDICTION.md)
at nonzero amplitudes satisfying \(|t_N|N^3\to0\). The periodic
gauge term in all three formulas is a quadratic response of the
specified massive one-loop reference.

## Why the constant background needs its own calculation

A constant Cartan field can have nontrivial holonomy. It cannot simply
be discarded by a periodic Ward identity. For charge \(\ell_c\), let
\(a_c=-\ell_c/2\in\{-1,1,0\}\). [GHPhases](ChargeLimit/GHPhases.lean)
and [GHKernel](ChargeLimit/GHKernel.lean) identify the change of
each positive and inverse edge with the translation \(p\mapsto
p+a_cte_i\). The resulting [gradient and face](ChargeLimit/GHBlocks.lean)
and [completed matrices](ChargeLimit/GHUniform.lean) are diagonal
in momentum at every real amplitude. This includes \(G^{-1}\).

Let \(L_c(r,m,u)\) be the free vector half log determinant minus
the free ghost log determinant in the radial chart, using log norms.
Define the [relative increment](ChargeLimit/GHSymbol.lean)
\[
 P(r,m,u,s)=\sum_c[L_c(r,m,u+a_cs e_i)-L_c(r,m,u)].
\]
For the constant real profile \(1\), [GHMesh](ChargeLimit/GHMesh.lean)
proves
\[
 E_1(qs)=\sum_k P(q,m,\operatorname{label}(k),s).
\]
The sum is zero for every integer \(s\) by [permutation of labels](ChargeLimit/GHPeriod.lean).
The curvature at zero does not follow from these zeros alone.

## A convergent expression for the missing finite term

For a scalar function \(P\), let \(D_sP=[P(s)+P(-s)]/2-P(0)\)
and \(T_sP=(16D_sP-D_{2s}P)/12\). Then
\[
 b_i(m)=\frac1{2\pi^4}\int_{\mathbb R^4}
   (\tfrac12\partial_s^2|_{s=0}-T_1)
       P(0,m,\lfloor x\rfloor,\cdot)\,d^4x .
\]
At finite period the [stencil sum vanishes exactly](ChargeLimit/GHIdent.lean).
The stencil matches the quadratic coefficient and cancels the full
fourth-order term. Its [error](ChargeLimit/GHStencil.lean) at
spacing \(s>0\) is at most \(Ks^5/6\) for a fifth derivative bound
\(K\) on \([-2s,2s]\). Rescale on each distant cell by \(\rho=|x|\)
using [GHScale](ChargeLimit/GHScale.lean). For
\(\rho\ge\max(32,m)\) the new spacing \(1/\rho\) puts all five
points in the [uniform strip](ChargeLimit/GHStrip.lean). The resulting
\(O(\rho^{-5})\) is integrable in four dimensions. The [inner cells](ChargeLimit/GHIntegral.lean)
use \(m>0\), including the zero label. [GHDominated](ChargeLimit/GHDominated.lean)
proves absolute convergence and \(q^2[t^2]E_1\to 2\pi^4 b_i(m)\).
Since \(q^2 C_N\to 2\pi^4\), this restores the full response with
its finite term.
