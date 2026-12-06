# Actual temporally averaged running-PV Hessian on a natural Wilson action shell

This is a deterministic **same-field average** over temporal link tangents, not a bound on every exterior-conditioned proxy link. Let D be literal adjoint overlap with uniform Wilson-sign gap on the admitted field, W any bounded nonnegative shift with uniformly local bounded first/second mark derivatives, and \(M=D+W\). Put \(G_\delta=(M+\delta I)^{-1}\) with \(\delta>0\). Use the actual covariant Laplacian form \(L\preceq14 D^\dagger D+U\), where U denotes the nonnegative site-diagonal geometric potential (use its corresponding true normalization).

**Counting nonnormal left singulars.** On the spectral space \(\Pi_s=1_{[0,s^2]}(MM^\dagger)\), one has \(\|M^\dagger f\|\le s\|f\|\). Since \(D^\dagger D=\operatorname{Re}D\preceq\operatorname{Re}M\), Cauchy gives \(D^\dagger D\preceq s\) on that space in quadratic form. Thus \((f,(L-U)f)\le14s\|f\|^2\). If \(u=\|U\|_\infty\), the usual variational principle and scalar dominated four-dimensional torus heat diagonal give
\[
 \operatorname{rank}\Pi_s\le C[V(s+u)^2+1]\quad (s+u\le C).
\]
Trivial rank handles the large range. At \(\delta\asymp1/\beta\), a uniform \(u=O(\beta^{-1/2})\) gives \(V^{-1}\operatorname{Tr}(MM^\dagger+\delta^2)^{-1}=O(\beta+(V\delta^2)^{-1})\) by dyadic integration.

There is a less restrictive **site-average potential** variant. At each s>0 remove the covariant Laplacian low space \(1_{[0,28s]}(L)\). On the remaining space \(L-14s\ge (L+s)/3\). Apply the standard dimension intersection argument with the spectral space of
\[
 C_s=(L+s)^{-1/2}U(L+s)^{-1/2}
\]
above 1/3: if the proposed bound on rank failed, one could find \(f\in\Pi_s\) orthogonal to the low L space with \((L+s)^{1/2}f\) orthogonal to the high \(C_s\) space, contradicting the preceding form inequality (choose a strict constant 1/4 to avoid endpoints). Therefore
\[
 \operatorname{rank}\Pi_s\le C\big[V s^2+1+\operatorname{Tr} C_s^2\big].
\]
With \(R=(L+s)^{-1}\), \(\operatorname{Tr} C_s^2=\operatorname{Tr} U R U R\le\operatorname{Tr} U^2 R^2\) by squared Hilbert--Schmidt commutator or Cauchy--Schwarz. The true site matrix diagonal of \(R^2\) has norm \(\le C[\log(2+1/s)+(Vs^2)^{-1}]\): use \(R^2=\int_0^\infty t e^{-st}e^{-tL}\,dt\), with the scalar bound \(C[(1+t)^{-2}+V^{-1}]\). Every AP sign and transport is kept in L and dropped only in the absolute heat majorant. Consequently for \(0<\delta\le1/2\),
\[
 \mathfrak g:=\frac{\|G_\delta\|_{\rm HS}^2}{V}
 \le C\left[\log(2/\delta)+\frac1{V\delta^2}+
    \frac{\operatorname{Tr}U^2}{V}
      \left(\delta^{-2}\log(2/\delta)+\frac1{V\delta^4}\right)\right],
\]
using \(G_\delta^\dagger G_\delta\preceq(MM^\dagger+\delta^2)^{-1}\) and dyadic singular-value shells. If U is bounded pointwise by a fixed local sum of plaquette deviations, \(\operatorname{Tr}U^2/V\lesssim S_g/V\) by finite overlap and the SU(2) chord-square identity. Thus on a true extensive action shell \(S_g/V=O(1/\beta)\), running \(\delta\asymp1/\beta\), one gets \(\mathfrak g=O(\beta\log\beta)\). This loses only an iterated logarithm relative to the uniform small-curvature cap. It does not assert that the native law gives such a shell high probability.

**Exact frame summation for literal hard Hessians.** The actual one-link hard log Hessian in each unit Lie tangent is
\[
 H_\ell=\tfrac12\Re\operatorname{Tr}\,[G_\delta\ddot M_\ell-G_\delta\dot M_\ell G_\delta\dot M_\ell] .
\]
From the literal first and second sign derivatives, each \(\dot M_\ell\), \(\ddot M_\ell\) is an integrable sum of \(X_t E_\ell(t) Y_t\) with \(X_t=\gamma_5R_t P_\ell\), \(Y_t=P_\ell R_t\), where P covers all physical link pins and \(\sum_\ell P_\ell\le C I\). A second sign derivative also has \(P_\ell\dot{\mathcal H}R_t\dot{\mathcal H}P_\ell\) inside E, which costs at most another inverse-root factor and remains integrable. The local W derivatives are included as their actual pin terms. Therefore for all temporal tangents, summed or supremum in each three-dimensional tangent up to a fixed constant,
\[
 \sum_\ell\|G_\delta\dot M_\ell\|_{\rm HS}^2
 \le C\|G_\delta\|_{\rm HS}^2.
\]
For the sign term use Minkowski over the resolvent parameter, \(\sum_\ell\|G_\delta\gamma_5 R_tP_\ell\|_{\rm HS}^2\le C\|G_\delta\|_{\rm HS}^2/(g^2+t^2)\), and the other end contributes \(1/\sqrt{g^2+t^2}\). Similarly by finite pin rank and Cauchy over links,
\(\sum_\ell|\operatorname{Tr} G_\delta\ddot M_\ell|\le C\sqrt V\|G_\delta\|_{\rm HS}\).
It follows that \(V^{-1}\sum_\ell |H_\ell|\le C(\sqrt{\mathfrak g}+\mathfrak g)\), **for each original gauge history**. No uniform soft inverse, no integration under a changed weight, and no assumption of normality of M. The same true original \(p_W\) and source anchor weight can be put outside this deterministic inequality.

This gives a usable natural-scale spatial/temporal averaged supplier (exact O(β) under stronger uniform cap; O(β logβ) under the extensive action shell), but it does **not** imply the linkwise log Hessian required in the full noncentral proxy good-start lemma. In that lemma the relevant starting points and segments lie in a normalized conditional proxy link law. Passing from same-field bulk average to enough conditional temporal link starts still needs an actual comparison/transport budget, especially on exteriors outside the admitted overlap shell. No native Hellinger or score conclusion follows.
