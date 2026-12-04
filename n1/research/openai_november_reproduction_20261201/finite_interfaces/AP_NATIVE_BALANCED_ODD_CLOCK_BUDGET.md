# Balanced native AP clock Green budget

Work with the original signed physical AP normalization and the actual Hermitian balanced source and partner \(A=(D+D^\dagger)/2,\ B=(D-D^\dagger)/(2i)\) of [the native paired-source test](AP_NATIVE_BALANCED_ODD_PARTNER.md). Use \(A_j,B_j\) for their *polarized Gram matrices* on a common finite real family, not operators or products of separately normalized fieldwise readings. Their native folded representation has kernel \(K_j(g)=[e^{-jg}+e^{-(N-j)g}]/(1+e^{-Ng})\). The partner inserts the multiplier \(w(g)=\tanh^2(g/2)\) against precisely the same positive matrix measure. There is no equality of the two Grassmann polynomials configuration by configuration. Each must retain its own native coherent products and CAR contacts. The following only needs the already verified positive AP transfer, not strict subpole screening.

## Exact separated discrete Poisson equation

For \(2\le j\le N-2\), with all three clock supports genuinely disjoint, one has
\[
 A_{j-1}-2A_j+A_{j+1}=B_{j-1}+2B_j+B_{j+1}.
\]
Indeed averaging a unit advance and retreat multiplies each thermal kernel, with both arcs, by \(\cosh g\). The multiplier on the left is \(2(\cosh g-1)\) and that on the right is \(2w(g)(\cosh g+1)\); they agree, also at zero gap. Infinite-gap atoms enter neither side at strictly interior clocks. Thus no literal equal-time product, contact operator estimate, or \(T^{-1}\) appears.

Choose \(j_0\ge1\) such that all clock supports at \(j_0,\dots,N-j_0\) are disjoint, \(m=N-2j_0\ge2\), and \(1\le t\le m-1\). Write
\[
 G(t,k)=\frac{\min(t,k)\,[m-\max(t,k)]}{m},\qquad 0\le k\le m .
\]
This is the scalar Dirichlet inverse kernel for minus the second difference on the interval (zero endpoints). Since both endpoints are exactly \(A_{j_0}\) by AP reflection, the exact native identity is
\[
 A_{j_0+t}=A_{j_0}-\sum_{k=0}^{m}\omega_t(k)B_{j_0+k},
\]
with
\[
 \omega_t(0)=G(t,1),\quad\omega_t(m)=G(t,m-1),\quad
 \omega_t(k)=4G(t,k)-{\bf1}_{k=t}\quad(1\le k<m).
\]
These weights are nonnegative: the interior formula equals \(G(t,k-1)+2G(t,k)+G(t,k+1)\). They sum to \(2t(m-t)\), including the endpoint weights. This follows by summing the second-difference inverse on the constant function, or by summing the exact displayed formulas. At odd periods one can take either midpoint clock; their values agree without an interpolation assumption.

In particular, on any real profile subspace, the partner budget inequality \(\sum_k\omega_t(k)B_{j_0+k}\preceq (1-\eta)A_{j_0}\) is **equivalent** to \(A_{j_0+t}\succeq\eta A_{j_0}\). This is not the stronger one-clock condition requiring a nearly pure slow component at \(j_0\). The budget includes all faster components rather than overcharging them through a fixed ultraviolet moment. It can be tested as one integrated undivided contrast \( (1-\eta)\mathcal A_{j_0}-\sum_k\omega_t(k)\mathcal B_{j_0+k}\), before division by the verified positive original integrated vacuum. All coefficients are exact rationals. At midpoint, \(B_{N-j}=B_j\) and \(B_j\) is decreasing in Loewner order for \(j\le\lfloor N/2\rfloor\). Therefore a deterministic coarse clock grid gives upper and lower certified budgets: fold the weights into the first half, partition into clock intervals, sum the known weights on each interval, and multiply by the measured left or right endpoint \(B\), respectively (do not count any clock twice). The difference of brackets is an explicit measured uncertainty, not an assumption about a smooth fitted spectral density. This allows measured refinement only in bins contributing significantly. It does not guarantee that few clocks or loose raw precision suffice on an arbitrary native history.

## Necessary mesoscopic partner constraint

In addition to this exact budget, one obtains a universal **necessary** single mesoscopic read, independent of contact. For \(j_0<j\le\lfloor N/2\rfloor\), put \(d=j-j_0\). For every finite \(g\ge0\), \(K_j(g)/K_{j_0}(g)\le 2e^{-dg}\). Using \(w(g)\le g^2/4\) and \(\sup_{g\ge0}g^2e^{-dg}=4/(e^2d^2)\) gives
\[
 B_j\preceq\frac{2}{e^2 d^2} A_{j_0}.
\]
This includes \(g=0\) and extends to infinite gaps by vanishing of both kernels. Thus if \(A_\ell\succeq\eta A_{j_0}\) for a macroscopic \(\ell\in[j,\lfloor N/2\rfloor]\), positive monotonicity yields \(B_j\preceq [2/(e^2\eta d^2)]A_j\). Where \(A_{j_0}\) is uniformly bounded and the target has a fixed positive absolute macro floor, this is a directly necessary relative statement on that subspace. Taking \(j\asymp N/\log N\) and fixed \(j_0\) imposes \(O((\log N/N)^2)\) relative size rather than requiring the overly strong short-clock one-shot threshold. Conversely this necessary condition at a single mesoscopic clock alone is not sufficient: a gap tending to zero slower than \(1/N\) may pass. The Dirichlet budget gives the exact criterion when measured finely enough. In the strict strip, for a fixed balanced short floor and verified long screening, the budget consumes the entire early Gram up to the actual exponentially small macroscopic remainder. No above-strip budget, pole position, or physical continuum existence is claimed.

[Exact clock and coarse-envelope replay](check_ap_native_balanced_odd_clock_budget.mjs).
