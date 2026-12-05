# Gauge-invariant plaquette and toron criterion for the overlapping weak chart

On the periodic four-dimensional \(N\)-torus use the original adjoint gauge variables \(U_i(x)\in SO(3)\) and the operator norm. Their lifted \(SU(2)\) center signs are irrelevant to this particular adjoint chart criterion, not to the Wilson gauge probability. Suppose
\[
 \max_{x,i,j}\|U_{ij}(x)-I\|\le\kappa,\qquad
 \max_i\|H_i(o)-I\|\le\eta,\qquad \eta+N^2\kappa\le c_* ,
\]
where \(H_i(o)\) is the entire straight \(i\)-cycle based at the same origin and \(c_*\) is sufficiently small once. There is a periodic site gauge \(g\) for which every genuine adjoint link satisfies
\[
 \max_{x,i}\|U_i^g(x)-I\|\le C(\eta/N+N\kappa).\tag{1}
\]
In particular \(\kappa\le\epsilon/N^2,\eta\le\epsilon\) yields the actual overlapping \(O(\epsilon/N)\) weak chart of RG_NATIVE_GAUGE_COVARIANT_DENSE_WEAK_BACKGROUND. This replaces a gauge-dependent flattened-link assumption by a sufficient criterion in two gauge-invariant norms. Large pure-gauge link motions are allowed.

## Exact strip transport and periodic roots

The key is to spread axis holonomy **on each line**, not merely a toron at the origin. On a chosen direction-\(i\) line write \(P_s(b)=U_i(0,b)\cdots U_i(s-1,b)\) and \(H(b)=P_N(b)\) for transverse coordinate \(b\). For neighboring \(b'=b+\hat j\), the exact ribbon relation is
\[
 \left\|P_s(b) U_j(s,b) P_s(b')^{-1}-U_j(0,b)\right\|\le s\kappa .
\]
Indeed each advance by one step multiplies the old ribbon boundary on the left by a conjugated elementary plaquette; all conjugations and factors are orthogonal. In particular
\[
 \|\,H(b)-U_j(0,b)H(b')U_j(0,b)^{-1}\,\|\le N\kappa .
\]
Moving along at most \(3N\) transverse steps (also across periodic edges) shows every \(H(b)\) is within \(\eta+3N^2\kappa\) of \(I\). Use its principal logarithm and put \(g_i(s,b)=H(b)^{-s/N}P_s(b)\), so \(g_i(N,b)=g_i(0,b)=I\) exactly and the \(i\)-links become \(H(b)^{1/N}\). For \(0\le t\le1\) and matrices within the same small identity neighborhood,
\[
 \|H^t-K^t\|\le Ct\|H-K\|.
\]
The log series gives a uniform Lipschitz bound by telescoping powers, and the matrix exponential Duhamel difference of the skew logarithms retains norm at most \(t\|\log H-\log K\|\). Equivariance of principal powers holds under every orthogonal conjugation.

Under \(g_i\), the original transverse link at \((s,b)\) differs from the original link at \((0,b)\) by at most \(C N\kappa\): first apply the exact \(s\)-step ribbon estimate in the displayed formula with the two outer unitary factors \(H(b)^{-s/N},H(b')^{s/N}\), then use the conjugate-cycle difference and the fractional-power Lipschitz estimate. In particular transverse deviations do not pay \(\eta\) each time they cross a seam.

## Sequential transverse slices

Apply this operation first to axis 1 on the entire torus. On the slice \(x_1=0\) all remaining transverse links are unchanged during this first gauge (there \(g_1=I\)); their plaquette norms and based remaining cycle norms are the inherited ones. Recurse over remaining dimensions on that slice, extending each subsequent transformation constantly in the previous coordinates. This preserves the norm bound on already spread links because each is then simply conjugated; deviations from the preceding base slice are preserved since corresponding link endpoints get identical rotations on both slices. At each stage a newly spread interior link costs \(C(\eta/N+N\kappa)\) and leaving the slice costs \(CN\kappa\). At most four stages give (1).

All transformations are periodic, and any sitewise lift needed in \(SU(2)\) preserves adjoint action. Thus they do not modify the AP seam or the original gauge-invariant Hessian. Combining with the dense chart and light mass jet results puts these physical low-curvature/tori configurations directly in that uniform native source-continuity class. No probability estimate for this chart or its complement, no required Wilson RG path, and no score claim is made.

The exact quaternion verifier on \(5^4\) periodic sites checks 21,408 algebraic comparisons in a finite-field model: the cyclic root assignment, equivariance, 156 spread seam links, 2,150 strip advances and actual plaquette conjugations. Its finite-field power selector only checks the algebra. The identity-neighborhood Lipschitz statement uses the real principal logs as proved above, not the finite state fixtures.
