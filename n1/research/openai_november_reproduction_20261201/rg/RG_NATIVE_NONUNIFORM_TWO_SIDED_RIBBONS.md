# Nonuniform two-sided ribbons to the native weighted RG chart

All fields below are actual adjoint links, with periodic gauge transformations and the original AP fermion seam. Work at the same finite cutoff and light scaled mass as RG_NATIVE_SAME_HISTORY_WEIGHTED_THICKNESS. The gauge criterion concerns the gauge-invariant separated mass contact; any other source must be transformed covariantly. No Gibbs typicality or probability of the chart is assumed.

## Measurable link-by-link envelope

Use ordered coordinates \(1,\ldots,d\), and put \(x^{[i]}\) equal to \(x\) with the first \(i\) coordinates zero. Stage \(i\) uses direction-\(i\) periodic lines in the original slice \(x_1=\cdots=x_{i-1}=0\). Earlier stages restrict to the identity on that slice, so its links are original. For a transverse coordinate \(b\), let \(p_s(b)\) be the ordered line prefix from 0 to \(s\), and \(h_i(b)=p_N(b)\). Require the measured line angles, on all these stage slices, to lie in a common fixed small principal-log neighborhood, say \(\|h_i(b)-1\|\le\eta_*<1/2\). This is a conjugacy-invariant measurable condition on actual Wilson lines. For a direction-\(j\) edge with \(j>i\), \(b'=b+\hat j\) on the slice, put
\[
 M_{ij}(s;b)=\sum_{r=0}^{s-1}\|U_{ij}(r,b)-1\|,\qquad M=M_{ij}(N;b).
\]
The periodic line gauge is \(g_i(s,b)=h_i(b)^{-s/N}p_s(b)\). For the transported transverse edge \(Q_s=p_s(b)U_j(s,b)p_s(b')^{-1}\), each consecutive difference is a plaquette conjugate times an orthogonal matrix, hence \(\|Q_{s+1}-Q_s\|\le\kappa_{ij}(s,b)\). Also \(Q_N=h_i(b)Q_0h_i(b')^{-1}\). The new edge is \(B_s=h_i(b)^{-s/N}Q_s h_i(b')^{s/N}\). Compare first to \(Q_0\) via the front ribbon, or to \(Q_N\) via the back ribbon; the equivariant principal-power estimate \(\|h^t-k^t\|\le C|t|\|h-k\|\) for \(|t|\le1\) gives both bounds. In the back bound substitute the exact formula for \(Q_N\), so the power mismatch is at exponent \(1-s/N\), not \(s/N\). Thus
\[
 \|B_s-Q_0\|\le L_{ij}(s;b):=\min\{M_{ij}(s;b)+C(s/N)M,\ M-M_{ij}(s;b)+C(1-s/N)M\}.
\]
One may also replace \(M\) in the *power* terms by any certified tighter bound on \(\|h_i(b)-Q_0h_i(b')Q_0^{-1}\|\), including the directly measured comparison, since it is gauge covariant. The proof uses the original links and original closed ribbon boundaries, not flattened plaquettes.

Extend stage gauges constantly in earlier coordinates. Previously spread links are merely conjugated by each later stage, so their distance to the identity is unchanged. For direction \(j\) first telescope the deviations from \(x\) to \(x^{[j-1]}\) over predecessor stages; when comparing two points in a predecessor direction later transformations apply identical left and right rotations to both compared links. At stage \(j\) itself the corresponding link in its base slice is spread to \(h_j(b)^{1/N}\). Therefore an explicit envelope for every genuinely gauge-transformed link is
\[
 B_{xj}=\frac{C}{N}\|\log h_j(b_j)\|+\sum_{i<j}L_{ij}(x_i;b_{ij}),
 \qquad \|U_j^g(x)-1\|\le B_{xj}.
\]
Here \(b_j\) is the transverse coordinate of \(x^{[j-1]}\), and \(b_{ij}\) is the transverse coordinate of \(x^{[i-1]}\) for the direction \(i\) line. A factor \(C\) can be retained harmlessly in the spread-link term. All inputs are line or plaquette norms on the original hierarchy of slices. The statement holds for any chosen origin and axis permutation, so a measured configuration may optimize over a finite predeclared set without changing the source readout.

## From a nonuniform envelope to the original native contact

No global \(O(1/N)\) pointwise link bound is needed for this use. Put \(k(a,b)=(1+d(a,b))^{-3}\) and \(\alpha=\sup_a\sum_{x,j}B_{xj} k(a,x)\). If \(\alpha\) is below a uniform constant, the original inverse in the above gauge exists and has \(\|G^g(a,b)\|\le C k(a,b)\). Indeed the link perturbations of \(D_0\) are individually nearest-neighbor, and the original free kernel obeys the cited bound. Consecutive endpoints within one link can be shifted in the majorant at constant cost. The exact \(G_0(VG_0)^r\) term is then controlled by paths of \(r\) link representatives, carrying each representative's weight \(B_{xj}\), with \(r+1\) edges carrying \(k\). The sum over a new weighted link costs at most a constant times \(\alpha\) from either orientation. This proves Neumann convergence in row norm. To retain decay between \(a,b\), reserve an edge of length at least \(d(a,b)/(r+1)\); bound it by \((r+1)^3 k(a,b)\). Sum the remaining two chains from their external roots, charging each selected weighted link once (the chains can also have length zero). At most \(r+1\) choices and a geometric sum give the claimed pointwise kernel. This permits overlapping weak link supports, without any iid assumption, and compared histories may each use their own chart.

For original probes \(a,b\) at macroscopic separation, set \(\mathcal T_{ab}=\sum_{x,j}B_{xj}[k(a,x)+k(b,x)]\). The exact free-to-field two-history resolvent difference, endpoint support and triangle inequality give the actual mass-contact remainder
\[
 |H_U-H_0|\le C N^{-6}\mathcal T_{ab}.
\]
The restriction to admissible charts and a separate certified control of \(\mathcal T_{ab}\) are explicit. One may integrate this inequality over a good-chart event for the original correlated Wilson–Majorana law: the sufficient inputs are a probability bound on \(\alpha\), actual weighted means of the ribbon envelope on that event, and independent control of the excluded contribution. This is neither replacing the measure nor bounding that excluded contribution. One can instead measure strip-prefix norms of the exact transported products, avoiding triangle loss where the actual correlation is alternating. The proof of the edge envelope only needs bounds on \(\|Q_s-Q_0\|\), \(\|Q_s-Q_N\|\), and the conjugate holonomy pair, so exact measured transported products may replace every plaquette sum in it.

The verifier checks exact forward and backward ordered ribbons, the common gauge edge expression, and seam spreading on four noncommuting quaternion configurations on \(5^4\), with 36,424 exact comparisons. The finite group fixture uses odd-cycle root identities for this algebraic test; the actual principal-log Lipschitz estimate and physical norms are analytic. No accepted score or statement about RG probability follows.
