# Thermal fluctuation comparison on the same native edge

On the good near-pole compact fiber of the [native thermal occupancy estimate](RG_NATIVE_THERMAL_OCCUPANCY_COARSE_HAAR.md), take the ordered edge with \(M\) plaquette-disjoint pivots at spacing \(R\ge B\beta\), all with staple norm at least one. The exterior, the staple centers, original antiperiodic Wilson operator and linkwise isolated Pfaffians stay fixed. Let \(\nu_0\) be the original isolated-link product reference and \(\nu=e^V\nu_0/E_0e^V\) the full normalized native conditional law; \(V\) is the real mixed log Pfaffian and \(d=C_{a,b}e^{-2c_b(R-1)/\beta}\) is a bound on its rooted support sums as before. Then
\[
 \|\nu-\nu_0\|_{\rm TV}
 \le C_b\,\frac{d\sqrt M}{\beta}
       \exp\!\left(C_b d\,\frac{M}{\beta}\right).
\]
This estimates the whole native pivot word in total variation, rather than only its product or its unweighted Fourier averages. The Wilson action, residual products at any prefixes, and bounded tests of the actual resolvent or source tensors can be read without changing their definitions: the bound applies to their joint pushforward on this same exterior. It does not control a ratio to a signed source of unknown size.

## Fluctuations rather than absolute interaction

Write \(V=\sum_S v_S\), where \(|v_S|\le b_S\prod_{i\in S}\xi_i\), \(|S|\ge2\), and \(\sup_i\sum_{S\ni i} b_S\le d\). Replacing the \(i\)-th pivot by an independent copy gives
\[
 |V-V^{(i)}|\le (\xi_i+\xi_i')\sum_{S\ni i}b_S\prod_{k\in S\setminus\{i\}}\xi_k.
\]
The second factor involves only other coordinates. Select one other site \(j\in S\setminus\{i\}\) per support, and use \(0\le \xi_k\le1\) to dominate it by \(\sum_j w_{ij}\xi_j\), with \(\sum_j w_{ij}\le d\). The Wilson radial law and the bounded isolated-Pfaffian tilt give \(\max_j E_0\xi_j^2\le C_b/\beta\) by the same Gaussian radial integral as for the first moment. Weighted Cauchy–Schwarz then gives \(E_0(\sum_j w_{ij}\xi_j)^2\le C_b d^2/\beta\), so \(E_0(V-V^{(i)})^2\le C_b d^2/\beta^2\). The product resampling variance bound
\[
 \operatorname{Var}_0 V\le \tfrac12\sum_i E_0(V-V^{(i)})^2
 \le C_b M d^2/\beta^2
\]
is the sum of single-site conditional variances (or follows by orthogonal product decomposition). A distinct finite discrete check of this step enumerated 1,000 exact signed support polynomials with rational product laws.

By thermal occupancy with coefficients \(2 b_S\), \(\log E_0 e^{2|V|}\le C_b dM/\beta\), and Jensen gives \(\log E_0 e^V\ge -C_b dM/\beta\). For two independent copies \(V,V'\),
\[
 E_0|e^V-E_0e^V|
 \le E_0|e^V-e^{V'}|
 \le \big(E_0(V-V')^2\big)^{1/2}
      \big(E_0(e^V+e^{V'})^2\big)^{1/2}.
\]
The displayed TV estimate now follows. In particular, finite heat time (\(M=O(\beta)\)) gives \(O_b(d/\sqrt\beta)\) at \(R=B\beta\). For any prescribed \(A\) and \(\varepsilon>0\), choose fixed \(B=B(A,b,\varepsilon)\) large to make the bound \(O(\beta^{-1/2+\varepsilon}\sqrt{\log\beta})\) when \(M\le A\beta\log\beta\). There is no factor \(M d\) from the worst angular configuration in either estimate. By contrast, \(M\asymp\beta^2\) for exponential Haar damping calls for the untouched-pivot method in the preceding note, not a claim of TV closeness of the full pivot laws.

For an edge at a deterministic position, the native absolute mass of an exterior failing the stiffness condition is at most \(8M\,2^9e^{-5\beta/2}Z_m\) by the same six-face tilted bound, in addition to the angular bad exterior. This ensures the conditional comparison also averages over the original exterior, in absolute signed-vacuum units for uniformly bounded tests. It neither asserts joint closeness across all edges at this rate nor compares a separated signed current to its own physical denominator. No change to the canonical score.
