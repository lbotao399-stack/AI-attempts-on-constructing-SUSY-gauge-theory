# Singular nullity-four part of the native zero-mass spacer cubic

Use the actual contact-preserving six-row ordered pair of epsilon-color cubic insertions at equal spatial site and distinct ordered times of separation \(1\ll R\ll N\), both quantitatively deep in one identity spacer. Outside the spacer the original Wilson-admitted gauge history is arbitrary. This is a bound on the absolute **undivided singular part** of the massless numerator. It can be integrated without a reduced determinant gap. It does not compare the auxiliary \(Z_m\) to the original massless vacuum \(Z_0\).

## Two-sided reduced Green identity

At a singular field let \(D\) be the normal half-overlap, \(P\) its orthogonal null projection and \(S=D^+\) the Moore–Penrose inverse on the positive singular complement, extended by zero on the kernel. Let \(D_f\) be the actual free AP operator and \(S_f=D_f^{-1}\); put \(\Delta=D-D_f\) and \(J=S-S_f\). Exact identities give
\[
 D_fJ=-P-\Delta S,\qquad JD_f=-P-S\Delta.
\]
As in the deep spacer comparison, for each unit spin–color point vector use \(\delta_x=D_f^*w_x+v_x\) and \(\delta_y=D_f w'_y+v'_y\). The cutoffs defining \(w,w'\) are supported deep in the identity region; \(\|w\|,\|w'\|\le C\), \(\|v\|,\|v'\|\le C N^{-2}\), and the endpoint Wilson sign difference on \(w,w'\) costs \(C e^{-cN}\), including its adjoint. In this geometry \(\|P\delta_z\|\le C N^{-2}\) uniformly on their supports, by applying \(P\) to the same cutoff decomposition (\(P D^*=0\)). The free kernel bound also gives \(\|w\|_1+\|w'\|_1\le C N\), by summing \((1+d)^{-3}\) over four-dimensional shells. Thus \(\|Pw\|+\|Pw'\|\le C N^{-1}\).

Apply both decompositions to \(\langle\delta_x,J\delta_y\rangle\). The two mixed terms' \(P\) parts cost \(C N^{-3}\). In the double-\(w\) term use \(P D_f w'_y=-P\Delta w'_y\), exponentially small, because \(PD=0\). All terms with the corresponding endpoint factor \(\Delta\) cost at most \(C e^{-cN}(1+\|S\|)\). The remaining \(v_x^*Jv'_y\) term costs \(CN^{-4}(\|S\|+\|S_f\|)\), with \(\|S_f\|\le CN\). This gives
\[
 |(S-S_f)(x,y)|\le C (N^{-3}+N^{-4}\|S\|).
 \tag{1}
\]
The estimate includes coincident endpoints and adjoint converted Majorana covariance entries. Exponential terms were absorbed for sufficiently large \(N\); no cutoff assumption on \(\|S\|\) was used.

## Pay for the one surviving reduced propagator at the same field

The pure untwisted condition is that the index is in \(4\mathbb Z\) and each of the two chirality nullities is even. Hence total nullity is in \(4\mathbb Z\). A singular field can have a nonzero raw six-row coefficient only at nullity four, since all null generators must be saturated. Four null evaluations cost \(C N^{-8}\) altogether, uniformly in the choice of charge-compatible orthonormal kernel basis. The remaining two original fermion legs contract through a reduced covariance. If their endpoints are different sites in spacetime, the free contribution is \(O(R^{-3})\). If both are at one of the cubic marks, they have distinct colors by the epsilon tensor, and the exact free same-site covariance, proportional to the identity in color, contributes zero. The contact term also has the same color property. Thus (1) yields the pointwise undivided bound
\[
 C N^{-8}p_{\rm red}\big(R^{-3}+N^{-3}+N^{-4}\|S\|\big).
 \tag{2}
\]

Write \(p_m=\operatorname{Pf}(C[m I+(1-m)D])\) in the positive original normalization. For \(0<m\le 1/2\), exact normality and the physical overlap circle give
\[
 p_{\rm red}\le m^{-2}p_m,\qquad
 p_{\rm red}\|S\|\le C m^{-3}p_m .
\]
The four zero modes give the factor \(m^2\). For the smallest positive singular value \(\sigma<1\), quaternionic pairing gives multiplicity at least two, so one factor \(\sigma/\sqrt{\sigma^2+m^2(1-\sigma^2)}\) in \(m^2p_{\rm red}/p_m\) pays for \(\sigma^{-1}\) at cost at most \(C/m\); all other such factors are at most one. If the only positive singular value is one the inverse is harmless. The two comparisons use the *same actual history* throughout.

Integrate (2) over any desired original spacer-gauge region (or its charge-four stratum) and write \(Z_m\) for its original positive-mass partition, including its actual exterior measure:
\[
 \int_{\mathrm{singular}}|I_6(U)|\,d\mu_\beta
 \le C(N^{-6}R^{-3}+N^{-9})\,Z_{1/N}.
\]
Its size is \(O((R/N)^6)\) relative to the leading ordered free scale \(R^{-9}\) in these positive-mass units. The remaining open tasks are to compare those units to the true massless normalization and control regular histories with soft small singular values; the estimate neither furnishes that comparison nor signs the ambient cubic.

## Remove the forced hard-mode inflation of the ordinary massive normalizer

The ordinary choice \(Z_{1/N}\) above is not a realistic proxy for \(Z_0\). On an identity spacer of fixed positive physical volume, choose a family of \(cN^4\) disjoint fixed-side cubes deep inside it and one normalized smooth discrete bump per cube. The cubes can have a fixed large side and disjoint derivative supports. For any vector in their span, \(\|\nabla v\|\le C/\ell\|v\|\) with \(\ell\) the fixed side; the free overlap symbol gives \(\|D_f v\|\le C\|\nabla v\|\). Since \(D-D_f\) on the entire deep region is exponentially small in operator norm, min–max gives \(cN^4\) singular slots below \(1/2\) by choosing \(\ell\) large. This argument applies regardless of the exterior and uses the actual AP history. On every invertible field their contributions yield \(p_m/p_0\ge\exp(cN^4m^2)\), so \(Z_{1/N}/Z_0\ge\exp(cN^2)\) when the gauge integral is on this exact spacer geometry and \(Z_0>0\).

A compensated replacement leaves the bound useful at physical mass scale without this artificial positive hard-mode cost. Use the actual [three-mass same-field product](../../overlap_adjoint_20261205/chiral_susceptibility_mass_comparison.md)
\[
 \mathcal G_m=\frac{p_m^3p_{\sqrt3m}}{p_{\sqrt2m}^{\,3}},
 \qquad
 g_a(u)=\frac{[u+a(1-u)]^3[u+3a(1-u)]}{[u+2a(1-u)]^3},\qquad a=m^2 .
\]
Its spectral factor \(g_a(u)\) on each positive squared-singular quartet obeys \(g_a(u)\ge u\) by the standard third-order cancellation, \(g_a(0)=3m^2/8\), and \(g_a(u)\ge [u+m^2(1-u)]/8\) by the ratio of the linear factors. The latter two comparisons give \(p_{\rm red}\le C m^{-2}\mathcal G_m\) and \(p_{\rm red}\|S\|\le C m^{-3}\mathcal G_m\) on the actual nullity-four stratum: use the nonzero quartet for the smallest \(\sigma=\sqrt u\) to pay \(\sigma^{-1}\) with \(\sqrt u/g_a(u)\le C/m\), and the zero quartet to pay \(m^{-2}\). Thus the same \(C(N^{-6}R^{-3}+N^{-9})\) bound holds with the *compensated* partition \(\int \mathcal G_{1/N}\,d\mu_\beta\) in place of \(Z_{1/N}\), and its hard factors over \(\sigma\ge h\) differ from the massless nonzero quartet factors by a total log at most \(C N^{-2}h^{-6}\). The latter follows by summing the existing pointwise compensated \(O((m^2/u)^3)\) log bound. Only the genuinely soft factors are left unassessed in the normalization.

There is also a positive coefficient-only version. Write \(Z_k^{(4)}=\int_{\mathrm{nullity}=4}[m^k]p_m\,d\mu_\beta\) on the stated geometry. There, \([m^2]p_m=p_{\rm red}\) and \([m^4]p_m=p_{\rm red}\sum_j(\sigma_j^{-2}-1)\) over positive quartets. Hence \(p_{\rm red}\|S\|^2\le [m^2]p_m+[m^4]p_m\). Cauchy–Schwarz makes the integrated version of (2) at most
\[
 C N^{-8}\!\left[
     (R^{-3}+N^{-3}) Z_2^{(4)}
     +N^{-4}\sqrt{Z_2^{(4)}(Z_2^{(4)}+Z_4^{(4)})}
 \right] .
\]
This exact inequality has no auxiliary mass or inflation. Neither form establishes the needed soft or original vacuum normalization.

Independent audit checked the projected equations, suppression of the same-vertex free color-diagonal pair by the original epsilon tensor, and the quartet powers in the same-field normalization. These checks do not assume ambient reflection positivity.
