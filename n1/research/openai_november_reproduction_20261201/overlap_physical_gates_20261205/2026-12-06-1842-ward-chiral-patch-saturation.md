# Ward: chirality saturation gains on literal finite interface fibers

Consider the native four-dimensional even AP torus, an actual fixed finite patch \(S\) of variable gauge links with flat AP identity exterior, and positive physical mass \(m\in[0,1/2]\). Use the original cap, Wilson weight and collar. Write \(h_\pm=\dim_{\mathbb C}(\ker D\cap\ker(\gamma_5\mp1))\); both are even by the real adjoint Kramers structure. Let \(J_{p,q}\) be a source monomial of \(p\) plus and \(q\) minus Weyl legs, in a fixed finite site support. Its coefficient can be kept outside the pointwise bounds. The undivided insertion is in the original oriented Berezin exponential; no inverse of \(D\) at a zero or positive square substitution for a signed mark is used.

## Exact mass power at every admitted history

A charge-compatible orthonormal frame splits the radical of \(D\) from its complement and splits the radical into its two chiralities. This follows from normality, chirality invariance of the kernel and charge self-transpose; the charge form is nondegenerate on each radical chirality by Kramers. On that subspace \(D_m=mI\). Its Gaussian radical factor is the product of two exterior exponentials of nondegenerate skew forms multiplied by \(m\), one in each Weyl sector. There are no radical/complement terms in the quadratic Gaussian. Each nonzero top coefficient must consume exactly \(h_\sigma\) radical variables of chirality \(\sigma\), so the number supplied outside its radical Gaussian must be even. Inserting one off-Weyl kinetic two-form (or its double-soft sandwich \(CEXE\)) supplies at most one extra radical leg in each chirality. The raw coefficient is therefore divisible by \(m^a\), where
\[
 a=\left(h_+/2-\lfloor(p+1)/2\rfloor\right)_+
   +\left(h_-/2-\lfloor(q+1)/2\rfloor\right)_+.
\]
Without the insertion the analogous exponent uses \(p,q\) instead of \(p+1,q+1\). The statement is for the finite raw coefficient, or term by term if the inserted coefficients vary with mass. In particular on a protected index-four stratum \(h_+\ge4\), an off-Weyl insertion with zero plus source legs still has a factor \(m^2\); one or two plus source legs leave at least \(m\). A hypothetical insertion covering two plus legs would have a different rule. This also explains why scalar relative bounds alone cannot uniformly control a Ward source which can saturate the radical. The sharp mass formula does not assert that the remaining coefficient is nonzero.

## Cutoff-uniform finite-patch upper bound

For the **unfiltered native local** off-Weyl kinetic two-form from a fixed link derivative, the relative raw coefficient is bounded by \(C_S m^{\min(a,2)}\) uniformly in the cutoff, relative to the actual free massive Pfaffian \(p_{m,0}>0\). For the double-soft sandwich the above divisibility remains exact but this uniform relative estimate is not asserted: its spatial localization scale grows as \(m\) or the soft cutoff shrinks.

Indeed let \(A_0=C D_{m,0}\). Add the original kinetic two-form with a scalar auxiliary parameter and add skew paired source insertions for the finitely supported basis monomial, each with an independent scalar parameter. The desired term is the positive-degree multi-coefficient in the finite Pfaffian polynomial, with the original exterior order up to the known overall ordering sign. On the unit auxiliary polydisc the full skew perturbation has the form \(A-A_0=W L W\) for one fixed scalar \(W(x)=e^{-c d(x,S')}\) covering the gauge patch, kinetic link and source sites. The gap of the actual Wilson kernels and endpoint sign-resolvent identity give bilateral exponential bounds at the original link set; differentiating with respect to the kinetic link gives the same bilateral localization because the Wilson derivative has fixed endpoint support. Thus \(L\), \(\partial_m L\), \(\partial_m^2 L\) are bounded uniformly (indeed the native \(D_m\) and its link derivative are affine in \(m\)). No interpolation of gauge histories is needed.

With \(G=W A_0^{-1} W\), the normalized Pfaffian is the polynomial skew-block ratio
\[
 \frac{\operatorname{Pf}(A_0+W L W)}{\operatorname{Pf}(A_0)}
 =\frac{\operatorname{Pf}\begin{pmatrix}G&I\\-I&L\end{pmatrix}}
 {\operatorname{Pf}\begin{pmatrix}G&I\\-I&0\end{pmatrix}},
\]
whose denominator is a fixed unit sign and whose square is \(\det(I+GL)\). For \(j=0,1,2\) the free AP Fourier estimate bounds each site block of \(\partial_m^j A_0^{-1}\) by \(C V^{-1}\sum_p h(p)^{-(j+1)/2}\le C\), because \(h(p)\asymp |p|^2\) at the only zero and the AP frequencies omit zero. The exact massive overlap circle gives \(|D_{m,0}|^2\ge h\). The surrounding \(W\)'s therefore yield uniform trace norms of \(G,G',G''\). Insert their quadratic Taylor jets and those of \(L\) into an auxiliary complex circle. Its coefficients through degree two are the corresponding mass derivatives; determinants bound the entire polynomial on the circle by \(\exp(C_S)\), uniformly also in the source parameters. Two applications of Cauchy give cutoff-uniform derivatives of the normalized raw coefficient through order two. Exact chirality saturation and Taylor's formula prove the claimed \(m^{\min(a,2)}\). Odd total exterior degree gives zero. This proof bounds the original raw coefficient, even through a true Pfaffian zero. It uses the oriented holomorphic Pfaffian in the auxiliary circle, not the absolute value as an analytic function.

With a common finite-support source coefficient bounded by \(B_J\) and \(\beta\ge1\), the true conditional positive-mass *unmarked* normalizer is at least \(p_{m,0}\exp[-C_S\log(2+\beta)]\). Use the literal identity neighborhood of the finite variable links, radius \(c_S(1+\sqrt\beta)^{-1}\); trace-norm comparison to free, original affected collar factors, Wilson action and Haar volume give this bound. Take a sector with \(|\mathrm{ind}\,D|\ge j\) in which the relevant bidegree forces \(a\ge a_*\). The already proved native index/action inequality, bounded affected collar and Haar mass then imply
\[
 \frac{\int_{\rm sector} |\text{raw marked coefficient}|\,d\nu_\beta}
      {\int \operatorname{Pf}(C D_m)\,d\nu_\beta}
 \le B_J\, C_S\,m^{\min(a_*,2)}
     \exp[C_S\log(2+\beta)-c\beta j].
\]
The statement also applies degree-by-degree to a literal wedge with the second history pinned wherever its native source coefficients have the stated envelope. It is not the sign of that wedge, a relative bound to the cancelling Ward determinant, or an all-interface statement; general pinned exteriors can have zero massless vacuum. Both the fixed finite patch and the bounded-support nature of the raw source/insertion are essential for the current cutoff-uniform proof.
