# An exact spectral window for the original Wilson thermal Ward channels

Keep the compact \(SU(2)\) Wilson–Majorana model, antiperiodic temporal spin, the original \(\chi,S_0,T_0\) rows and the complete clover probe. The six channels \(c_i,s_i,\tau_i\) are evaluated at \(t=N/3\) including their prescribed central time shifts, with all gauge links integrated in the original signed law. At every bare mass \(|m|\le1\) and compatible \(N\ge9\), their Berezin polynomials admit an exact separated spectral filtering identity. A window \(|\lambda|<A(\log N)^2/N\) then contains the original integrated channels up to a superpolynomial absolute error relative to the absolute-Pfaffian vacuum. The formula keeps any exact zero-eigenspace contribution of the original two-coordinate minors. The common vacuum factor cancels from the Ward ratio and can only increase the magnitude of the determinant when moving from absolute to signed vacuum normalization, wherever the latter is defined.

This is the nearest-neighbor Wilson counterpart of the [separated physical spectral cutoff][spectral] for the anti-Hermitian cutoff Dirac operator. The calculation here uses an exact finite-range polynomial, the signed Wilson Pfaffian and the thermal time slices.

## Local polynomial contact and Pfaffian extension

Put \(H=\gamma_5D_W(m,U)\), a Hermitian matrix of hopping range one, and \(p(U)=\operatorname{Pf}(CD_W)\) in the original orientation. The bound \(\|H\|\le B=9\) holds for \(|m|\le1\). Indeed each of the four half-hopping terms is a direct sum of a forward and backward unitary shift on the two complementary spin projections, and the diagonal term is \(m+4\). The time shift includes the antiperiodic sign, which leaves both its unitary norm and its range unchanged.

Let \(J(U)\) be the full two-coordinate Pfaffian-minor matrix oriented so that \(J=p(CD_W)^{-1}\) on the invertible set. Define \(L=JC\gamma_5\). Both identities \(HL=LH=pI\) extend as polynomial adjugate identities for the skew matrix, including singular links. In particular, where \(H\) is invertible, \(L=pH^{-1}\). No division enters the definition of \(L\).

Let \(d=N/3-1\), \(n=\lfloor d/2\rfloor\) and \(0<\omega<B\). In terms of the Chebyshev polynomial \(T_n\), use
\[
 q_n(x)=\frac{T_n((B^2+\omega^2-2x^2)/(B^2-\omega^2))}
                    {T_n((B^2+\omega^2)/(B^2-\omega^2))}.
 \tag{1}
\]
It is even, \(q_n(0)=1\), and \(P_n(x)=(1-q_n(x))/x\) is an odd polynomial of degree at most \(2n-1<d\). Thus the block of \(pP_n(H)\) between probe time \(0\) and every sink time \(N/3+e\), \(e\in\{-1,0,1\}\), is exactly zero. It follows that at every gauge field the full source pairing has the substitution
\[
 J=L\gamma_5C^{-1}\ \longmapsto\
 L q_n(H)\gamma_5 C^{-1}.
 \tag{2}
\]
Indeed \(L(1-q_n(H))=LH P_n(H)=pP_n(H)\), and the spin matrices following it are site diagonal. Each spatially summed row of the three sources is a fixed sum of pairings of a sink time-slice vector and a probe vector at a single site, with their original clovers and spin matrices. The central differences are linear combinations of the same pairings on the two shifted slices. Consequently (2) holds for the full original rows before their Haar integration.

The high/low decomposition in (2) uses \(\mathbf1_{|H|<\omega}\) and its orthogonal complement. It is defined on every configuration and includes possible exact zero contributions through the minors. From \(LH=pI\) one has \(L\mathbf1_{|H|\ge\omega}=pH^{-1}\mathbf1_{|H|\ge\omega}\), where the restricted inverse always exists, even when the full \(H\) is singular. No small-eigenvalue denominator is used in the high part.

## Sharp high-frequency weight and low-mode accuracy

For \(\omega\le |x|\le B\) the Chebyshev numerator has modulus at most one. The denominator is \(\cosh(n\ell)\) with \(\ell=2\operatorname{atanh}(\omega/B)\ge2\omega/B\). Therefore
\[
 \max_{\omega\le |x|\le B}
  \frac{|q_n(x)|}{|x|}
   \le \frac{2}{\omega}e^{-2n\omega/B}.
 \tag{3}
\]
Among even polynomials of degree at most \(2n\) equal to \(1\) at zero, (1) minimizes the supremum of \(|q|\) on \(\omega\le |x|\le B\). To verify the minimax statement, move to \(x^2\) and consider the difference from any competitor with smaller supremum. It alternates sign at the \(n+1\) Chebyshev extrema, and it has one extra zero at \(x^2=0\), which contradicts its degree. The argument gives an optimum for the scalar filter.

For \(|x|\le\omega/2\), \(0<q_n(x)\le1\) and
\[
 0\le 1-q_n(x)\le \frac{Cn x^2}{B\omega}.
 \tag{4}
\]
For this, let \(\ell(u)\) be the inverse hyperbolic cosine of the numerator's argument at \(u=x^2\). The derivative is
\(-[(B^2-u)(\omega^2-u)]^{-1/2}\). The derivative of \(\log\cosh(n\ell)\) in \(\ell\) is at most \(n\), which gives (4). With \(\omega=A(\log N)^2/N\), the weights differ from one by \(O_{M,A}((\log N)^{-2})\) uniformly at \(|x|\le M/N\). The rest of the retained window keeps the exact weight in (1).

## Integrated error at the physical normalization

For each channel \(O\), let \(\mathcal A_O\) be its unnormalized signed Haar integral, including the bare-gauge weight \(e^{-4S/g^2}\), and let \(\mathcal A_O^{<\omega}\) replace its Pfaffian-minor matrix by the low part of (2). Define
\[
 Z_\mathrm{abs}=\int e^{-4S/g^2}|p(U)|\,dU,
 \qquad Z=\int e^{-4S/g^2}p(U)\,dU .
\]
Every fixed spin polarization of the sink row has Euclidean norm at most \(C N^{3/2}\) by compactness of the clovers. The point probe row has norm at most \(C\). The number of spin traces and time differences is fixed. Applying (3) to each yields
\[
 |\mathcal A_O-\mathcal A_O^{<\omega}|
   \le C N^{3/2}\omega^{-1}e^{-2n\omega/B}Z_\mathrm{abs}.
 \tag{5}
\]
The right side can also include the factor \(C\mathcal E_\mathrm{abs}\), where \(\mathcal E_\mathrm{abs}\) is the average sum of the six plaquette prices at one site under the same normalized absolute-Pfaffian law. The clover square is bounded by a fixed sum of prices in its leaves, so the mean square sink norm is at most \(CN^3\mathcal E_\mathrm{abs}\) and the mean square probe norm at most \(C\mathcal E_\mathrm{abs}\). Translation invariance of the absolute law and Cauchy–Schwarz give this refinement. The elementary bound (5) uses compactness alone.

Where \(Z\ne0\), the canonical thermal amplitudes have prefactors \(N^{d_O}/g^2\), where \(d_O=4\) for \(c_i\) and \(d_O=5\) for \(s_i,\tau_i\). At the shifted sequence \(m=-\alpha_*g_N^2+z/N\) with \(g_N^2=K_0/\log N\) and bounded \(z\), the difference of original and filtered canonical amplitudes has the explicit bound
\[
 \frac{C N^{d_O+3/2}}{g_N^2\,\omega}\,
      e^{-2n\omega/B}\frac{Z_\mathrm{abs}}{|Z|}.
 \tag{6}
\]
If \(Z_\mathrm{abs}/|Z|\le e^{K_1(\log N)^2}\) uniformly along this window, an \(A\) large enough in \(\omega=A(\log N)^2/N\) makes the right side smaller than any fixed power of \(1/N\). Formula (5) is unconditional before signed division.

## A sufficient low-window test for the Ward ratio without an upper bound on the partition ratio

For this test normalize each signed insertion by \(Z_\mathrm{abs}\). Denote by \(X_C,X_S,X_T\) the resulting two-vectors including the canonical factors \(N^4/g^2,N^5/g^2,N^5/g^2\). Let \(X_C^{<},X_S^{<},X_T^{<}\) use (2) restricted to the low window. Bound (5) makes their differences superpolynomial for \(\omega=A(\log N)^2/N\) at any fixed \(A>0\). The original signed Ward ratio in mass units \(N^{-1}\) is
\[
 -\frac{\det(X_S,X_T)}{\det(X_C,X_T)},
\]
since both determinants have two factors of the same normalized vacuum. Also the magnitude of the signed canonically scaled denominator is
\[
 \left|\frac{Z_\mathrm{abs}}{Z}\right|^2 |\det(X_C,X_T)|
 \ge |\det(X_C,X_T)|
 \tag{7}
\]
whenever \(Z\ne0\). Consequently, if the six filtered absolute-vacuum units have polynomial upper bounds and \(|\det(X_C^{<},X_T^{<})|\ge d_0>0\) on a shifted mass window, then all six differences can be absorbed in the two determinants with a superpolynomial error. The original signed denominator has a lower margin \(d_0/2\), and its Ward ratio agrees with the filtered ratio with a superpolynomial error. These statements only require the vacuum to be defined and nonzero for the signed normalization. A lower margin for the filtered signed overlap in \(Z_\mathrm{abs}\) units is the substantive remaining estimate in this route. The unnormalized signed insertion itself always contains the same original Pfaffian minors.

An alternative lower-margin test avoids the polynomial upper bounds. Let \(A^{<}=[X_C^{<}\ X_T^{<}]\), and suppose its least singular value is at least \(d_0\) on the shifted window. Since \(A=[X_C\ X_T]\) differs from \(A^{<}\) by a superpolynomial \(\varepsilon_N\) in operator norm, its least singular value is at least \(d_0-\varepsilon_N\). By (7) the original canonical determinant has magnitude at least \(d_0^2/4\) for large \(N\). For real channels the determinant has the same sign as \(\det A^{<}\), since every matrix on the linear interpolation has least singular value at least \(d_0-\varepsilon_N\). Also, writing \(u^{<}=(A^{<})^{-1}X_S^{<}\),
\[
 \|A^{-1}X_S-u^{<}\|\le \frac{2\varepsilon_N}{d_0}(1+\|u^{<}\|).
\]
The first component with a minus sign is the canonical Ward ratio. Thus a bound on the filtered solution coefficients suffices to compare ratios without separate absolute upper bounds on the three row vectors.

For the physical shifted sequence at large \(N\), \(Z>0\) follows from the [existing source-faithful thermal transfer][transfer]. In the pinned interval \(|m|\le1/2592\), its hopping parameter is \(1/[2(m+4)]<1/6\), the canonical partition function is the positive physical trace multiplied by \((m+4)^{6N^4}\), and the antiperiodic seam is the same. This supplies precisely the nonzero signed normalization used in (7). Neither smallest-singular-value nor the determinant margin of the filtered low overlaps is supplied by the transfer positivity alone.

Run `python3 -B verify_wilson_thermal_spectral_filter.py` in this directory. The replay \(\texttt{verify\_wilson\_thermal\_spectral\_filter.py}\) checks the three prescribed time slices on antiperiodic Wilson matrices with compact link backgrounds. It also checks the scalar high bound and the survival of a rank-two zero-mode minor through the filter.

[spectral]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/separated_gluino_spectrum.md
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md
