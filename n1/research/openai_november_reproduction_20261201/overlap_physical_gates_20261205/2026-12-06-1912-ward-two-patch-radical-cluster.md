# Native two-patch marked Ward factorization with isolated radicals

Fix finite link patches \(S_1,S_2\) at distance \(d\) on a flat identity AP exterior, with no common plaquette and both isolated/joint histories admitted. Use physical mass \(0\le m\le c/N\). All degrees and supports of the original exterior sources below are fixed and assigned entirely to one patch; include the literal unfiltered off-Weyl link derivative if its endpoints are in that neighborhood. No cross-patch transports, double-soft filtered derivative, or source normalization substitutions are asserted.

Write \(A_0=C D_{m,0}\), \(W_i(x)=e^{-a\,d(x,S_i)}I\), enlarging each set to include its marked sites. Put \(L_i\) for the skew perturbation of the isolated patch with its local source parameters included, \(A_i=A_0+W_iL_iW_i\). The source-free overlap difference and literal link derivative have bilateral endpoint resolvent exponential bounds, so \(L_i\) and its first mass derivative are uniformly bounded on the unit auxiliary source polydisc. To extract a site exterior monomial of even degree \(2r_i\), pair its fixed legs into \(r_i\) disjoint skew rank-two updates, each with its own source variable; keep exact Grassmann order by including its known permutation sign. A literal link-kinetic insertion is one additional auxiliary skew update. More general finite projections are bounded termwise keeping their original coefficients.

Set \(G_{ij}=W_iA_0^{-1}W_j\). The normalized oriented additive two-patch Pfaffian is the Pfaffian of \(\begin{psmallmatrix}G&I\\-I&L\end{psmallmatrix}\), divided by its constant unit sign at \(L=0\), with \(L=\operatorname{diag}(L_1,L_2)\). Its square is \(\det(I+GL)\). This follows by the skew Schur identity as a polynomial identity, including singular histories. The fixed free massive AP inverse satisfies
\[
 \|G_{ii}\|_1\le C,\quad \|\partial_mG_{ii}\|_1\le C,\quad
 \|G_{12}\|_1+\|G_{21}\|_1\le C(1+d)^{-3}.
\]
For the first two estimates use the Fourier averages of \(h^{-1/2}, h^{-1}\) in 4D, respectively, then sum the exponential weights. For the third, the actual free massive inverse symbol on a shell \(q\gtrsim1/N\) has derivatives of order \(j\) bounded by \(C_j q^{-1-j}\): use the overlap circle \(|D_m|^2\ge h\asymp|p|^2\) and differentiate inverse products. Smooth dyadic localization plus finite periodic summation by parts gives the shell kernel \(C_\ell q^3(1+q\,d(x,y))^{-\ell}\) for \(\ell>4\); the \(O(1)\) lowest AP frequencies themselves give \(C N^{-3}\). Sum shells, then sum the exponential weights. This derivation does not require any interacting Dirac gap.

Multiply both cross blocks of \(G\) by \(t\). Congruence changing sign on both copies of patch 2 has determinant \(+1\), so the normalized Pf polynomial is even in \(t\). On \(|t|\le c(1+d)^3\) its absolute value is bounded uniformly by \(\exp(\|GL\|_1/2)\); \(t=0\) gives the product of the exact isolated normalized Pfaffians with their ordered source coefficients. Cauchy for the even coefficients in \(t\), then separately in each local source variable, proves
\[
 \left| \frac{M_{12}}{p_{m,0}}-
 \frac{M_1}{p_{m,0}}\frac{M_2}{p_{m,0}} \right|
 \le C_J[(1+d)^{-6}+e^{-c d}]
\]
for the original raw marked coefficient \(M_{12}\), with no comparison margins and through isolated Pfaffian zeros. The stated sign uses the product of even exterior words in the original declared order. To restore the actual nonadditive \(D_{12}\), apply the exact endpoint sign-resolvent inclusion–exclusion; each mixed term has both original link supports joined by a uniformly gapped Wilson resolvent. Its trace norm after \(A_0^{-1}\) is \(O(e^{-cd})\), using the free AP uniform \(\ell^1\to\ell^2\) bound. The difference between the true literal derivative at patch 1 and its isolated derivative likewise has at least one Wilson resolvent joining the kinetic-link support to patch 2 (apply resolvent difference to either endpoint factor in the differentiated sign integral), so it has the same estimate. Original source coefficients must be local to their assigned patch or have the same verified exponentially small change. Add the resulting relative error as an auxiliary skew interpolation; on a complex circle of radius \(e^{c'd}\) for sufficiently small \(c'>0\) the normalized determinant remains bounded in trace norm. Cauchy gives the asserted exponential absolute Pf error before coefficient extraction. None of these Pf arguments treats an absolute value as holomorphic.

## Stronger vacuum bound on two individually singular patches

Suppose both isolated massless patches have \(h_i\ge4\) kernel dimensions, including opposite native index four. At zero mass and no cross blocks, the doubled skew matrix is a direct sum with isolated radical dimensions \(h_i\): solve its block kernel equations, or use invertibility of the free \(A_0\) and the Schur equivalence. In the additive massive case interpolate diagonal changes of \(G_{ii}\) and \(L_i\) by separate \(\lambda_i\), and the actual massive cross blocks \(G_{12},G_{21}\) by \(t\). The former changes have trace/operator norm at most \(Cm\) by the free first derivative and native affine mass; the latter at most \(C(1+d)^{-3}\). The normalized polynomial is uniformly bounded at radii of order \(1/m,1/m,(1+d)^3\) (use the determinant bound; \(m=0\) by continuity). In a fixed radical/complement basis for each zero-mass isolated skew matrix, an unperturbed matrix entry cannot saturate any of its radical legs. A Pf monomial \(\lambda_1^a\lambda_2^b t^k\) has at most \(2a+k\) usable legs in radical 1 and \(2b+k\) in radical 2. Hence both must be at least four, and \(k\) is even by the block sign congruence. The Taylor sum at \((1,1,1)\) now gives the cutoff-uniform vacuum upper envelope
\[
0\le p_{m,12}/p_{m,0}
\le C[ m^4+m^2(1+d)^{-6}+(1+d)^{-12}+e^{-cd} ].
\]
Indeed \(k=0\) requires \(a,b\ge2\); \(k=2\) needs \(a,b\ge1\); \(k\ge4\) gives the last polynomial power. The exponential term is the same actual Wilson interaction correction. This does not assert lifting or a spectral lower bound for an opposite-index neutral pair. For marked coefficients analogous sufficient vanishing tests subtract at most \(2r_i\) supplied patch-local exterior legs (including the derivative if present); the sharper isolated chirality rule can still be used for the \(t=0\) coefficient separately.

## Literal conditional integration, not a signed Ward denominator

The original affected-collar Haar–Wilson measure factors between patches because no plaquette is shared. Its true positive unmarked massive Pf normalizer is at least \(p_{m,0}\exp[-C_S\log(2+\beta)]\) using the common small-link balls about identity by trace-norm Pf comparison and Gaussian-scale Haar cost. On a product sector with isolated \(|\operatorname{ind}D_i|\ge j_i\), actual total Wilson action is \(S_1+S_2\ge c(j_1+j_2)\) by the established local index/action bound, even when the combined index is zero. Therefore for each pair of fixed local marks whose isolated chirality rule gives exponents \(a_i\) as in the previous native patch proof,
\[
 \frac{\int_{\mathrm{sector}} |M_{12}|\,d\nu_\beta}{\int p_{m,12}\,d\nu_\beta}
 \le C_J(2+\beta)^{C_S}e^{-c\beta(j_1+j_2)}
 \big[m^{\min(a_1,2)+\min(a_2,2)}+(1+d)^{-6}+e^{-cd}\big].
\]
The analogous vacuum sector estimate uses the sharper bracket above when both isolated nullities are at least four. These are genuine finite-patch absolute envelopes in the actual conditional gauge law, with the original undivided local marks. They do not replace the signed Ward denominator, do not cover arbitrary rough exterior/position-growing sources, and do not close an ambient gate or change the score.
