# Genuine N36 magnetic support and the first electric–magnetic bridge

Use \(N=36,m=-1/2\), periodic gauge links and ordinary AP fermions, and the fixed source base \(0\). Keep the two temporal links \(A:35\to0\) and \(B:11\to12\) at spatial origin from the complete electric fixture, with angles \(a,b\) and axes \(n_A=e_1,n_B=e_2\) in **color** space. Add a forward **spatial direction one** link \(C\) based at \((0,2\hat e_1)\) and a spatial direction-one link \(D\) at \((h,2\hat e_1)\), \(h=11\) or \(13\) in separate fields. Both use axis \(n_C=n_D=e_3\), angles \(c,d\), for the magnetic test. The spatial offset two means no temporal-link plaquette from the origin shares \(C\) or \(D\). Spin uses the original explicit projected bilinear convention \(P_\sigma=(I+\sigma\gamma_0)/2\), \(\Gamma^E_j=\gamma_0\gamma_j,\ \Gamma^B_j=\gamma_1\gamma_j\), with the dagger on the source. This is a complete **fixed-field clover bilinear** or the stated restricted conditional integral, not an unrestricted Ward determinant or a claim about the score.

## Literal magnetic source and its leading \(BB\) coefficient

For either spatial link let \(r\) be its time, \(\delta\) its angle and \(n\) its color axis. In each \(1j\) plane \(j=2,3\), the two oriented elementary faces on its transverse sides have opposite skew parts. After all four leaves and their gauge parallel transports (products of the link and identities, fixing its skew axis), the actual magnetic profile is
\[
 F_{1j}^B(r,\mathbf x)
 =\frac{\sin\delta}{4}n\,
 (\delta_{x_1,2}+\delta_{x_1,3})
 (\delta_{x_j,+1}-\delta_{x_j,-1})
 \prod_{k\notin\{1,j\}}\delta_{x_k,0}.
\]
The magnetic support is only the specified time. The electric incoming/future faces of this *spatial* link cancel at its own time base: the past uses \(q\), the future its inverse (with the same corresponding orientation at incoming and outgoing spatial vertices). Its electric marks at the neighboring times need not vanish, and must be included in any eventual complete centered-current calculation. The disjoint plaquette support makes the temporal \(A,B\) clovers unchanged; their axes are transported within each exact leaf as before. The Wilson AP minus sign is used on fermion seam hops only.

Take both spatial sums; the free leading \(cd\) coefficient of the \(BB\) row is
\[
 {\cal B}_\sigma(h)=\frac1{2N^4}
 \sum_p |1+e^{ip_1}|^2(\sin^2p_2+\sin^2p_3)
 \frac{(m+W)\cos(hp_0)+\sigma\sin p_0\sin(hp_0)}{(m+W)^2+\sum_\mu\sin^2p_\mu}.
\]
The factor \(1/2\) is the two projected spin traces, two signed spatial Fourier dipoles and both leaf factors \(1/4\); the independent \(j=2,3\) off-plane cross traces vanish by the Clifford algebra. The common translation by \(2\hat e_1\) drops out. This leading term is for aligned axes; independently averaging magnetic axes at the two links would kill the bare \(n_C\cdot n_D\) factor and does **not** certify the same leading integral. The genuine fixed-origin other shifted clock has no magnetic reader for this single choice of \(D\).

## Actual nonflat \(E_A\to B_D\) coefficient

The unshifted flat coefficient vanishes even if the two axes are not orthogonal: the full electric source spatial symbol is \(\gamma_0 L\), \(L=\sum_i\sin p_i\gamma_i\); multiplying the flat inverse symbol by \((\gamma_0L)^\dagger\) gives only \(\gamma_0L,L,\gamma_0\), whose traces with a spatial bivector and \(P_\sigma\) are zero. A single inverse perturbation in either of its own links \(A,D\) is also zero at all strengths, since it annihilates the matching source or reader color. The other *temporal* bridge \(B\) alone cannot help even in the orthogonal-axis example: with the full signed dipoles on the common temporal endpoint column the \(E\) end is proportional to \(\gamma_0\) and the \(B\) end to \(\gamma_1\). Every same-column AP free block and temporal Wilson projector commutes with \(\gamma_0\); one external \(\gamma_1\) therefore makes the projected trace zero. A spatial bridge \(C\) alone also annihilates the reader's chosen color \(n_D=n_C\).

The first unequivocally nonzero mixed monomial with \(C,B\) set to zero is \(a^2d^2\), or that same monomial in the four-variable expansion. It has ordered inverse perturbations \(G\delta D_A G\delta D_D G\): the reverse order is zero, and in general \(n_D^\mathsf T L_A L_D n_A=1-(n_A\cdot n_D)^2\). Here \(L_\nu v=n_\nu\times v\). The result can be computed in the two-dimensional Clifford pair \(\gamma_0,\gamma_1\) (with multiplicity two for the four-spin trace).

Write the genuine axial AP inverse as \(G(u,r\hat e_1)=A_r(u)I+B_r(u)\gamma_0+C_r(u)\gamma_1\), obtained by the free \(36^4\) Fourier sum. Define \(C_T(u,r)\) by the genuine \(\gamma_j\) coefficient of \(G(u,r\hat e_1+e_j)\) for \(j=2,3\); its numerator in the real Fourier sum is \(\sin^2 p_j\cos(rp_1)\cos(up_0)\). The fully signed magnetic reader from its two spatial columns contracts onto the temporal active column as
\[
 {\cal L}(u,\ell)=4[C_T(u,\ell)+C_T(u,\ell+1)]\gamma_1,\qquad \ell=2.
\]
On the source side, the electric clover dipole reaching a spatial endpoint \(r\hat e_1\) is
\[
 {\cal R}(u,r)=(\Delta C_r-4C_T(u,r))\gamma_0
                          -\Delta B_r\,\gamma_1-\Delta A_r\,\gamma_0\gamma_1,
\quad \Delta X_r=X_{r-1}(u)-X_{r+1}(u).
\]
These expressions include every \(j=1,2,3\) electric plane and \(j=2,3\) magnetic plane; leaf factors \(1/4\) are still external. In particular the off-column \(A,B,C\) terms in the electric source cannot be replaced by the common-column \(\gamma_0\) simplification once a spatial hop intervenes.

Let the two ordered seam options \((A_L,A_R,s)=(0,35,+1),(35,0,-1)\) select \(P_{0,s}=(I+s\gamma_0)/2\). Let the spatial options \((D_L,D_R,t)=(3,2,+1),(2,3,-1)\) select \(P_{1,t}=(I+t\gamma_1)/2\). These signs use the forward Wilson minus and the adjoint transpose sign on the reverse hop; the extra AP sign is factored out below. The unnormalized coefficient (for perpendicular axes) is
\[
 {\cal E\!B}_\sigma(h)
 =-\frac14\operatorname{tr}_{4} P_\sigma
 \sum_{s,t} st\,{\cal L}(h-A_L,2)P_{0,s}
                  G(A_R-h,-D_L\hat e_1) P_{1,t}{\cal R}(h,D_R).
\]
The factor \(-1/4\) comes from two adjoint generator factors 2, two leaf factors \(1/4\), and the seam sign. All propagator arguments are folded with the actual antiperiodicity, keeping both thermal orientations in the Fourier inverse. The formula does not assert that other monomials involving \(B,C\) vanish.

## Actual \(36^4\) outward values

Multiply by \(36^{-3}\) for the usual normalized bilateral read. The numbers below approximate exact directed interval outputs at integer scale \(10^{48}\).

| Reader magnetic time | \(BB\) \(\sigma=+\) | \(BB\) \(\sigma=-\) | \(E_A\to B_D\) \(\sigma=+\) | \(E_A\to B_D\) \(\sigma=-\) |
|---|---:|---:|---:|---:|
| 11 | \(+1.6248056615562430\,10^{-6}\) | \(-2.5589241285808117\,10^{-6}\) | \(-2.75795939375142419\,10^{-19}\) | \(-9.69220599576146629\,10^{-19}\) |
| 13 | \(+2.3916421952052940\,10^{-7}\) | \(-4.4054518677438407\,10^{-7}\) | \(-1.77308527663298532\,10^{-21}\) | \(-7.51625822070713996\,10^{-21}\) |

The independent published \(BB\) donor at lag 12 is also exactly reproduced in outward intervals (restore \((40/401)^2/36^3\)); the \(11,13\) values are new same-geometry leading evaluations, in two different fixed exterior fields rather than the three clocks of one field. All displayed \(EB\) magnitudes are certified above \(10^{-21}\).

## Finite two-link angular conditional check for the \(EB\) signs

In the actual \(A,D\)-only subfamily on these frozen fields, use \(0<a,d\le10^{-26}\), not just a formal equal-angle limit. In the inverse expansion the first and last active perturbations must be \(A\) on the reader side and \(D\) on the source side, respectively, by neutrality. The low terms discussed above vanish exactly. For \(S=a+d\le1/8\), \(\|G\|\le2,\|\delta D_\nu\|\le2\epsilon_\nu,\|\delta D_\nu-\epsilon_\nu\delta D_\nu'\|\le2\epsilon_\nu^2\) imply that the two-correction error is bounded by \(32adS\), and all higher terms together by \(256adS\) before projected source contraction. The latter follows by the geometric norm bound on the internal arbitrary extra hops, while preserving the forced outer \(A,D\) factors. The normalized source maps after stripping \(\sin a,\sin d\) have norms at most one, and \(P_\sigma\) trace two. Thus the unnormalized divided read is
\[
 \sin a\,\sin d\,ad\,\left[{\cal E\!B}_\sigma(h)(1-(n_A\cdot n_D)^2)+r\right],
 \qquad |r|\le1000S .
\]
Restoring the original oriented \(p/p_{\rm flat}\), the combined finite-rank update of at most 48 endpoint degrees and same Neumann bound give \(1/2\le p/p_{\rm flat}\le2\) on the small caps (use the trace-log series for the determinant square and the positive branch at flat).

For the actual pure Wilson conditional law, these two links share no plaquette; all exterior links are identity, and the direction variables of both links are independent uniform \(S^2\) at each fixed pair of radii. Hence the factor \(1-(n_A\cdot n_D)^2\) has mean \(2/3\). With the signed vacuum restored, the averaged bracket has negative leading magnitude at least \(|{\cal E\!B}_\sigma|/3\), whereas the absolute correction is at most \(2000S\le4\cdot10^{-23}\). Both projections therefore remain strictly negative for this genuine angular/radial conditional integral over an extremely small but positive-radius cap, even after dividing by its positive restricted signed vacuum. No claim extends this cap estimate to the physical full-radius one-link law or the unrestricted exterior or current normalization. The combined four-active-link full \(S_0,T_0\) centered regression still needs all \(EE,BB,BE,EB\) terms with their interacting signs and both independent histories.

The standalone verifier uses exact fixed-point intervals, Machin/trig tail control, the actual AP mesh, orientation-sensitive two-by-two spin products and the independent lag-12 magnetic archive check. It makes no claim about a finite nonzero unrestricted Ward numerator.
