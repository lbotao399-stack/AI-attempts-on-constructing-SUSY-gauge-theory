# B02: chart-localization Weyl window in the actual massless AP law

**Result.** On the canonical four-dimensional thermal lattice, in the original normalized massless law \(\nu=p_0\,d\mu_g/Z_0\), the mean count obeys
\[
 {1\over V}\mathbb E_\nu \#\{\sigma(D)\le\eta\}
 \le C\eta^4+C\eta^{-4}{[\log(2+\beta)]^4\over\beta}
\]
in the moderate window \(\beta^{-1/8}\sqrt{\log(2+\beta)}\le\eta\le\eta_0\) at \(\beta=4\log N\), after enlarging constants for bounded sizes. In particular the right hand side is \(O(\eta^4)\) there. For pure powers this allows any exponent \(a<1/8\), compared with \(a<1/16\) from the prior diagonal filter. No deep inverse or full positivity follows.

## Coordinate charts and the true quadratic transport cost

Use overlapping contractible coordinate boxes on the original torus with center spacing comparable to \(L\) and bounded overlap, and a real square partition \(\sum_j\chi_j^2=1\) subordinate to their interiors. Normalized lattice tents give such a partition with
\[
 \sum_j|\chi_j(x)-\chi_j(y)|^2\le C\min(1,d(x,y)^2/L^2).
\]
Choose \(L=\lceil C_0/\eta\rceil\) with \(C_0\) fixed large, and sign-polynomial truncation \(\ell=\lceil C_1\log(2+\beta)\rceil\). Each chart has radius \(O(L+\ell)\), including a halo of width \(O(\ell)\). If \(L\ge\ell\), this is \(O(L)\); otherwise one can take \(L=\lceil C_0/\eta\rceil+\ell\). The slightly simpler statement and quantitative bound below first apply for \(L\ge\ell\). For larger \(\eta\) with \(L<\ell\), use the enlarged radius and the separate estimate recorded below. All charts fit for sufficiently large \(N\) in the stated window. Use the coordinate-ordered tree rooted at the chart center, and remove the original AP seam within the contractible lift using its scalar sign. Neither operation changes the genuine gauge law.

The tree paths to nearest neighbors are joined by width-one ribbons, not area-\(L^2\) surfaces. For a step in direction \(i\), the paths agree through stages \(<i\), the \(i\)-stage differs by its final step (or truncation by one), and for each subsequent coordinate stage the two segments are translated by one \(i\)-step. Commuting that step through each subsequent segment uses exactly its length in elementary plaquettes. Later stages may be positively or negatively oriented. The outgoing gauge-straightened link therefore costs \(O(L)\) actual plaquette factors modulo unitary transports. With the actual plaquette second-moment bound \(C\log(2+\beta)/\beta\) from massless pressure and conjugation-invariant operator norms, Minkowski gives a *single-link* \(L^2(\nu)\) discrepancy \(C L\sqrt{\log(2+\beta)/\beta}\).

Embed a chart in an auxiliary free torus of side comparable to its full chart diameter, with its AP seam outside the local calculation. The patched donor uses actual tree links in the chart halo, arbitrary unitary completion (for example all remaining links free), and the same auxiliary AP signs. Contractions of the common binomial sign polynomial do not require the patch to be admissible. On deterministic right vectors supported in the \(\chi_j\) interior, ordered telescopes of the sign polynomial, squared donor and Wilson hops as in the preceding comparison give
\[
 \| (D_{{\rm patch},\ell}-D_{{\rm free},\ell})f\|_{L^2(\nu)}
 \le C(\ell+1)^{3/2} L\sqrt{\log(2+\beta)/\beta}\|f\|.
\]
The finite-hop free supports stay inside the comparison halo. Here only deterministic chart coordinate basis vectors are used, never correlated actual eigenvectors.

## Absorb the commutator, square only the actual/free comparison

Let \(U=(U_j)_j\) with \(U_j=I_j\chi_j\), where \(I_j\) is tree gauging followed by embedding. This is an isometry despite its gauge dependence. Set \(A=\bigoplus_jD_{{\rm free},j}\), using exact free AP overlaps. The exact comparison on the original Hilbert space has a decomposition
\[
 AU-UD=B+K+J,\qquad
 K_j=(D_{{\rm free},j,\ell}-D_{{\rm patch},j,\ell})I_j\chi_j .
\]
The finite-hop patch agrees with the actual polynomial on a chart-supported input, including its output halo. The commutator term \(B\) is the embedded original polynomial commutator \([D_\ell,\chi_j]\); it is supported in the same padded chart. Both free and original sign tails contribute \(J\) with direct-sum norm at most \(Cq^\ell\), using the square partition on the appropriate side. For the commutator use the infinite-series original \(D\) first: the norm of the direct-sum kernel from \(y\) to \(x\) is bounded by \(C e^{-c d(x,y)}\min(1,d(x,y)/L)\). For this Schur estimate identify the padded chart outputs with their original sites before taking the pointwise \(\ell^2(j)\) norm; chart gauge unitaries do not alter that norm. Schur gives \(C/L\). The direct-sum difference from \(D_\ell\) is bounded by \(2Cq^\ell\): both \(((D-D_\ell)\chi_j)_j\) and \((\chi_j(D-D_\ell))_j\) have that square-partition bound separately. Restricting the resulting commutator to embedded halos cannot increase the norm. Thus \(\|B\|+\|J\|\le\eta/2\), with the constants chosen above.

For every fixed gauge field, the *full* Hilbert-Schmidt norm of each \(K_j\) is computed on the pulled-back chart basis, in which \(I_j\) cancels column by column. Equivalently multiplication by the site gauge is a unitary commuting with \(\chi_j\), so that the random right orientations disappear exactly from this norm. Sum the deterministic column estimate using \(\sum_j\chi_j(x)^2=1\):
\[
 {1\over V}\mathbb E_\nu\|K\|_{\rm HS}^2
 \le C(\ell+1)^3 L^2{\log(2+\beta)\over\beta}.
\]
No estimate on individual actual low eigenvectors or independence between sites or plaquettes is assumed.

Let \(E\) be the original spectral projection of \(|D|\) to \([0,\eta]\), and \(F\) the direct-sum free projection of \(|A|\) to \([0,4\eta]\). For any \(v\in E\), the singular threshold gives
\[
 (4\eta)^2\|(1-F)Uv\|^2\le\|AUv\|^2
 \le \tfrac92\eta^2\|v\|^2+2\|Kv\|^2 .
\]
Taking an orthonormal basis of \(E\), using \({\rm Tr}(FUEU^\dagger)\le{\rm rank}(F)\), and absorbing the \(9/32\) term yields the pointwise estimate
\[
 {\rm rank}(E)\le {32\over23}\left({\rm rank}(F)+{1\over8\eta^2}\|K\|_{\rm HS}^2\right).
\]
The free symbol of the canonical Wilson overlap has just the one physical zero, with linear singular behavior there. Free momentum counting on each auxiliary torus gives \(C[1+(L\eta)^4]\), and the number of charts is at most \(CV/L^4\) when \(L\) denotes the spacing; hence the first term divided by \(V\) is \(C\eta^4\).

For \(L=C_0/\eta<\ell\), enlarge the spacing, support, and full radius to comparable \(L'=\lceil C_0/\eta\rceil+\ell\); the same free term remains \(C\eta^4\). The squared error then carries \(\eta^{-2}(\eta^{-1}+\ell)^2(\ell+1)^3\log(2+\beta)/\beta\). In this upper portion of the window \(\eta\gtrsim1/\ell\), it is \(O(\eta^4)\) for large \(\beta\), since its ratio to \(\eta^4\) is bounded by \(C[\log(2+\beta)]^{12}/\beta\). It also fits the displayed two-term bound after adjusting the constant of \(\eta^4\). For fixed larger \(\eta\), the per-volume spin/color dimension suffices.

Dyadic summation gives the original-law windowed inverse second moment \(V^{-1}\mathbb E_\nu\sum_{\eta_*\le\sigma\le\epsilon}\sigma^{-2}=O(\epsilon^2)\), now with \(\eta_*=\beta^{-1/8}\sqrt{\log(2+\beta)}\). This is still a moderate-window result: it has no statement about the physical absolute inverse or saturation for \(\sigma<\eta_*\), and no B02 or score closure.

The finite algebra replay checked 5,000 signed coordinate-step ribbon reductions and 10,201 nonnegative integer instances of the norm absorption inequality. The claim itself follows from the analytic argument, not the replay.

On the prescribed \(N=32\cdot3^j\) subfamily where the already proved degree-zero massless action-shell estimate supplies the stronger \(O(\beta^{-1})\) mean plaquette bound by translation invariance, exactly the same proof removes the fourth logarithm: the low cut may be \(\beta^{-1/8}[\log(2+\beta)]^{3/8}\). This refinement depends on that pressure supplier, not on extra spectral assumptions.
