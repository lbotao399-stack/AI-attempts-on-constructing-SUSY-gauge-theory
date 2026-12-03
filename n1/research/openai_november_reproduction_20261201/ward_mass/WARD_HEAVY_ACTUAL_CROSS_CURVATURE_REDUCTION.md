# Actual heavy mixed Ward rows as curvature and defect insertions

Use the original AP Wilson–Majorana gauge integral at \(m=-1/2,\ \beta=4\log N\). In the [signed cross contrast](WARD_HEAVY_SIGNED_CROSS_CONTRAST.md), the two moments \(x,y\) are the centered slopes of the mixed identity and mixed \(\gamma_0\) trace readers (with the original clock signs). Keep **both** orders of the mixed source and the original oriented undivided Majorana cofactor. The result below does not prove \(P<0\).

Let \(T_\mu\) be the unitary covariant shifts including the original AP sign; set \(S_\mu=(T_\mu-T_\mu^\dagger)/2\), \(W=\sum_\mu[1-(T_\mu+T_\mu^\dagger)/2]\), \(M=m+W\), \(A=\sum_\mu\gamma_\mu S_\mu\), \(D=M+A\). Put \(Q_0=M^2-\sum_\mu S_\mu^2\), which is scalar in spin. Use the defect-site projection \(P_{\rm bad}\) of the [heavy endpoint reduction](../majorana_elimination/WILSON_HEAVY_DEFECT_ONLY_BORDERED_ENDPOINT.md), with local adjoint chord threshold \(1/240\). Define
\[
R=Q_0+60P_{\rm bad},\qquad K_L=DD^\dagger+60P_{\rm bad},\qquad K_R=D^\dagger D+60P_{\rm bad}.
\]
The [heavy commutator estimate](../majorana_elimination/WILSON_HEAVY_PLAQUETTE_GAP_AND_DEFECT_RANK.md) gives all three \( \succeq 1/8+W\). For \(Q_0\) use exactly its scalar anticommutator terms (no curvature spin terms are needed). For \(DD^\dagger\), the sign of \([W,A]\) is opposite to \(D^\dagger D\), with the same local bound. Thus the three inverses are uniformly exponentially localized: conjugation by a scalar distance weight sufficiently close to one uses the same bounded-range quadratic Wilson operator; the defect potential commutes with the weight.

Write \(K_\alpha=R+V_\alpha\), where
\[
V_L=-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu[S_\mu,S_\nu]-[W,A],
\qquad V_R=-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu[S_\mu,S_\nu]+[W,A].
\]
Each term contains an elementary adjoint plaquette commutator, since signed shifts in distinct directions fail to commute exactly by such a plaquette, with parallel transport. At nonsingular fields the two exact physical inverse representations are
\[
D^{-1}=D^\dagger K_L^{-1}+\mathcal D_L
       =K_R^{-1}D^\dagger+\mathcal D_R,
\]
where each \(\mathcal D_\alpha\) is the defect Schur term from
\[
( K_\alpha-60JJ^\dagger)^{-1}-K_\alpha^{-1}
=60K_\alpha^{-1}J(1-60J^\dagger K_\alpha^{-1}J)^{-1}J^\dagger K_\alpha^{-1};
\]
\(J\) is inclusion of the bad space. Retain the original oriented \(p=\operatorname{Pf}(CD)/\operatorname{Pf}C\). Products \(p\mathcal D_\alpha\) extend through singular fields **by subtraction of the regular term from the actual polynomial cofactor**, not by separately evaluating either singular inverse. No Pfaffian phase is recovered from a positive square. The finite-rank term can alternatively be organized by the original charge-skew endpoint border.

## Four Clifford sectors and a regular curvature expansion

Let \(E_i=F^{\rm cl}_{0i}\), \(B_{jk}=F^{\rm cl}_{jk}\), \(j<k\), in the original color frame, and write the spin blades \(e_i=\gamma_0\gamma_i\), \(b_{jk}=\gamma_j\gamma_k\). The original coherent adjoints are \(\bar e_i=e_i,\bar b_{jk}=-b_{jk}\) for \(\bar K=\gamma_0 K^\dagger\gamma_0\). Cyclic spin traces yield:
- Identity reader, electric sink/magnetic source: \(-b_{jk}e_i\). Magnetic sink/electric source: \(e_i b_{jk}\). With \(i=j\) or \(k\) these select the temporal-spatial bivector with the other index; with \(i,j,k\) distinct they select the pseudoscalar.
- \(\gamma_0\) reader, electric sink/magnetic source: \(-b_{jk}\gamma_0e_i=-\gamma_j\gamma_k\gamma_i\). Magnetic sink/electric source: \(e_i\gamma_0 b_{jk}=-\gamma_i\gamma_j\gamma_k\). For \(i=j\) the first is \(+\gamma_k\), and for \(i=k\) it is \(-\gamma_j\); the reversed order has opposite signs in overlap. In the disjoint case these are spatial trivectors.

These statements concern spin only and do not commute color matrices or change either AP orientation. Both readers annihilate the pure scalar and pure temporal-vector sectors on every gauge field. The \(1,\gamma_0\) leading heavy AP pole alone cannot supply the cross term, irrespective of its color matrix. The identity reader annihilates all of \(D^\dagger R^{-1}\) (or \(R^{-1}D^\dagger\)). The rest includes an explicit curvature by the exact resolvent identity. More precisely,
\[
K_\alpha^{-1}
=R^{-1}-R^{-1}V_\alpha R^{-1}
 +R^{-1}V_\alpha R^{-1}V_\alpha K_\alpha^{-1}.
\]
In the identity reader, disjoint indices require at least **two** explicit curvature insertions since Clifford degree cannot reach four in the middle term. For overlap the degree \((0,\ell)\) first-order coefficient in \(D^\dagger K_L^{-1}\) is
\[
\left[M R^{-1}[S_0,S_\ell]-S_0 R^{-1}[W,S_\ell]+S_\ell R^{-1}[W,S_0]\right]R^{-1}.
\]
The \(\gamma_0\)-reader disjoint first-order term uses one spatial-vector part of \(D^\dagger\) and the spatial commutator \([S_j,S_k]\) with distinct spatial indices; the grade-one part of \(V_\alpha\) cannot yield that trivector in one curvature.

## Exact elimination of the bare spatial-vector term

Only the overlap in the \(\gamma_0\) reader appears to have a zero-curvature term. In the EB order use \(D^\dagger R^{-1}\) (use \(K_L\) in its remainder), and in BE order use \(R^{-1}D^\dagger\) (use \(K_R\)). Spatial translation averaging of the original signed row permits the summed zero-momentum slice fields at both ends, with original normalization. In EB, spatial summation by parts moves the skew \(S_\ell\) to the electric sink. In BE the same derivative already acts on the electric source. The Clifford signs above and the minus sign of \(D^\dagger=M-A\) give for each \(j<k\), up to the shared spin trace normalization, the sum
\[
 \langle (S_k E_j-S_j E_k)_h,R^{-1}B_{jk,q}\rangle
 +\langle B_{jk,h},R^{-1}(S_k E_j-S_j E_k)_q\rangle ,
 \qquad h=q+k_{\rm lag}.
\]

For the original centered clover, the following uniform nonlinear Bianchi estimate holds for all fields:
\[
 \mathcal B_{0jk}(x)= S_0 B_{jk}(x)+S_k E_j(x)-S_j E_k(x),\qquad
 |\mathcal B_{0jk}(x)|\le C\!\sum_{p\ {\rm in\ a\ fixed\ local\ box}} D_p ,
\quad D_p=1-\tfrac12\operatorname{Tr}U_p .
\]
Here on gauge fields \(S_0\) is periodic; AP is used only for their lifted slice embeddings. To prove the bound, choose an ordered-tree gauge in a fixed contractible box containing the centered differences and all their clover leaves. Each gauge-fixed link chord is bounded by a fixed sum of fundamental plaquette chords in this box, by the finite rectangle/path-interchange identity. A unit quaternion has real part \(1-\tfrac12|q-1|^2\), so a product of the finitely many local links can be expanded as the linear sum of its imaginary link vectors, with error \(C\sum|q-1|^2\). Inverting an oriented link reverses the sign of its imaginary part exactly. Covariant transport of a clover differs from the ordinary shift by an error \(C|q-1|\cdot |F^{\rm cl}|\) of the same quadratic order. Linearized clover on ordinary commuting shifts is exactly
\[
 F^{\rm lin}_{\mu\nu}(x)
 =S^{\rm free}_\mu a^{\rm avg}_\nu(x)-S^{\rm free}_\nu a^{\rm avg}_\mu(x),
 \qquad a^{\rm avg}_\nu=(1+(T_\nu^{\rm free})^{-1})a_\nu/2,
\]
by the four-leaf average of the forward lattice curl. The linear Bianchi sum is zero. A finite Cauchy bound converts squared link chords into \(C\sum_p D_p\). This proof needs no good-angle event and is covariant back in the original frame.

Use this identity in both terms. The resulting two temporal differences cancel **up to a commutator**, without replacing them by the physical centered derivative of the magnetic reader. Explicitly write \(b_r\) for the magnetic color vector supported on slice \(r\bmod N\) extended by \(b_{r+N}=-b_r\), and \(T=T_0\) with the original AP seam. The lifted covariant clover derivative is \(d_r=(T b_{r+1}-T^\dagger b_{r-1})/2\): signs from AP and the lifted slice vectors cancel to give the periodic local Bianchi derivative in its own lift. Average over all translated origins \(q\). This is exactly the original signed row after moving the AP seam by scalar unitary transport. The scalar site signs restoring a translated seam act by congruence on the charge-skew matrix; their determinant is (+1) because each site has twelve spin/color components. Thus the physical Pfaffian orientation is unchanged and the wrapped odd insertions carry their AP lift signs. For each fixed lag,
\[
\begin{aligned}
&\sum_{q=0}^{N-1}\left[
 \langle d_{q+k_{\rm lag}},R^{-1}b_q\rangle+
 \langle b_{q+k_{\rm lag}},R^{-1}d_q\rangle\right]\\
&=\frac12\sum_{q=0}^{N-1}\left[
 \langle b_{q+k_{\rm lag}},[T^\dagger,R^{-1}]b_{q-1}\rangle-
 \langle b_{q+k_{\rm lag}},[T,R^{-1}]b_{q+1}\rangle\right].
\end{aligned}
\]
To see this, move the shifts from the left vector to the operator and reindex \(q\) by one. Every summand is periodic in \(q\) since it contains two AP-lifted vectors. The identity holds even for a nonsymmetric test kernel \(R^{-1}\). The inverse commutator is \([T,R^{-1}]=-R^{-1}[T,R]R^{-1}\). Every term in \([T,Q_0]\) contains a mixed-direction **electric** plaquette commutator: apply Leibniz to \(M^2\) and \(S_\mu^2\), and the same-direction shifts commute exactly. The remaining \([T,P_{\rm bad}]\) is supported only on links crossing the defect-site projection. The description with \(T^\dagger\) is identical.

Thus the **sum of both coherent EB orders** for both mixed readers, prior to any determinant, has only regular curvature insertions, local quadratic Bianchi defects, stabilizer-boundary terms and exact physical defect-Schur terms. In particular all zero-curvature spatial-vector contributions cancel from the original spatially and temporally translation-averaged mixed \(\gamma_0\) reading. This is an operator/mark reduction in the original full ensemble, not a diagonal envelope or a restricted exterior experiment. Centered slopes at the original clock follow by taking the same adjacent-lag linear combination. It does not assert that the defect terms, the signed full curvature contribution or the mixed kernel is small relative to the actual physical \(D\).

A basic absolute comparison is available for all regular curvature and Bianchi terms from the exponential locality of \(R^{-1},K_\alpha^{-1}\). For example a single explicit \(V\)-kernel between two regular inverses has bound \(C\sum_z e^{-c(d(x,z)+d(z,y))}\epsilon_{\rm loc}(z)\); deflate \(c\) to absorb polynomial volume growth in this convolution, uniformly in \(N\). Products with further localized factors are treated identically. The actual curvature factors and the projection boundary are local, uniformly bounded, and the latter vanishes if all nearby plaquette chords are below threshold. In the normalized absolute Pfaffian law, the original pressure bound gives \(\mathbb E D_p=O(\beta^{-1})\) on each fixed plaquette orientation, and \(|E_i|^2,|B_{jk}|^2\) are bounded by constants times local sums of \(D_p\). Consequently any regular curvature term with E/B endpoints has absolute expectation bounded by \(C\beta^{-1}\) times its localized spatial-sum/time envelope, using Cauchy on the two endpoints and the uniform bound on the extra insertion. Bianchi terms cost \(O(\beta^{-1})\) already from the quadratic local defect. Converting this to signed-vacuum units multiplies by \(Z_{\rm abs}/Z_N\), and neither this factor nor the ratio of the absolute envelope to the physical complete-current gap scale may be discarded. This comparison does not cover the physical defect Schur term. The missing result is still a *signed* normalized bound on these actual marks sufficient to pay the affine \(k_s\) contrast.

Exact independent arithmetic replay covered 72 Clifford trace/projection controls and 270 AP-lifted reindex/commutator controls and 20,592 exact four-leaf/linear Bianchi checks (odd/even lengths, nonconstant link signs and arbitrary noncommuting kernel).


[Exact Clifford and AP replay](check_heavy_actual_cross_curvature.mjs) and an [independent AP integer check](verify_heavy_cross_ap_reindex.py) (1,200 fixtures) accompany the reduction.
