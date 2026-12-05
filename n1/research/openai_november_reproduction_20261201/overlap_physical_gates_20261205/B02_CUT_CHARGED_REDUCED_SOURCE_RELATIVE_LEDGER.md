# Actual cut insertion: relative reduced chiral coefficient and distant source visibility

Keep the original normalized bare massless AP overlap measure at \(\beta=4\log N\) and the one-cut finite-support index insertion of the preceding packet. The incoming \(D\) is invertible, \(p_0=\operatorname{Pf}(CD)=|\det D|^{1/2}\). The outgoing \(D'\) is admitted but is **not** divided by its massless vacuum density. Let \(P\) be the actual chiral projection of selected original positive-half \(Q_b\) rows, supported inside the half; these transports and \(P\) are unchanged by the cut-link modification. The same result applies to other original compatible orthogonal chiral source projections with this support invariance. Let \(F_4'\) be the original centered degree-four coefficient with its physical mean factor omitted until displayed. On an outgoing index-\(4\) history with \(d=\dim\ker D'=4\), its exact raw value is
\[
 F_4'=|\det{}'D'|^{1/2}\sqrt{\det_{\ker D'}(\Pi_K P\Pi_K)} .
\]
The positive square root and coefficient equality are the accepted original chiral source identity; \(K=\ker D'\) here denotes the subspace, and \(\Pi_K\) its orthogonal projection. On \(d>4\) the degree-four coefficient is zero. Distinct chirality can be treated by choosing the opposite charge. This note is one-sided; no outgoing reduced Pfaffian lower bound is assumed.

## 1. Exact Gram cancellation in the true incoming metric

Put \(B=|D|^{-1/2}\), \(U=BDB\) (unitary by normality), \(\Delta=D'-D\), \(L=B\Delta B\), and \(M=BD'B=U+L\). Since \(D'\) is normal, both the right and left kernel of \(M\) are the same subspace \(E=B^{-1}K\). In particular its orthogonal complement is reducing. For an isometric column frame \(Z\) of \(K\), set \(G=Z^\dagger |D|Z\). Then \(W=B^{-1}ZG^{-1/2}\) is an isometric frame of \(E\). On lifting \(D'\) by \(t\Pi_K\) and conjugating by \(B\), the leading \(t^4\) coefficient of the absolute determinant gives
\[
 \frac{|\det{}'D'|}{|\det D|}
 =\frac{|\det{}'M|}{\det G}.
\]
Indeed \(W^\dagger BZ=G^{-1/2}\); in the \(E\oplus E^\perp\) basis the leading coefficient is \(\det(W^\dagger B\Pi_K B W)\det(M|_{E^\perp})\) before absolute values. It follows that the desired physical weighted cofactor cancels the Gram denominator exactly:
\[
 \frac{F_4'}{p_0}
 =|\det{}'M|^{1/2}\sqrt{\det(W^\dagger B P B W)}.
\]
No lower bound on the \(d+1\)-st outgoing singular value, or on the unweighted Gram \(G\), occurs. The second factor is the four-dimensional volume of \(P^{1/2}BW\). Since \(MW=0\), \(W=-U^\dagger LW\), and \(BU^\dagger B=D^{-1}\). Thus
\[
 \frac{F_4'}{p_0}\le
       \prod_j(1+s_j(L))^{1/2}
       \|P^{1/2}D^{-1}\Delta B\|^4.
\]
Here \(s_j\) are decreasing singular values; \(s_j(U+L)\le 1+s_j(L)\) by singular-value perturbation by a contraction, so the bounded product also bounds the product excluding the zero directions. This estimate bounds the actual relative source, not an artificially positive outgoing vacuum.

## 2. Exponential spatial localization gives a logarithmic relative determinant budget

For the actual fixed-size set \(S\) of endpoints of changed cut links, the Wilson resolvent difference and its gap give
\(\|\Delta(x,y)\|\le C_R \exp[-c(d(x,S)+d(y,S))]\).
One proves this by writing the sign difference on a common contour of the two gapped Wilson matrices, with the changed stencil between the two resolvents, and conjugating each finite stencil by a small exponential graph-distance weight. Constants may depend on this fixed finite patch and are uniform in either exterior, in the AP seam, and in the cutoff. Choose \(0<\kappa<c/2\), let \(J_S\) be multiplication by \(e^{-\kappa d(x,S)}\), and set
\[
 X=\|B J_S\|,\qquad Y=\|P^{1/2}D^{-1}J_S\|.
\]
Then \(\Delta=J_S K_\Delta J_S\); the remainder \(K_\Delta\) has a uniformly summable two-sided exponential envelope. Compress it to the sites within distance \(r\) of \(S\): rank is at most \(C_R(1+r)^4\) and operator error at most \(C_R e^{-c_R r}\), by summing its kernel. Therefore
\[
 s_j(L)\le C_R X^2 e^{-c_R j^{1/4}},\qquad
 \|P^{1/2}D^{-1}\Delta B\|\le C_R X Y .
\]
Constants can absorb small indices and finite patch overlap. Sum \(\log(1+C_R X^2e^{-c_Rj^{1/4}})\), splitting at \(j\asymp[1+\log(2+X)]^4\); the remainder is bounded by the corresponding exponential tail integral. The resulting true relative estimate is
\[
 \boxed{\frac{F_4'}{p_0}
 \le C_R (XY)^4
        \exp\!\big[C_R(1+\log(2+X))^5\big].}
\]
In particular only a subpolynomial cutoff determinant loss remains if \(X\) grows at most like a fixed power of \(\beta\). Both prices refer to the **same incoming massless history and actual half source**. Relative normalization, not ambient estimates for \(X,Y\), is established here.

## 3. Original gauge integration on the actual insertion image

The local cut pattern can be inserted by conditional Haar-preserving link multiplication, not just overwriting. In the fixed buffer choose a rooted tree avoiding the marked links, joining the two sides by one unchanged temporal edge outside the marked patch. Gauge frames depend only on the unchanged links. In those frames left-multiply each marked link by the fixed wound value, then undo the frames. Conditional on all unchanged links this is a bijective product of left translates (possibly with fixed conjugations when expressed in the original frames); hence it preserves product Haar. On the locally weak buffer where the incoming tree-gauge links are sufficiently close to identity, the outgoing collar is strict on all touched faces, the changed original index is \(+4\), and the gauge weight ratio is bounded above by \(C_R e^{-a_R\beta}\). Indeed the pure reference charged cut template has a fixed strictly positive Wilson cost, and the actual Wilson cost and touched collar factors are continuous in the finitely many buffer variables. Untouched factors cancel. For an arbitrarily large but then fixed patch radius \(R\) the reference cost grows linearly in \(R\): for a fixed smooth nonconstant degree-one \(g\) on the unit ball, the lattice cut links are \(g(x/R)\), and
\[
 E_{\rm wound}
 =\sum_{x,i}\tfrac12\|1-g(x/R)g((x+\hat i)/R)^{-1}\|^2
 = c_g R+o(R),\qquad c_g>0.
\]
This follows from uniform first derivative difference quotients and three-dimensional Riemann sums. One may choose \(a_R\) below this fixed cost and maintain a small positive margin; cut support and buffer remain independent of \(N\).

For any measurable subset \(\mathcal E\) of the admitted weak incoming buffer with invertible \(D\), and the above exact Haar-preserving map \(\mathscr I_R\), the **original normalized** raw source contribution on its image obeys
\[
 \frac{1}{Z_0}\int_{\mathscr I_R(\mathcal E)}
       \xi_b^2 F_4'(U')\,d\mu_g(U')
 \le C_R \xi_b^2 e^{-a_R\beta}
       \mathbb E_{\nu_0}\!\left[
        \mathbf1_{\mathcal E}(XY)^4
                  e^{C_R(1+\log(2+X))^5}\right].
\]
Here \(\xi_b\) is the actual chosen original pair strength (for example \(2/(b+1)\) in the full terminal contact-subtracted convention; use the corresponding known physical mean factor for the exact source chart). This comparison is genuine incoming **vacuum** after change of variables, but the left side is the actual outgoing source pressure, never the outgoing zero vacuum. On the subset \(X\le\beta^{p}\), \(Y\le N^{q}\) for fixed nonnegative \(p,q\), the bound is \(N^{-2-4a_R+4q+o(1)}\) at physical \(b=N/32\). The fixed cut template may be chosen to make this decay for any specified finite \(q\). This does not show that the omitted price complement is small under the needed weight, or that the chosen single-image family covers all charged fields. It gives a cutoff-uniform bound on an actual, explicitly priced conditional chart.

## 4. True zero-mode visibility with no price assumption for distant small-support rows

A different statement controls actual outgoing zero-mode geometry in the same incoming probability without assuming any outgoing gap, though it does not include the reduced-Pfaffian weight. Let \(A=D^\dagger D\), \(\eta\ge\beta^{-1/24}\) in the moderate Weyl range, and put
\[
 F_\eta(A)=\eta^4(A+\eta^2)^{-2},\qquad
 B_\eta(A)=(A+\eta^2)^{-1}+\eta^2(A+\eta^2)^{-2}.
\]
For every outgoing unit zero mode \(e\), \(D e=-\Delta e\), so
\(e=F_\eta(A)e-B_\eta(A)D^\dagger\Delta e\) exactly. Suppose an original bounded row \(v\) with \(\|v\|\le M_v\) has site support \(T\) at distance \(d_*\) from the changed links. Uniformly over all admitted completions of this patch,
\[
 \|\Pi_K v\|\le\|F_\eta(A)v\|
                 +C_R M_v \eta^{-4}e^{-c_R\eta\sqrt{d_*}}.
\]
To see locality, replace each overlap by its bounded finite-hop binomial sign approximation of degree \(\ell=O(\eta\sqrt{d_*})\), with norm error \(O(e^{-c\ell})\); its squared positive contraction has comparable norm error. The rational \(B_\eta\) changes by \(O(\eta^{-4}e^{-c\ell})\) by the resolvent identity. Then approximate the resolvent by degree \(k=O(\sqrt{d_*}/\eta)\) geometric truncation in \((1-A_\ell)/(1+\eta^2)\), and square this approximation for the second term. Its product error in \(B_\eta D^\dagger\Delta\) is \(O(\eta^{-2}e^{-c\eta^2 k})\). The difference of the two degree-\(\ell\) overlap stencils has range supported within \(O(\ell)\) of the changed links, by telescoping its finite paths. The remaining finite-hop left factors have total radius \(O((k+1)(\ell+1))\); choose the implicit constants small enough relative to \(d_*\), so its pairing with \(v\) is identically zero. Small \(d_*\) or \(\eta\sqrt{d_*}\) are covered by the trivial norm bound upon enlarging constants.

By the true incoming Weyl estimate down to \(\eta\), \(V^{-1}\mathbb E_{\nu_0}\operatorname{Tr}F_\eta(A)^2\le C\eta^4\): its tail on singular-value shells is at most \((\eta/\sigma)^8\), summable against the actual \(\sigma^4\) count. Translation invariance up to native AP signs equates the normalized diagonal site trace. Positivity and the row's actual support give fieldwise \(\|F_\eta(A)v\|^2\le M_v^2\operatorname{Tr}(P_TF_\eta(A)^2P_T)\), without independence between row and gauge. Consequently on any incoming event, with zero continuation of the outgoing reading across its complement,
\[
 \mathbb E_{\nu_0}\big[\mathbf1_{\mathcal E}\|\Pi_K v\|^2\big]
 \le C_R M_v^2\left[|T|\eta^4+\eta^{-8}e^{-c_R\eta\sqrt{d_*}}\right].
\]
This bound is for exact outgoing zero modes on the same incoming history, including the charged cut channel, and is uniform over the choice of local outgoing completion. It is useful for bounded diffuse rows supported on a slowly growing number of sites away from the cut patch, not for macroscopic rows with \(|T|\asymp N^4\). It is not a bound for moving outgoing reduced-Pfaffian probabilities and does not imply the original integrated B02 gate.
