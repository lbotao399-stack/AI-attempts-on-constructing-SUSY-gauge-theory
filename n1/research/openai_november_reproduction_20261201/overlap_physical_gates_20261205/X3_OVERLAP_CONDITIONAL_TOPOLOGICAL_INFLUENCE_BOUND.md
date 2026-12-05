# Conditional true top-law influence of compact local surgery via Ward's joint semigroup

Keep the original compact massless overlap, literal AP seam, original Wilson/collar weight, actual Q_b and genuine terminal top Pfaffian \(T_b=c_b^{r/2}\mathrm{Pf}(C F)\), \(F=D+tQ_b^\dagger Q_b\). This supplies a conditional finite-size comparison on local resonant cylinders whose **actual image** has a moderate local joint certificate. It does not estimate the frequency of such images, impose a global Dirac gap, or use a determinant-root-wide typicality assertion. The separate actual absolute odd-source pressure cannot replace the top pressure or its conditional normalization.

## 1. Off-input locality of the exact relative semigroup influence

Let candidate U and image/reference V differ on k fine links with the same actual Q_b. Let H_U,H_V be their actual finite-range Wilson donors with preserved AP seams. Reference F_V is invertible on the event in question. Adopt Ward's exact reference-local norm
  
  \(\mathcal L_e(V)=\sum_\pm\int_0^\infty
   \|F_V^{-1}\gamma e^{-s|H_V|}\Pi_\pm(H_V)E_e^\dagger\|_1\,ds,\quad
   L=\sum_e\|L_e\|\mathcal L_e(V)\),
  
where \(H_U-H_V=\sum_e E_e^\dagger L_e E_e\). The exact cross-eigenbasis semigroup identity in OVERLAP_B085_GAP_FREE_LOCAL_REFERENCE_CERTIFICATE.md gives \(X=F_V^{-1}(D_U-D_V)\), \(\|X\|_1\le C L\) with no sign/spectral-gap assumption on the reference beyond its defining finite spectrum and finite tested local L.

For a cutoff \(\Pi_R\) onto all spin/color input columns within distance R of the changed endpoints, there is a stronger tail estimate
  
  \(\|X(1-\Pi_R)\|_1\le C L e^{-cR}.\)
  
If the **candidate** H_U has its uniform admissible donor gap h, deform the contour representation of \(\Pi_\mp(H_U)e^{-s|H_U|}\) on the corresponding positive/negative spectrum. For either sign use fixed contours separated by h/2 from zero, with \(\Re z\) bounded away from zero in the sign chosen. Fixed-nearest-neighbor CT on these contours bounds
  \(\|E_e\Pi_\mp(H_U)e^{-s|H_U|}(1-\Pi_R)\|\le C e^{-cR}e^{-c'hs}\)
uniformly in cutoff and s. Insert exactly on the *right* of Ward's joint product and keep the true reference local norm without dropping a left factor. Both AP arcs and the actual source orientation remain.

Only a candidate local gapped completion is sufficient for R up to a fixed fraction of its matching buffer B, if a global donor gap is unavailable. Here are explicit functional ingredients. The completion agrees on the range-B neighborhood of each tested endpoint and has a uniform gap h. Use a fixed lower split 0<a<h and a degree-O(B) filter \((1-H^2/M_0^2)^m\) to get \(\|E_e\mathbf1_{[-a,a]}(H_U)\|\le C e^{-cB}\) by exact finite-range matching and the scalar contraction ratio; M_0 bounds all donor norms. For times \(s\ge c_0R\), the high part of \(\Pi_\mp e^{-s|H_U|}\) is ≤e^-as and the low part has the small endpoint injection, bounding the right leg. For \(s<c_0R\), approximate \(\Pi_+ e^{-s|H|}\) by the product \((1+S_m(H))/2\) times a Taylor truncation of \(e^{-sH}\), where \(S_m=(H/M_0)\sum_{j<m}c_j(1-H^2/M_0^2)^j\) is the binomial sign polynomial and \(c_j\in(0,1]\). Take degrees with total range <R and both truncations of order proportional to R. The Taylor remainder and high sign approximation are exponential in R for sufficiently small c_0, even after multiplying by the opposite-sign factor \(e^{s M_0}\). On low values \(|S_m|\le1\); error against the true semigroup is at most \(C e^{sM_0}\) and the endpoint low projection absorbs it when \(R\le c B\) and c_0 small. The negative sign uses \(e^{sH}\). The polynomial right leg vanishes exactly beyond R, proving the tail inequality uniformly in s. This does not bound the **reference** inverse semigroup, and no tiny low donor eigenvalue is divided by its small cold penetration. A growing local collar matching a gapped compact template suffices for this candidate-side input.

## 2. Finite-rank locality converts linear trace influence into polylogarithmic log determinant

The truncated XΠ_R has input rank at most C k(1+R)^4. The trace-norm singular tail of X after that rank is bounded by \(\|X(1-\Pi_R)\|_1\) (best rank approximation, or singular min–max). Consequently the exact pointwise Pfaffian ratio satisfies
  
  \(\log[T_b(U)/T_b(V)]\le
   C k(1+R)^4\log(1+C L)+C L e^{-cR}\),
  
using the singular product bound \(|\det(I+X)|\le\prod_j(1+s_j(X))\) and the accepted nonnegative Pfaffian branch. If R can be chosen ∼log(2+L), this is
  
  \(\log[T_b(U)/T_b(V)]\le C k[\log(2+L)]^5.\)
  
At finite cutoff use the stated R form if the local completion buffer is shorter; if R covers the torus the actual tail is zero. This avoids a false assumption of finite-rank D_U−D_V (the overlap sign difference is in general infinite range), while exploiting effective **input** rank. The V gauge field and top source are the true comparison image, not a free comparator evaluated in its place. Q-preservation is essential for this exact formula; an added original P change needs its own separately controlled finite-range/rank term.

For exact zero saturation, let K=ker D_U dimension s, \(Q_0=Q|_K\) and \(Y=F_V^{-1}\Pi_K\), rank s. Kernel fill and high-complement Schur as before give
  
  \(T_b(U)/T_b(V)\le t^{s/2}\det(Q_0^\dagger Q_0)^{1/2}
    (1+C L+\|Y\|)^{s/2}\exp\{C k[\log(2+L)]^5\},\)
  
since \(s_{j+s}(X+Y)\le s_j(X)\) by a rank-s perturbation, and the first s singular factors are bounded by \(1+\|X\|+\|Y\|\). This sharpens exponentially paying the kernel-fill trace norm: its cost is polynomial of degree s/2 even when \(\|Y\|\) is large. It does not imply \(\|Y\|\) is small at actual topological resonances, and Gram volume must be evaluated in the true original source.

## 3. Exact conditional finite-size probability on a genuine localized surgery class

Fix all links outside the k link surgery set, so the local compact measure denominator is the same for U and V. Let C be the localized index/resonance cylinder on which the earlier Q-preserving compact template surgery \(\Phi:U\mapsto V\) is injective with Haar Jacobian loss at most J, original Wilson action drop e, and original collar factor ratio bounded by B_0. Restrict it to \(C_L\), actual image certificate \(L(V,U)\le L_N\) and enough candidate completion buffer. The preceding **original** ratio and positive conditional measure give
  
  \(\nu_{\rm top}(C_L\mid\mathrm{exterior})
   \le J B_0 \exp[-\beta_N e+C k[\log(2+L_N)]^5]\,
      \nu_{\rm top}(\Phi(C_L)\mid\mathrm{exterior}).\)
  
This is exact after the same genuine conditional normalization and integrates over any allowed exterior without independence. For fixed k,J,B_0, \(L_N\le\beta_N^p\), the bound is \(N^{-4 e/K_0+o(1)}\) times the image probability at \(\beta_N=4\log N/K_0\). One prescribed label therefore has vanishing probability on this genuinely comparison-controlled subcylinder for any e>0. With O(N⁴) possible labels, this action-only estimate wins if e>K_0, or the explicit detected-kernel power can supply a further gain. No claim that a unit physical index defect meets e>K_0 or that the subcylinder covers the genuine resonances is made. To cover the other histories one must bound the actual distribution of *large* \(\mathcal L_e(V)\)/kernel-fill or exhibit another reference; a tail under an independent free/pure-gauge/odd-source law cannot be inserted. This is a local influence comparison at fixed physical source, not determinant-root-wide typicality, an arbitrary inverse moment, or a C14 closure.

## 4. Stronger source influence: use actual candidate Krylov columns, not a spatial ball

Let \(\mathcal K_R=\mathrm{span}\{H_U^j E_e^\dagger v:0\le j<R,\ e\text{ changed},\ v\text{ endpoint spin/color}\}\). This is a single finite-dimensional **actual candidate** subspace; its dimension is at most C k R regardless of the space-time dimension or any overlap spectral density. Every polynomial endpoint row of degree <R vanishes on \(\mathcal K_R^\perp\). Use the *same* small-time polynomial approximation from §1, but project on \(\mathcal K_R^\perp\) rather than on the spatial complement. Its estimated error was not based on spatial tails: high-spectrum scalar error is exponential, and low error is controlled by the actual local low endpoint projector under the gapped completion. For large s, high semigroup damping and the same low projector again control the entire row. This gives uniformly in s
  
  \(\|E_e\Pi_\pm(H_U)e^{-s|H_U|}(I-\Pi_{\mathcal K_R})\|\le C e^{-cR}\)
  
whenever R≤cB for a local buffer B, or arbitrarily R when the candidate has uniform global donor gap. \(\|X(I-\Pi_{\mathcal K_R})\|_1\le C L e^{-cR}\) follows with the true Ward left factor exactly as before. The singular-rank determinant estimate therefore sharpens to
  
  \(\log[T_b(U)/T_b(V)]\le C k R\log(1+C L)+C L e^{-cR}
   \le C k[\log(2+L)]^2\)
  
at R≈log(2+L) within the same permitted buffer. This replaces the log^5 exponent in §§2–3 by **log²**. The rank-s kernel-fill factor and exact Haar same-exterior conditional comparison improve identically. This stronger bound exploits the fixed number of endpoint columns rather than declaring the entire overlap sign difference finite-rank. No estimate on the actual size distribution of L(V) or on physical comparison-image nearzero profiles is inferred.

For a fixed candidate label and conditional exterior with energy drop e, choose \(L_N=\exp[c\sqrt{\beta_N e/k}]\) with c small enough. Provided the admitted/global or local completion buffer permits R≈log L_N, the allowable part of the true conditional cylinder has probability ≤\(J B_0 e^{-\beta_N e/2}\), since the image probability is at most one. If the cylinder itself persists at much larger conditional frequency, virtually all of that frequency must land on images with certificate beyond this explicit stretched-log threshold (or fail the stated completion/image conditions). Conversely deterministic local completion buffers \(B\sim\beta_N^\alpha\), \(0<\alpha<1/2\), already permit \(\exp(cB)\) certificate size with an o(β_N) influence cost. This is a necessary conditional influence obstruction, not a distributional estimate for the remaining images.

Exact independent check_X3_overlap_conditional_krylov_influence.mjs passed 10,365 arithmetic checks of bounded binomial sign approximation/tails and actual endpoint polynomial Krylov representation on finite local matrices. The normalized Haar momentum and determinant inequalities, including all original same-history weights, are analytical. No conditional certificate typicality has been extrapolated from the replay.
