# Strict negative fixed-cutoff AP half-local Gram in the actual capped \(2^3\times T\) overlap regulator

On the canonical admissible spatial widths \(2^3\), every fixed even \(T=2m\ge4\), and at massless literal donor overlap, the actual compact \(w\cdot\mathrm{Wilson}\) measure admits a strictly negative **even, gauge-invariant, half-local** reflected dual-top source at all sufficiently large \(\beta\) (threshold may depend on \(T\)). Both actual AP cut sheets, the full smooth collar and the original ordered Pfaffian are retained. The source has bounded continuous half-field coefficients and finite but high Grassmann degree; its color connection uses an **internal temporal Wilson line within the positive half**. This result does not establish a negative source made only of separately gauge-invariant spatial-slice factors if that narrower algebra is required. It gives neither a negative sign on the prescribed isotropic running trajectory \(\beta=4\log N\), nor a nonvanishing asymptotic negative defect or a B02 score.

## Actual source and literal reflection sign

At the nominated identity half-field pair, at each of the two cut-adjacent positive slices choose one real spin axis in its active temporal chirality and the normalized constant spatial color row, \(u_{j,a}\) for seam \(j=0,1\), color \(a=1,2,3\). These are opposite temporal chiralities: ordinary cut has \(\gamma_4=-1\), the wrapping AP cut has \(+1\). Extend on general positive-half links by spatial and then temporal tree transport entirely within that half to a common anchor, so that the even omitted tensor
\[
 v=3^{-1/2}\sum_{a=1}^3 u_{0,a}\wedge u_{1,a}
\]
is genuinely gauge invariant. Its dual exterior complement in the full half top is the physical probe. Multiplying by \(\kappa^{-1}\), \(\kappa=1/2\), scales the two omitted coordinates to donor-relative normalization and leaves the sign unchanged.

In the actual C convention \(C=-J\Gamma\), primitive reflection \(R=-\gamma_4C\) has \(R^T C=\gamma_4\), and anti-linear order reversal gives a negative factor for two missing coordinates. The mixed \(2+2\) Pfaffian supplies exactly the other minus, so the ordered mixed coefficient is the positive compound determinant, as in the already checked exterior identity. Since the two seams use different temporal chiralities, the true cross-seam mixed blocks vanish at the nominated half pair; the actual \(D\) commutes with \(\gamma_4\) at width two with identity spatial half links. Denote the two actual active donor-relative color blocks by \(b_0,b_1\). The raw mixed diagonal relative to the positive cut top is therefore \(\frac13\operatorname{tr}(b_0^T b_1)\). The remaining term of the actual four-missing-coordinate Pfaffian is the same-half contraction on each side multiplied together, with its ordered sign retained. Both same-half contacts vanish at flat reference and start at order two in spatial cut deviations, so their product is order four; no contact term is omitted from the exact test or its remainder.

Represent the two crossing anchors \(A_0,A_1\) in the negative-to-positive orientation. In the \(\gamma_4=-1\) block write \(X=B-S\), with forward AP shift \(S\) equal to \(A_0\) at the ordinary cut and \( -A_1^T\) on the wrapping edge; within each half all temporal links at the nominated pair are identity. For \(U=\operatorname{pol}(X)\),
\[
 b_0=-U_{0,1}^{(P_0)},\qquad
 b_1=(U_{m,1-m}^{(P_0)})^T .
\]
The second formula uses \(X_{\gamma_4=+1}=X_{\gamma_4=-1}^\dagger\) and thus the adjoint polar. At flat reference these are \(A_0,A_1\), respectively, with the AP minus already accounted for. In particular the zeroth-order cut Haar average vanishes, not just an unweighted reflected matrix entry.

## Exact negative shell response

Use the preceding three-shell reduction: conditional on the anchors, actual skew tangent shape moments are centered, isotropic in color and cubic in space; separate sheets are independent; the spatial-constant first-order Frechet term vanishes including the symmetric mean drift. Only the same-sheet tangent covariance return through a nonzero spatial Fourier shell can contribute at quadratic order. The three shell labels are \(b=2,4,6\), the eigenvalues of the width-two positive spatial Wilson Lap. Fix one shell and one seam. Let \(P\) denote the spatial-constant mode and \(Q\) this shell mode; the reference \(X_P=-S\), \(X_Q=b-S\). Let \(Y\) be a single tangent link vertex taking \(P\leftrightarrow Q\) on the perturbed cut edge. Its color matrix is the derivative of an **orthogonal** anchor rotation, so \(Y^TX_P=-X_P^TY\) and the off-diagonal linear coefficient of \(X^T X\) is \(C_{QP}=bY\) and \(C_{PQ}=bY^T\).

Set \(r=(1+t^2)^{-1}\) and \(R_b=(X_Q^TX_Q+t^2)^{-1}\). The quadratic spatial-constant polar return from \(X\int_0^\infty (X^TX+t^2)^{-1}(2/\pi)dt\), after removing the identically zero mean-drift Frechet term, has integrand
\[
 -b r\,Y R_bY + b^2r^2 X_PY^TR_bY-r^2X_PY^TY .
\]
Since \(Y\) occupies only one directed cut edge, each term changes only the primitive active mixed block at **that same cut**. Color covariance sums over the three real generators \(L_a\) with \(\sum_a L_a M L_a=M^T-\operatorname{tr}(M)I\). There is no proxy replacing the genuine high-mode resolvent.

First perturb the ordinary cut and gauge-fix its anchor to \(I\), the other anchor to relative Haar \(G\). Here the active \(b_0\) coefficient in the first two terms is
\(b r\sum_a L_a R_b(1,0)L_a-b^2r^2\sum_a L_a R_b(0,0)L_a\). The last term is proportional to \(I\), so contracts to zero against the other seam's Haar \(G\). For integer \(k\), use the exact SO(3) contraction
\[
 I_k=\mathbb E_G[\operatorname{tr}G^{k+1}-\operatorname{tr}G^k\operatorname{tr}G]
 =1-2m_k-2m_{k-1},\quad
 m_0=1,\quad m_{\pm1}=-1/2,\quad m_k=0\ (|k|>1).
\]
This follows from normalized angle weight \((1-\cos\theta)d\theta/\pi\), and equals 0 for \(k=0,1\), 2 for \(k=-1,2\), otherwise 1.

For \(D_b=b^2+1+t^2\), set \(\Delta_b=\sqrt{D_b^2-4b^2}\), \(\lambda=(D_b-\Delta_b)/(2b)\) and \(z=\lambda^T\). The exact wrapped tridiagonal Green is obtained by periodizing the infinite 1D kernel \(\lambda^{|s-r|}/\Delta_b\) with winding multiplier \((-G^T)^n\). At the ordinary cut the direct backward edge has identity color and the positive/negative windings in \(R_b(1,0)\) have distances \(nT-1,\ nT+1\). Summing their Haar contractions gives, with
\[
 A(z)=\sum_{n\ge1}(-z)^n I_{-n}
     =-\frac{z(2+z)}{1+z},\qquad
 \sum_{n\ge1}(-z)^n I_n=-z A(z),
\]
the weighted contractions \(A(z)(\lambda^{-1}-\lambda z)/\Delta_b\) for \(R_b(1,0)\) and \(A(z)(1-z)/\Delta_b\) for \(R_b(0,0)\). Thus the exact leading linked-probe quadratic coefficient of this seam and shell is
\[
 -c_b(T)=\frac{2}{3\pi}\int_0^\infty
 \frac{b r\,A(z)}{\Delta_b}
 \left[(\lambda^{-1}-b r)+z(b r-\lambda)\right]dt .
\]
It is **strictly negative**: \(A(z)<0\), \(\lambda\le1/b\), and \(\lambda=b/(D_b-b\lambda)\le b r\), with a strict positive bracket (even at \(t=0\) its second term is positive for \(b\ge2\)). The Green entries and the winding sums retain the actual antiperiodic sign. As one nonzero bound, integrating only \(1/2\le t\le1\) yields \(c_b(T)\ge b^2[30\pi(b^2+2)]^{-1}(b/(b^2+2))^T\).

For the other perturbed seam fix \(A_1=I,A_0=G\); the forward wrapping link is now \(-I\), its tangent in \(X\) is \(-L_a\), and \(X_P\) on that edge is \(+I\). The linked contraction uses \(\operatorname{tr}(G U_{\rm AP})\) instead of \(\operatorname{tr}((-U_{\rm ord})^T G)\), hence replaces \(I_k\) by \(I_{-k}\). The backward Green block has a direct transport factor \(-I\) and global winding \((-G)^n\); the extra minus cancels the sign reversal from using \(U_{\rm AP}^T\) instead of \(-U_{\rm ord}\) in the first term. The diagonal Green term already carries the common minus, since \(X_P=+I\) and the two tangents give opposite transpose signs. Thus the same formula \(-c_b(T)\) holds at the AP interface. It explicitly checks both orientations instead of doubling an unverified sign.

## Strict sign under the actual full smooth collar, not only at leading order in a changed law

The exact shape law on an individual sheet is invariant under simultaneous inversion of all its fundamental links. In adjoint coordinates the resulting shape is the conjugate of \(K_x^T\); since the Haar barycenter is independent and the shape conjugation-invariant, its conditional shape law is invariant under simultaneous \(Z_x\mapsto-Z_x\), independently at the two sheets. Use the rotation interpolation \(K_x(s)=\sqrt{I+s^2Z_x^2}+sZ_x\) on the **source operator only** to control its expansion under the true, unchanged physical cut weight. It equals the true shape at \(s=1\) and its transpose at \(s=-1\), has the exact centered first-order tangent, and stays within a uniform kernel-gap neighborhood at fixed \(T\) by the prior collar operator bound. Thus each odd sheet order of the true averaged Gram vanishes; the first omitted averaged terms are bounded at fixed \(T\) by a constant times the fourth shape moments (and products of second moments). All exact same-half contact products lie in that remainder. A cubic bound would also suffice for the following sign promotion.

For \(\beta\to\infty\) at fixed \(2^3\times T\), the actual rooted cut sheet measure is a finite-dimensional Laplace problem. Fix one sheet link by common left rotation and write the remaining relative fundamental links as \(\exp(\xi_x^a Q_a)\) near identity, where \(Q_a\) are fundamental generators normalized so their adjoint derivatives are \(L_a\). The exact Wilson energy is \(\sum_{\langle xy\rangle}(1-\frac12\operatorname{tr}(g_xg_y^{-1}))\), with each physical cut plaquette counted as in the actual action. Its unique rooted zero is the identity because the spatial sheet graph is connected. The smooth supported product \(w\) is strictly positive there; the energy quadratic is \(\xi^T L\xi/8\), with \(L\) the actual connected spatial sheet multigraph Laplacian (including the ordinary duplicated-neighbor geometry at side two). The quadratic rooted form is positive definite. Compactness bounds the complement of any zero neighborhood by a positive energy, and the standard change \(\xi\mapsto\sqrt\beta\,\xi\) plus dominated Gaussian comparison on a small rooted chart gives fourth moments \(O(\beta^{-2})\). Passing from rooted to mean-free coordinates is invertible on the fluctuations. For every nonconstant width-two Fourier mode \(q\), with \(\widehat z=(1/8)\sum_x\chi_q(x)z(x)\), the polar-centered tangent agrees to leading order with the corresponding mean-free logarithm. Hence
\[
 \widehat C(q)=\mathbb E(\widehat z_a(q)^2)
   =\frac{4}{8\beta\,\ell(q)}+o(\beta^{-1}),
\]
where \(\ell(q)>0\) is the eigenvalue of \(L\) at that mode (one may retain \(L\) as defined by the actual plaquette sum). This uses the unchanged actual smooth collar as a smooth positive Laplace density, not a different Gaussian regulator.

The two independent physical cut sheets thus give normalized raw linked-probe diagonal
\[
 -\frac{2}{\beta}\sum_{q\ne0}\frac{4\,c_{b(q)}(T)}{8\ell(q)}
     +o(\beta^{-1})<0
\]
at fixed \(T\) and sufficiently large \(\beta\). The strict coefficient is a sum of genuinely positive mode variances times the exact negative response at both cuts. All entries are integrated over the original compact supported law; relative cut-top notation removes a positive common factor, not the original complete \(Z_{\rm phys}>0\).

Finally use continuity of the actual smooth collar times the ordered source coefficients in the two half fields, including zero collar weights. Multiply this specific legal half-local probe by a common bounded continuous separately gauge-invariant half-orbit bump concentrated about the nominated identity half orbit. The true unrestricted physical reflected numerator divided by positive factors converges to the negative cut-averaged diagonal above. At fixed sufficiently large \(\beta\), a small enough bump therefore produces a **genuine negative physical Gram for this half-local even probe**, not merely a frozen background sign. This supplies a fixed-volume exact-positivity obstruction for any admitted source algebra containing that half-local temporal-Wilson-line dual-top probe; it leaves open a narrower slice-by-slice class, a cutoff-uniform asymptotic lower bound, and the trajectory \(\beta=4\log N\).

The checker replays 10,355 exact rational Haar-character, antiperiodic windings and strict-sign bracket identities. The Gaussian large-\(\beta\) argument is analytic and supplies existence of a fixed-\(T\) threshold, not a verified threshold value at any given \(\beta\).
