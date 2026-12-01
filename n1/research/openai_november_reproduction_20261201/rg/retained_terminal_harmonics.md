# Retained terminal harmonics under a rooted chart change

Take the frozen fine history and all exterior data as in the rooted terminal cap construction. Fix one of the selected links. The original normalized heat law is the law of \(V=RQ\), where the law of \(R\) is central. The modified law writes \(V=Cw\) with \(w\) in the fixed angle-\(r\) cap and the original heat conditioned and normalized there. Neither law here absorbs any fermion coefficient. Write \(D_j\) for the unitary spin-\(j\) representation, with \(j=0,1/2,1,\ldots\), and set
\[
 a_j I={\mathbb E}_{\rm heat}D_j(R),\quad
 B_j={\mathbb E}_{c}D_j(w),\quad T=C^{-1}Q .
\]
Centrality and Schur's lemma give the first equality, including the identity \(a_0=1\); it also gives \(|a_j|\le1\). The eigenvalues of \(D_j(w)\) are \(e^{2im\theta(w)}\), \(m=-j,\ldots,j\), so \(|B_j-I|\le 2jr\). In particular \(B_j\) is invertible when \(2jr<1\), with \(|B_j^{-1}|\le (1-2jr)^{-1}\).

Define the lift of a matrix coefficient by replacing the matrix \(D_j(V)\) with
\[
 \mathcal L_c[D_j](V)=D_j(V) B_j^{-1}a_jD_j(T).
\]
Multiplication order matters: the right factor \(B_j^{-1}\) cancels the **right** conditional cap mean after factoring out \(D_j(C)\). Directly at each frozen history,
\[
 \mathbb E_c\mathcal L_c[D_j](V)
   =D_j(C)B_jB_j^{-1}a_jD_j(T)
   =a_jD_j(Q)=\mathbb E_{\rm heat}D_j(V).
\]
The lift fixes \(j=0\), including the vacuum. It transforms as the original insertion when the frames and both predictors transform as links: under \(V,C,Q\mapsto L(V,C,Q)R^{-1}\), \(w,T,B_j\) are right-frame conjugated, and the corrected matrix changes by left \(D_j(L)\) and right \(D_j(R^{-1})\).

On multiple selected links expand the whole terminal polynomial into matrix-coefficient blocks **per link**, including any coincident insertions, and then lift the blocks. A product of markings on one link is first fused by tensor decomposition into irreducible blocks; the lift is linear, not an algebra map. Disjoint sets of links can be lifted independently. The exact equality of terminal conditional means survives integration against each original undivided signed fine coefficient, or against the original two independent signed histories, by linearity. Thus the unmodified signed normalization is retained, without an absolute-Pfaffian comparison or any division at a Pfaffian zero. This is an exact rooted reconstruction of finitely many marked descendants, not equality of the original and cap laws on unmodified terminal fields.

## Bounds and contacts

On a fixed spin cutoff, the correction is uniformly bounded by \((1-2jr)^{-1}\) even for a completely rough predictor. Pointwise comparison to the uncorrected field takes the stronger form
\[
 \|\mathcal L_c[D_j](V)-D_j(V)\|
 \le \frac{|1-a_j|+2j\theta(T)+2jr}{1-2jr}.
\]
Indeed, subtract \(B_j\) from \(a_jD_j(T)\) before multiplying by \(B_j^{-1}\). As normalized SU(2) heat with density proportional to \(e^{-\kappa(1-\cos\theta)}\) has \(\mathbb E\theta^2\le C/\kappa\) for \(\kappa\ge1\), symmetry of the character eigenvalues and \(1-\cos y\le y^2/2\) give \(|1-a_j|\le Cj^2/\kappa\). The heat moment bound follows by bounding the Haar radial density by \(C\theta^2\), \(1-\cos\theta\ge c\theta^2\) for \(0\le\theta\le\pi\), and the normalization below by \(c\kappa^{-3/2}\) from \(0\le\theta\le\kappa^{-1/2}\). Thus for a fixed degree and a local predictor with \(\theta(T)=O(r)\), this is \(O(r+1/\kappa)\). It is not a small relative estimate for a vanishing connected stress covariance.

Parameter differentiation in the fixed cap coordinates follows the original normalized cap contacts. For fixed \(\kappa\), in real-quaternion coordinates with parameter-dependent \(T\) write \(s_i=\kappa\langle w,\partial_i T\rangle\), \(s_{12}=\kappa\langle w,\partial_{12}T\rangle\). Entrywise covariance yields
\[
 \partial_iB_j=\operatorname{Cov}_c(D_j(w),s_i),\qquad
 \partial_{12}B_j=\operatorname{Cov}_c(D_j(w),s_{12})
                   +\operatorname{Cum}_c(D_j(w),s_1,s_2).
\]
Here the third cumulant is the expectation of the product of centered quantities, and the order of the matrix next to scalar scores is immaterial. Consequently
\[
 \|\partial_i B_j\|\le C j\kappa r^2\|\partial_i T\|,\quad
 \|\partial_{12} B_j\|\le Cj\kappa r^2\|\partial_{12}T\|
           +Cj\kappa^2 r^3\|\partial_1T\|\|\partial_2T\|.
\]
This uses cap diameter \(2r\), and \(|D_j(w)-B_j|\le4jr\). The \(B_j^{-1}\) derivatives are those of an ordinary matrix inverse; one must also differentiate \(D_j(T)\), \(D_j(Cw)\) for moving centers, and \(a_j\) if heat strength is marked. The exact conditional mean identity holds as a smooth identity before differentiation, so retaining these derivatives together with the kernel derivatives restores the original first and mixed responses. In particular the \(\operatorname{Cov}_c(D_j(w),s_i)\) term in the raw product is canceled by the matching derivative of \(B_j^{-1}\) at the conditional-mean level. There is no separate mixed connected estimate for the shared ancestry.

## Boundary of this construction

A terminal marked calculation restricted to the new chart can use this identity to restore the *integral* of an original bounded-degree polynomial; it must calculate its corrected local insertion, not identify a raw fixed-output stress theorem with the reconstructed insertion. On one link the lift of a quadratic product need not be the product of lifted linear factors. On selected terminal links the signed integral and contacts above remain exact, but the joint gauge, wavefunction and mass trajectory, a physical relative stress error, and an interacting continuum lower bound remain open.

For example, with one pivot in a plaquette, a retained adjoint holonomy takes the form
\(\operatorname{tr}(D_1(V)D_1(H))\), with \(H\) the frozen remainder of the loop. Its corrected value is
\[
 a_1\operatorname{tr}\!\big(D_1(V)B_1^{-1}D_1(T)D_1(H)\big),
\]
which averages to \(a_1\operatorname{tr}D_1(QH)\) on every frozen outside history. Reverse orientations can be expanded as conjugate coefficients. Products of such marked polynomials on two patches are preserved by correcting the whole product, and the correction factorizes when the selected link sets are disjoint.

An exact failure of multiplicativity already occurs for this actual SU(2) heat, in the fundamental representation, when \(C=Q=I\) and \(0<r<\pi/2\). Both first moments are scalar, with \(B_{1/2}=bI\) and \(0<a_{1/2}<b\): positivity of \(a_{1/2}\) follows by pairing \(\cos\theta\) and \(-\cos\theta\) with weights \(e^{\pm\kappa\cos\theta}\), and the normalized restriction to the cap strictly raises the mean of \(\cos\theta\). The corrected fundamental matrix is \((a_{1/2}/b)D_{1/2}(V)\). Multiplying it by its adjoint gives \((a_{1/2}/b)^2I\), whereas applying the lift to the original product gives \(I\). Hence repairing only individual source means and then multiplying on the same link does not preserve even that elementary marked identity.

A bound based only on the small output chart cannot make the restored adjoint plaquette close to its raw cap value uniformly over the frozen exterior. Take \(C=H=I\) and a predictor with fundamental angle \(\pi/2\). Then \(\operatorname{tr}D_1(Q)=-1\), while \(\operatorname{tr} D_1(V)=1+2\cos(2\theta(V))\ge 3-4r^2\) everywhere in the cap. Any integrable replacement \(F_c\) whose cap mean is the original mean \(-a_1\) satisfies
\[
 \mathbb E_c |F_c-\operatorname{tr}D_1(V)|\ge 3-4r^2+a_1 .
\]
At \(r\to0\) and \(\kappa\to\infty\) the lower bound tends to \(4\). This is a conditional obstruction, not a statement about the frequency of rough predictors under the original signed fine law. A stress proof that needs small correction in physical units must use predictor-dependent information or bound the corrected expression itself.
