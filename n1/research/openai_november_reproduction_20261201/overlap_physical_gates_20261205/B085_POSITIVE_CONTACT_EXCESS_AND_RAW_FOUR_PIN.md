# B08.5: positive contact excess pays the raw four-pin response

On the same physical fine gauge background, retain the original adjoint overlap pivot \(A=D+\alpha Q^\dagger Q\), \(\alpha=(bc_b)^{-1}\), and its original oriented body \(p=\operatorname{Pf}(\mathcal C A)\). The operator \(A\) is accretive. For an estimating contact \(H\ge0\) satisfying \(H^T\mathcal C=\mathcal C H\) and the native reality condition, write \(p_H=\operatorname{Pf}(\mathcal C(A+H))\). Here \(T\) is transpose, not adjoint. The same orientation makes \(p_H\ge p\ge0\). We will use only a positive addition to the body as a comparison; the physical measure, width and marks stay unchanged.

Let \(V\) comprise the actual \(2k\) ordered Grassmann pins, in \(\operatorname{ran}H^T\), in the units of the original mark. Set
\[
 \mathcal R_k(V)=\operatorname{Pf}\begin{pmatrix}\mathcal C A&V\\-V^T&0\end{pmatrix},\qquad
 \mathcal G_k=\sqrt{\det(V^\dagger(H^T)^+V)}.
\]
An overall sign of a prescribed ordered insertion is set by its Grassmann convention; this absolute majorant is insensitive to that sign. The transpose on \(H\) in the pin Gram is required in a complex basis. Then
\[
 |\mathcal R_1(V)|\le\mathcal G_1\sqrt{p_H^2-p^2},\qquad
 |\mathcal R_k(V)|\le\mathcal G_k\,(p_H-p)\quad(k\ge2).
\]
For four pins this does not require an inverse moment of the smallest unperturbed singular mode, or a separate inequality for each Wick pairing. A real skew four-dimensional fixture saturates the four-pin bound even with strictly positive unmarked body.

## Proof

First assume \(A\) invertible. Put \(G=H^{1/2}A^{-1}H^{1/2}\). It is accretive since \(\operatorname{Re} A^{-1}=A^{-\dagger}(\operatorname{Re}A)A^{-1}\). Compatibility implies
\[
 H^{1/2}(\mathcal C A)^{-1}(H^{1/2})^T=G\mathcal C^{-1}.
\]
This matrix is skew, and \(\mathcal C\) is unitary, so the singular values of \(G\) occur in pairs \(s_1,s_1,s_2,s_2,\ldots\) in decreasing order. In the original orientation,
\[
 {p_H\over p}=|\det(I+G)|^{1/2}
 \ \ge\ \prod_i (1+s_i^2)^{1/2}.
\]
The determinant inequality follows from \((I+G)^\dagger(I+G)\ge I+G^\dagger G\); no positivity of the individual Wick terms is assumed. Write \(V=(H^{1/2})^T W\) with \(W=((H^{1/2})^T)^+V\). If the pins are dependent the bordered Pfaffian vanishes. Otherwise factor \(W\) in orthonormal columns times a square factor whose determinant has modulus \(\mathcal G_k\). Skew congruence and singular-value compression give a bound \(\mathcal G_k\prod_{i=1}^k s_i\) for \(|\operatorname{Pf}(V^T(\mathcal C A)^{-1}V)|\). The Pfaffian Schur complement gives \(|\mathcal R_k|=p|\operatorname{Pf}(V^T(\mathcal C A)^{-1}V)|\).

For \(k=1\) this gives the stated square-root budget. For \(k\ge2\), \(x=\prod_{i=1}^k s_i\) satisfies
\[
 \prod_{i=1}^k(1+s_i^2)^{1/2}\ \ge\ (1+x^{2/k})^{k/2}\ \ge\ 1+x .
\]
The first step follows by convexity of \(\log(1+e^z)\) (or continuity when an \(s_i\) is zero); the second uses \(k/2\ge1\). Keeping the middle expression also gives the tighter pointwise bound \(\mathcal G_k(p_H^{2/k}-p^{2/k})^{k/2}\). Finally first add a compatible \(\epsilon I\) to \(A\) and then let \(\epsilon\downarrow0\), with \(H,V\) fixed at the field. The two bodies and bordered coefficients are polynomials and the same estimates therefore hold on the original exact zero fibers.

## Application to original source scales and what needs measuring

For a literal physical bilinear \(f^\dagger A^{-1}h\), the ordered skew pins admit the representatives \(\bar f,\mathcal C h\) with its exact specified ordering. For the actual coarse Gaussian, \(f,h\) in the retained channel are of the form \(B^\dagger u,B^\dagger v\) with \(B=b^{-1/2}Q\) and unit coarse vectors. In a real-transpose convention use the corresponding transpose. This scale is inherited from the Gaussian, not from assigning unit norm to a missed row. For finitely many such pins choose a native-compatible \(J\le Q^\dagger Q\) containing the primal directions and set \(H=\lambda\alpha J\). Then \(\mathcal G_k\le(c_b/\lambda)^k\) for normalized individual coarse rows (more sharply, keep their volume). The original supported compressed inverse bound \(\|J A^{-1}J\|\le1/\alpha\) gives \(p_H\le(1+\lambda)^{\operatorname{rank}(J)/2}p\), including original zeros by continuity. This provides a cutoff-uniform relative bound for bounded \(c_b,\lambda,\operatorname{rank}(J)\), but no vanishing bound on general four-coarse-pin rows.

For escaped row directions or a fixed actual mark pair, a positive finite-rank \(H\) can instead be built from the original vectors and their finite native compatibility orbit, keeping their physical amplitudes. For the resulting Gram and any original gauge-law weight \(d\mu_g\), integration over the same field gives the precise criterion
\[
 \int |\mathcal R_2|\,d\mu_g
 \le \int \mathcal G_2\,(p_H-p)\,d\mu_g .
\]
A sum of distinct ordered four-pin terms must carry its actual spin/color coefficients; do not rotate away their literal sources or change the original dividing pressure. An actual mixed two-pin contact separately costs the \(k=1\) budget and must stay in the response. This estimate does not cover a product of normalized derivatives at the same field; it covers the single raw Grassmann coefficient. It supplies a first excess-pressure criterion at the physical source level; the normalized excess for the escaped part, the Ward denominator comparison, and local renormalized mass identification remain open. No gate/score change.

The accompanying deterministic integer replay tests real noncommuting accretive skew-compatible matrices with singular anisotropic contacts, deliberately singular base pivots, and one-, two-, and three-pair bordered coefficients. These fixtures verify the algebraic certificate, not the interacting gauge integral.
