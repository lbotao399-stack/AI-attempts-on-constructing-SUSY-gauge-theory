# 20:42 UTC overlap RG: one saddle-point certificate using four local probes

Keep the native fixed-patch AP setup and B=B(0)=[[G,I],[I,-K]] from the bordered Fredholm checkpoint (G=WH0^-1W), with index ±4 independently established on the actual link field. This supplies at least four native zero modes; neither a topological analogy nor a determinant sign alone supplies the index here. Let E=ker B, and choose exactly four orthonormal, compactly supported coordinate columns Y in the lower component of B. Define the single Hermitian saddle matrix
\[
 \mathcal A_Y=\begin{pmatrix} B&Y\\Y^\dagger&0_4\end{pmatrix}.
\]
If a rational calculation certifies \(\sigma_{\min}(\mathcal A_Y)\ge t>0\), there can be no spectral subspace of B of dimension at least five inside (-t,t). Indeed such a subspace contains a nonzero v perpendicular to the four probe columns, whereas \(\mathcal A_Y(v,0)=(Bv,0)\) then has norm <t||v||. Hence dim ker B=4 and the physical complement gap is ≥t. The previous explicit lower bound for the native z² Pf coefficient and the O(|z|² log N) relative phase remainder now apply. Invertibility of the saddle is equivalent to dim E=4 and Y*|E invertible: necessity follows via (v,0), and sufficiency by projecting Bv+Ya=0 onto E to kill a, then using Y*v=0 to kill v. No small eigenvalue matching or two shifted inertia factorizations are needed.

**Finite coordinate selection.** In the minimal four-null case the chirality is the majority sign everywhere on E. The lower component y=-Wψ has that chirality (W is scalar), and x=Ky, so ||y||≥(1+||K||²)^−1/2 ||v||. Moreover y=-Gx gives ||(1−P_R)y||≤|| (1−P_R)G ||=O(e^−cR) for a centered patch projection P_R, from the exponential anchor and bounded free AP entries. For large fixed R the map from E to lower majority-chiral coordinates P_R y has least singular value a>0 uniformly. Represent it by an M×4 matrix in an orthonormal E-basis. Cauchy–Binet supplies a four-row coordinate minor of absolute determinant ≥a⁴/sqrt(C(M,4)); since all other singular values of that selected matrix are ≤1, the selected restriction Y*|E has smallest singular value at least the same number. Thus four coordinate probes supported on one known chirality suffice: one can nominate them by a numerical low-mode pivot and certify independently, or enumerate a finite set. This existence result is conditional on minimal nullity and is not itself a certificate that any given candidate passes.

**Single exact rational residual test.** Separate finite interior (including four probe auxiliary coordinates) and tail, write \(\mathcal A_Y=[[A_R,C],[C^\dagger,T]]\), with T differing from unitary swap \(J_{\rm tail}\) by at most e<1, and ||C||≤δ. The exact interior Schur block \(S=A_R-C T^{-1}C^\dagger\) differs from rational approximation \(\widehat A_R\) by at most \(\epsilon+\delta^2/(1-e)\). If rational X satisfies
\[
 \alpha = \|I-X\widehat A_R\| +
       \|X\|\bigl(\epsilon+\delta^2/(1-e)\bigr)<1,
\]
using certified upward norm bounds, then \(\|S^{-1}\|\le\|X\|/(1-\alpha)\), and triangular block factorization gives
\[
 \|\mathcal A_Y^{-1}\|\le
 (1+\delta/(1-e))^2
 \max\{(1-e)^{-1},\|X\|/(1-\alpha)\}.
\]
One may use rational row/column sum bounds, a rational LDL factorization with nonsingular pivot blocks, or certified fixed-size vector arithmetic. The criterion uses quadratic cross-tail error and a single strict nonsingularity report. If evaluated at the infinite AP local limit, the strict margin transfers to large finite N by the existing anchored continuity estimates; the actual finite-N native index still needs separate evidence. No candidate or physical ambient score has been certified.
