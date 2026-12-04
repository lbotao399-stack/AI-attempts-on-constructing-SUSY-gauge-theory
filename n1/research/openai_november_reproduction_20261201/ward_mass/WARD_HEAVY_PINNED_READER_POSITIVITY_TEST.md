# Preserve positivity when constructing a restricted heavy clock probe

In the archived [six-link \(N=48\) conditional](WARD_N48_FULL_SIX_LINK_CONDITIONAL_CERTIFICATE.md) the two unnormalized \(G_{17}\) spin eigen-read intervals are, in units of \(10^{-29}\),
\[
 [-16.1299188,-15.9739188],\qquad
 [-0.514014140,-0.358014140].
\]
The common conditional vacuum lies in \([.95343729,.95343744]\). These are signed, directed clover cofactor readings on a pinned exterior, not the Hermitian auto-Gram of the whole physical transfer. They cannot be inserted as native positive eigen-reader norms. The negative values do not contradict the certificate of the pinned integral; they show exactly where its transfer-Gram interpretation fails, independently of the determinant step.

Even making the two restricted arcs reverses of each other is insufficient. Consider
\[
 T=\begin{pmatrix}2&1\\1&2\end{pmatrix},\
 P=\operatorname{diag}(11,1),\
 Q=\operatorname{diag}(1,11),\
 A=TPTQT=\begin{pmatrix}354&573\\213&354\end{pmatrix},\
 O=\operatorname{diag}(1,-1).
\]
Every transfer factor and both masks are strictly positive. The reverse is \(A^{\mathsf T}\), but
\[
 \operatorname{tr}(AA^{\mathsf T})=624330,\qquad
 \operatorname{tr}(AO^\dagger A^{\mathsf T}O)=-123066 .
\]
The conserved positivity statement is different: if **each** restricted arc produces a PSD transfer operator \(A,B\), then \(\operatorname{tr}(A O_i^\dagger B O_j)\) is the Hilbert–Schmidt Gram of \(B^{1/2} O_j A^{1/2}\). One sufficient construction is separately palindromic products \(A=C^\dagger M C\), \(B=E^\dagger L E\) of actual transfer factors and admissible positive gauge-invariant masks, with \(M,L\succeq0\). Retain the original AP holonomy projection on the physical Hilbert space and place each complete temporal leaf in the proper endpoint source or its coherent adjoint. No pointwise pin of a marked temporal leaf is assumed equivalent to that prescription.

This suggests a positivity-safe conditional benchmark directly in the already defined transfer algebra. It is not a replacement for the unrestricted clock data or proof that the existing off-origin six-link certificate gives the same coefficients. A restricted calibration or center average is not by itself a physical transfer Gram for arbitrary new sources.
