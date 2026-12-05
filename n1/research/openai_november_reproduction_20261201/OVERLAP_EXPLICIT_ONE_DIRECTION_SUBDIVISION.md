# Explicit free one-direction donor subdivision homotopy with a uniform gap

This sharpens the previous existential Bloch K-theory step by an elementary finite Fourier-symbol path. It reduces eventual calibration to concrete almost-commuting operator inequalities; it does not yet certify the original max plaquette bound \(1/60\).

Take the Wilson parameter and donor mass both one and subdivide a single coordinate by two. In the free Bloch symbol use the basis of the \(\gamma_1\) eigenspaces (dimension two each), in which the Hermitian Wilson donor is of the form
\[
 H(z,p_\perp)=\begin{pmatrix}K(p_\perp)&w(p_\perp)-z\\
 w(p_\perp)-\bar z&-K(p_\perp)\end{pmatrix},\quad
 w=\sum_{\nu=2}^4(1-\cos p_\nu),\quad K^2=k^2 I_2,\quad k^2=\sum_{\nu=2}^4\sin^2p_\nu.
\]
Here \(K\) is the corresponding two-component Hermitian Pauli symbol; depending on the convention \(z\) may instead be conjugated throughout, with both endpoints unchanged relative to one another. All entries scalar in spin unless \(K\) is present. For actual concentrated refinement \(z\) is cyclic in the two subsite coordinates with the true \(T_1\) on its wrap. The subsite permutation just in the negative \(\gamma_1\) sector (commuting with the free diagonal \(K\)) brings the offdiagonal folded block to
\[
 X_1(z,w)=\begin{pmatrix}-1&w\\ w&-z\end{pmatrix}.
\]
Use the finite polynomial path
\[
 X_t=\begin{pmatrix}-1&t w\\t w&-z+(1-t^2)w^2\end{pmatrix},\quad 1\ge t\ge0 .
\]
The exact scalar Schur complement at the upper entry is \(w^2-z\), independent of \(t\). For free variables \(K\) commutes with each entry of \(X_t\), so the complete Hermitian square is block diagonal with \(k^2+X_tX_t^\ast\) and \(k^2+X_t^\ast X_t\). If \(k\ge1/4\) the gap is at least \(1/4\). Otherwise each \(|\sin p_\nu|<1/4\), so \(w\) is within \(3(1-\sqrt{15}/4)<1/10\) of one of \(0,2,4,6\). When \(w\le1/10\), \(s=|w^2-z|\ge99/100\); when \(w\ge19/10\), \(s\ge w^2-1\). The exact inverse and its maximum absolute row/column sums are bounded in either case by
\[
 \|X_t^{-1}\|\le\max\{1+(w^2+w)/s,\ (1+w)/s\}<4 .
\]
Thus the first stage has uniform free gap \(1/4\) without flattening the Bloch matrices.

At \(t=0\) the two subsites are diagonal. Keep the auxiliary offdiagonal entry \(-1\), and interpolate the other from \(w^2-z\) to \(w-z\) using \((1-s)w^2+s w-z\). The same \(k\) dichotomy gives gap at least \(1/4\): in the two small-\(k\) cases the real coefficient stays respectively at most \(1/10\) or at least \(19/10\). Finally damp the auxiliary Pauli \(K\) to zero holding its offdiagonal \(-1\) fixed, which has gap at least one. The final symbol is the exact old Wilson donor plus a constant signature-zero auxiliary involution. Matrix coefficients are trigonometric polynomials of degree at most two in the transverse coordinates and one in the subdivided coordinate, with a uniform gap and exact original endpoint matrices. Symmetrized ordered Fourier quantization therefore produces a real-parameter gapped *Hermitian* path on the true AP unitary tuple for all sufficiently small commutator norms, by the previous lemma. No requirement that the interpolating operator itself be a local physical Wilson action is needed.

For an isotropic doubling, perform these one-direction comparisons in succession. Exact concentrated fine shifts preserve the plaquette commutator bound after each stage: elementary squares on a nonwrapping fine coordinate cancel, and wrapping both relevant coordinates gives exactly the old square. Thus the same positive smallness threshold can be taken for four stages; the uncalibrated homotopy constants do not accumulate with volume or subdivision count. This proof removes the free stabilized K-class computation as a practical bottleneck. To cover the **original** overlap route one still needs either a quantitative actual operator gap along this path for the given \(1/60\) collar plus a smoothed comparison of compatible size, or another argument covering that larger domain. It does not produce A09 credit by itself.

Independent review checked the actual gamma-sector and subsite symbols, inverse norm, and width. Exact rational complex gap/Schur runner passed 263,736 checks; analytic proof gives the uniform rather than sampled free gap.