# Direct three-cross Ward channel by two local 6-dimensional solves

Use the actual original AP source dictionary and Wilson/Haar geometry of WARD_NATIVE_ODD_INDEPENDENT_MARK_COLOR_SELECTION. The exact third common-crossing coefficient isolates the spectator pair as a decoupled vacuum factor. This note computes the remaining A/B coefficient in real directed arithmetic, not the whole original row at \(\lambda=1\).

For fixed source quaternions and one elementary E/B row write the two-mark matrix and border as
\[
 M(\lambda)=\begin{pmatrix}A&\lambda W_{AB}\\ \lambda W_{BA}&B\end{pmatrix},\quad
 \mathbf b=(b_A,\lambda b_B)^T,\quad\mathbf t=(\lambda t_A,t_B),\quad f_{\rm free}=\lambda f.
\]
All coordinates here are the actual spin-compressed color rows; the \(b\) notation for right-hand side is distinct from the original quaternion scalar multiplying the clover. Set \(X=A^{-1}W_{AB},Y=B^{-1}W_{BA},a=A^{-1}b_A,e=B^{-1}b_B-Ya\). Then for the two blocks of \(\mathbf x=M(\lambda)^{-1}\mathbf b\)
\[
 \mathbf x_A=a-\lambda^2Xe+O(\lambda^4),\qquad
 \mathbf x_B=\lambda e+\lambda^3YXe+O(\lambda^5).
\]
Vacuum expansion is \(\det M=\det A\det B[1-\lambda^2\operatorname{tr}(YX)+O(\lambda^4)]\). Consequently writing \(L=f-t_Aa-t_Be\), the exact direct third coefficient is
\[
  \det A\det B\,[(t_A-t_BY)Xe-L\operatorname{tr}(YX)]
\]
times the unchanged clover prefactor, with the original E/B combination performed afterward. The linear coefficient is \(\det A\det B L\) times that prefactor and cancels on the actual independent Haar. These identities in the nonsingular local chart are also identities of the undivided bordered-coefficient polynomials by continuity. The directed runner certifies positive pivots and all inverse residual enclosures in the 12 actual source cases; it does not carry an interacting-pole approximation into those cases.

The physical radial nodes and relative-angle nodes are the same as the verified two-mark Haar law. The third coefficient of the native polynomial in \(\lambda\) inherits the same source quaternion degree (at most six), so these same 12 native radial/angle cases integrate it exactly. The independent exact modular AP N36 verifier checks all six directed-structure Schur coefficient formulas against the full bordered polynomial interpolant. The real calculation enforces all six first-coefficient cancellations as outward zeros for each sampled mass. No spectator tensor grid is needed for this isolated direct term.

The displayed \(P_3,\widehat\delta_3\) below use the same quadratic forms on the two-mark direct third coefficients, with the common isolated spectator vacuum *not included*. That vacuum is one scalar factor on every row and its square multiplies both quadratic forms when reinstated.

| Bare \(m\) | \(P_3\) | \(\widehat\delta_3\) |
|---:|---:|---:|
| \(-1/2\) | \(-9.27756033414\cdot10^{-51}\) | \(+9.65162659623\cdot10^{-51}\) |
| \(-1/340\) | \(-2.76904867727\cdot10^{-47}\) | \(+1.88668761323\cdot10^{-43}\) |
| \(-1/350\) | \(+3.69259894594\cdot10^{-48}\) | \(+1.88574732996\cdot10^{-43}\) |
| \(-1/2592\) | \(+9.10565972229\cdot10^{-46}\) | \(+1.85551193030\cdot10^{-43}\) |

The direct third channel itself changes sign over the same light bracket as the full original \(P\). The full \(P\) at either narrow endpoint differs from the direct-channel magnitude at the small \(P\) scale, so the channel is not an adequate replacement for the full original sign or for the root position. Neither endpoint \(\widehat\delta_3\) nor the full endpoint \(\widehat\delta\) is a common-mass margin. The complete exact intervals are saved. No score or unrestricted inference is attached.
