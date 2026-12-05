# An explicit small commutator threshold for the one-direction donor subdivision

Use the preceding finite polynomial free path. Its Wiener norm is at most \(128\): for \(w=3-\sum_{\nu=2}^4\cos p_\nu\), \(\|w\|_W\le6\), \(\|w^2\|_W\le36\), and \(\|K\|_W\le3\). Counting the blocks of the Hermitian stages separately gives at most \(2(1+12+1+36)+6<128\). Every active multi-index has \(|n|_1\le2\). The real gap is at least \(1/4\).

Let \(\rho=2^{-25}\) and extend each path matrix \(H\) holomorphically to \(|\Im p_\nu|\le\rho\). Then \(\|H(p+i y)-H(p)\|\le128(e^{2\rho}-1)\le512\rho\). For \(F=H^2-I/64\) this implies \(\|F(p+i y)-F(p)\|\le(256+512\rho)512\rho<1/128\); on the real torus \(F\ge3I/64\). In the strip \(\Re F\ge I/32\) and \(\|F\|<2^{15}\). The principal square root \(b=F^{1/2}\) is analytically defined by the convergent accretive-matrix integral
\[
 b=\frac1\pi\int_0^\infty s^{-1/2}F(s+F)^{-1}ds .
\]
On \(s\le1\) use \(F(s+F)^{-1}=I-s(s+F)^{-1}\), of norm at most two, and on \(s\ge1\) use \(\|F\|/s\); thus \(\|b\|<2^{17}\) on the entire strip. Fourier contour translation gives \(\|b_n\|\le2^{17}e^{-\rho |n|_1}\). The elementary sums \(\sum_{j\in\mathbb Z}e^{-\rho|j|}\le3/\rho\) and \(\sum j^2e^{-\rho|j|}\le32/\rho^3\) for \(0<\rho\le1\) show both its first and second weighted Fourier norms are below \(2^{182}\); its unweighted norm is below \(2^{124}\). The stages need not be analytic in interpolation time; these bounds are uniform stage by stage and endpoint continuity is enough.

The ordered-unitary defect estimates from the subdivision proof now bound the error in
\[
 Q_s(H)^2=Q_s(b)^2 + I/64 + \mathcal E
\]
by \(2^{368}\kappa\). For clarity, for a Hermitian symbol \(f\) the multiplicative plus symmetrization error is at most a constant times \(\kappa(M(f)^2+\|f\|_W S_2(f)+S_2(f^2))\); alternatively avoid the final term by comparing \(Q_s(f)^2\) with \(Q(f)^2\) and keep \(Q(f^2)\) unsymmetrized in both identities. In that latter proof \(2\|f\|_W\|Q_s(f)-Q(f)\|\) plus the crossing error suffices. The errors for \(H,b\) therefore comfortably fit the displayed universal bound. At \(\kappa\le 2^{-400}\) the homotopy is gapped, in fact \(\|\mathcal E\|<1/128\) and its signature does not change. Exact concentrated subdivision preserves the commutator bound in each direction, so these constants apply to actual dyadic four-dimensional subdivision. No limit over torus volume is used.

This number is a deliberately conservative fully specified sufficient threshold for the **concentrated** donor step, not a proposed admissibility parameter. It is vastly below the regulator's \(1/60\), and the independent smoothing comparison still needs quantitative connection constants if one wants a numeric threshold for the full parity theorem. Enlarging the actual threshold, not replacing the original regulator by this crude sufficient condition, remains the gap to A09.

Independent review checked all quantitative conservative scales, AP endpoint representation, and the unchanged original collar gap.