# Relative fermionic half-density restoration for the native odd packet

Use the [native Fisher variance proof](ODD_NATIVE_FISHER_VARIANCE.md) at the same AP seams and mass strip. Instead of contracting \(B_L\) with one onsite Clifford row, use a real normalized bump \(\chi\) on a possibly different scale \(L_f\) and the fixed axial-tree paths \(P_x\) from the same root:
\[
 O(U)=\sum_x \chi_x\big(\operatorname{Ad} P_x^{-1} B_L(U)\big)\cdot\Gamma_x,\qquad \sum_x\chi_x^2=1 .
\]
Its gauge invariance and \(O^2=|B_L|^2I\) are exact. The original variance lower bound is unchanged. Apply the actual fermionic shear \(O'=F^{1/2}OF^{-1/2}\) pointwise in the gauge variables, using the one-row version of the [native axial-tree half-density bound](ODD_NATIVE_AXIAL_TREE_AP_CLOCK_SUPPLIER.md). Both positive multiplication orderings of \(O'-O\) are bounded by
\[
 C\bigl[|m|^2|B_L|^2+\sum_{x\sim y}\|D_R q(x,y)\|^2\bigr]I,\qquad q(x)=\chi_x\operatorname{Ad}P_x^{-1}B_L .
\]
Cap the squared fundamental spatial face chords of all tree-neighbor ribbons at \(C_M\log\beta/\beta\). The union contains at most \(O(L_f^3)\) distinct faces in the padded tree box. The same one-face all-AP exponential insertion and physical seam and absolute exceptional comparison proves that its complement in the actual positive equal-time AP law has probability \(O(\beta^{-M})\) for any prescribed \(M\) at polynomial \(L_f\). On this event the deterministic ribbon estimate bounds the sum by \(C |B_L|^2[L_f^{-2}+L_f^2\log\beta/\beta]\); outside, its deterministic bound is \(C|B_L|^2\le C\), by nearest-neighbor energy and fixed row norm. Consequently the two native equal-time orderings, divided by \(C(0)=\mathbb E_{\rm phys}|B_L|^2\), are bounded by
\[
 C\left[|m|^2+L_f^{-2}+L_f^2\log\beta/\beta+\beta^{1-M}L^4\right].
\]
Positive AP spectral log-convexity transfers both endpoint shear bounds to every unequal-arc split, so the square root of this bound controls the actual restoration error relative to \(\sqrt{C(0)}\), throughout the original AP trace. For \(L_f=\lfloor(\beta/\log\beta)^{1/4}\rfloor\), it is \(O((\log\beta/\beta)^{1/4})\), with \(M\) fixed sufficiently large.

This secondary smearing also preserves the angular conclusion. By the differentiated CAR row norm, the derivative of \(B_L\) contributes the already proved numerator times an absolute constant, while derivatives of the path rotations contribute at most \(C |B_L|^2\sum_x \chi_x^2 |P_x|\le C L_f |B_L|^2\) configuration-wise. The added normalized Dirichlet expense is \(O(L_f/\beta)\). Thus there is a packet with the actual variance lower, a small angular quotient, and a small **fermionic** half-density restoration. The original **gauge kinetic** square-root commutator against the AP remainder is still missing; the angular estimate is not substituted for that commutator.
