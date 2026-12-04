# A single second-moment split for the nearest even-period clocks

Use [the native nearest-clock identities](WARD_HEAVY_NEAREST_CLOCK_CONES.md) in the **unnormalized** notation
\[
 A=(G_0+G_1)/2,\quad B=(G_1-G_0)/2,\quad D=D_1/2,\quad
 X=(H_++H_-)/2,\quad P_\pm=(X\pm D)/2 .
\]
In each branch write the degree-two moments as \(A_s,P_s,B_s\). Eliminating the two unmeasured branch masses gives the following exact test for a proposed \(X\) in the closed abstract relaxation: there is one symmetric \(C\) with
\[
 0\preceq C\preceq P_+,\qquad 0\preceq B-C\preceq P_-,\qquad
 \begin{pmatrix}A&P_+&P_-\\P_+&C&0\\P_-&0&B-C\end{pmatrix}\succeq0 .
\]
Necessity integrates \((f+xg_s)^\dagger dT_s(f+xg_s)\), using the same \(f\) in both branches. Conversely put \(B_+=C\), \(B_-=B-C\). Generalized Schur gives \(\operatorname{ran}P_s\subseteq\operatorname{ran}B_s\) and \(A\succeq\sum_s P_s B_s^\dagger P_s\), with \(\dagger\) here the Moore–Penrose inverse. Take zeroth masses equal to these minimum matrices, and put the remaining PSD mass at \(x=0\) in either branch. The [degree-two matrix dilation](WARD_HEAVY_FOLDED_MIDPOINT_CONE.md) gives the two measures. Singular \(A,B,C\) require no numerical regularization in this test. This is a common-clock constraint, not a model of fixed-exterior data.

## Quantitative loss from a noncommuting spin split

For a fast necessary pruning test assume \(B\succ0\) on the working source space and normalize by congruence with \(B^{-1/2}\), retaining the same letters (so \(B=I\) in this subsection). Feasibility requires \(X\succeq I\). Let \(P=P_+\), \(E=A-X^2\), and \(R=P-XC\). Because each \(P_s\) is supported on its own \(B_s\), \(R\) vanishes on the \(0\) and \(1\) eigenspaces of \(C\): there the corresponding minus or plus branch moment is zero. Expand the two regression costs on their natural supports:
\[
 E\succeq R[C^\dagger+(I-C)^\dagger]R^{\mathsf T}\succeq4RR^{\mathsf T}.
\]
The expansion uses \(P=XC+R\), \(P_-=X(I-C)-R\); the linear terms cancel. The second inequality is \(1/c+1/(1-c)\ge4\) on the interior spectrum. Since \(X^{-1}R=X^{-1}P-C\) and \(C=C^{\mathsf T}\), the skew part cannot be changed by selection of \(C\). In particular
\[
 \operatorname{tr}\!\left[X^{-1}(A-X^2)X^{-1}\right]
 \ \ge \|[X^{-1},P]\|_{\mathrm F}^2 .
\]
Indeed \(4\|X^{-1}R\|_{\mathrm F}^2\) dominates the squared norm of its antisymmetrization. This trace test is separate from the [\(A\)-normalized commutator cap](WARD_HEAVY_EVEN_MIDPOINT_NONCOMMUTING_CAP.md): it addresses the cost of allocating the **second** moments between spin branches for a proposed \(X\).

If \(X,P\) commute and \(0\preceq P\preceq X\), \(X\succeq I\), then choose \(C=X^{-1}P\); the split is admissible and costs exactly \(X^2\). Thus in this commuting subcase \(A\succeq X^2\) is sufficient as well as necessary. Conversely saturation \(A=X^2\) is impossible for a noncommuting spin split. The exact one-split test above remains preferable near singular measured data. The included integer-rational replay checks the regression identity and noncommuting penalty (6,144 checks; 1,910 noncommuting fixtures). No physical clock values are inferred.
