# Exact folded midpoint moment cone for the heavy Ward sign

Use the [original heavy folded contrast](WARD_HEAVY_SIGNED_CROSS_CONTRAST.md), with both coherent antiperiodic arcs, \(m=-1/2\), \(t=N/3\), and the original derivatives and vacuum normalization. In one folded spin let \(dG\) be the real positive electric–magnetic Gram measure with the native \(I\)-weight. Write
\[
 I=\int dG,\quad J=\int z\,dG,\quad
 H=\int\sqrt{1-z^2}\,dG,\qquad z=\tanh[(N/2-t)\omega],\quad \omega>0.
\]
These are \(2\times2\) matrices. The off-diagonal entries of \(I,J\) give the original cross terms, without changing their normalization. The extra \(H\) is the **folded spin-resolved** midpoint reading with the same \(\sinh\omega\) derivative weight and the symmetric sum of forward and reverse arc weights; its relative factor is \(1/\cosh[(N/2-t)\omega]\). At half-integral midpoint it is defined by the fractional power of the same positive transfer; it is not a new lattice time site. The usual centered derivative at the midpoint of an orientation sum cancels and is not this measured quantity.

## Exact small cone, without measuring a second gap moment

Parametrize the quarter circle by \(u=z/(1+\sqrt{1-z^2})\in[0,1]\). Then \(z=2u/(1+u^2)\), \(\sqrt{1-z^2}=(1-u^2)/(1+u^2)\). Push \(dG/(1+u^2)\) to \(d\Sigma(u)\), and put \(S_j=\int u^j\,d\Sigma\). The data are exactly
\[
 S_0=\tfrac12(I+H),\qquad S_1=\tfrac12 J,\qquad S_2=\tfrac12(I-H).
\]
Consequently the closed-interval relaxation for the midpoint data consists of just
\[
 \begin{pmatrix} I+H & J\\ J&I-H \end{pmatrix}\succeq0,
 \qquad J-I+H\succeq0 .
\]
These conditions are necessary and sufficient for some abstract positive matrix measure with these complete \(I,J,H\). Thus even if only diagonal entries of the midpoint mark are measured, leave its off-diagonals as optimization variables and require the display in each spin. The Ward cross objective and a measured full slope are linear in the same variables. No independent \(z^2\) measurement or relaxation of its interval is needed. This exact small cone is complementary to the [multi-clock physical matrix cone](../continuum/FOLDED_CLOCK_MATRIX_MOMENT_CERTIFICATE.md).

For sufficiency of the degree-two interval conditions, the block condition and \(S_1-S_2\succeq0\) force \(S_1,S_2\) to vanish on \(\ker S_0\). Normalize \(S_0\) to identity on its support and put \(A=S_1,\ B=S_2,\ X=(B-A^2)^{1/2}\) in that normalized frame. Then \(A^2\preceq B\preceq A\), so \(0\preceq A\preceq I\), and \(X^2\preceq A(I-A)\). On the eigenspaces \(A=0,1\), \(X\) vanishes. Define the self-adjoint block
\[
 K=\begin{pmatrix}A & X\\ X & X A^\dagger X\end{pmatrix}.
\]
Here \(\dagger\) on \(A\) denotes the Moore–Penrose inverse, not an adjoint. The generalized Schur complement gives \(K\succeq0\). Also \(K\preceq I\), because \(X(A^\dagger+(I-A)^\dagger)X\preceq I\). For the last inequality, on the interior eigenspace set \(D=A(I-A)\); then \(D^{-1/2}X^2D^{-1/2}\preceq I\) implies that \(D^{-1/2}X\) is a contraction. The first-block compressions of \(1,K,K^2\) are \(I,A,B\). The spectral projections of \(K\) furnish the measure on \([0,1]\) with at most four atoms in the two-source case. Undo the normalization and multiply the atomic weights by \(1+u^2\) to return to \(dG\). This asserts exactness of the *closed* abstract cone, not realizability of endpoint atoms or independent phases by an interacting Wilson theory.

If true \(Q=\int z^2dG\) data are available as well, instead push \(dG/(1+u^2)^2\), and write \(S_j\) for its moments through degree four. The joint constraints are the degree-four interval cone with
\[
 I=S_0+2S_2+S_4,\quad J=2(S_1+S_3),\quad H=S_0-S_4,\quad Q=4S_2.
\]
In particular these are linear constraints and retain the *same* matrix measure and both arcs.

## A direct quantitative overlap certificate

For a source \(Y=E,B\) of nonzero diagonal mass \(I_Y\), choose a unit reference point \(v_Y=(z_Y,h_Y)\) on the quarter circle and set \(R_Y=2(I_Y-z_YJ_Y-h_YH_Y)\). This is the exact integrated squared distance from \(v_Y\), not a fitted variance. If \(d=\|v_E-v_B\|>0\), split the arc at its points nearer \(v_E\) or \(v_B\). Triangle inequality and Markov give two opposite leakage bounds, at most \(4R_B/d^2\) outside the \(B\)-near set and \(4R_E/d^2\) outside the \(E\)-near set. For the affine cross kernel \(k\), positivity and Cauchy–Schwarz on the two sets then yield
\[
 \left|\int k\,dG_{EB}\right|
 \le \frac{2\|k\|_\infty}{d}
  \left(\sqrt{I_E R_B}+\sqrt{I_B R_E}\right).
\]
A simple rational example is \(I_E=I_B=1\), \((J_E,H_E)=(3/5,4/5)\), \((J_B,H_B)=(4/5,3/5)\). Both \(R_Y\) vanish for these two points and the true cross overlap is zero, whereas the first-moment diagonals alone permit nonzero overlap. Feasible data with nonzero \(R_Y\) give a quantitative margin, without a new gap moment. The interacting folded midpoint readings have not been supplied; no sign or score conclusion follows without them.

The two-by-two noncommuting dilation and its second compression were independently checked in 2,048 exact rational fixtures.
