# Original heavy Ward signs as signed-energy regressions

Start from the [Wronskian and diagonal mismatch](WARD_HEAVY_WRONSKIAN_DIAGONAL_MISMATCH.md). All source weights below are the original full AP transfer weights at the heavy endpoint \(m=-1/2,\ \beta=4\log N,\ t=N/3\), including both arcs. The formulas use the positive common midpoint measure of complete electric and magnetic clover marks. The physical fields and source definitions are unchanged.

Let \(X=s z\in(-1,1)\) be the signed folded energy variable \(z=\tanh[(N/2-t)\omega]\), and \(F(X)=s\sinh\omega\) with \(F(0)=0\). Equivalently \(F(x)=\sinh(\operatorname{arctanh} x/(N/2-t))\) is strictly increasing. Retain any equal-energy mass at \(X=0\). Let \(\chi=E+B,\ \xi=E-B,\ U=c_2>0\). Use the normalized physical central full-current intensity \(\mu=d\nu_\chi/U\) on \(X\), and the polarization \(C=d(\Re\langle\chi,\xi\rangle\,d\nu)/d\nu_\chi\) after pushing both measures to \(X\); in a direct integral, it is the conditional full-current-weighted ratio. Here \(\Re\langle\chi,\xi\rangle=\|E\|^2-\|B\|^2\). Absolute continuity holds because \(\chi=0\) implies the unmixed difference vanishes on each label; no pointwise bound on \(C\) or absence of cancellation is required. Write \(K=F C\) and \(h=\mathbb E_\mu X=c_1/c_2\). From the exact native folded formulas,
\[
 G=U\mathbb E(XF),\quad A=-U\mathbb E F,\quad
 d=b-a=-U\mathbb E K,\quad e-m_B=U\mathbb E(XK).
\]
Consequently
\[
 W/U^2=\operatorname{Cov}(X,F),\qquad T/U^2=\operatorname{Cov}(X,K),
\]
and \(T/W\), when \(W>0\), is precisely an average of the secants \((K(X)-K(X'))/(F(X)-F(X'))\) with nonnegative pair weight \((X-X')(F(X)-F(X'))\), where \(X'\) is an independent sample. This supplies a concrete original-current-relative control target for the diagonal mismatch, including signs. In particular
\[
\begin{aligned}
 \frac{2P}{Z_N^2 U^2}
 &=\mathbb E F\,\mathbb E(XK)-\mathbb E K\,\mathbb E(XF)
   =\tfrac12\mathbb E[FF'(X-X')(C-C')],\\
 \frac{2\widehat\delta}{Z_N^2 U^2}
 &=\operatorname{Cov}(X,F+K).
\end{aligned}
\]
The prime denotes the independent second transition, not differentiation. The kernel formulas were cross-checked with 4,096 exact integer folded two-arc fixtures (2,405 dark labels with exactly vanishing full source and difference). Equal-energy weights contribute to the second line through \(\mu,h\); the first line has zero contributions from those weights.

## A native branch test without pointwise polarization

Let \(M_s=\int_{sX>0}|F|d\mu>0\); normalize each \(|F|\)-weighted branch to mean variables \(x_s=\mathbb E_s X,\ c_s=\mathbb E_s C,\ v_s=\operatorname{Var}_s(X),\ \kappa_s=\operatorname{Cov}_s(X,C)\). The independent-energy expansion gives
\[
 \frac{2P}{Z_N^2 U^2}
 =(M_+-M_-)(M_+\kappa_+-M_-\kappa_-)
   -M_+M_-(x_+-x_-)(c_+-c_-).
\]
Indeed the exact two branches contribute \(\sum_s M_s^2\kappa_s\); the paired opposite branches contribute \(-M_+M_-[\kappa_++\kappa_-+(x_+-x_-)(c_+-c_-)]\). Thus equal \(|F|\)-weighted branch masses remove *all* intrabranch terms, independently of their signs, and give the strict negative target as soon as \(c_+>c_-\). More generally the coefficient of intrabranch uncertainty is the actual difference of native branch masses, not their sum.

For a bound from positive readings, let \(B_s\) be the original \(|F|\)-weighted wrong-source branch intensity divided by \(U\), namely \(B_+=I_+^B/U,\ B_-=I_-^E/U\); put \(\epsilon_s=\sqrt{B_s/M_s}\). On branch \(s\), \(\xi-s\chi\) is twice the wrong component, with one immaterial sign. Conditional Cauchy gives \(\mathbb E_s(C-s)^2\le 4\epsilon_s^2\) including where \(\chi\) cancels. Therefore \(|\kappa_s|\le 2\epsilon_s\sqrt{v_s}\) and \(c_+-c_-\ge2-2(\epsilon_++\epsilon_-)\). A sufficient negative bound is that
\[
 2|M_+-M_-|\sum_s M_s\epsilon_s\sqrt{v_s}
 -M_+M_-(x_+-x_-)[2-2(\epsilon_++\epsilon_-)]<0.
\]
Use the exact \(c_s\) in place of its lower bound when available: \(c_s=(I_s^E-I_s^B)/I_s^\chi\). As \(F(1+C)=2F_++F(C-s)\) on the branches and zero at \(X=0\), Cauchy on the same positive branch laws also yields
\[
 \frac{\widehat\delta}{Z_N^2 U^2}
 \ge M_+(x_+-h)-
     \sum_s\sqrt{M_s B_s[(x_s-h)^2+v_s]}.
\]
The ideal first term is nonnegative by monotonicity of \(F_+\) in \(X\); it is positive when a genuine positive branch has nondegenerate transitions that correlate with \(F_+\). One can replace \(v_s\) by the readily available upper bound \(|x_s|(1-|x_s|)\), since \(|X|\le1\). Thus the test can use only original central full ratio \(h\), same-branch \(I_s^\chi,J_s^\chi\), and wrong diagonal intensities, with no second gap moment and no comparison based on a bare source. Strict margins imply both target signs. These inequalities are sufficient, not necessary.

An independent simple shape criterion follows directly from the pair kernels: it suffices that \(C\) be nonincreasing within each half-line, ordered \(C(x_+)\ge C(x_-)\) across branches, and \(F(1+C)\) nondecreasing on the occupied signed energies. Strictness on positive pair mass gives strict sign; no such monotonicity is assumed in the branch test.

## Scope

The branch formula and test are exact or rigorous relaxations on the original interacting transfer, but the cutoff-uniform bounds on its actual native moments are not supplied. No frozen-field distribution, choice of phase or comparator replaces \(\mu\). This does not establish B08.3.3 or a score change. It identifies a route for the already required measurements: target imbalance-normalized intrabranch covariance and cross-branch polarization instead of a uniform pointwise mixed-source bound.

The cleared-denominator pair identities were also independently replayed on 2,048 exact signed fixtures, retaining the zero-gap label.
