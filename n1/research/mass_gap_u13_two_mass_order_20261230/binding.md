# From measured comparisons to the signed mass estimate

## A finite test, allowing errors

Use [the notation of the comparison](comparison.md), where $0<v\le1/2$ and $|h|\le1/2$. The squared masses are $v_-,v,v_+$. Suppose there exist real $a,b,R$ such that
$$
 e^{a+bw-R}\le Z(w)\le e^{a+bw+R},\qquad w\in\{v_-,v,v_+\}.
$$
Here $Z(w)$ is the original total at mass $\sqrt w$. Then $e^{-4R}\le C\le e^{4R}$, since the constant and linear pieces cancel exactly. This is [centered_fit](WardMassOrderDiagonal.lean). In particular, the coefficient $b$ may diverge at any rate.

Let $f,g$ be measurable functions of the independent pair, and $w_*$ any nonnegative integrable penalty on the pair. On $\{w_*<1\}$ require only
$$
 f(U,V)\le Y(U)+e,\qquad Y(V)\le g(U,V)+d .
$$
For instance $w_*$ can be the indicator of a set on which a numerical trace calculation has no certificate. Write $\widehat P_c=\Pr(f+c\ge g)$. For every natural $L$ and real $p$,
$$
 \widehat P_c >
 \mathbb E w_*+ e^{c+e+d+4R}\big(p+e^{-Lh^2/32}\big)^2
 \quad\Longrightarrow\quad \pi_0(|\nu|\le L)>p.                    \tag{6}
$$
Indeed $\widehat P_c\le\mathbb E w_*+P_{c+e+d}$ by [the pointwise comparison](WardMassOrderApproximate.lean). Equations (2)–(3) of [comparison](comparison.md) bound the latter order probability by $e^{c+e+d} C D^2$. Outside the central window the integrand in $D$ is at most $e^{-Lh^2/32}$. See [Window](WardMassOrderWindow.lean) and [Integrated](WardMassOrderIntegrated.lean).

For fixed $h\ne0$, bounded $R,c+e+d$ above and a positive lower margin $\delta\le \widehat P_c-\mathbb E w_*$, choose a fixed $p>0$ with $2p<\sqrt{\delta}\exp[-(c+e+d+4R)/2]$ uniformly, then choose $L$ so $e^{-Lh^2/32}\le p$. This proves the window at $M=\sqrt v$. For either [bounded one-field test](WardMassOrderOne.lean), $B_\pm>p+e^{-Lh^2/32}$ suffices even without fitting $C$. For vanishing $h$ the same finite formulas hold, but a bounded $L$ no longer follows from this argument.

## The exact remaining evaluations

To state the connection explicitly, for positive dimensionless mass $s$ let
$F_s(z)=\mathbb E_{\pi_s}\exp(z\nu/2)$, using $\pi_s$ now indexed by the mass itself. The [ordered Pfaffian identity](../mass_gap_u13_axial_imbalance_20261230/original.md) identifies this with the original opposite-chiral partition ratio. Put
$$
 \mathcal B(A,B,z)=A(e^{2z}-1)+B(e^{-2z}-1),\qquad
 g_0=\log((1+\sqrt5)/2).
$$
Use one pair $A,B\in\mathbb C$ and the following finite inputs, with $D_0\ge0$, $u\ge0$.

1. Choose $0<q\le1$ and an integer $n\ge2$ with $(2L+1)(q+1/n)\le p$. Take $t>0$ with $2nt\le\pi$.
2. At the central mass $M$, for each $z=\pm ikt$ with $1\le k<n$, require $|e^{-\mathcal B(A,B,z)} F_M(z)|\le e^{D_0}$.
3. At the physical mass $m>0$, for $z=\pm g_0,\pm2g_0$, require $|e^{-u\mathcal B(A,B,z)} F_m(z)|\le e^E$.
4. Take $K\ge(D_0-\log q)/(1-\cos(2t))$ and $0\le4uK+4E\le1/2$.

A central window of probability $>p$ gives an atom with probability $>q+1/n$. The [one-probe proof](../mass_gap_u13_axial_imbalance_20261230/criterion.md) bounds $\operatorname{Re}(A+B)$ from the finite phase tests. Its four real evaluations then give
$$
 g_0^2\,\mathbb E_{\pi_m}\!\left[\nu^2 e^{g_0|\nu|/4}\right]\le256(uK+E).       \tag{7}
$$
For measurement (6), [measured_tail](WardMassOrderPhysical.lean) checks this entire finite implication with $p=(2L+1)(q+1/n)$ in Lean. See also [reversed_tail](WardMassOrderCriterion.lean) and [single_tail](WardMassOrderOne.lean). The index need not be measured to use these criteria. Estimates on the analytic partition function remain necessary.

## Specialization on the selected trajectory

Use the original unmarked [two-sign extraction](../post100_actual_physical_source64_20261230/U13/U10-actual-primary-signed-two-mass-family-polydisk-and-quadratic-scalar-source-binding-dec30.md) at a fixed period under its actual Local, Connected and terminal hypotheses. Keep its single set of quadratic coefficients $b_{20}, b_{02}, b_{11}$ and reference total $Z[0,0]>0$. In physical coordinates its scalar remainder has bound $C_R(s/r_N)^4$ and the compensated empty factor differs from one by at most $C_G(s/r_N)^2$ for maximum coordinate modulus $s\le r_N=c_*/\beta_N$. No quadratic coefficient bound is assumed.

Set $M=\kappa a_N/\beta_N$, $m=a_N\rho_N$, $u=(m/M)^2\to0$. Choose $\kappa>0$ small enough for the [two-radius specialization](../mass_gap_u13_axial_imbalance_20261230/binding.md) with $\xi=e^{2g_0}\kappa/c_*<1$ and $C_G\xi^2\le1/2$. This also covers both auxiliary diagonal masses since $\sqrt{1+|h|}\le\sqrt{3/2}<e^{2g_0}$. On the real diagonal the positive total has the affine log fit above with
$$
 a=\log Z[0,0],\qquad b=\operatorname{Re}(b_{20}+b_{02}+b_{11})/a_N^2,\qquad
 R=C_R\xi^4+2C_G\xi^2 .
$$
Take the modulus of the extracted identity and use $\big|\log |1+x|\big|\le 2|x|$ for $|x|\le1/2$. The same extraction with $A=(\kappa/\beta_N)^2 b_{20}$ and $B=(\kappa/\beta_N)^2 b_{02}$ gives $D_0=O(1)$ and $0\le E=O(u)$ by the cited specialization. A fixed positive success margin allows fixed $L,q,n,t,K$. Thus (7) applies for late cutoffs and gives the claimed rate.

This last application is a written argument. It assumes the stated signed estimates on the same bare trajectory and an actual positive lower margin. No independence of the two readings from their respective fields is assumed. The **fields** must have the original product law, or the comparison must be transferred to that law with a quantified error.
