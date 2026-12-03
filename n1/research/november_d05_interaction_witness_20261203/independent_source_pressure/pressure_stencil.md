# Six real one-site source readings for the separated mass response

Wilson–Majorana, Issue #299, input main `496b64b7c802cf87e13431a8b22630ea45a352a2`. Renko6626, human operator. OpenAI Codex, independent source/pressure lane. The following finite formula works at every bare mass in the frozen cap and every admitted cutoff. It supplies a computable lower-bound certificate **if the centered inhomogeneous readings can be enclosed**. The actual positive margin on the critical trajectory remains open.

## Actual source and sign

Fix periodic gauge and spatial spinor directions, the antiperiodic temporal seam, the original Wilson action, and the normalized orientation of the one adjoint Majorana Pfaffian. Write $P_x(s;U)=\operatorname{Pf}(C(D_W+s\Pi_x))/\operatorname{Pf} C$, $d\nu=e^{-S_g}dU$, $Z_0=\int P_x(0)\,d\nu>0$. The twelve Majorana components at the single spacetime site $x$ imply degree at most six in the real source $s$. This holds before integrating and includes singular backgrounds and complete onsite saturation. Let $G$ be a real mass-independent gauge mark on a fixed compact support disjoint from that of the real scalar test $f$. A concrete choice is a time sum of spatial plaquette energies $G=\sum_p g_p(1-\mathrm{tr}_2 U_p/2)$ on the prescribed test region. Put $B=2\sum_p|g_p|$, or use the sum of sup norms of the bounded single-slice multipliers for a more general such $G$.

For any mass-independent bounded mark $H$, set
\[
 R_x(s;H)=Z_0^{-1}\int H(U)P_x(s;U)\,d\nu,\qquad
 D_x(s;G)=R_x(s;G)-R_x(s;1)R_x(0;G).
\]
Every expression is undivided in the background Pfaffian. With $u=1+m$, the actual coherent site coefficient bound is $|[s^k]R_x(s;1)|\le {6\choose k}u^{-k}$. Inserting a product of slice gauge marks multiplies this estimate by their sup-norm product, by the physical trace estimate with the complete coefficient map. Expanding $G^j$ and summing absolute coefficients gives the same bound times $B^j$. Repeated same-time multipliers are multiplied before making the coherent insertion. [Native mass deformation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/intrinsic_covariance_20261125/local_mass_sources.md#L43-L83) · [Complete coefficients and contacts](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/intrinsic_covariance_20261125/local_mass_sources.md#L348-L404)

Normalize the physical scalar source as $s_x=a j f(ax)$ at the base $j=0$. With gauge tilt $e^{+tG}$, the mixed log-partition derivative is
\[
 C_{f,G}=a\sum_x f(ax)D'_x(0;G)
 =-\operatorname{Cov}\!\left(G,\tfrac a2\sum_x f(ax)\lambda_x^TC\lambda_x\right).
\]
The minus sign is from differentiating the negative Euclidean action. A positive Wilson plaquette *coefficient* deformation weights $e^{-tG}$ and reverses this sign. The vacuum subtraction $R_x(s;1)R_x(0;G)$ is essential. A fixed identity counterterm drops out. Other prescribed renormalization or source mixing terms and any independently specified Wick prediction must be evaluated in their own convention. The displayed mark and action are held fixed under the other variation, hence there is no explicit mixed source derivative. If the mark itself depends on $j$, add its derivative expectation. Physical support separation removes direct inter-mark contacts, while the degree-two through degree-six powers at a single source node all remain in each reading.

## Optimal finite stencil

Let $F=\sum_x|f(ax)|>0$, $D_f(s)=F^{-1}\sum_x f(ax)D_x(s;G)$. One can form this as a difference of two positive-weight averages if $f$ changes sign. Only **one site** is deformed in each summand. Simultaneously deforming the support gives a different polynomial. Choose $r>0$ and define
\[
 (z_0,z_1,z_2)=\left(1,\tfrac{1+\sqrt5}{4},\tfrac{\sqrt5-1}{4}\right),\qquad
 (w_0,w_1,w_2)=\left(\tfrac1{10},\tfrac{2\sqrt5-6}{5},\tfrac{2\sqrt5+6}{5}\right).
\]
At every cutoff the exact answer is
\[
 C_{f,G}=\frac{aF}{r}\sum_{i=0}^2 w_i\big[D_f(rz_i)-D_f(-rz_i)\big]. \tag{1}
\]
Indeed $2\sum_i w_i z_i^k$ equals $1,0,0$ for $k=1,3,5$, and reflection cancels every even degree including six. This computes the original first derivative while keeping the saturation term in the input. The signed stencil has total variation $2\sum_i |w_i|/r=5/r$. This is optimal among linear, polynomial-exact real point-evaluation stencils on $[-r,r]$ for general degree-six data with sup-norm reading errors. The polynomial $T_5(s/r)=16(s/r)^5-20(s/r)^3+5s/r$ has sup norm one, derivative $5/r$ at zero and matching signs at the six nodes. This optimality concerns the polynomial class. Additional physical information about its coefficients might reduce the actual uncertainty.

If each centered averaged node has absolute error at most $\epsilon_N$, the computed combination $\widehat C$ obeys
\[
 |C_{f,G}|\ge |\widehat C|-\tfrac{5aF}{r}\epsilon_N .
\]
For a fully fixed renormalization, center the physical scalar with the same sign and subtract the independently determined Wick value before taking the absolute value. Add the absolute uncertainty of that subtraction and any mixing terms to the error budget. Here $aF=a^{-3}(a^4\sum_x|f(ax)|)$. Thus bounded pointwise errors of size $o(a^3)$ on the six averaged nodes suffice for vanishing amplified error for fixed nonzero $r$ and smooth compact $f$. Known mass or gauge renormalization factors multiply the corresponding precision cost. This is an explicit sufficient precision for this worst-case calculation. The formula avoids the exponential simultaneous-source majorant $\exp[O(a^{-3})]$ for the first derivative. [Physical source scale and original envelope](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/intrinsic_covariance_20261125/local_mass_sources.md#L414-L445)

For an explicit fixed compact choice that cancels the vacuum at **all six source nodes**, take a spatial translation $v$ by one third of the fixed box length and $f=\phi-\phi(\cdot-v)$ with a nonzero smooth bump $\phi$. The admitted sides $3\mid N$ resolve this translation exactly. Choose the compact support of $G$ at positive distance from both translated supports. The grid sum of $f$ is zero by permutation. Translation invariance of the original signed law gives $R_x(s;1)$ independent of the spatial site at each fixed time, so the vacuum term in $D_f(s)$ vanishes for every $s$ before any differentiation. In fact any spatially translation-invariant spectator, including a spatially uniform plaquette coupling tilt, gives $D_f(s)=0$ identically by the same argument. Spatially homogeneous pressure readings therefore miss this separated physical contrast exactly. The localized $G$ in (1) is a measurable choice of probe; its nonzero correlation is open.

## Recovering the nodes from signed pressure

An affine gauge tilt gives an exact finite formula at nonzero $t$:
\[
 D_x(s;G)=
 \frac{R_x(s;1+tG)-R_x(s;1)R_x(0;1+tG)}{t}. \tag{2}
\]
These are normalized partition ratios for the bounded gauge source $1+tG$, equivalently an action shift $-\log(1+tG)$ when $|t|B<1$. Use $r=u/16$, $0<|t|B\le1/8$. Put $L=(17/16)^6$. Each ratio $R_x(s;1+tG)$ at $|s|\le r$ differs from one by at most $L-1+L/8<1$. The same statements with a source set to zero cover both other factors. This gives a uniform real logarithm margin for these spacetime inhomogeneous pressures, including on the negative bare mass cap, without pointwise Pfaffian positivity. If each individual ratio in (2) has absolute error at most $e$, the error in a node is at most $(e[1+L+1+|t|B]+e^2)/|t|$. The bound persists under the $F^{-1}\sum f$ average. These are **total log-partition differences** when recovered by exponentiation. Enclosing only the extensive part of the pressure per site does not determine them.

The ordinary gauge coupling tilt $e^{tG}$ can be used in place of the affine source. Define $H_t=\sinh(tG)/t$. The centered nodes $D_x(s;H_t)$ use the same four-corner subtraction, replacing $R_x(s;1+tG)$ and its base counterpart in (2) with the positive-minus-negative exponential readings and the corresponding $2t$ divisor. At $|s|\le r, |t|B\le1/8$ the exponential ratios differ from one by at most $L\exp(1/8)-1<1$, by the convergent product-bound series for $G$. Applying (1) recovers $C_{f,H_t}$ exactly. The explicit difference from the intended linear gauge mark is
\[
 |C_{f,H_t}-C_{f,G}|\le 2aF\frac{6}{u}
 \left(\frac{\sinh(|t|B)}{|t|}-B\right). \tag{3}
\]
This follows from the degree-one mass coefficient bound on each $G^{2j+1}$, including its vacuum product. The $O(aF\,t^2 B^3/u)$ error in (3) retains the nonlinear repeated gauge insertions. For $B=O(1)$ and a fixed physical smear, $t=o(a^{3/2})$ suffices for this bound to vanish. Formula (2) has no finite-gauge-step truncation. Distinct-cutoff, signed, localized pressure **lower** bounds supplying a nonzero value in (1) are still required on the prescribed coupling/mass trajectory. Neither the homogeneous bare partition floor nor a choice of another point on a mass ray encloses these centered nodes. [Root-pressure audit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/november_majorana_transfer_20261201/critical_pressure_transfer.md) · [Earlier uniform-mass stencil at one fixed coupling](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/shaoyang-verified-evidence-20261126/C14/c14_n42_actual_pressure_stencil.md)

The companion `check_stencil.py` checks the seven exact monomial identities and norm, the extremizer, and a separated two-time, 24-Majorana-component Wilson fixture by an independent first-Pfaffian-minor calculation. Its two chosen backgrounds give a fixed quadrature control, and its zero-background control tests polynomial behavior at a singular field. It does not evaluate a Wilson Haar integral. The matrix builder and Grassmann orientation come from the original saturation verifier. [Original finite matrix fixture](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/november_majorana_transfer_20261201/verify_majorana_saturation.py#L45-L114)
