# Actual compact pressure after the local classical subtraction

Use the exact centered tagged October step with prescribed reflection-symmetric input ${\cal R}_j$, and the admissible real terminal bases $V_0$ of [the compact relative theorem](october_history_uniform_nonlinear_reference_step.md). The independent chart variables are those of [the actual classical comparison](october_actual_intrinsic_classical_compensation.md). This note bounds the pressure, with no replacement of its exact compact integration domain or probabilities. It applies uniformly over $j$, volumes, admissible real bases, and their holonomies. All support weights refer to connected one-step cells.

Let $v=v(V_0)$ be the common real stationary fine field, $G_*=G_{\rm sm}(v;V_0)$ the gauge energy including the terminal bond prices, $H$ its Hessian, and $J(v)$ the product of the principal Haar Jacobians at $v$, with the normalized orbit Haar factors included by integration. With one of the coefficient support norms of the companion notes, there are $a,c,g_0,C>0$, independent of $j$, such that at Pauli radius $s=cg$, $g\le g_0$, the gauge-only scalar partition $Z_j^{\rm g}$ satisfies
\[
 \log Z_j^{\rm g}(V^\zeta)=
 -\frac{S_{\rm cl}(V^\zeta)}{g^2}
 +\log C_{\rm ker}(g)+d|\Lambda_c|\log g
 +\log J(v)+\frac{d|\Lambda_c|}{2}\log(2\pi)
 -\frac12\log\det H+\mathcal E(\zeta),
 \qquad \|\mathcal E\|_{a,s}\le Cg.                    \tag{1}
\]
Here $C_{\rm ker}$ is the exact product of original bond normalizations, $d=732$, and $S_{\rm cl}$ is the analytic stationary gauge energy with the continued terminal field. The four Gaussian and Haar terms on the right are evaluated at the fixed real $V_0$. In particular their differences cancel in the actual same-chart scalar quotient. For $\delta(V_0)\le A g$, the curved classical comparison gives
\[
 \left\|
 \log\frac{Z_j^{\rm g}(V^\zeta)}{Z_j^{\rm g}(V_0)}
 +\frac{{\cal R}_{j+1}(V^\zeta)-{\cal R}_{j+1}(V_0)}{g^2}
 \right\|_{a,cg}\le C_A g .                             \tag{2}
\]
This concerns the exact gauge-only marginal of a prescribed input. The bound in (2) does not give a full compact envelope for the generated scalar body.

## Extending only the interpolation variables

Use the positive finite-range polynomial $T$ in the [long Mayer estimate](october_history_unbounded_long_mayer.md), and $u=v+w=v+gT\phi$. Its range, condition number and weighted rows are fixed uniformly. Use a small fixed norm weight after $T$ has been chosen. To interpolate away the Haar indicators we need the gauge energy at all $\phi\in\mathbb R^{d|\Lambda_c|}$. At each independent edge use $\bar u_e=u_e$ within the principal Haar ball and $\bar u_e=v_e$ outside that ball. Set $\bar w=\bar u-v$. Boundary values may be assigned either way since the original Haar measure of the boundary is zero. For all gauge energies and all site and bond probabilities in the interpolation evaluate the original compact expressions at $\bar U=E(V_0)\exp(i\bar u\cdot\sigma/2)$. Add the scalar cost $c_1\|w-\bar w\|_2^2$ to the extended energy, with any fixed $c_1>0$. On the actual principal domain this changes neither the integrand nor the probabilities. Since $v$ has a fixed margin in that ball, the extension affects an edge only if its $|w_e|$ exceeds a fixed positive constant. The lower bound on the extension follows from the original tagwise relative theorem and
\[
  c_2\|\bar w\|_2^2+c_1\|w-\bar w\|_2^2
       \ge c_3\|w\|_2^2.
\]
Every possible site and bond tag is included in this estimate, with the exact extended probabilities of the normalized original tag sums.

Subtract from the extended relative exponent the full common quadratic, evaluated at the *unclipped* $w$. The remaining potentials $\Phi_Y$ are each divided by $g^2$. Use one label for every reference path pair, one per bond-tag potential, and one per local stabilizer and added extension cost. Put no division by a tag weight into $\Phi_Y$. Here is the coefficient estimate needed for both the Hessian subtraction and the interpolation:
\[
 |\Phi_Y|\le\epsilon_Y\sum_{x\in Y}|\phi_x|^2,
 \qquad
 g^{-1}|\Phi_Y|\le\epsilon_Y\sum_{x\in Y}|\phi_x|^3.     \tag{3}
\]
For finitely supported short labels $\epsilon_Y$ can be a uniform fixed constant after the whitening range is fixed. For long reference paths it is the exponential path coefficient times a polynomial in length and whitening range. To check this, Taylor each unscaled smooth compact reference atom through order two with $\bar w$ before subtracting its linear and quadratic. The derivative estimates give second and third powers of the sum of edge variations along its paths and faces. Coefficient placement counts are polynomial, as in the previous long Mayer argument. For the finite-support actual bond-tag cost, the same Taylor estimate holds on the common smooth branch. On its complement at least one local angle difference exceeds a positive threshold, so the compact price plus its subtracted Taylor polynomial satisfies both the quadratic and cubic bounds. The constant, linear and quadratic terms there are the common ones at $v$. The complete linear sum vanishes at $\bar w$ by exact stationarity. The difference between the full quadratics at $\bar w$ and $w$ is assigned to their original labels and supports. A path quadratic term changes only if some angle on its own support crosses the fixed extension margin. Thus that difference satisfies both powers in (3) as well, with no loss except polynomial length factors. The added extension cost has the same estimates at each edge. The finite-range $T$ and its row bounds now give (3).

To vary the terminal field, extract exactly its static per-bond price change $\mathcal T(\zeta)$ at $U_*=E(V_0)e^{iv\cdot\sigma/2}$. For each bond write the remaining exact marked price difference, before division by $g^2$, as
\[
 \ell_e(\zeta)[w]+g^2R_{e,t}(\zeta),
\]
where $\ell_e(\zeta)$ is the linear fine derivative at $v$, common to every tag $t$. It is evaluated at the raw $w$. Its coefficient norm is at most $C s\sum_{e'\in X_e}|w_{e'}|$, by the exact price difference formula of the [one-copy proof][onecopy]. Its remaining coefficient norm is bounded by $C s\sum_{e'\in X_e}|w_{e'}|^2$. At low angles this is the ordinary remainder of the smooth predictor in that formula. Outside the fixed small-angle cover the exact difference is uniformly $O(s)$, the linear approximation is $O(s\sum|w|)$, and the extension affects the approximation only past a fixed threshold. Enlarge $X_e$ by the finite whitening neighborhood. In scaled variables the bounds are
\[
 g^{-2}\|\ell_e(\cdot)[w]\|_s\le Cc\sum_{x\in X_e}|\phi_x|,
 \qquad
 g^{-1}\|R_{e,t}\|_s\le Cc\sum_{x\in X_e}|\phi_x|^2.      \tag{4}
\]

## Exact interpolation and one derivative mark

Keep the product standard Gaussian reference and the full Hessian residual $T^THT-I$. As in the long Mayer theorem, split the residual into the finite whitening defect of the finite-range truncated Hessian and the long exponentially decaying tails. For $0\le\theta\le1$, multiply each purely gauge remainder by $\theta$ in its exponential, and for each bond use the literal local factor
\[
 \sum_t p_e(t;\bar U,s_x,s_y)
       \exp[-\theta(\Phi_{e,t}+R_{e,t})] .                  \tag{5}
\]
The common linear source $\sum_e\ell_e[w]/g^2$ is present at every $\theta$ as a product of local exponentials. Thus (5) has the original exact normalized sum at $\theta=1$ and equals one at $\theta=0$. It needs no logarithm or complex fractional power of a bond sum on rough fields. Use the original uniform counting probability for site tags and the original independent orbit Haar variables. If $P_x=\mathfrak f p_x(s_x;\bar U)$ is the exact site factor and $h_e(u)=J_e(u_e)1_{u_e\ \mathrm{principal}}/J_e(v_e)$ the exact Haar ratio, use $P_{x,\theta}=1+\theta(P_x-1)$ and $h_{e,\theta}=1+\theta(h_e-1)$. The normalization remains outside, including the exact Jacobian of the finite change $u=v+gT\phi$. Write $I_\theta(\zeta)$ for this interpolated integral, after the external static factors. At $\theta=1$ it is the original measure with its external constants removed. At $\theta=0$ it is precisely the full real $H$-Gaussian with the linear analytic source. At every $\theta$ the real unmarked exponent before averaging bond tags is a convex combination of the full quadratic and the extended exact relative exponent, so it has a common strict lower bound $\alpha\sum_x|\phi_x|^2$ on all real $\phi$.

Introduce one scalar mark $t_*$. For each $\theta$-dependent factor $F$, replace it by
\[
 F+\frac{t_*}{g}\partial_\theta F.                         \tag{6}
\]
This includes factors that can vanish. There is no division by $F$; in particular $P_x$ may be zero and $h_e$ may have a hard zero. The constant and linear coefficients of this finite product, or of its absolutely convergent factor expansion, give $I_\theta(\zeta)$ and $g^{-1}\partial_\theta I_\theta(\zeta)$ exactly.

The scaled derivative of $P_{x,\theta}$ is zero on its full local smooth-branch region. Outside that region its bounded difference divided by $g$ is at most $C\sum|\phi_x|$ since $\sum_{e\in X}|w_e|$ then exceeds a fixed threshold. For $h_{e,\theta}$ the same $C\sum|\phi_x|$ bound follows from the uniform local Lipschitz bound on $J_e$ when all variables are close to $v$, and from the fixed threshold and bounded hard ratio otherwise. After (6), the complete factors are therefore bounded by $C(1+C'|t_*|\sum|\phi_x|)$ everywhere. Good support increments of these factors cost at most $C(g+|t_*|)r$, for fixed good threshold $r$. A short gauge or bond exponential, with its derivative mark, costs the tagwise unmarked real weight times
\[
 \exp\bigl(\|R_{e,t}\|_s\bigr)
 \left[1+C|t_*|\sum_{x\in X}( |\phi_x|^3+
                                       c|\phi_x|^2)\right]
\]
by (3) and (4); omit $R_{e,t}$ for a purely gauge factor. Good increments are uniformly small by $g,c,|t_*|$ at fixed $r$. On a bad collar, the degree-three mark factor fits into a Gaussian reserve, using
\[
 \log(1+A S_3)\le C A^{2/3}\,S_3^{2/3},
 \qquad S_3=\sum_{x\in X}|\phi_x|^3,
 \qquad S_3^{2/3}\le\sum_{x\in X}|\phi_x|^2 .
\]
The lower-degree factors fit the same reserve with a fixed cost per site; this follows from $log(1+y)\le y$ and the corresponding linear and quadratic Young bounds. The common linear marked source is handled by (4) and Young's inequality, at a small fixed $c$. Count only one short factor per original label, so all incidence constants after the fixed whitening are finite and volume-independent.

For a long factor the increment after (6) is $v_Y=e^{-\theta\Phi_Y}(1-t_*\Phi_Y/g)-1$. Give each such label a separate auxiliary Cauchy circle $|z_Y|=\epsilon_Y^{-1/2}$. On the circle,
\[
 1+|z_Y|\|v_Y\|
 \le
 \exp[(1+|z_Y|)|\Phi_Y|]
   \left(1+|z_Yt_*|\,|\Phi_Y|/g\right).
\]
Hence its cost at Gaussian sites is at most
$C(\epsilon_Y+\sqrt{\epsilon_Y}+|t_*|^{2/3}\epsilon_Y^{1/3})  \sum_{x\in Y}|\phi_x|^2$, while Cauchy extraction pays
$\sqrt{\epsilon_Y}$ for each selected long label. The true Hessian tail factors, independent of $\theta$, use the same bound with no derivative term. Summing weighted rows over long labels is exponentially small at a sufficiently large fixed truncation. This holds also for the cube-root cost, since path counts and whitening enlargements have only polynomial overhead. These estimates are coefficient norms at the full commuting Pauli radius and the scalar mark disk.

For completeness, when bounding a bad component keep every short factor touching its bad set in the disjoint collar, and extend its Gaussian variables by zero outside the collar. The real interpolation lower bound is global by the extension. Omitted short factors now have good support and omitted long potentials spend at most their reserved Gaussian fraction. The derivative-mark factors just estimated spend at most another fixed fraction of the Gaussian exponent, since each short label meets only a bounded number of collars and their site incidences are uniformly bounded. Haar and site factors cost fixed constants per incidence, including their exact hard zeros. This gives a collar integral bound
$\exp[-c_4r^2|B|+C_N|\Gamma_B|]$
with a further uniform small Gaussian reserve for long Cauchy marks. The complete factors (6), including those with a formerly zero Haar or site value, enter exactly on their assigned short supports. Their good increments and the normalization of the Gaussian good-ball measures yield the same disjoint-collar one-copy component expansion as before.

Choose truncation first, then $r$, then $g,c$ and a uniform mark disk $|t_*|\le\tau$. All the original weighted rooted smallness conditions hold at these radii: the long budgets decrease exponentially, the collar smallness follows by $r^2|B|$, and the remaining short good bounds decrease with $g,c,\tau$. The finite residual of the polynomial whitening also fits, since its exponential truncation bound times the polynomial $r^2$ is arbitrarily small. The same two Mayer regroupings therefore give a bounded connected logarithm in the absolute Pauli-and-$t_*$ coefficient norm, uniformly for all real $\theta\in[0,1]$. This use of the connected expansion relies only on the already proved one-copy and Gaussian-majorized long-factor estimates and the explicit new derivative bounds above. All constants and independent Gaussian Jacobians have remained outside the polymer sum.

Taking the coefficient of $t_*$ in the connected logarithm gives, exactly,
\[
 [t_*]\log I_\theta(\zeta,t_*)=g^{-1}\partial_\theta
                                     \log I_\theta(\zeta).
\]
The support norm of the left side is uniformly bounded by the connected estimate divided by $\tau$. Finite-volume differentiation is justified by the same Gaussian reserve and the absolute integrability of the first marks. Analytic logs are fixed by the positive value at $\zeta=t_*=0$; the connected expansion continues the same branch for every $\theta$. Integrate the coefficients from $\theta=0$ to one. This proves the rooted estimate
\[
 \|\log I_1(\zeta)-\log I_0(\zeta)\|_{a,s}\le Cg.        \tag{7}
\]

## Gaussian end and curved compensation

Let $\ell=\sum_e\ell_e$ as a fine-variable force. At $\theta=0$, exact completion of the square gives the marked logarithm
$\ell^TH^{-1}\ell/(2g^2)$ plus the free reference Gaussian constants, including $-\tfrac12\log\det H$ after the external $\det T$ is restored. There is no complex integration shift in the proof; this formula holds by the complete entire Gaussian exponential series. The stationary energy in the chart with frozen fine coordinates agrees with the stationary energy in the moving-predictor chart for small real marks because they are coordinates on the same forest-gauge links. The equality extends to complex marks by analyticity. In the frozen fine coordinates the actual stationary solution obeys
\[
 w_*(\zeta)=-H^{-1}\ell(\zeta)+O_{a,s}(s^2),\qquad
 S_{\rm cl}(V^\zeta)
 =G_*+\mathcal T(\zeta)-\frac12\ell^TH^{-1}\ell
                          +O_{a,s}(s^3).
\]
This uses the supported actual Hessian inverse of the companion curved proof in fixed real coordinates. More directly, the analytic fine Hessian at the marked field differs from $H$ by $O_{a,s}(s)$, the marked force is $O_{a,s}(s)$, and the quadratic cancellation in the classical value gives the same cubic estimate. No numerical inverse at a variable coarse background is assigned to a path without its support there. Dividing the cubic by $g^2$ costs $O(g)$ at $s=cg$. Equations (1) and (7) now follow, and the actual classical comparison and subtraction of the exact chart constant give (2).

The same proof includes a positive lifted bare pinned Wilson–Majorana Pfaffian if its all-compact real scalar logarithm has the established exponentially supported analytic decomposition and its pin is independent of the terminal gauge mark at zero retained fermion. Extract the exact value at $U_*$ as a further real constant, and give each remaining atom $P_Y(\bar U)-P_Y(U_*)$ the factor $e^{\theta(P_Y(\bar U)-P_Y(U_*))}$ with its derivative mark (6). A first derivative and the same path incidence bound give
\[
 g^{-1}|P_Y(\bar U)-P_Y(U_*)|
    \le \epsilon_Y\sum_{x\in Y}|\phi_x|.
\]
For the short labels this costs a Gaussian reserve by Young's inequality, and for long labels the same auxiliary extraction handles it with $O(\sqrt{\epsilon_Y})$ local linear cost. This conditional variant assumes the positive bare pinned scalar throughout.

[onecopy]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/186
