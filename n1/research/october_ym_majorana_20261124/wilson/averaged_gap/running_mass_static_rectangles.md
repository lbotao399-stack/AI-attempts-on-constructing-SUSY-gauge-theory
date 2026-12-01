# Static rectangles at the negative Ward mass

Issue 149, Wilson–Majorana B08.3. Human operator Li Botao. OpenAI Codex, calculation on `9e265c62664be6b668f73458533a6ffb99ff72e4`. On the all-antiperiodic torus, for every $|m|\le1/2592$ and every coordinate rectangle of sides $1\le w,j<N$, the original oriented expectation satisfies
$$
 \left\langle\tfrac12\operatorname{tr} U_{w,j}\right\rangle_m
 \ge \left[\frac{I_2(\beta)}{I_1(\beta)}\right]^{wj}.
$$
Here $I_1,I_2$ are the modified Bessel functions from the fundamental Wilson one-link kernel. The lower bound is positive for every $\beta>0$. It holds even when the original gauge marginal is signed.

**One plaquette.** Put $q_P=\operatorname{tr}U_P/2$ for a temporal plaquette $P$. At $0\le s<\beta$ the [actual electric-kernel insertion](../signed_window/temporal_plaquette_transfer.md) gives $|\langle e^{s(1-q_P)}\rangle_m|\le c_\beta(s)$, with
$$
 c_\beta(s)= e^s\frac{I_1(\beta-s)/(\beta-s)}{I_1(\beta)/\beta}.
$$
Both sides equal one at zero. The right derivative inequality for the signed expectation gives $1-\langle q_P\rangle_m\le c'_\beta(0)=1-I_2(\beta)/I_1(\beta)$, using $(I_1(\beta)/\beta)'=I_2(\beta)/\beta$. Also $c'_\beta(0)\le3/(2\beta)$ by differentiating the one-link upper bound $(1-s/\beta)^{-3/2}$ at zero.

**Two transfer directions.** For spatial width $w$ take the matrix of the whole open straight path divided by $\sqrt2$ as the isometry into the two endpoint charge space in the [static transfer calculation](positive_mass_static_ribbon.md). Internal vertex rotations cancel. Its norm and the common kinematic normalization are unchanged for each $w$. At negative mass the [original positive canonical slice density](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) and the positive link convolution still give positive transfers on both invariant spaces. The ratio spectrum includes both thermal arcs with their actual lengths. Jensen in the $j$ direction gives $F(w,j)\ge F(w,1)^j$, where $F$ denotes the oriented fundamental half-trace of the rectangle. Taking the other axis as transfer time gives $F(w,1)\ge F(1,1)^w$ for the same physical all-antiperiodic field integral; reversing the loop conjugates its real trace. The one-plaquette bound proves the result.

**The original charged source weights.** On the [strict running-mass strip and even mesobox refinements](../signed_window/critical_mass_subpole_signed_chessboard.md), let $F_k(m,s)$ be the original undivided complementary comass of degree $2k$, $s$ any of the sixteen real spin seams, $Z_{m,s}$ its original oriented partition, and let $dW$ be the unnormalized Wilson gauge weight. Use the positive measure
$$
 d\rho=Z_{m,s}^{-1}\max_{k\ {\rm source\ degrees}}(c/\beta)^k F_k(m,s)\,dW
$$
with the source constant of the signed estimate. It is dominated by that estimate's positive lift, of mass $1+O(e^{-c'\beta^2})$ in the same units and within $O(e^{-c'\beta^2})$ in variation of the all-antiperiodic oriented functional after normalization. These comparisons hold uniformly for $-b/\beta\le m\le0$ at fixed $b<b_{\rm pole}$ and include $m=-12/(25\beta)$. For the bounded nonnegative chord square the rectangle bound gives
$$
 \int |U_{w,j}-I|^2\,d\rho
 \le 2\left[1-\left(\frac{I_2(\beta)}{I_1(\beta)}\right)^{wj}\right]
        +C e^{-c'\beta^2}
 \le \frac{3wj}{\beta}+C e^{-c'\beta^2}.
$$
For a single falling stiffness $s'=\beta/2$ the positive lift also integrates the exponential of the scaled chord square with a uniform bound, by the [one-face variation estimate](../signed_window/critical_mass_subpole_curvature_clusters.md): the test supremum $e^\beta$ costs $e^{\beta-c'\beta^2}$ in the comparison. Fill the rectangle with $wj$ distinct plaquettes. Ordered telescoping in strips gives a sum of their chords as an upper bound for the boundary chord. By convexity, $Y=\sqrt\beta\,|U_{w,j}-I|/(wj)$ therefore has $\int e^{c_1Y^2}d\rho\le C$. Its second moment is bounded by $C/(wj)$ by the preceding estimate. Splitting its fourth moment at $Y^2=C'\log(2wj)$ proves
$$
 \int |U_{w,j}-I|^4\,d\rho
 \le C(wj)^3\log(2wj)/\beta^2 .
$$
These bounds retain all source degrees simultaneously at their declared radius and allow singular original fermion matrices. They give gauge transport control on rectangles of area $o(\beta)$. The signed physical current ordering at $N/3$ remains open.
