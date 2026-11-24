# Physical normalization of the complete source density on a fixed complex gauge neighborhood

Use the cubic thermal sequence and the original $d_0,\varepsilon$ of the [unlifted sign estimate](sign.md). Put $h=m+d_0>0$, with $\varepsilon<1/2$, and retain all $j$ blocks with $n=3^j$, $c_j=(1-n^{-1})/2$, $p=2/(n-1)$. Write $Z_m$ for the **original signed physical partition**, integrated over all fine links and fermions. The [normalized block](../intrinsic/iterated_cycle_body.md) integrates back to that partition. For any complex terminal link take its polar form $V_e=U_e\exp(v_e\cdot\sigma)$ with $U_e\in SU(2)$, real $v_e\in\mathbb R^3$ and Pauli matrices $\sigma$. The tube $|v_e|\le t$ permits an independent perturbation at every terminal link.

In the density $c_j^{-6V_j}e^{\chi^TC\chi/(2c_j)}\rho_j(V,\chi,\eta)/Z_m$, take every coefficient of *strictly positive total source or terminal spinor degree*. Its absolute coefficient sum, with supremum on this complex tube taken separately at each coefficient, is at most
$$
\frac{K_0^{4V_j}e^{4\beta V_j(\cosh t-1)}(1+p/h)^{6V_j}}
     {(1-\varepsilon)(1-2\varepsilon)}
\,[\cosh X-1],\qquad
 X=h^{-1/2}\left[\frac{12V_j H}{\sqrt n\,c_j}
                       +\sum_{i\ {\rm original\ rows}} r_i u_i\right] .     \tag{1}
$$
Here $V_j$ counts terminal sites, $H$ is the common terminal Grassmann radius, $r_i$ the original radii, and $u_i$ are uniform original row norms. Rows may depend on all earlier gauge fields. They may also depend holomorphically on the terminal field when their stated norm bound holds throughout the tube. Nonzero coefficients include all terminal and original contacts other than the displayed, exactly removed, terminal Gaussian; no vacuum division at an individual complex background is used.

Indeed the real quaternion path mean gives $U_e^{-1}M_e=q_e I+i\mathbf q_e\cdot\sigma$ with $q_e,\mathbf q_e$ real and $q_e\le |M_e|$. Its complex real-part pairing obeys
$$
 \operatorname{Re}\operatorname{tr}(V_e^{-1}M_e)/2
                = q_e\cosh |v_e|.
$$
The Haar denominator $Z(\beta|M_e|)$ still depends only on the previous links. Monotonicity of $e^u/Z(u)$ on $[0,\beta]$ and the quaternion bound therefore give $|K(V_e,M_e)|\le K_0 e^{\beta(\cosh t-1)}$, with $K_0=e^\beta/Z(\beta)\le C(1+\beta)^{3/2}$ by the [real cap estimate](../../gauge_running/variational_history.md). Remove these last kernels in an absolute majorant. Expand the terminal pin into its $6V_j$ normalized row pairs by the [finite-rank identity](physical_terminal_window.md). Every remaining pair of rows costs at most $1/h$ in the original unpinned integral, with the single common signed factor in (1), including singular fine matrices. The earlier gauge transitions integrate to one after the row bounds. A positive degree $2k$ costs the product of the selected row weights times $h^{-k}$. Summing over distinct row sets bounds its coefficient sum by $X^{2k}/(2k)!$. This proves (1).

Suppose $g_N^2=K/\log N$ with $K>0$, $m\ge-(1-\eta)d_0$ for fixed $0<\eta<1$, and $V_j\le V_*$ for some fixed positive site count $V_*$. Fixed physical original resolutions with a finite number of bounded rows have $\sum_i r_i u_i\le C N^{-1/2}$. Also $n=N/V_j^{1/4}$ and $X^2\le C(1+\log N)/N$. The whole source norm on the left of (1) tends to zero at every fixed $t$ satisfying
$$
 16 V_* (\cosh t-1)<K .                                             \tag{2}
$$
More precisely its upper bound has the factor $N^{-1+(16V_*/K)(\cosh t-1)}$ times at most $C(1+\log N)^{6V_*+1}$. Any fixed support-cardinality weight costs at most $e^{aV_*}$ in terminal cells. To get absolute coarse Taylor norms take independent Pauli exponential coordinates around any real base. On a sufficiently small complex polydisk their polar norms obey $|v_e|\le t$, since the link operator norm is bounded by the exponential of the generator norm. Cauchy's formula, followed by summing the geometric series on any strictly smaller polydisk, costs a constant depending only on the radius ratio and $12V_*$. This also bounds every fixed derivative in these coordinates.

The proof supplies a fixed complex neighborhood for the joint source density divided by the actual original partition at fixed terminal physical resolution. A logarithm divided by the terminal vacuum at each complex field would additionally require a uniform zero-free region for that scalar; the [real conditional logarithm](physical_contact_norm.md) uses its proven signed lower bound on real fields.
