# The integrated first-block logarithm through two coarse derivatives

Human operator Li Botao. OpenAI Codex, 24 November 2026. Use the bare first averaged Wilson–Majorana block, $|m|\le1/2592$, $\eta=0$, and the fixed sufficiently small real plaquette-curvature rectangle in the [one-block construction](../compact_whitening/extraction.md). All coarse holonomies and all fine compact fields are included on this domain. Keep the full retained Grassmann polynomial at radius two; setting $\chi=0$ gives its scalar body. The density convention is relative to coarse Haar and the normalized Majorana measure $d_C\chi$.

## Two analytic radii for the physical remainder

Write $T=1+\log(1/g)$. Choose the polynomial degree and the Jacobian-walk cutoff $N=K=\lceil AT\rceil$, and the original compact-support cutoff $L_0=N+162$, in the [joint budget](../compact_whitening/budget.md). The constant $A$ is fixed so that $q^N,e^{-aL_0/2},(2\theta)^K\le g^3$ on the small-coupling interval: here $q,\theta,a$ are respectively the matrix-tail, Jacobian and compact-source constants of that budget. Choose the number of local center iterates $k\le C T$ with the linked contraction error $C4^{-k}\le g^6$ in (3) of the [center proof](../compact_whitening/center.md). Its approximate center is denoted by $U_k$. All geometry bounds in (2) of the budget persist; in particular the coarse argument count of a transformed link is at most $C v$, $v\le CT^4$, and $b^{-1}\le CT^8$.

Use the good-cell cutoff of (1) in that budget, **adding $8\log(1/g)$ inside the braces**. Thus $r^2\le CT^{12}$ still, and increasing $r$ in this way preserves every good smallness test for sufficiently small $g$. In the integrated bad-component cost the additional reserve is $g^8$ per bad center, since the negative radial exponent is $-a_*r^2|B|/2$. A factor $\tau$ per nonempty bad component is therefore allowed at absolute commuting radius $\tau_*=g^{-8}$. In particular its entire marked elementary rooted cost is still at most $b/16$. The reference good-cell probability is always computed with the actual $r$.

On this geometry there is a constant $c_0>0$ independent of $N,k,g$, volume and coarse center for which the choices

$$
 \rho_{\rm good}=c_0/v^2,\qquad \rho_{\rm bad}=c_0g^2/v^2
 \tag{1}
$$

work for the all-good and the unrestricted integrals, respectively. To verify the lower radii quantitatively, the finite gauge-center iterates and $I-H_k/32$ have a **fixed** complex outer tube by the linked contraction and fixed fluctuation stencil. The full $p$ compact-map steps send each arbitrary real input link into bounded matrices and inverses on a fixed smaller outer *coarse* tube by the uniform entrywise estimates in [map.md](../compact_whitening/map.md). Each such matrix uses at most $C v$ coarse coordinates. At common radius $\rho$ in these coordinates its nonconstant absolute coefficient norm, also for a group inverse, is at most

$$
 C[(1-\rho/s_0)^{-Cv}-1]\le C' v\rho
 \qquad (Cv\rho/s_0\le 1/4)
$$

with fixed $s_0>0$. The map's Jacobian-walk atoms have an available simultaneous coefficient radius at least $c/v$ by their per-vertex Cauchy estimate. The residual $R_N=(I+A_N)^pH_k(I+A_N)^p-I$ has complete row and column envelopes at most $C T^d q^N$ at (1), for some fixed finite $d$, from its finite range and the complex spectral tail. The force envelope is at most $C g^6$ there by the common outer tube. All central compact Pfaffian/source substitutions fit their original fixed fine radius after this Cauchy reduction.

For unrestricted fine inputs, the numerator and denominator estimate (3) of [stability.md](../compact_whitening/stability.md) costs at most $C t v\rho$ per kernel when $t v\rho$ is sufficiently small, $t=4/g^2$. The Wilson plaquette costs at most $C g^{-2} v\rho$. Their transformed root multiplicities are at most $C v$. The substituted compact Pfaffian costs at most $C v (v\rho)$, and the Jacobian log at most $C v\,\rho/(c/v)$. Thus the full nonconstant scalar budget $D_N(g,\rho)\le Cg^{-2}v^2\rho$ at $\rho_{\rm bad}$. Choosing $c_0$ small enforces its $2D_N\le1$ test and the nonzero normalized Haar denominator. For entirely good supports, the fixed physical kernel has $|\sqrt{\det M}-1|<1/4$ on the independent fine good-ray disk and fixed coarse outer tube at the small shifted center. Uniform analyticity of the dimensionless kernel there controls the $z^3$ remainder along the ray exactly as in [good.md](../compact_whitening/good.md). All short Cauchy costs use at most $Cv$ coordinates per output stencil or walk vertex; long Jacobian cycles use their per-vertex products, and arbitrary long original compact atoms use the already complete fine norm under link-by-link substitution. Consequently the purely good estimates hold at $\rho_{\rm good}$. They use no rough-denominator radius.

At $\eta=0$ only the first four nonzero weak families are needed. At $\rho_{\rm good}$ their combined rooted Mayer cost on the pure good measure is bounded by

$$
 \delta_{\rm good}\le C\left[
 vg(r^3+r+gr^2)+v r^2(N+1)^d q^N+
 v e^{-aL_0/2}+v(2\theta)^K\right]\le C T^{d'}g
 \tag{2}
$$

for a finite fixed $d'$, enlarged for any per-vertex good-Jacobian Cauchy cost. For the pure good sector all cells are under the conditioned product Gaussian, so even the long factors can be restricted to good input variables when taking these suprema. The fixed original compact Pfaffian and retained radius two are used before all enlargements. The unrestricted marked sum at radius $\rho_{\rm bad}$ has elementary cost at most $5b/32$, including $\tau_*$. The exact one-copy hard-component grouping applies with this mark. Let $\Xi(1)$ be the actual relative integral and $\Xi(0)$ the integral in which every cell is good. The two overlap-tree inductions and coefficient extraction in the **full absolute mark norm** give

$$
 \|\log\Xi(0)\|_{b,2,\rho_{\rm good}}\le\delta_{\rm good},\qquad
 \|\log\Xi(1)-\log\Xi(0)\|_{b,2,\rho_{\rm bad}}\le(5b/32)g^8 .
 \tag{3}
$$

Every term in the second difference carries at least one marked bad component. The common real restrictions of the all-good activities from the two radii are identical. Their holomorphic germs agree, since the compact substitution, hard indicators on the independent input coordinates, and same-background subtractions are identical. No Taylor radius is enlarged on a term containing a rough normalized kernel.

For a scalar or retained polynomial with its given support representation write its order-$h$ derivative bound for the supremum over root cells of the sum of $e^{b|Y|}$ times the absolute coefficients of **all** $h$ coarse Pauli derivatives at a real field, retaining Grassmann radius two. Ordered derivatives cost at most $h!$ times the total order-$h$ Taylor coefficient sum. Thus for $h=0,1,2$ the bound for $\log\Xi(1)$ is at most

$$
 h!\left[(v^2/c_0)^h C T^{d'}g+
            (v^2/(c_0g^2))^h(5b/32)g^8\right]\le C T^{d''}g .
 \tag{4}
$$

The statements are uniform in volume on the fixed real rectangle at this order of differentiation. Any fixed additional power of the support size, including the two displacement factors in the anchored curvature extraction, costs at most a fixed power of $b^{-1}$ after halving its exponent and leaves the bound tending to zero. This estimate controls the connected activities after full compact gauge integration. A pointwise Taylor remainder at one prescribed coarse link would not imply (4).

## Stationary action and the group determinant

For one averaged edge retain $q_e=\operatorname{tr}(V_e^{-1}M_e)/2$ and put $a_e=\sqrt{\det M_e}$ on the branch equal to one at the staircase. In this section $a_e$ is evaluated exclusively in the fixed small tube of the center. The leading classical action there is

$$
 \mathcal S_{\rm cl}(U;V)=S_W(U)+4\sum_{\substack{e\\\mathrm{coarse\ edges}}}(a_e-q_e).
$$

The actual normalized gauge action $\mathcal S_g$ is the one in the compact block. Its exact Haar logarithm, at $t=4/g^2$, obeys the [uniform formula (6)–(9)](../../stage35_followup_20261124/kernel_normalization/exact_normalization.md). Hence in the fixed local analytic norm, including any fixed number of derivatives on an interior tube,

$$
 \mathcal S_g
 =\mathcal S_{\rm cl}-\tfrac32 g^2
       \sum_{\substack{e\\\mathrm{coarse\ edges}}}\log a_e
       +\sum_{\substack{e\\\mathrm{coarse\ edges}}}
       g^2[\log(1+\varepsilon(ta_e))-\log(1+\varepsilon(t))],
 \qquad |\log(1+\varepsilon(ta_e))|\le4/t .
 \tag{5}
$$

The last terms have rooted norm at most $C g^4$ before division by $g^2$. Let $U_g$ and $U_{\rm cl}$ be the stationary fine fields of $\mathcal S_g$ and $\mathcal S_{\rm cl}$ in that same linked small ball. Their relative Pauli vectors exist by the center contraction; the local functions, gradients, Hessians and finite preconditioners for these two iterations differ in the rooted norm by at most $C g^2$, by (5). Subtract the contractions on their common ball. The factor $1/4$ gives $\|v_g-v_{\rm cl}\|\le(4/3) Cg^2$, and $\|v_k-v_g\|\le C4^{-k}\le Cg^6$. These norms have fixed positive background radius and support exponent on a sufficiently small fixed rectangle, by [center.md, (3)–(4)](../compact_whitening/center.md).

The gradient of $\mathcal S_{\rm cl}$ at $U_{\rm cl}$ vanishes in every fine coordinate. The exact integrated second-derivative formula along the segment of the two Pauli centers expresses the difference $\mathcal S_{\rm cl}(U_k)-\mathcal S_{\rm cl}(U_{\rm cl})$ as connected products with two factors $v_k-v_{\rm cl}$. Its rooted norm is at most $C g^4$. Substitution in the $\log a_e$ terms of (5) costs at most $C g^2$ in the log-density. This uses stationarity of the summed physical gauge energy; no individual plaquette gradient is set equal to zero.

Write $H_k$ and $H_{\rm cl}$ for the Hessians in multiplicative Pauli coordinates about $U_k$ for $\mathcal S_g$ and about $U_{\rm cl}$ for $\mathcal S_{\rm cl}$, respectively. In particular $H_k$ includes the additive-coordinate gradient times the second derivative of the group change. For the real finite whitening polynomial $L_N=(I+A_N)^p$, the central group Jacobian satisfies the exact identity

$$
 \log\det L_N=-\tfrac12\operatorname{Tr}\log H_k+
                    \tfrac12\operatorname{Tr}\log(I+R_N),
 \qquad R_N=L_N H_k L_N-I .
$$

Both real matrices have their positive branches. Each residual entry involves one radius-$O(T)$ ball and the rooted incidence costs a polynomial in $T$. The trace series of $R_N$ is therefore bounded at $\rho_{\rm good}$ by $C T^d q^N$ in the $b$-rooted norm: give its matrix-walk vertices their full support, charge a root to any visited ball and use the complete row envelope of the residual; the cyclic choice cancels $1/n$ for a walk of length $n$. The weight per ball is at most $e^{Cbv}$ and the summed envelope is less than $1/2$. This proves the determinant replacement also through order two at cost $C T^d q^N\rho_{\rm good}^{-2}$, with $d$ enlarged as needed.

For completeness the true center substitutions in the extensive determinants cost only $C g^2$ in a **fixed** support and coefficient norm. For connected matrix atoms whose supports contain both endpoints, use the maximum of their absolute weighted row, column and full support-root sums. A product has its root in either factor, with the other bounded by the corresponding row or column; twice this maximum is a submultiplicative norm. The proof of the center estimates makes $(I-H_0/32)^M$ small in this norm for fixed $M$ at the staircase, since its ball incidences cost $C M^8 q^M$. Thus $H_0^{-1}$ has a convergent connected geometric expansion in blocks of $M$ powers. On shrinking the same fixed rectangle the shifted Hessians differ little from $H_0$ in this norm by the finite-stencil linked Taylor estimate. All interpolations between $H_k$ and $H_{\rm cl}$ have uniformly bounded inverses in it. Their difference has norm at most $C g^2$ by (5) and the center estimates, including the group-coordinate terms. Integrating $\operatorname{Tr}[H_s^{-1}\partial_s H_s]$ on the straight matrix segment yields the asserted rooted Hessian log difference; a trace restriction only reduces the full endpoint/root sums up to the fixed component multiplicity. The absolute log at the staircase is defined by the same blocked power series, keeping its exact scalar trace.

For the lifted fine Wilson matrix $L=D_W+Q^\dagger Q$, the inverse at the staircase has the original uniform all-compact path expansion. Composing its local staircase arguments preserves a fixed positive support exponent. Its variations at the two shifted centers are small in the same matrix algebra after one fixed decrease of the center ball. The inverse identity and integration of $\tfrac12\operatorname{Tr}[L_s^{-1}\partial_sL_s]$ then give a $C g^2$ rooted difference for the oriented lifted log Pfaffian. The same inverse identity between the two means gives a $C g^2$ difference of the quadratic $-\chi^TC(3I-3Q L^{-1}Q^\dagger)\chi/2$ at retained radius two. The ordinary curvature of the coarse background need not vanish in any of these substitutions.

## Absolute first-block response

Write $K_0=e^{4/g^2}/Z(4/g^2)$, $L_{\rm cl}=D_W(U_{\rm cl},m)+Q^\dagger Q$, and $D_{{\rm out},{\rm cl}}=3I-3Q L_{\rm cl}^{-1}Q^\dagger$. The first-block log-density with original sources zero equals

$$
\begin{aligned}
 \log\rho_{\rm out}(V,\chi,0)
 ={}&V_c\log\!\left[K_0^4\,3^{-6}
       \left(\frac{g^3}{16\pi^2}\right)^{244}(2\pi)^{366}\right]
       -\frac{\mathcal S_{\rm cl}(U_{\rm cl};V)}{g^2}\\
 &+\frac32\sum_{\substack{e\\\mathrm{coarse\ edges}}}\log a_e(U_{\rm cl})
       -\frac12\operatorname{Tr}\log H_{\rm cl}
       +\frac12\operatorname{Tr}\operatorname{Log}L_{\rm cl}
       -\frac12\chi^TC D_{{\rm out},{\rm cl}}\chi
       +\mathcal E_g(V,\chi).
 \tag{6}
\end{aligned}
$$

For each order $h=0,1,2$, the $b$-rooted absolute derivative sum of $\mathcal E_g$ at retained radius two is at most $C(1+\log(1/g))^d g$, with fixed $C,d<\infty$. The factor $p_r$ has been included in the error here: its per-site scalar satisfies $1-p_r\le2^{366}e^{-r^2/4}$ by the $732$-dimensional Gaussian exponential moment. It has zero coarse derivatives. It stays explicit in the exact finite construction. The logarithm of the central group Jacobian has supplied the single gauge Hessian determinant in (6). The lifted fine Majorana is counted once; the retained spinor has yet to be integrated. Equation (6) applies to one actual compact block and does not compare two different physical blocking depths.
