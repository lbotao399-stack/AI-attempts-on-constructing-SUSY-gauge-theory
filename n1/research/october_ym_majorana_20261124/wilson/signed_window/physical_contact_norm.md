# The complete normalized Grassmann source norm at physical terminal resolution

Use [the prescribed-terminal signed estimate](physical_terminal_window.md) on its stated domain $h=m+d_0>0$, $\delta<1$, and let $n=3^j$, $c_j=(1-n^{-1})/2$. Keep all fine gauge and earlier spinor histories. Let the original fermion source couple linearly to rows $f_i$ (allowed to depend on the gauge history) with uniform Euclidean bounds $\|f_i\|\le u_i$, giving each Grassmann mark coefficient radius $r_i$. Give each of the $12V_j$ terminal spinor generators $\chi$ one fixed radius $H$. Write $\|\cdot\|$ for the absolute sum of all coefficients with these radii, taking the supremum over every real prescribed terminal field separately for each coefficient. If no original sources are requested, the corresponding row sum below is zero.

Remove the exact known terminal contact and normalize by the physical scalar vacuum at this prescribed terminal field:
$$
 G(V,\chi,\eta)=e^{\chi^T C\chi/(2c_j)}\,
        \frac{\rho_j(V,\chi,\eta)}{\rho_j(V,0,0)} .
$$
At fixed gauge history the remaining polynomial uses linear insertions into the original finest Grassmann integral. Their rows have norms $u_i$ at the original marks and at most $n^{-1/2}c_j^{-1}$ per unit terminal coordinate, by the physical repeated coisometry. Factors of the fixed charge matrix are unitary. The exact order and signs of terms are those inherited from the original Berezin integral. In the absolute norm, for every distinct $2k$-generator monomial the [complete tensor estimate (1)](physical_terminal_window.md) bounds its weighted coefficient by $(1+\delta)/(1-\delta)$ times the product of the selected row norms and radii divided by $h^k$. The exponential of the linear source has no residual factorial on a fixed ordered generator set. Odd coefficients vanish. Put
$$
 X=h^{-1/2}\left[\sum_{\substack{i\\\mathrm{original\ source\ rows}}}r_i u_i
                 +\frac{12V_j H}{\sqrt n\,c_j}\right].
$$
The elementary symmetric polynomial of order $2k$ of these nonnegative row weights is at most $X^{2k}/(2k)!$. Summing all degrees gives
$$
 \|G-1\|\le \frac{1+\delta}{1-\delta}(\cosh X-1)=:u.
 \qquad
 \|\log G\|\le-\log(1-u)\quad(u<1).
 \tag{1}
$$
Both inequalities include all original/terminal mixed coefficients, the degenerate fine histories and saturated terms. The remaining explicit physical contribution to the normalized log is $-\chi^T C\chi/(2c_j)$. No positivity of an individual signed Pfaffian was used in (1).

On cubic physical refinement $g_N^2=K/\log N$, $m\ge-(1-\eta)d_0$ with fixed $0<\eta<1$, and $V_j=o(\log N)$, one has $n=N/V_j^{1/4}$ and $c_j\ge1/3$. With terminal marks only,
$$
 X^2\le C_{K,\eta,H}\,(1+\log N)V_j^{9/4}/N.
$$
The same bound up to a fixed factor holds with a fixed number of original physical rows of bounded resolutions away from zero and bounded radii: the squared norm of a physical row of resolution $R$ is $a/R^4$ with fine spacing $a=\ell/N$. More generally (1) applies with the displayed actual aggregate row weight. Each coefficient and its log may conservatively be assigned the entire connected terminal lattice as its gauge support, containing all terminal links and source endpoints projected there. At any fixed positive support exponent $a_*>0$, the resulting rooted coefficient sum is bounded by $e^{a_*V_j}$ times (1). This still tends to zero for these physical rows, since $a_*V_j=o(\log N)$. Thus in this resolution regime the whole contact-subtracted source log, at arbitrary fixed $H$, has vanishing absolute norm uniformly over all real terminal gauge configurations. This global-support assignment does not establish a local-in-volume estimate for arbitrary terminal volumes or a fixed complex terminal gauge radius.

For terminal-independent row maps, the same limit holds after any fixed order of real terminal gauge differentiation. The only terminal dependence of the history integrand before gauge fixing is through the outgoing kernel numerators: each is the exponential of $\beta$ times a bounded finite group trace, with normalized denominator independent of $V$. A fixed mixed derivative of total order $d$ of their product divided by that product has absolute value at most $C_d(1+\beta)^d$. The same numerator bound applies on each selected source tensor under its absolute norm measure, and on the vacuum. Differentiate the normalized quotient recursively by the product rule. For a $2k$-coefficient and these specified derivatives this costs at most $C_d(1+\beta)^d[(1+\delta)/(1-\delta)]^{d+1}$ times the same product of $2k$ weights divided by $h^k$. Summing derivative labels costs at most $(12V_j)^d$, still a polylogarithm on this refinement. The corresponding derivatives of $\log G$ are bounded by the finite product-rule sums of derivatives of $G-1$ and powers of $G^{-1}$, with $\|G^{-1}\|\le1/(1-u)$. Their source norm at the stated support weight therefore tends to zero as well.
