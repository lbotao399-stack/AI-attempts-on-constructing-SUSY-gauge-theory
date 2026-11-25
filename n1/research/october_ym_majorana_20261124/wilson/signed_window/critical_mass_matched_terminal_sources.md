# Physical source norm at a prescribed terminal field on the matched Wilson event

Fix a physical torus of side $\ell$ and a fixed even terminal side $M$ in lattice sites. Use the original side-three refinements $N=M3^j$ in [the compatible terminal subsequence](critical_mass_subpole_prescribed_hierarchy.md), $V=N^4$, $a=\ell/N$, $\beta=4\log N/K$. For some deterministic $m_N\in[-A/\sqrt\beta,-b/\beta]$ and a positive-orientation event on the original links, the contact-subtracted *entire* restricted physical source hierarchy obeys a uniform bound at every real terminal field. The estimate uses the same mass and sea event for every terminal field, either value of the terminal pin, and every history and original source degree. In particular the gauge law on this event has a physical-scale Wilson pair while all alternating physical row coefficients are integrable under the event's own vacuum normalization. Its vacuum weight has subextensive logarithmic cost against the original unconditioned thermal partition. The weight of the complementary histories against the signed normalization is a separate input for C14.

**Choosing the gap with the physical pin in place.** Write $n=3^j=N/M$ and $p=0$ or $p=2/(n-1)$ according as the terminal gluino is integrated or pinned at zero. Then $Np\le 3M$ for all sufficiently large $j$. In the [matched first-approach proof](critical_mass_matched_first_approach.md) stop at $(10+8\pi+6M)/N$ and keep the same mass mesh of spacing at most $1/N$. The [mass sweep](critical_mass_smoothed_twist_interval.md) still crosses this level because the starting gap is $c_b/\beta$ and the approached residual is at most $(1+4\pi)/N$. The same reference argument gives, at the one selected mesh mass,
$$
   \frac{9+4\pi+6M}{N}\le s_{\min}(D_{m_N,z})
              \le\frac{11+12\pi+6M}{N}
$$
for every unitary twist $z$ on one event with positive Pfaffians at all sixteen real seams. Its matched restricted partition at the physical thermal seam is at least $Z_{m_N}e^{-o(V)}/(2+AN/\sqrt\beta)$. The product estimate for the low pairs only used the lower $1/N$. All mass and mesh constants here are fixed before taking $j\to\infty$.

For each original forest history the repeated blocking map $Q_{(j)}$ is a coisometry onto the $12M^4$ terminal spin-color coordinates. The physical pin adds $pQ_{(j)}^*Q_{(j)}$ in the fine Wilson matrix. Its operator norm is at most $p$, uniformly on the interpolation from zero to the full pin. Thus positivity of the original Pfaffian continues and, on the same event, the pinned least singular value is in
$$
 \left[\frac{9+4\pi+3M}{N},\frac{11+12\pi+9M}{N}\right].           \tag{1}
$$
For both pin choices put $h=(9+4\pi+3M)/N$. Every fieldwise undivided complementary comass at degree $2k$ is at most $h^{-k}$ times the pinned vacuum: the original real skew singular pairs give the complementary product by removing the $k$ smallest paired amplitudes. Equality of the degree-zero ratio to one therefore gives exactly
$$
 \frac{\int_{\mathcal E_N}\max_{0\le k\le6V}h^k F_{j,k}\,d\mu_{V_{\rm term}}}
      {\int_{\mathcal E_N}P_{\rm pinned}\,d\mu_{V_{\rm term}}}=1            \tag{2}
$$
for every prescribed terminal link field $V_{\rm term}$. Here $d\mu_{V_{\rm term}}$ is the original Wilson weight with all intermediate positive gauge kernels and prescribed outgoing terminal links. The integration restricts only the fine gauge configuration to the stated positive spectral event. Common explicit contact constants cancel. Arbitrary bounded fine and history-dependent gauge spectators are allowed in the coefficient bound resulting from (2).

To check the size of the denominator, let $h_0=(9+4\pi+6M)/N$. By the determinant lemma on the $12M^4$ terminal coordinates and continuity of the Majorana orientation, the pointwise vacuum ratio is at least $(1-p/h_0)^{6M^4}$. For the unpinned event the upper ratio is one. Under the Haar density normalization of the [physical terminal kernel](physical_terminal_window.md) the last step at the prescribed field is at least $(e^{-\beta}/Z(\beta))^{4M^4}$, with $Z(\beta)$ the single-link normalizer there. Each preceding gauge transition integrates to one. Relative to the original unconditioned thermal signed partition the prescribed-field event integral therefore has lower bound
$$
 (1-p/h_0)^{6M^4}
 (e^{-\beta}/Z(\beta))^{4M^4}\frac{e^{-o(V)}}{2+AN/\sqrt\beta}
       =e^{-o(V)}\quad\text{in logarithmic rate}.                     \tag{3}
$$
The last statement refers to the lower bound: $Z(\beta)$ lies between $e^{-\beta}$ and $e^\beta$, $p/h_0<1/2$, and $M$ is fixed.

**All source degrees.** Use the [original coefficient norm and contact](physical_contact_norm.md). The terminal Gaussian constant is $c_j=(1-n^{-1})/2$. For original rows bounded in fine Hilbert norm by $u_i$ and carrying radii $r_i$, and terminal radius $H$, set
$$
 X=h^{-1/2}\left(\sum_{i\;\mathrm{original\ source\ rows}}r_i u_i
                         +\frac{12M^4H}{\sqrt n\,c_j}\right).
$$
A terminal row on a history has norm at most $1/(\sqrt n\,c_j)$. Dividing each restricted original coefficient by the positive denominator of (2) bounds its absolute value by the product of its selected row norms times $h^{-k}$ at degree $2k$. Summing ordered subsets gives the normalized, explicitly contact-subtracted source polynomial $G$ the bounds $\|G-1\|\le\cosh X-1$ and $\|\log G\|\le-\log(2-\cosh X)$ for $\cosh X<2$. A physical original row of fixed resolution $R$ has squared norm at most $a/R^4$ in the given normalization. In particular for $\sum_i r_i u_i\le B\sqrt a$, one has
$$
 X\le\frac{B\sqrt\ell+36 M^{9/2}H}{\sqrt{9+4\pi+3M}}
$$
since $c_j\ge1/3$. This is independent of the fine cutoff and of the terminal field. The polynomial bound applies for all finite source radii, and a fixed open neighborhood of the origin satisfies the logarithm bound. At fixed $M$ assigning each coefficient the entire terminal support increases its norm by at most the prescribed support weight $e^{a_* M^4}$. The finite cutoff integrand and its denominator in (2) are those of the positive subset at the chosen bare mass; (3) compares the cost of the restriction with the full original vacuum.
