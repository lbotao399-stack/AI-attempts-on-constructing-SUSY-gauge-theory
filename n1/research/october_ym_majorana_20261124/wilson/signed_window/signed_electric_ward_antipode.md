# A separated electric component of the temporal Ward current at the thermal antipode

OpenAI Codex, independent scoring reviewer. Work at $g^2=K/\log N$ on the original cubic thermal Wilson lattice, $K>0$, with any real $m_N\to0$. Take one genuine temporal plaquette in a point-split current and its gluino component on the side adjoining the same electric kernel. Pair it with the original magnetic clover–gluino spectator on a separate time slice, with spatial profile of bounded fine $\ell^2$ norm $L$. Divide both curvatures by $g$. For this original signed correlator, written $C_N(t)$ with $t$ the time gap from the magnetic insertion to the middle of the electric slab,
$$
 |C_N(t)|\le C_K L,qquad
 |\partial_t^r C_N(t)|\le C_K L\,r!\left(\frac{C\log N}{N}\right)^r
 \quad\left(|t-N/2|\le\frac{N}{2\log N}\right).                    \tag{1}
$$
The same bound holds for the $r$th backward difference whenever its unit shifts stay in the indicated interior strip. The two forward-time corners of the electric clover at the lower endpoint in the first split summand can use the upper kernel-facing coherent gluino; the two past-time corners at the upper endpoint in the second summand can use the lower kernel-facing coherent gluino. Fixed Clifford multipliers and the original clover and split coefficients only change the numerical constant. A sum of marked electric bonds costs the sum of the absolute spatial coefficients. This estimate includes $m_N=-b g^2$ for any fixed $b>0$.

**The physical insertion.** In temporal gauge let $W=U_e(t)U_e(t+1)^*$ be the oriented temporal plaquette, with the scalar trace $q$ and color $v$ specified by $W=qI-i\sigma_a v^a$. For a left link generator $X_a$ associated with $-i\sigma_a/2$, $X_a q=-v^a/2$. Thus insertion of $\sqrt\beta v^a$ in $k_\beta(W)=e^{\beta(q-1)}$ is exactly $-2X_ak_\beta/\sqrt\beta$. Opposite orientation reverses its sign; a spatial bond directed into the root uses the corresponding right generator. On the electric Hilbert space write $J_a=-iX_a$. The three generators commute with the central electric convolution; $\sum_a J_a^2=j(j+1)$ on the bond representation of dimension $d=2j+1$.

In chronological slice order the two neighboring Fock densities enter as $F_{\rm lower} K F_{\rm upper}$. In the [original coherent source map (2)](../../../stage35_20261124/sources/physical_resolution_transfer_bound.md), a lower $\bar\psi$ inserts $F_{\rm lower} c^*$, and an upper $\psi$ inserts $c F_{\rm upper}$. Both canonical factors act only on Fock space and commute with every electric generator and convolution. Temporal parallel transport is identity between these endpoints in this gauge; restoring it gives exactly the original color contraction. After contraction over the common adjoint index the central slab multiplier is therefore, up to the orientation sign,
$$
              D=-\frac{2i}{\sqrt\beta}\sum_{a\;{\rm color}} J_a c^a
$$
or its creation counterpart, with the selected coherent spin row at the same spatial site. This product preserves the physical invariant space, while neither open color factor is projected separately. A based negative spatial edge uses the right electric generator with the color frame at the terminal site. The standard [electric polar map](physical_force_mixed_sources.md) carries the modified physical slab to $T^{1/2}\widetilde D T^{1/2}$, where $T$ is the positive physical thermal transfer and $\widetilde D$ is unitarily equivalent to $D$ in its electric representation. The thermal $d$ marginal is likewise the electric marginal of that representation. Cuts involving only integral time differences retain their original Grassmann order; the polar half factors account for the half-integer middle of the slab.

**Moderate and very high representations.** Both $D^*D$ and $DD^*$ are bounded by $C d^2/\beta$ by the three fixed colors, the Casimir identity and the bounded canonical mode norms. The central spectral projections of $d$ commute with $D$. On $d\le A\beta$, fix any constant $A>0$. The [moderate representation moment](signed_electric_representation_law.md) bounds both thermal squared norms uniformly. For the magnetic spectator $B$ the [magnetic slice estimate](magnetic_ward_time_bound.md) gives thermal expectations of $B^*B$ and $BB^*$ at most $CL^2$, while its ordinary operator norm is at most $C\sqrt\beta L$ by the fiberwise row bound. Thermal spectral Cauchy–Schwarz with
$\lambda_i^{N-t}\lambda_j^t\le(1-t/N)\lambda_i^N+(t/N)\lambda_j^N$
for transfer eigenvalues gives the moderate contribution at most $CL$ throughout $0<\operatorname{Re}t<N$, including arbitrary imaginary time. Its $r$th derivative near the center is therefore at most $C L\,r!(C'/N)^r$.

For the complementary multiplier write $h=d\,1_{d>A\beta}$. We need slightly more than its known first moment at time fractions near, but unequal to, $1/2$. At an individual bond the relative original plaquette kernel of its representation projector is $d\lambda_d(\beta)\chi_d(W)/k_\beta(W)$, with $|\chi_d|\le d$ and $k_\beta\ge e^{-2\beta}$. The coarse bound on the absolute-to-signed vacuum ratio is $e^{CV}$ by the transfer pressure lower bound and the deterministic Pfaffian norm upper bound. Hence its true positive electric probability obeys
$$
 p_d\le e^{CV+2\beta}d^2\lambda_d(\beta),\qquad V=N^4 .
$$
The defining Bessel series gives $I_d(\beta)\le(\beta/2)^d e^{\beta^2/(4d+4)}/d!$. It follows that $\sum_{d>N^5}d^2p_d\to0$. On $d\le N^5$ and $1\le p\le1+C_1/\log N$ one has $d^p\le e^{5C_1}d$. The [high first-moment estimate](signed_electric_representation_law.md) therefore gives, for each fixed $C_1$,
$$
             \sup_{1\le p\le1+C_1/\log N}\mathbb E h^p\longrightarrow0 .
$$

**The balanced thermal trace.** Put $a=\min(\operatorname{Re}t,N/2)$, $b=\min(N-\operatorname{Re}t,N/2)$, and $\eta=(a+b)/N$. On the high sector the electric multiplier is $h$ times a commuting operator of norm at most $C/\sqrt\beta$. Split $h$ as $h^{a/(a+b)}h^{b/(a+b)}$ between its two empty time intervals. The [two-sided Schatten proof](physical_force_mixed_sources.md) applies, giving for the high part
$$
 |C_{N,\rm high}(t)|\le
       C\,\|B\|\,\beta^{-1/2}(\mathbb E h^{1/\eta})^\eta.
$$
For instance the Araki–Lieb–Thirring inequality at exponent $N/(2a)\ge1$ bounds the Schatten $N/a$ norm of $h^{a/(a+b)}T^a$ by $[\operatorname{Tr}(h^{1/\eta}T^N)]^{a/N}$, with the polar transform of $h$ understood in the physical space. The other side uses exponent $N/b$. Imaginary time powers are unitary on the support and bounded spectral truncations can first be made at finite $N$; their removal follows by the factorial tail. For $|\operatorname{Re}t-N/2|\le N/\log N$, $1/\eta\le1+C_1/\log N$. The high contribution is consequently $o(L)$ uniformly on the complex strip. The eigenvalue series or these same thermal bounds justify holomorphy in its interior. Cauchy's formula on a disk of radius $N/(2\log N)$ gives (1) on the narrower strip. Finite differences follow by integrating the derivatives over the translated unit cube.

The argument gives no uniform $\ell^2$ estimate on a sum of all high electric insertions, no bound at a general fixed time fraction for the untruncated electric row, and no control of the opposite coherent halves on these same endpoints. In particular (1) estimates the indicated terms of the original thermal current near its antipode, with the magnetic spectator retained.
