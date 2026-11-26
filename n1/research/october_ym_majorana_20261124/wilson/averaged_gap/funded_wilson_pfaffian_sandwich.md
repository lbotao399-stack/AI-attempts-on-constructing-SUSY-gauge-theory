# Comparison to two Wilson stiffnesses on every fine field

Use the original thermal Wilson–Majorana operator of the [funded-mesh calculation](funded_ward_rooted_pressure.md). Let $N$ be the side, $V=N^4$, $E$ the sum of the fundamental plaquette prices, $P_v(U)$ the oriented Pfaffian at positive bare mass $v$ on gauge field $U$, and $Q_N(v)$ the free thermal Pfaffian at that same mass. For $N^{-1}\le v\le1$ put $h=(1+|\log v|)^2$. There is an absolute $C$ such that on **every** fine gauge field
$$
 \left|\log\frac{P_v(U)}{Q_N(v)}\right|\le C h(E+N^2).                 \tag{1}
$$
For the unnormalized Wilson weight this gives
$$
 e^{-ChN^2}e^{-(\beta+Ch)E}
 \le e^{-\beta E}\frac{P_v(U)}{Q_N(v)}
 \le e^{ChN^2}e^{-(\beta-Ch)E}.                                      \tag{2}
$$
The two comparison stiffnesses occur only in the original fine Wilson factor. Multiply by any nonnegative bounded observable of the fine field and its retained October gauge history, then integrate both sides using the same original transition kernels at their prescribed stiffnesses. Thus (2) compares the complete undivided marked integrals, with all normalizing factors explicit.

**Pointwise action estimate.** At a nonwrapping displacement $y$ the rooted comparison loop contains at most $d(y,0)$ elementary plaquettes, where $d$ is periodic graph distance. The squared adjoint chord of their product is at most their number times the sum of their squared chords, and each one costs a fixed multiple of its fundamental price. The average over roots of that sum, at this displacement, costs at most $C d(y,0) E/V$. At a centered-coordinate cut $d(y,0)\ge N/2-1$, so the uniform bound on the squared chord is at most $C(1+d(y,0))^2 N^{-2}$. This holds also for inverse hops. Thus the squared-chord estimate used in the [twice-subtracted diagonal trace](funded_ward_rooted_pressure.md) has the all-field factor $C(E/V+N^{-2})$ in place of $C_J/\beta$. All subsequent real-ray estimates there are deterministic. Integration from infinity to $v$ at fixed angle allowance gives (1). The thermal Pfaffian is positive for $v>0$ by accretivity, reality and continuation from positive infinite mass. For arbitrary flat holonomies the $N^{-2}$ term in the rooted chord estimate allows for wrapping bonds.

For $s>0$ each forward/backward pair in one coordinate is a unitary shift on each of two orthogonal spin projectors. Thus the full free hopping sum has norm at most four. A free propagator between sites at distance at least $D=\lfloor N/2\rfloor-3$ comes entirely from its Neumann tail at $s$, with operator norm at most $s^{-1}(4/(4+s))^D$. The sum of squared Hilbert–Schmidt norms of those blocks in any one row or column is at most $12s^{-2}(4/(4+s))^{2D}$. Both displacements in the linear trace term on a wrapping hop meet this distance bound. For the second trace term retain the centered-cut indicator in each squared outer norm. Its cost in the trace divided by $V$ is at most $C(1+s^{-1})s^{-2}(4/(4+s))^{2D}$. Integration over $[v,1]$ uses $(4/(4+s))^{2D}\le C e^{-cNs}$; on $[1,\infty)$ factor out $(4/5)^{2D}$. Thus in (1)–(2) the additive log error $ChN^2$ can be replaced by the smaller of that error and $CVv^{-2}e^{-cNv}$. At $v=1/\beta$ the latter tends to zero. The stiffness shift $Ch$ is unchanged.

**Normalized pressure.** At the fixed-period October stiffness, $\beta/\log N\to11/(3\pi^2)$. Suppose $h=o(\beta)$. The pure mean total price at stiffness in $[\beta-Ch,\beta+Ch]$ is bounded by $CV/\beta$ uniformly. Indeed convexity bounds the mean at any such stiffness $u$ by $2u^{-1}\log[Z_{\rm g}(u/2)/Z_{\rm g}(u)]$; the [pure pressure ratio](../signed_window/pure_su2_pressure_ratio.md) bounds this logarithm by $CV$ on the full interval, by its fixed-fraction estimate along each such sequence. Integrating the logarithmic derivative of $Z_{\rm g}$ over the stiffness interval in (2) gives
$$
 \left|\log\frac{Z_v}{Z_{\rm g}(\beta)Q_N(v)}\right|
 \le C h(N^2+V/\beta).                                                 \tag{3}
$$

Let $\mu$ be the normalized pure Wilson probability at $\beta$ and $\nu_v$ the one weighted by $P_v$. The relative entropy $H(\nu\mid\mu)$ means the integral of the log density ratio against $\nu$. For pure and positive Majorana histories,
$$
 H(\mu\mid\nu_v)+H(\nu_v\mid\mu)\le C h(N^2+V/\beta).                 \tag{4}
$$
For the first term apply (1), (3) and the pure mean bound. For the reverse term first bound $\mathbb E_{\nu_v}E$. Its exponential moment at $\beta/4$, from (2) and (3), is at most
$$
 \exp[C h(N^2+V/\beta)]\;Z_{\rm g}(3\beta/4-Ch)/Z_{\rm g}(\beta).
$$
The pure ratio has log at most $CV$, and $h(N^2+V/\beta)=o(V)$. Jensen gives $\mathbb E_{\nu_v} E\le C V/\beta$. Integrating the log density from (1), (3) now proves (4). Adjoining the same normalized gauge transitions leaves entropy unchanged if the incoming field is retained; passing to a marginal can only decrease each entropy by convexity of $x\log x$.

**Critical-size real sea masses.** Fix $M$ and take $|m|\le M/\beta$, $v=1/\beta$, with $h=(1+\log\beta)^2$. Let $F_k(m)$ be the comass of the full complementary source tensor of $2k$ orthonormal fine rows (the product of the largest $6V-k$ paired singular amplitudes). The [positive-mass determinant regularization](../signed_window/critical_mass_true_ward_mass_anchor.md) gives, on every field,
$$
 v^k F_k(m)\le\det[D_W(m)^*D_W(m)+v^2 I]^{1/4}
              \le P_v\exp(C_M V/\beta).
$$
Indeed factor out $D_W(v)$ and its adjoint, and use $\log\det X\le\operatorname{Tr}(X-I)$ on the remaining positive matrix. The linear term costs $C_M v(CV+C/v)$ by the trace norm of the inverse at $v$; the quadratic terms cost $C_M v^2 V(1+\log\beta)$ by its squared Hilbert–Schmidt norm. The positive transfer comparison near mass zero gives $Z_m\ge Z_v\exp(-C_M V/\beta)$ on this interval. This follows by comparing the complementary occupation factors of $B_m$ and $B_v$ slice by slice, since the spatial spectrum of $B_0$ lies in $[1,7]$. [Canonical physical transfer](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md)

The Wilson norm is at most $13$ for these masses eventually, so $F_k(m)\ge13^{-k}|P_m|$. For $\nu$ the positive law proportional to $F_k(m)\,d\mu$, it follows pointwise that
$$
 \frac{d\nu}{d\nu_v}\le (13\beta)^k e^{C_M V/\beta}.                 \tag{5}
$$

**Uniformity through the top source order.** For every $0\le k\le6V$,
$$
 V^{-1} H(\nu\mid\mu)\le C_M\beta^{-1/4}.                            \tag{6}
$$
For a fixed large $J$, the pure plaquette tail outside $E\le JV/\beta$ is at most $\exp[(-J/2+C)V]$. First consider $k$ below a fixed multiple (depending on $J$) of $V/\beta$. From (5) the exponential moment at $\beta/4$ used in (4) still has log at most $CV$, giving $\mathbb E_\nu E\le CV/\beta$. On integrating the log density ratios from (1), (3) and (5) we get $V^{-1}H(\nu\mid\mu)\le C_{M,J}\beta^{-1}(1+\log\beta)^2$.

For larger $k$ compare $F_k$ to the product of the same number of largest singular pairs of the *flat* thermal matrix at $m$. Denote that free product by $F_k^{\rm flat}$. Its log is at least $-CV$ uniformly in $k$: near zero the modulus of the free symbol is bounded below by $c|p|$ from its Dirac sine term, and away from zero the Wilson scalar protects the corners for $|m|\le M/\beta$. The negative part of the log has a bounded four-dimensional thermal momentum mean. This applies to every partial product as well.

On $E\le JV/\beta$ take the [transported flat momentum packets, (3)](all_mass_source_spectra.md), of width comparable to $\beta^{1/4}$. Sum over the actual finite thermal momentum grid. This gives the same exact identity resolution as momentum integration, since unequal packet offsets differ by less than the period, and summing over the complete spin-color eigenbasis removes its momentum dependence. Weight each normalized packet's spectral measure under the Hermitian Wilson operator by $1/(12V^2)$, and mark it with its corresponding signed free eigenvalue. Summing over $V$ centers, $V$ momenta and twelve eigenvectors gives a probability coupling of the two empirical signed spectra. Its mean squared eigenvalue difference is at most $C_J\beta^{-1/2}$ by the packet residual. Taking absolute values decreases the cost. In one dimension sorting minimizes the squared transport cost by the rearrangement inequality. Since the singular values come in equal skew pairs for both thermal matrices, the mean squared difference of the $6V$ ordered singular amplitudes is also at most $C_J\beta^{-1/2}$.

For either field the [curvature rank and pure heat estimate](all_mass_source_spectra.md) bounds the fraction of singular amplitudes at most $u\le1$ by $C_J(\beta^{-1}+u^4+V^{-1})$ on this same cap: apply min–max to the squared Wilson operator, remove at most $C(1+E)$ curvature directions and use the scalar heat count below $C u^2$ for the remaining covariant half-Laplacian. Consequently when $k$ exceeds a sufficiently large fixed multiple of $V/\beta$, all retained singular amplitudes are at least $\beta^{-1/4}$. The sum of their inverse squares divided by $6V$ is bounded by a constant, since
$$
 1+2C_J\int_{\beta^{-1/4}}^1
     (\beta^{-1}+u^4+V^{-1})u^{-3}\,du\le C'_J.
$$
For two matched positive amplitudes $s,s'$ the absolute log difference is at most $|s-s'|(s^{-1}+{s'}^{-1})$. Cauchy–Schwarz on the retained pairs thus gives $|\log(F_k/F_k^{\rm flat})|\le C_J V\beta^{-1/4}$ on the cap.

The pure integral of $F_k/F_k^{\rm flat}$ is at least $(1-e^{(-J/2+C)V})e^{-C_J V\beta^{-1/4}}$. On its complement the ratio is at most $e^{C_M V}$ by the uniform bare norm and the flat lower, independently of $J,k$. Choose $J$ large enough to dominate this last exponent; it also fixes the dividing source order above. Thus the complementary $\nu$ probability is at most $e^{-cV}$ eventually. Integrating the log density against $\nu$ on the cap costs at most $2C_J V\beta^{-1/4}+O(1)$ and its positive part on the complement costs at most $C_M V e^{-cV}$. This proves (6), including $k=6V$ where the weight is constant. Data processing gives (6) for every gauge marginal after division by the original fine volume. The low-order estimate uses the actual signed thermal vacuum as a lower input. The positive source weights in (6) retain the entire complementary tensor comass.

The complementary comass is translation invariant, including translations of the thermal seam implemented by its spin frame. By (6) the [subextensive-entropy curvature theorem](../signed_window/critical_mass_entropy_curvature_moments.md) and its [pure fixed-period input](../../october/selected_lattice_curvature.md) apply even to sequences selecting an extensive number of source pairs. On all these fine positive ensembles the mean $\beta E/V$ tends uniformly to $9/2$; each of the six elementary plane prices multiplied by $\beta$ has mean tending to $3/4$. These are microscopic curvature observables in the original normalization.

[Independent AI review, reverse entropy and the signed Ward event bound](funded_wilson_pfaffian_sandwich_review.md)
