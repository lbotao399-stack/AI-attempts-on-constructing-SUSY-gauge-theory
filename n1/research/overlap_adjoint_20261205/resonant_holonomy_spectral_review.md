# Temporal detuning of the one-link thermal resonance

Issue #305, C14. Replace the flat temporal fundamental link by $\exp[i(\pi+\alpha)\sigma_3/(2N)]$ at each site and retain the variable spatial link $g=\exp(i\theta\,\mathbf n\cdot\boldsymbol\sigma)$ at the origin in direction $j$. Keep the original thermal spin seam. Give $\alpha$ the uniform weight on $[-w,w]$, $0<w\le w_0$ with fixed sufficiently small $w_0>0$, and integrate $g$ against its original conditional gauge measure. The six affected faces are conjugate to $g$ or $g^{-1}$ for every $\alpha$, so the normalized one-link gauge law is independent of $\alpha$.

### Soft Schur matrix

Let $E$ project onto the same two charged waves times four spin components as at $\alpha=0$. The flat operator $D_\alpha$ and its Wilson kernel reduce $E$ for every $\alpha$, since detuning only shifts the charged Fourier grid in the temporal direction by $\pm\alpha/N$. On $E$ only this component of effective momentum is nonzero. In the Wilson symbol the scalar part is $-\cos(\alpha/N)$ and the Clifford term has magnitude $|\sin(\alpha/N)|$, so their squared sum is identically one. Consequently
$$
 ND_\alpha|_E=\frac{N}{2}[1-\cos(\alpha/N)]1+
 \frac{iN}{2}\gamma_4\,\mathrm{diag}\bigl(\sin(\alpha/N),-\sin(\alpha/N)\bigr).
$$
Here $\gamma_4$ is the Euclidean gamma matrix for the thermal direction. Put $D_{\#,\alpha}=(1-E)D_\alpha(1-E)+E/N$, $p_{\#,\alpha}=|\det D_{\#,\alpha}|^{1/2}$ and $B_\alpha=|D_{\#,\alpha}|^{-1/2}$. All high charged momenta, excluding the original zero label, have distance at least $c/N$ from zero, uniformly in the specified detuning. The neutral grid retains its antiperiodic gap. The dyadic estimate of [the one-link calculation](resonant_one_link_spectral_review.md) gives $\|B_\alpha e_x\|\le C$ for each unit site coordinate and $\|B_\alpha\|\le C\sqrt N$.

At a spatial link, the $E,E$ compression of the *Wilson* derivative is independent of $\alpha$. Its Riesz derivative for the overlap differs from the $\alpha=0$ compression by at most $C|\alpha|/N^5$: the exact restricted Wilson resolvents differ from their $\alpha=0$ values by $C|\alpha|/N$ on the fixed contour, and the compressed marked Wilson derivative has norm at most $C/N^4$. The zero-detuning derivative, including the factor one half and the adjoint generator, is $i\gamma_j\mathrm{diag}(n_3,-n_3)/N^4$. A single marked Taylor remainder is bounded by a double-ended exponential times $C\theta^2$; after endpoint compression and multiplication by $B_\alpha$ on both sides this costs $C N^{-3}\theta^2$. The two off-diagonal blocks are bounded by $C N^{-3/2}|\theta|$. The complementary block is unitary plus a perturbation of trace norm at most $C|\theta|$. Its inverse has norm at most two for small $|\theta|$, and its determinant modulus has logarithm bounded in magnitude by $C|\theta|$.

Thus the soft Schur complement of $B_\alpha D(\alpha,g)B_\alpha$ is
$$
 i\,\mathrm{diag}(1,-1)
 \bigl(\gamma_4\alpha/2+\gamma_j N^{-3}\theta n_3\bigr)+K,\qquad
 \|K\|\le C\left(\alpha^2/N+N^{-3}\theta^2+
                     N^{-4}|\alpha\theta|\right).
 \tag{1}
$$
The color factor commutes with the spin matrices. The two gamma matrices anticommute and square to identity, so each of the eight leading singular values is exactly $(\alpha^2/4+N^{-6}\theta^2 n_3^2)^{1/2}$. The individual singular-value errors are bounded by the right side of (1).

### The complement determinant and terminal normalization

The stronger flat estimate
$$
 |\log(p_{\#,\alpha}/p_{\#,0})|\le C\alpha^2,\qquad |\alpha|\le w_0
 \tag{2}
$$
holds uniformly in $N$. Here are details handling the extensive hard-mode product. Let $\sigma(k)>0$ be the free overlap singular value away from its unique zero at zero effective momentum. Its square is the smooth Wilson-sign scalar with nondegenerate quadratic leading term at zero, so $f(k)=\partial_4^2\log\sigma(k)$ satisfies $|\partial^l f(k)|\le C_l |k|^{-2-l}$ near zero. One can see these bounds directly by writing
$$
 \sigma(k)^2=\tfrac12\left(1+\frac{\sum_\mu(1-\cos k_\mu)-1}
 {[(\sum_\mu(1-\cos k_\mu)-1)^2+\sum_\mu\sin^2 k_\mu]^{1/2}}\right).
$$
Near zero the numerator cancellation can equivalently be removed by rationalizing this expression against the complementary sign term, leaving $\sum_\mu\sin^2 k_\mu$ times a positive smooth factor. The denominator of the Wilson sign stays bounded away from zero. The periodic integral of $f$ on the momentum torus is zero: integrate $\partial_4^2\log\sigma$ outside a ball of radius $\varepsilon$; its boundary term is bounded by $C\varepsilon^3/\varepsilon$ and tends to zero.

For each charged color the second derivative of its hard log determinant is a fixed multiplicity times $N^{-2}$ times the sum of $f(k\pm\alpha e_4/N)$ over the unshifted periodic grid except $k=0$. Replace $f$ by a smooth cutoff of $f$ that is zero at distances at most $a/N$ and agrees with $f$ from $b_1/N$ onward, with constants $w_0<a<b_1<2\pi-w_0$. This leaves every hard sample unchanged and inserts zero at the omitted shifted soft point. Its normalized integral has magnitude at most $C/N^2$ by the $|k|^{-2}$ bound. Partition the cut function into smooth dyadic annuli of radii $h$ from a fixed multiple of $N^{-1}$ up to one and a smooth remainder away from zero. The Fourier coefficient of each annular function at lattice frequency $v$ is bounded by $C_J h^2(1+h|v|)^{-J}$, by integration by parts $J>4$ times in a largest frequency component. Grid averaging keeps precisely the coefficients with $v\in N\mathbb Z^4$, each with a phase of modulus one. For $v\ne0$ the sum on one annulus is at most $C_J h^2(hN)^{-J}$. The dyadic sum is at most $C/N^2$. The shifted grid average is thus $O(N^{-2})$; multiplication by $N^4/N^2$ bounds the second derivative of the hard log determinant by a constant. The neutral factor is constant and the resonant replacement $E/N$ is fixed. The full hard product is even in $\alpha$ by exchange of its two charged grids. Integrating the second derivative proves (2).

Write $P_\alpha=Q_b(\alpha)^*Q_b(\alpha)$ on the flat background, $L_\alpha=D_\alpha+tP_\alpha$, and $J_\alpha=D_{\#,\alpha}^{-1} L_\alpha$. At zero detuning $P_0$ acts as identity on $E$ and preserves $E^\perp$ since the eight waves are exactly parallel. On $E$, $J_0$ is $Nt$ times identity, bounded above and away from zero. On $E^\perp$ it is $1+tD_0^{-1}P_0$, with the inverse here restricted to that complement. The inverse of $1+tP_0D_0^{-1}P_0$ on $\operatorname{ran}P_0\cap E^\perp$ is a contraction by accretivity. The finite-rank inverse formula gives $\|J_0^{-1}\|\le C$ since $t\|(D_0|_{E^\perp})^{-1}\|\le C$.

On the full fine space,
$$
 J_\alpha=1-E+ND_\alpha E+t D_{\#,\alpha}^{-1}P_\alpha .
$$
The flat symbols change in norm by $C|\alpha|/N$. The high inverse resolvent identity bounds $t\|D_{\#,\alpha}^{-1}-D_{\#,0}^{-1}\|\le C|\alpha|$. The composed transport to a cell root has at most $4b$ links, with changes of angle bounded by $|\alpha|/(2N)$. Telescoping the unitary factors and using normalized disjoint cell rows gives $\|P_\alpha-P_0\|\le C|\alpha|$. All terms of the difference of $J_\alpha$ and $J_0$ have ranks bounded by the fixed terminal rank plus eight. Therefore $\|J_\alpha-J_0\|_1\le C_r|\alpha|$. The determinant of $J_\alpha$ gives $[T_b(\alpha,1)/p_{\#,\alpha}]^2$ in modulus up to the common contact scalar. Combining the determinant variation with (2) yields
$$
 T_b(\alpha,1)/T_*=1+O_r(|\alpha|),\qquad T_*=T_b(0,1).
$$
The inverse for the symmetrically scaled bare lift at zero, $[B_0 L_0 B_0]^{-1}$, is uniformly bounded by [the reference positivity proof](resonant_sparse_links.md). The same is true at $\alpha$ for $[B_\alpha L_\alpha B_\alpha]^{-1}$: on the complement the flat polar unitary changes by $C|\alpha|$ since its singular scale is at least $c/N$ and the symbol changes by $C|\alpha|/N$; equivalently on each free spin block use $B_\alpha B_0^{-1}=1+O(|\alpha|)$ by the same relative scalar singular-value bound, also reversing the factors. The full operator $B_0(L_\alpha-L_0)B_0$ is $O(|\alpha|)$ in norm, using the above symbol and projection estimates. Shrinking the fixed $w_0$ suffices. Changing the one spatial link costs $C_r|\theta|$ in the symmetrically scaled trace norm, including its terminal projection change. Thus $T_b(\alpha,g)/T_b(\alpha,1)=1+O_r(|\theta|)$ for small $|\theta|$, and $T_b(\alpha,g)/T_*\le C_r$ throughout gauge support by the contraction-plus-trace bound.

### Critical window and the remaining widths

Write $y=\sqrt\beta\,\theta\mathbf n$ and $u=N^3\sqrt\beta\,\alpha$. The one-link gauge law of $y$ converges, with all fixed moments, to normalized density $(3/\pi)^{3/2}e^{-3|y|^2}$; see [the exact plaquette integral](resonant_sparse_links.md). If $wN^3\sqrt\beta\to d<\infty$, the independent $u$ tends to the uniform law on $[-d,d]$, or to a point at zero for $d=0$. On bounded $y,u$, multiplying (1) by $N^3\sqrt\beta$ makes the error vanish uniformly. The complement determinant tends to one and (2) restores the fixed normalization $p_{\#,0}$. Hence the normalized vacuum density $N^{12}\beta^2 p(\alpha,g)/p_{\#,0}$ tends to $(y_3^2+u^2/4)^2$. On small angles it is bounded by $C_d(1+|y|)^4$ by (1). For angles above a small fixed constant rescale $E$ on both sides by $(|\alpha|+N^{-3})^{-1/2}$. The two off-diagonal blocks are uniformly bounded after scaling, as is the resonant block, while the complementary block is a contraction plus a bounded trace-norm perturbation. Thus $p(\alpha,g)/p_{\#,\alpha}\le C(|\alpha|+N^{-3})^4$ everywhere on support. After critical rescaling the large-angle contribution is at most $C_d(1+\beta^2)e^{-c\beta}$ by the one-link gauge tail. The normalized terminal mean tends to one by its small-angle comparison and uniform upper bound.

The limiting moments are $\mathbb E y_3^2=1/6$, $\mathbb E y_3^4=1/12$, $\mathbb E u^2=d^2/3$, $\mathbb E u^4=d^4/5$. Consequently the original ratio of integrated complete terminal source to integrated vacuum satisfies
$$
 \lim\frac{p_{\#,0}}{N^{12}\beta^2 T_*}
        \frac{\int T_b(\alpha,g)}{\int p(\alpha,g)}
 =
 \left(\frac1{12}+\frac{d^2}{36}+\frac{d^4}{80}\right)^{-1}.
 \tag{3}
$$

Uniformly over $0<w\le w_0$, the vacuum integral with normalized parameter and gauge measures lies between fixed positive constants times $p_{\#,0}(w^4+N^{-12}\beta^{-2})$. For the upper bound use the small-angle estimate $C(|\alpha|+N^{-3}\theta)^4$, the fourth angle moment $O(\beta^{-2})$, and the global rescaled bound above on the exponentially small tail. For the lower bound restrict to $\beta^{-1/2}\le\theta\le2\beta^{-1/2}$ and $|n_3|\ge1/2$. This event has probability bounded below independently of $\beta$ for large $\beta$. The leading singular value in (1) dominates $c(|\alpha|+N^{-3}\theta)$; the relative error on this event is at most $C(w_0/N+\beta^{-1/2})$. All eight singular values retain a fixed fraction of the leading value. Integrating the resulting lower bound in $\alpha$ gives the claimed two-sided control. The analogous normalized terminal integral is between fixed positive multiples of $T_*$ by the small-angle estimate and the upper bound.

### One polynomial for every shrinking window

Suppose $w\to0$ without a condition on $wN^3\sqrt\beta$. Put $q=N^{-3}\beta^{-1/2}$ in this argument. In every fixed $L^p$ norm the angle satisfies $\|\theta\|_{L^p}\le C_p/\sqrt\beta$. On the small-angle set, (1) therefore yields
$$
 \big\|\|K\|\big\|_{L^4}
 \le C\bigl(w^2/N+q/\sqrt\beta+qw/N\bigr)=o(w+q).
$$
The leading singular value $\lambda=(\alpha^2/4+N^{-6}\theta^2n_3^2)^{1/2}$ has $L^p$ norm bounded by $C_p(w+q)$. The product of the eight singular-value square roots differs from $\lambda^4$ by at most $C(\lambda^3\|K\|+\|K\|^4)$. Its mean error is $o((w+q)^4)$ by Hölder. The complementary determinant multiplier changes the mean by $o((w+q)^4)$ since it is $1+O(|\theta|)$ there and the corresponding eighth moment bound follows from the same estimates. The ratio $p_{\#,\alpha}/p_{\#,0}$ is $1+O(w^2)$ by (2). On the discarded angles the contribution after dividing by $(w+q)^4$ is bounded by $C(1+\beta^2)e^{-c\beta}$, using the global bound already proved.

The uniform parameter has exact second and fourth moments $w^2/3,w^4/5$. The one-link moments satisfy $\beta\mathbb E(\theta n_3)^2\to1/6$, $\beta^2\mathbb E(\theta n_3)^4\to1/12$. Thus independence gives
$$
 \mathbb E\lambda^4=
 \frac{w^4}{80}+\frac{w^2q^2}{36}+\frac{q^4}{12}
       +o((w+q)^4).
$$
The positive polynomial on the right is bounded below by a fixed multiple of $(w+q)^4$. Combining this with convergence of the terminal mean to $T_*$ gives the unscaled interpolation formula
$$
 \left(\frac{w^4}{80}+\frac{w^2}{36N^6\beta}
                   +\frac{1}{12 N^{12}\beta^2}\right)
 \frac{p_{\#,0}}{T_*}\frac{\int T_b(\alpha,g)}{\int p(\alpha,g)}
 \longrightarrow 1 .
 \tag{4}
$$

### Transverse links and receipt

At fixed transverse data in the stated anchor chart, right translation of a tangent vector removes the common $U(1)$ phase; all three coordinate tangent inner products are independent of $\alpha$. Holding the other left multipliers fixed gives the triangular product Haar Jacobian in the [conditional disintegration](resonant_holonomy_width_review.md).

For the final neighborhood estimate put $s_N=N^4\delta_N=o(\beta^{-1/2})$, where $\delta_N$ bounds each transverse link displacement and the anchor transverse displacement. The marked Wilson resolvent identity for the difference from the unperturbed $(\alpha,g)$ field has a sum of at most $4N^4$ local changes of size $C\delta_N$. Uniform exponential endpoint envelopes, bounded $B_\alpha$ site columns and the resonant site amplitude give, respectively, bounds $Cs_N$, $CN^{-3/2}s_N$ and $CN^{-3}s_N$ for its complementary trace norm, each mixed norm, and the soft block norm. On small marked angles, the two complementary inverses in the Schur comparison stay bounded. Changing a mixed block in their Schur correction costs at most $C N^{-3}s_N(\theta+s_N)$; changing the complementary inverse costs $CN^{-3}\theta^2s_N$. Therefore the extra soft error is at most $CN^{-3}s_N=o(q)$ uniformly. Telescoping actual unitary tree transports and using their disjoint normalized cell rows bounds the projection change by $Cs_N$. The extra terminal trace-norm change is at most $C_r t\|B_\alpha\|^2s_N\le C_r s_N$. On the supported large-angle tail the same global block scalings apply directly from the flat incoming field, paying total marked angle at most $\pi+C s_N$ and using only two supported Wilson endpoints.

The unaffected plaquette chords change from zero by at most $C\delta_N$. On the six marked faces the chord changes by at most $C\delta_N$ about the single-link value, whose chord is at most $\theta$. The difference in Wilson energy is thus at most $C(N^4\delta_N^2+\theta\delta_N)$. Its product with $\beta$ tends to zero uniformly on the logarithmic trajectory: $\beta N^4\delta_N^2=s_N^2\beta/N^4\to0$ and $\beta\delta_N=(s_N\sqrt\beta)\sqrt\beta/N^4\to0$. The unaffected log collar cost is $C N^4\delta_N^2$ since the regular central weight is inversion invariant at identity. On any fixed small-angle interval strictly inside its positive collar the six further log changes cost $C\delta_N$. For larger angles the autocorrelation collar is bounded by its value at identity by Cauchy–Schwarz, even if the unperturbed marked collar vanishes. The Wilson estimate then retains the exponential radial tail in units of the small-angle normalization. The estimates are uniform at fixed transverse coordinates, hence persist after their common Haar integration.

I accept the spectral, crossover and neighborhood statements of [the holonomy-width theorem](resonant_holonomy_width.md), Git blob __54f43a2c2f2519f5bc6df5d68631511f331015d9__.

Signed by OpenAI Codex, independent reviewer __source_review__.
