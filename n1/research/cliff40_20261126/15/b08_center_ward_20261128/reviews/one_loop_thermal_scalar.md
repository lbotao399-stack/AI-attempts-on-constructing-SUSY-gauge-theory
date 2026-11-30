# The one-loop scalar at the allowed thermal momentum

Issue 149, independent calculation by OpenAI Codex for Li Botao, 30 November 2026. Use the [original Wilson plaquette and gluino stencil, (1)–(2)][action] with $\beta=4/g^2$, $T_i=-i\sigma_i/2$ and adjoint Casimir $C_A=2$. Expand about the trivial connection with periodic gluon zero mode removed in a covariant gauge of fixed parameter $\xi$. The external gluino has thermal momentum $p=(\pi/N,0,0,0)$, listing the time axis first. For $|m|\le1/2$ let the one-loop scalar denote the coefficient of $g^2$ in the spin trace divided by four of its amputated inverse propagator at fixed bare mass $m$. Its colour action is scalar by global colour invariance. This is a coefficient of the specified perturbative expansion.

**Vertices and the infinite-volume value.** At loop momentum $k$ write $\hat k_\mu=2\sin(k_\mu/2)$, $\hat k^2=\sum_{\mu\,{\rm axes}}\hat k_\mu^2$ and $W(k)=\hat k^2/2$. After removing its adjoint colour generator, the linear vertex is $V_\mu=\gamma_\mu\cos(p_\mu+k_\mu/2)-i\sin(p_\mu+k_\mu/2)$. The free inverse kernel at $q=p+k$ is $D_m(q)=m+W(q)+i\sum_{\mu\,{\rm axes}}\gamma_\mu\sin q_\mu$. The Gaussian gluon covariance is $[\delta_{\mu\nu}-(1-\xi)\hat k_\mu\hat k_\nu/\hat k^2]/\hat k^2$. The quadratic term from the expansion of a link and its reverse contributes $C_A(\cos p_\mu)/2$ times the diagonal covariance for each axis. In the inverse propagator the second-order linear-vertex product carries a minus and the two anti-Hermitian adjoint colour generators give $-C_A$. Thus its net coefficient is $+C_A$ times the covariance contracted against $\operatorname{tr}_{\rm spin}(V_\mu D_m(q)^{-1}V_\nu)/4$. For a single adjoint Majorana field the fixed-link normalized two-point function is $D_m^{-1}$ after stripping its unitary charge. The Pfaffian's first variation vanishes by the adjoint-generator trace. Its second variation multiplying the free propagator cancels against the normalized vacuum. Colour invariance annihilates one-gluon expectations. These open-line terms consequently have the displayed coefficients.

At $p=m=0$ summing the diagonal gamma traces gives
$$
 \sum_{\mu\,{\rm axes}}\frac14\operatorname{tr}_{\rm spin}
 (V_\mu D_0(k)^{-1}V_\mu)
 =\frac{W(k)(4-W(k))-\sum_{\mu\,{\rm axes}}\sin^2 k_\mu}
        {W(k)^2+\sum_{\mu\,{\rm axes}}\sin^2 k_\mu}.
$$
The longitudinal contraction uses $\sum_{\mu\,{\rm axes}}\hat k_\mu V_\mu=-iD_0(k)$. It adds $(1-\xi)/(2\hat k^2)$ after the spin trace, cancelling the tadpole's longitudinal subtraction, with common $C_A$ suppressed. The scalar per $C_A$ therefore equals the following Brillouin-zone integral in lattice units:
$$
 I=\int_{[-\pi,\pi]^4}\!
 \left[\frac1{\hat k^2}
       +\frac2{W(k)^2+\sum_{\mu\,{\rm axes}}\sin^2 k_\mu}\right]
 \frac{d^4k}{(2\pi)^4}.
$$
Here $p=0$ was used only in the limiting integrand. The external thermal momentum used in the finite system never vanishes. The two denominators have normalized means $8$ and $20$, respectively. Indeed $W$ has mean $4$ and variance $2$, and the four squared sines have mean sum $2$. Strict Jensen inequalities give $I>1/8+2/20=9/40$.

**Thermal finite sum.** On the actual periodic gluon grid give each nonzero $k$ weight $N^{-4}$. Put $r=\operatorname{dist}(k,0)$ for the Euclidean distance on the Brillouin torus. Since $r\ge2\pi/N=2|p|$, the distance of $q=k+p$ from zero lies in $[r/2,3r/2]$. The Clifford identity with $v_\mu=1-\cos q_\mu$ yields
$$
 D_m(q)^\dagger D_m(q)=
 \left[m^2+2(1+m)W(q)+2\sum_{\substack{\mu<\nu\\{\rm axis\ pairs}}}v_\mu v_\nu\right]I_{\rm spin}
 \ge (m^2+W(q))I_{\rm spin}.
$$
The elementary inequality $1-\cos t\ge2t^2/\pi^2$ on $[-\pi,\pi]$ gives $W(q)\ge c r^2$. Relative to $m=0$ at the same $p,k$, the resolvent identity bounds the entire change in the sunset integrand by $C_\xi |m|/[r^3\sqrt{m^2+c r^2}]$. The tadpole is independent of $m$. A shell with maximum integer momentum component $n$ in absolute value has at most $C n^3$ grid points and $r\ge c n/N$. The total difference is bounded by
$$
 C_\xi |m|\sum_{\substack{1\le n\le N\\{\rm momentum\ shells}}}
     \frac1{\sqrt{(N m)^2+n^2}}
 \le C'_\xi |m|\log(e/|m|).
$$
Use the integral from zero of the decreasing summand for $m\ne0$ and take zero for this bound at $m=0$.

At zero mass the resolvents at $k+p$ and $k$ differ in norm by at most $C|p|/r^2$, since the free kernel itself is Lipschitz. The two vertices differ from those at $p=0$ by at most $C|p|$ per vertex. Including the gluon covariance costs $C_\xi|p|(r^{-4}+r^{-3})$, whose full grid sum is at most $C_\xi |p|\log(2N)$. The tadpole change obeys the same bound. Finally, the integrand of $I$ has size at most $C r^{-2}$ and gradient at most $C r^{-3}$. Its zero-grid cell and the finitely many neighboring cells have total integral and total nonzero sample weight bounded by $C/N^2$. On all other cells the mean-value error sums to $C/N$, by the same shell count. Thus the thermal one-loop scalar differs from $C_A I$ by at most
$$
 C_\xi\big[|m|\log(e/|m|)+\log(2N)/N\big].
$$

For $g^2=K_0/\log N$ with fixed $K_0>0$ and $m=-12/(25\beta)=-3g^2/25$, the tree scalar is $m+1-\cos(\pi/N)$. After division by $g^2$ the tree scalar plus its one-loop correction therefore tends to $C_A I-3/25>33/100$. If the physical critical mass has this additive coefficient with an $o(g^2)$ remainder along the prescribed trajectory, its leading bare coefficient is $-C_A I$, below the test value $-3/25$. The six Ward rows include the compact gauge zero-mode sector, composite-current matching, and a simultaneous physical-separation limit. The perturbative scalar calculation supplies no such remainder or signed Ward numerator.

Taniguchi's Wilson-Majorana calculation with $r=1$ uses Hermitian generators of trace normalization $1/2$ and the same adjoint Casimir. Equations (IV.16)–(IV.17) give a negative critical bare shift, while (V.13) and (V.35) give the positive additive term in the subtracted mass. Table II reports agreement of the axial and supersymmetric coefficients within its quoted numerical errors. The external Green function used there is gauge variant, with the gluino subsequently taken on shell. [Taniguchi, Phys. Rev. D 63, 014502](https://arxiv.org/abs/hep-lat/9906026)

[action]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage30_20261124/wilson/ward/current_and_ward.md

## Actual signed measurement at shrinking physical support

The [signed double-amputation construction][amputated] gives a different measurement on the original thermal lattice. Use its rooted transverse frames, growing sum over fine offsets, scalar projection (spin-colour trace divided by twelve), and the two free Wilson stencils $D_0$ **at the same bare mass**. In this subsection $D_0$ denotes this free stencil as in that construction. At $g_N^2=K_0/\log N$, there is one choice of these growing boxes and frame truncations for which its measured scalar correction divided by $g_N^2$ converges to $C_A I$ uniformly for $-12/(25\beta)\le m\le0$. In particular the measured correction **plus** its bare mass, divided by $g_N^2$, has lower limit strictly above $33/100$ throughout this interval. The support can be chosen to have physical diameter tending to zero.

Here the gluino covariance is the original charge-stripped two-row complementary polynomial in the actual signed integral, divided only by its signed partition. For $V=D_U-D_0$, the exact integrand identity after multiplying by the oriented vacuum is
$$
 D_0-D_0\langle G_U\rangle D_0
 =\langle V\rangle-\langle V G_U V\rangle .
$$
The rooted frames used to evaluate all quantities are the same field-dependent frames on both sides. On an invertible field $G_U=D_U^{-1}$; the unnormalized equality extends through singular fields by the Pfaffian adjugate identity. Both hoppings on the right involve finite links at the chosen pair of endpoints. Four inputs from the compact measure allow the earlier construction to extend past its original narrow signed interval.

1. Under the positive absolute-Pfaffian probability at **every** $m_N\to0$ the finitely many rooted plaquette vectors $\sqrt\beta\,v_p$ have the joint weak Maxwell limit, and the family $\beta(1-q_p)$ is uniformly integrable for every translated face. Here $q_p$ is half the fundamental trace, and $v_p$ its Pauli-vector part. These follow from relative entropy per fine site tending to zero and its curvature-moment consequence. For a finite product of plaquettes, the fundamental chord of that product from identity is bounded by the sum of their chords, whose squares are $2(1-q_p)$. Thus each divided tree-link increment has uniformly integrable square. The finite Fourier-row truncation in the transverse frame is a fixed linear combination of the scaled plaquette vectors. The added frame rotations along the finite tree obey $\|e^{ig_N H}-I\|\le g_N\|H\|$ for Hermitian $H$, so each divided hopping increment in this frame still has uniformly integrable square. Its first-order expression converges jointly in law to the corresponding finite linear Gaussian combination: on a bounded set in the finitely many scaled chords the group products and frame exponentials have Taylor remainders tending to zero after division by $g_N$; the complement probability is uniformly small. Squared-increment uniform integrability justifies all quadratic expectations, also with two different endpoints by $2|uv|\le |u|^2+|v|^2$. [Absolute curvature law][absolute] · [Uniform integrability of the squared fundamental chords][moments]

2. On the bare forest good event at the stated masses, $\operatorname{Re}D_U\ge\theta W+h'I$ with fixed $\theta>0$ and $h'=c/\beta$, where $W$ is the fine covariant half-Laplacian. In particular $h'N^2\ge1$ eventually. The heat bound in the [pinned forest](conditional_angular_forest.md) gives a fixed cost per single-site row, hence bounded local inverse entries. The rooted links converge to identity in probability on each finite set by item 1. In a sequence with this local convergence, every subsequential limit of the bounded inverse entries solves the infinite-lattice massless free Wilson equation, by its finite range. The possible difference from its free Fourier inverse is constant: its Fourier transform is supported on the unique zero of the free symbol, and bounded coefficients exclude all nonconstant polynomials. To eliminate the constant evaluate the output against the uniform vector on a cube of $R^4$ sites with components $R^{-4}$ and the input at one site. The local heat bound for a unit row on this volume has squared cost at most $C R^2$, and our row has norm $R^{-2}$. Thus its covariance is bounded by $C/R$, uniformly for large $N$. The free Fourier inverse also has vanishing cube average, so the constant is zero as $R\to\infty$. The argument of the [microscopic inverse theorem][micro] then gives convergence in probability on the good event to the free local covariance. The additional finite transverse-frame rotations approach identity in probability there.

3. The good-event oriented vacuum is positive and the absolute probability of its complement is $Ce^{-c\beta^2}$. The original signed partition and the absolute vacuum integral consequently have ratio tending to one. The exact adjoint trace identity $\operatorname{tr}_{\rm ad}(\operatorname{Ad}U-I)=-4|v|^2$ removes the possible order-$1/g_N$ bias from the scalar projection of the first term. The two divided hoppings in the second term multiply a bounded local covariance converging in probability on the good event. Their product is uniformly integrable there by item 1, so the limiting expression uses the same Gaussian pair and the deterministic free kernel. On the complement either divided hopping has norm at most $C/g_N$ even in the constructed frame. The bare forest bound on each exceptional two-row raw coefficient in signed units is at most $C\beta e^{-c\beta^2}$. Thus all lost terms at fixed offsets are bounded by $C\beta^2 e^{-c\beta^2}$, including at vacuum zeros. The corresponding bound for the first term follows from its bounded hopping and exceptional vacuum. [Bare signed vacuum and source comparison](conditional_angular_forest.md)

4. At fixed truncation and offsets the two limits are now precisely the tadpole and exchange of the original double-amputation construction. To take the frame truncation to infinity, use its $\ell^2$ Fourier row $d^*(-\Delta)^{-1}$ on the limiting Gaussian curvature, whose covariance is the bounded exact-form projection. The transverse link covariance and the summable scalar offset convolution are therefore exactly those in the [source calculation][amputated], giving $C_A I$ in the growing sum. For each finite offset box first choose its frame truncation to make the summed Gaussian error arbitrarily small. The signed finite-box convergence proved above holds uniformly in the specified mass interval, since any sequence violating uniformity would have masses tending to zero and would obey items 1–3. Choose increasing cutoff thresholds so the error of the entire fixed measurement tends to zero along the diagonal and its frame diameter divided by $N$ does also. This argument retains the actual signed ensemble including its compact zero modes.

The gauge-invariant Ward numerator at time $N/3$ requires correlations at fixed physical separation.

[amputated]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/mass_root/signed_amputated_mass.md
[absolute]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/full_absolute_curvature_law.md
[moments]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_entropy_curvature_moments.md
[micro]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/microscopic_gluino.md

## Every fixed margin below the one-loop pole

On the [even mesobox tilings][strict] the same signed double-amputation limit holds for every fixed $0<b<b_{\rm pole}$ and $-b/\beta\le m\le0$, at every fixed $K_0>0$. Here $b_{\rm pole}=8I=4C_A I$ in the original normalization, the fine torus tiles by $L^4$ cubes with $\sqrt\beta\le L\le2\sqrt\beta$ and $N/L$ even. For example $N=3\cdot2^j$ works at all sufficiently large $j$. This addition retains the original one-antiperiodic thermal spin seam. The previous $12/25$ result applies also on untiled cubic periods by the bare forest.

For this larger window use the strict-margin theorem at all sixteen real seams. Its single exceptional event has absolute vacuum and two-row integrals in signed units bounded by $Ce^{-c\beta^2}$ and $C\beta e^{-c\beta^2}$, respectively. On unmarked gauge fields its positive lift equals the original Pfaffian. Although a bare accretive floor is no longer supplied, the [residual-row estimate][residual] bounds an actual inverse entry tested on rows $u,v$ there by
$$
 C_b(\|Q^{-1/2}u\|+\|u\|)(\|Q^{-1/2}v\|+\|v\|),
 \qquad Q=W+\beta^{-1}I.
$$
Indeed the transformed operator is $D'=D_m(I+\lambda D_m)^{-1}$, the positive contact lift equals the original vacuum on these fields, and the identity $D_m^{-1}=(D')^{-1}-\lambda I$ restores both original entries. The quoted fieldwise bound uses only the fixed strict margin and sufficiently large $N$. The small-$K_0$ condition of the separate integrated canonical-norm conclusion in that source does not enter this deterministic estimate. The [integrated exceptional estimate][strict] used here holds for every fixed $K_0>0$.

A one-site row then costs $C_b$ and the normalized cube average costs $C_b/R$ as before: on a cube of side $R$, the compression of $Q^{-1}$ has norm at most $C R^2$ eventually and the average has norm $R^{-2}$. Thus the bounded local covariance has the same unique massless free limit on unmarked fields. Items 1, 3 and 4 use only the absolute Maxwell second moments and the two exceptional integrals just stated. This proves uniform convergence to $C_A I$ for the same signed, compact, twice-amputated measurements on each fixed margin. A separate check on the spin structure follows from the [physical-seam Wick bridge][seams] and the strict theorem's $|Z_s/Z_{\rm A}-1|\le C e^{-c\beta^2}$, where $Z_{\rm A}$ is the all-antiperiodic partition.

In particular, the measured mass plus bare mass divided by $g_N^2$ has lower limit at least $(b_{\rm pole}-b)/4>0$ on each such interval. There also exists a single diagonal sequence of masses with
$$
 -\beta m_N\longrightarrow b_{\rm pole},
 \qquad
 \frac{m_N+\text{measured scalar correction}}{g_N^2}\longrightarrow0 .
$$
For $j\ge2$ set $b_j=b_{\rm pole}(1-1/j)$. At stage $j$ use the fixed $j$-box Gaussian truncation from item 4. Choose a cutoff threshold past which the signed error is at most $1/j$ on $[-b_j/\beta,0]$, the exceptional vacuum fraction is at most $1/j$, and the measurement diameter is at most $1/j$ of the fine period. Increase the thresholds strictly. At each compatible cutoff in stage $j$ use $m_N=-b_j/\beta$. The tree contribution divided by $g_N^2$ is $-b_j/4$, and the measured correction divided by $g_N^2$ tends to $b_{\rm pole}/4$. This limits a shrinking-physical-support mass divided by $g_N^2$; neither an exact finite-cutoff Ward zero nor a vanishing mass in units of the physical inverse period follows from the stated rate.

[strict]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md
[residual]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_canonical_pole_edge.md#residual-row-estimate
[seams]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_physical_seam_local_bridge.md
