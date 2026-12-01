# The electric law and the joined Ward contact at the fixed negative endpoint

Li Botao, human operator. OpenAI Codex, calculation. Use the $N$, $m$, $\beta$, original signed partition and Pfaffian of the [endpoint pressure bound](endpoint_pfaffian_pressure.md). The [November chiral finite test][chiral] needs a normalized positive reflected functional on its specified class. For one Majorana gluino the spatial probability and electric representation probability below come from the physical temporal transfer with the original Gauss projection. Positivity of a general signed four-dimensional gauge test is unnecessary.

## Pressure derivatives with the same physical denominator

Consider each of the following physical sources on repeated thermal slabs.

* On the disjoint sparse translates of a fixed finite set $X$ of distinct temporal faces in a slab, insert $1+v\exp(H)$, where $H=\sum_{P\in X}u_P\beta(1-q_P)$, $q_P=\operatorname{tr}_{\bf2}U_P/2$, $0\le u_P<1/96$. Use the fixed grid and open-box mask in the [electric transform][electric]. Its limiting density $p$ is strictly positive. Each relative operator $D_X$ is the product of the ratios $\lambda_{d_P}((1-u_P)\beta)/\lambda_{d_P}(\beta)$, with $d_P=2j_P+1$ and $\lambda_d(x)=2e^{-x}I_d(x)/x$. Thus $I+vD_X$ remains a positive operator for either real sign of sufficiently small $v$. In the coordinate majorant replace $1+v e^H$ by $1+v e^H+v^2 e^{2H}\ge3/4$.
* For a fixed collection of spatial faces transported along fixed paths in one slice, let $F$ be the sum of all space and time translates of a bounded real Lipschitz test $f$ of their $\sqrt\beta$-scaled curvature vectors. Average $f$ over simultaneous color rotations at the root. Use the positive one-slice source $e^{vF}$ and the [pure spatial source estimate][spatial].
* Multiply the three temporal, or the three spatial, plaquette stiffnesses by $1+v$, $|v|\le1/2$, with all additive Wilson constants. The [anisotropic pure pressure][pure] has slope $-9/4$ per site at zero for either choice.

For each coordinate majorant write its unnormalized gauge weight as $W_v$. The positive law proportional to $|P_m|W_v$ has $\mathbb E E/V\le C/\beta$ uniformly in the cap. In detail, $W_v\ge e^{-CV}e^{-3\beta E/2}$ and $e^{\beta E/4}W_v\le e^{CV}e^{-\beta E/4}$. These follow from boundedness of $f$, positivity of the plaquette defects and disjointness of the electric sets. Its partition is at least $e^{-CV}Z_m(3\beta/2)\ge e^{-C'V}Z_{\rm g}(3\beta/2)$ by the coarse Fock comparison. Its exponential moment numerator is at most $e^{CV}Z_{\rm g}(\beta/4)$. The two pure pressures differ by at most $CV$. Jensen proves the energy bound. This step uses a coarse isotropic comparison, with no sharply matched signed pressure at a nonzero source.

Let $Z_m(v)$ be the genuine source partition, positive by the corresponding transfer and satisfying $Z_m(v)\le\int |P_m| W_v\,dU$. Relative entropy with respect to the pure majorant law $W_v/\int W_v$ bounds the logarithm of the latter integral divided by $\int W_v$ by $\mathbb E\log|P_m|$. Applying the [clipped comparison (3) and the signed baseline](endpoint_pfaffian_pressure.md) yields
$$
 f_N(v):=\frac1V\log\frac{Z_m(v)}{Z_m(0)}
 \le \frac1V\log\frac{\int W_v\,dU}{Z_{\rm g}}+C(\beta^{-1/5}+N^{-1}).
                                                                    \tag{1}
$$
At zero source $f_N(0)=0$ exactly. In the electric case $f_N''\ge-C_X$ by the positive tangent-kernel proof in [the original transform][electric]: each mask contributes at worst $-4\|D_X\|^2$ in the second derivative of its spectral logarithm. For the spatial bounded source and the spatial stiffness $f_N$ is convex by Schatten interpolation. For the temporal stiffness the [Bessel curvature bound][mean] gives $f_N''\ge-C$. Indeed for $x\in[\beta/2,3\beta/2]$ the expectation of $\min(d,d^2/x)$ is bounded by the doubled-temporal-stiffness pressure comparison using the coarse $e^{\pm CV}$ Fock factors and the monotonic pure Wilson integral. That positive electric estimate is uniform in the full mass interval. Consequently if $C_0$ is the appropriate lower-curvature constant, both upper secants give
$$
 -f_N(-h)/h-C_0h/2\le f_N'(0)\le f_N(h)/h+C_0h/2.                 \tag{2}
$$
The upper pure majorant secants on the first two sources are $v$ times their Maxwell reading (times $p$ for the sparse mask), plus $O(v^2)+o_N(1)$; see the open-box Gaussian estimates in the linked proofs. The electric derivative counts the exact finite density of masks, which tends to $p$, and the measure at $v=0$ is translation invariant. Take $N\to\infty$ followed by $h\downarrow0$. Equations (1)–(2) therefore prove uniformly throughout the cap:
$$
 \begin{aligned}
 \left\langle e^{\sum_{P\in X}u_P\beta(1-q_P)}\right\rangle_m
     &\longrightarrow \det(I-\Pi_X\operatorname{diag}(u_P))^{-3/2},\\
 \langle f\rangle_m&\longrightarrow\mathbb E_{\rm Maxwell}f,\\
 \beta\langle1-q_P\rangle_m&\longrightarrow 3/4
                   \qquad(\text{each spatial or temporal plane}).
 \end{aligned}                                                       \tag{3}
$$
Here $\Pi_X$ is the restriction of the orthogonal projection onto exact two-cochains on the infinite four-dimensional lattice. The spatial Maxwell curvature has three independent colors with covariance $\Pi$. The one-slice curvature marginal is a probability; bounded Lipschitz convergence determines its joint weak law.

For the last line one can keep a rate. In the [pure open-box proof][pure] take the box side $b=\lfloor\beta^{1/44}\rfloor$ for large $N$, with the same list of interval lengths on all four axes. On the upper integration region the chart radius is $C b^4\sqrt{\log\beta/\beta}$ and the error per site for the quadratic action is bounded by $C b^{12}(\log\beta)^{3/2}/\sqrt\beta$. In the lower comparison the radius $b^7/\sqrt\beta$ costs $C b^{21}/\sqrt\beta$. Both Haar errors are bounded by the corresponding squared radii. The discarded Gaussian tail $Cb^4e^{-cb^6}$ is smaller than half the boundary-clamp probability $e^{-Cb^3\log b}$ eventually; the other discarded tail costs exponentially little compared with the box partition. The per-site cost of restoring the boundary is $C(\log\beta+\log b)/b$. These estimates are uniform in $|v|\le1/2$ since the stiffness multipliers stay in $[1/2,3/2]$. The normalized pure upper secant numerator is at most $-9v/4+C v^2+C\beta^{-1/44}\log\beta$, including the $O(1/b)$ error in the finite sum of projection traces. Take $h=\beta^{-1/88}\sqrt{\log\beta}$ eventually in (2). Then uniformly in each orientation,
$$
 \left|\beta\langle1-q_P\rangle_m-3/4\right|
       \le C\beta^{-1/88}\sqrt{\log\beta}.                          \tag{4}
$$

## The electric representation and unbounded insertions

The positive commuting electric labels on $X$ have $d_P^2/\beta$ tight by the coarse doubled-stiffness estimate. The Bessel Fourier integral in the [representation proof][law] identifies $D_P$ on compact $d_P/\sqrt\beta$ intervals, up to a uniform error tending to zero, with
$$
 (1-u_P)^{-3/2}\exp[-u_P d_P^2/(2(1-u_P)\beta)] .
$$
It is uniformly bounded for each allowed $u_P$. Thus the first line of (3) determines a joint Laplace transform on an open cube. Specifically the random vector of $d_P^2/\beta$ in the electric state tends in law to the squared norms of three-color Gaussian vectors with one-color covariance $I-\Pi_X$. This follows from $\det(I-\Pi_X U)/\det(I-U)=\det[I+(I-\Pi_X)U(I-U)^{-1}]$ for diagonal $U=\operatorname{diag}(u_P)$ and uniqueness of the transform. Each single squared norm $X$ has density $2\sqrt{x}\,e^{-x}/\sqrt\pi$ for $x>0$.

For an unbounded one-link test use $q_\beta(d)=5/2+\beta(\log\lambda_d)'(\beta)\ge0$. The same Fourier calculation gives weak convergence to $1+X/2$; the temporal derivative in (3) gives convergence of the means to $5/2-3/4=7/4$, precisely its mean. Hence $q_\beta$ is uniformly integrable on any sequence in the cap. The Bessel lower estimate $q_\beta(d)\ge\beta(\sqrt{1+(d/\beta)^2}-1)$ controls $d^2/\beta$ up to any fixed multiple of $\beta$, and $d$ above it. Thus $\mathbb E[d\,\mathbf1_{d>A\beta}]\to0$ for each fixed $A>0$. Sum the [physical component-tail inequality][tail] over integers $J\ge J_0=\lceil A_0\beta\rceil$. It gives
$$
 \mathbb E(j-J_0-1)_+^2/\beta
 \le C\mathbb E(j-J_0+1)_+ + C(1+J_0)^{1-M}/\beta\longrightarrow0
$$
for fixed sufficiently large $A_0,M$. This controls the remaining tail above $2(J_0+1)$. The complete one-bond $d^2/\beta$ is uniformly integrable and its mean tends to $3/2$. On a spatial slice the third line of (3) likewise gives uniform integrability of $\beta(1-q_P)$ since its positive weak limit has mean $3/4$.

Apply the translated finite-block averaging, all fixed spatial moments, and complex clock estimates of the [slab](electric_slab_moments.md) and [current](physical_current_root_contact.md) proofs with these uniform inputs. For every sequence $|m_N|\le1/2592$, including either constant endpoint, the directional spatial mean of $j_e(j_e+1)/\beta$ tends to $3/8$ in every fixed $L^p$, $1\le p<\infty$. The separated spatially averaged, color-traced pair on the same kinetic plaquette, and a single spatial squared curvature, both have coefficient $3/2$ in the original propagated Ward rows. The summed fifteen distinct outward-generator products at a Gauss star have coefficient $-9/8$. The negative-sector projector and negative-part readings are given by the same gamma-tail integrals in the current proof. With the exact ordering for a mark on either native determinant history as in its equation (6), one obtains in particular
$$
 \sup_{|m|\le1/2592}
 \frac{N^2\beta^2}{Z_m^2}
 \left|\beta P_N^{[w^2]}-\tfrac32P_N\right|
 \longrightarrow0.
$$
Here $P_N$ is the physical undivided Ward numerator, distinct from the gauge-field Pfaffian $P_m$. The analogous denominator error has prefactor $N\beta^2/Z_m^2$. Uniformity follows by taking an arbitrary sequence of masses in the cap at each step. The formula estimates an absolute difference; a negative sign for the unmarked $P_N$ at every required cutoff still needs a signed current margin.

[chiral]: november_chiral_source_review.md
[electric]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_electric_plaquette_transform.md
[spatial]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_spatial_curvature_law.md
[pure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md
[mean]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_plaquette_coefficient.md
[law]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_electric_representation_law.md
[tail]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_electric_casimir_tail.md
