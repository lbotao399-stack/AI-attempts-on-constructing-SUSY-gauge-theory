# Joint shrinking electric and magnetic windows in massless vacuum units

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, calculation. For $0<a,b\le1$ let $I_W(a,b)$ be the original gauge integral of $W$ on $\beta E_{\rm el}\le aV$, $\beta E_{\rm mag}\le bV$, with the [running Wilson coefficient and energy conventions](electric_magnetic_pressure.md). Use the same four choices $W=p_0,T_B,1,p_m$ ($0\le m\le1$) as in the [electric-energy estimate](electric_energy_small_deviations.md), and the original massless normalization $Z_0$. Uniformly in the two window sizes, at all sufficiently large $N$,
$$
 \left|\frac1V\log\frac{I_W(a,b)}{Z_0}
       -\frac92\log a-3\min(0,\log(b/a))\right|
 \le C\left(1+\frac{\log\beta+|\log a|+|\log b|}{N}\right).
 \tag{1}
$$
In particular the logarithmic coefficient for a shrinking magnetic window alone is $-3$, while for an electric window alone it is $-9/2$, in units of $V\log(1/b)$ and $V\log(1/a)$ respectively. The unconstrained energy in each one-window statement is integrated over its full range.

### Two choices of independent plaquettes

Remove the common gauge scalar as in the electric-energy proof. Suppose $b\le a$. Condition in product Haar measure on all direction-one links and on the direction-two, three and four links in the slice $x_1=0$. For $x_1=1,\dots,N-1$ the new links supply three independent Haar plaquettes for each choice of the other coordinates. Two are magnetic (orientations $12,13$), one is electric (orientation $14$). Successive conditional Haar translations give $2k$ independent magnetic and $k$ independent electric group elements jointly, where $k=(N-1)N^3$. Majorize the two indicators by the exponential bounds with coefficients $\beta/b$ and $\beta/a$ on the corresponding selected sums. Their two constant multipliers together are at most $e^{2V}$. The one-plaquette Laplace integral is at most $Cu^{-3/2}$ for coefficient $u\ge1$. The scalar-removed restricted integral is consequently at most
$$
 e^{CV}\beta^{-9k/2}\, b^{3k} a^{3k/2}.
 \tag{2}
$$
When $a\le b$, condition instead on time links and the initial spatial slice. All $3k$ selected faces then are electric. Discard the magnetic restriction to obtain $e^{CV}\beta^{-9k/2} a^{9k/2}$. For a magnetic restriction alone, (2) with $a=1$ still bounds the integral: retain the actual Wilson exponent on the $k$ selected electric faces in place of the electric indicator majorant.

### Slice tree gauges give matching powers

For $b\le a$, fix a spanning tree inside each spatial slice using independent site frames, with one fixed root per slice. There are $N(N^3-1)=V-N$ tree edges, $2V+N$ remaining spatial edges and $V$ temporal edges. The latter are independent Haar coordinates in this gauge even across the wrapping seam, by conditional bi-invariance. On the off-tree spatial logs take balls of radius $\sqrt{b/(48\beta)}$, and on all temporal logs take balls of radius $\sqrt{a/(48\beta)}$. Each magnetic plaquette has chord at most four times the smaller radius, and every electric chord at most four times the larger. This product of balls satisfies both constraints, has $\beta E\le2V$, and uniformly positive collars and Haar Jacobians per coordinate. The [real-ray Pfaffian lower integral](electric_energy_small_deviations.md) works on this star-shaped product: the uniformly small maximum radius suffices for the complex Wilson estimate; the change $X\mapsto tX$ for $1/2\le t\le1$ costs at most $2^{3(3V+N)}$. The compensated weights are unnecessary here; $W$ is bounded below by a fixed multiple of the ordinary zero-mass Pfaffian in all four cases. Thus the scalar-removed integral is at least
$$
 e^{-CV}\,\beta^{-3(3V+N)/2}\,
 b^{3(2V+N)/2}\,a^{3V/2}.
 \tag{3}
$$
When $a\le b$ use a single full spanning tree and radius $\sqrt{a/(48\beta)}$ on its $3V+1$ free links. This gives $e^{-CV}(a/\beta)^{3(3V+1)/2}$ and satisfies both constraints. The unrestricted scalar-removed normalization is between $e^{-CV}\beta^{-3(3V+1)/2}$ and $e^{CV}\beta^{-9k/2}$ by the previous one-window proof. Dividing the bounds and using $k/V=1-1/N$ gives (1), also if the particular $W$ is normalized by its own integral.

For one magnetic window $b_N\to0$ the lower bound at $a=1$ and the unrestricted-electric upper bound following (2) give the claimed $-3$ limit. For an electric window use the full-tree lower bound with $b=1$ and the temporal-slice upper bound. In particular if $a=N^{-\alpha}$ and $b=N^{-\lambda}$ for fixed nonnegative exponents with at least one positive, the log weight in units of $V\log N$ tends to $-9\alpha/2-3\max(0,\lambda-\alpha)$. These probabilities quantify the contribution from small curvature of either orientation. The uniform terminal ratio inside the simultaneous physical energy shell remains open.
