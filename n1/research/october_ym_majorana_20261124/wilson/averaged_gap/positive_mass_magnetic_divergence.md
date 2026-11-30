# Magnetic divergence and curl in the propagated current

Wilson–Majorana B08.3.4, PR 53, input a92c586a1bd5bb752fa0de3ff7bf5ccd915d6a14. Li Botao, human operator. OpenAI Codex, calculation. Use $t=N/3$, $m=1/2592$, $\beta=4\log N/K$, $K>0$, and the positive spatial gauge probability at the long-arc midpoint $2t$ of the [spin-projected current](positive_mass_midpoint_curvature.md). All estimates are uniform in the complex unit electric–magnetic source direction and in the spin projection. The three spatial components of the original magnetic clover are $F_{23},F_{31},F_{12}$ with their cyclic signs. Denote the original centered covariant difference $(T_i-T_i^*)/2$ by $\nabla_i^c$, where $T_i$ is the unit spatial adjoint shift. At the midpoint,
$$
 \mathbb E_{\rm cut}\exp\!\left[c_{m,K}\beta\,
  |\nabla_1^c F_{23}+\nabla_2^c F_{31}+\nabla_3^c F_{12}|\right]\le C_{m,K}.
 \tag{1}
$$
Here $|\cdot|$ is the original adjoint color norm. On the same probability the mean squared covariant magnetic curl, multiplied by $\beta$, tends to a strictly positive Maxwell value. These distinguish the two spatial derivative terms in the [original Wilson spin block][spin].

**A one-face exponential moment in the current.** Fix a spatial face orientation on the cut. Let $n=N^3$ be the number of its translates and $Y_P=\beta(1-\operatorname{tr}_{\mathbf2}U_P/2)$. For any subset $S$ of these faces the [four-axis mask inequality](positive_mass_plaquette_masks.md), with fixed coefficient $1/2$, gives
$$
 \mathbb E_\nu\exp\left(\tfrac12\sum_{P\in S}Y_P\right)
       \le \exp[C_m|S|+C_mN^3e^{-MN}]
$$
in the physical vacuum $\nu$, where $M=\log(1+m)$. For any $y\ge0$ let $J$ count the faces on the cut with $Y_P\ge y$. Expand $e^J$ as the product of $1+(e-1)\mathbf1_{\{Y_P\ge y\}}$. For each term of that expansion apply the subset bound and exponential Markov. Summing the binomial terms and using $\log(1+x)\le x$ gives
$$
 \log\mathbb E_\nu e^J
 \le C_mN^3e^{-MN}+n(e-1)e^{C_m-y/2}.
$$
At $l=\lfloor\beta^p\rfloor$, $0<p<1/72$, the density of the normalized current on the spatial cut relative to the vacuum cut is bounded by $\exp[C_m(N/l+\log N)]$ by the [sheet-inverse and Gram bounds](positive_mass_midpoint_curvature.md). The entropy inequality $\mathbb E_{\rm cut} J\le \log\mathbb E_\nu e^J+\mathbb E_{\rm cut}\log(d\Pr_{\rm cut}/d\nu_{\rm cut})$ follows by Jensen with the tilted reference. Spatial translations preserve the current cut. Dividing by $n$ proves at each specified face, eventually,
$$
 \Pr_{\rm cut}(Y_P\ge y)\le C_m e^{-y/2}+ C_m/(lN^2).
 \tag{2}
$$
The deterministic bound $Y_P\le2\beta$ now matters. With $\eta=\min(1/4,K/8)>0$, integrate $\eta e^{\eta y}$ times (2) only up to $2\beta$. The first integral is bounded since $\eta<1/2$, and $e^{2\eta\beta}\le N$ in the second. Consequently $\mathbb E_{\rm cut}e^{\eta Y_P}\le C_{m,K}$. This also applies to every finite product of lower powers by Hölder, irrespective of overlaps.

**Finite local joint laws on the cut.** Fix any finite list of spatial plaquette leaves transported on fixed paths to one root. Their divided vectors are $\sqrt\beta\,\operatorname{Im}U_P$ with their original adjoint transports. Conjugation-invariant polynomial moments of these vectors in each normalized current direction converge to the corresponding Maxwell moments, with error $C_{m,K,f}\beta^{-1/24}(\log\beta)^{C_f}$ for each fixed polynomial $f$. To see this, clip every vector radially at $T=\sqrt{D\log\beta}$. On a fixed list the resulting test of polynomial degree $h$ has size $C_f(1+T)^h$ and Lipschitz bound $C_f(1+T)^{h-1}$ on its vector arguments. In the [bulk ribbon log-moment comparison](positive_mass_ribbon_window.md) each translated test now reads a fixed finite number of curls. The number of tests reading any one linearized face remains bounded independently of $N$. Gaussian concentration therefore costs $C_fs^2(1+T)^{2h-2}$ per spacetime site. The discarded boundary, additive replacement and open-Gaussian coupling errors carry these same fixed powers of the clip on their original geometric estimates. The retained volume-action error is still $C_m\beta^{-1/12}(\log\beta)^C$. At $s=\pm\beta^{-1/24}$ this gives the same divided power with a constant log exponent depending on $f$. Repeating the positive spatial multiplier by trace Hölder and applying the entropy inequality on the cut costs at most $C_m(N/l+\log N)/(N^3|s|)$ additionally. For a constant polynomial the two expectations agree exactly. For a positive degree $h$, remove all clips by (2) and the resulting $\eta$-exponential face moment, using $|\sqrt\beta\,\operatorname{Im}U_P|^2\le2Y_P$ and Hölder on the finitely many factors. Taking $D$ sufficiently large makes the tail at most $\beta^{-2}$ on the cut and in the Maxwell law. This proves the moment statement.

It also applies to the fixed tree-gauge link logarithms in the divergence calculation at the level of their leading scaled moments. To each internal link assign the signed sum of the linear curls on its fundamental tree ribbon. Replace these curls by the corresponding physical divided face leaves transported to the tree root. In this tree gauge each rooted transport on the fixed patch differs from identity by at most a constant times the largest internal face chord. Expanding the product of the bounded number of conjugated plaquettes on the ribbon gives an error in the scaled link logarithm bounded by $C\sqrt\beta$ times the sum of squared face chords, for all fields: on a fixed small neighborhood use the exponential chart Taylor bound, and off it the fixed cube has a face chord bounded away from zero while every principal link log is bounded. The error has $L^j$ norm $O_{m,K,j}(\beta^{-1/2})$ for every fixed $j$, by the exponential moment above. Gauge-invariant contracted polynomials in the tree coordinates can thus be evaluated in the finite-patch additive Maxwell tree frame.

**The centered magnetic divergence.** All links in the divergence stencil fit in a fixed open spatial cube. Gauge-fix a coordinate tree there. Every free link in this finite tree gauge is a product of a bounded number of conjugated internal plaquettes or their inverses, by the [edge ribbon](positive_mass_ribbon_window.md). Its principal logarithm has length at most $\pi/2$ times its quaternion chord. Thus its squared log length is at most a fixed constant times the sum of squared chords of plaquettes in this cube.

At the flat link field all magnetic leaves vanish. To compute the linear term of the divergence use the commuting forward translations $T_i$ at the flat field and $\Delta_i=T_i-I$. For spatial link logarithms $A_i$, a positive $jk$ face has linear term $\Delta_j A_k-\Delta_k A_j$. In the complete magnetic clover the four rooted faces give their common source factor times
$$
 (I+T_j^{-1})(I+T_k^{-1})(\Delta_j A_k-\Delta_k A_j).
$$
Parallel transport of a zero-order clover gives no extra linear term. Since $(T_i-T_i^{-1})/2=(I+T_i^{-1})\Delta_i/2$, the cyclic sum at linear order contains the common product of all three factors $I+T_i^{-1}$. What remains is
$$
 \Delta_1\Delta_2 A_3-\Delta_1\Delta_3 A_2+
 \Delta_2\Delta_3 A_1-\Delta_2\Delta_1 A_3+
 \Delta_3\Delta_1 A_2-\Delta_3\Delta_2 A_1=0.
$$
The original divergence is a finite sum of smooth products of unit link matrices and their inverses. Along the paths $\exp(sA_e)$, $0\le s\le1$, each second derivative is bounded by a constant times the sum of squared log lengths, by differentiating the finite ordered products twice. Taylor's formula and gauge covariance give on every field
$$
 \beta|\nabla_1^c F_{23}+\nabla_2^c F_{31}+\nabla_3^c F_{12}|
       \le C\sum_{P\,\text{in the fixed spatial cube}}Y_P .
$$
Apply Hölder to the finite product of the exponentials and use the preceding one-face bound. This proves (1), in particular a second moment at most $C_{m,K}/\beta^2$ in every normalized current direction.

**The transverse derivative.** Each squared component of the covariant curl of $(F_{23},F_{31},F_{12})$ is a fixed sum of inner products of two spatial clover leaves transported to the same root. Hence its mean multiplied by $\beta$ has the [full two-leaf Maxwell limit](positive_mass_midpoint_curvature_review.md) with error $C_m\beta^{-1/24}(\log\beta)^C$. To check strict positivity, take lattice momentum with only first spatial component nonzero in $(0,\pi)$, time momentum zero, and a polarization along axis two. The $12$ curl of the potential is nonzero, both clover factors $1+e^{-ik_1}$ and $1+e^{-ik_2}$ are nonzero, and the centered difference in direction one contributes $i\sin k_1\ne0$. This gives a nonzero component of the magnetic curl. On a neighborhood of this nonzero momentum the lattice Maxwell covariance is the continuous orthogonal projection to exact curls and assigns positive squared norm to this test. Its Brillouin integral is strictly positive. The longitudinal loss in (1) therefore does not extend to the whole two-spin covariant derivative. The spin comparison in the endpoint problem also includes the two nonlocal dressings and the propagated inverse at the marked ends. [Spin-ordered Wilson contractions][spin]

[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_spin_derivatives.md
