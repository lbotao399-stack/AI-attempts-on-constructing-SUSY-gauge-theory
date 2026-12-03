# The first curvature coefficient of the massive Wilson–Majorana pressure

Li Botao, human operator. OpenAI Codex, Wilson–Majorana C14/C18 and B08, [Issue 107][issue]. Input [c2934dfa][input]. The November massive-QCD integrated density estimate and the chiral SU(5) normalized marked reading require the density and its own partition. Here the comparison is to the flat massive Majorana Pfaffian times the pure Wilson partition on the original lattice. [Massive QCD][qcd] · [Chiral SU(5)][su5]

Take $N=3t$, $V=N^4$, $\beta=4\log N$ and a fixed $d_0>0$. Write $Z_{\rm g}$ for the pure gauge partition, $p_m(I)>0$ for the thermal Pfaffian at identity links, and $Z_m>0$ for the original signed partition, with the antiperiodic time seam. For $d_0\le |m|\le1/2592$ let $c(m)$ denote the integral in (2). Uniformly on these fixed-mass intervals,
$$
 \frac{\beta}{V}\log\frac{Z_{\rm abs}}{p_m(I)Z_{\rm g}}-c(m)
 \longrightarrow0,\qquad
 c(m)\le-\frac{9}{(4+m)^4+9(4+m)^2+13}<-\frac1{46}.                    \tag{1}
$$
Here $Z_{\rm abs}$ integrates the absolute value of the original Pfaffian. At positive mass $Z_m=Z_{\rm abs}$. At negative mass the same limit holds for the regular-reference and largest two-row cofactor partitions of the [endpoint entropy theorem][entropy]. The signed partition there obeys the corresponding upper bound by $Z_m\le Z_{\rm abs}$. In particular the scaled signed upper limit at $m=-1/2592$ is at most $-9/413$.

## Computing the coefficient from the actual measure

Use the [rooted curvature law][maxwell] in the original quaternion coordinates $qI-i\sigma_j v^j$, where the three $\sigma_j$ are the Pauli matrices. Its tangent is three Maxwell colors with face covariance equal to the orthogonal projection onto exact lattice 2-cochains. For the negative interval, conditional Jensen and the entropy upper bound in [the local Hessian proof][entropy] squeeze the scaled log partition between the same rooted Maxwell expectations of half the second derivative of the regular log Pfaffian per site, up to an error tending to zero. The fundamental admissibility log cost per site is exponentially small in $\beta$. The first site derivative vanishes by color conjugation. The mean truncation error of the rescaled site logarithm at radius $R$ is at most $C e^{-aR}+C\beta e^{-aN}$, and at fixed $R$ uniform integrability gives the quadratic limit for the entire finite patch.

At $m\ge d_0$ let $T_\mu$ denote the covariant positive lattice shift, including the spin seam. The directional hop $P_\mu^- T_\mu+P_\mu^+ T_\mu^\dagger$ is unitary, where $P_\mu^\pm=(I\pm\gamma_\mu)/2$ are the Euclidean spin projections. The four-hop sum has norm at most four. The Wilson matrix is $(4+m)I$ minus that sum. The log series divided by $4+m$ therefore converges with ratio at most $4/(4+d_0)<1$. Half the real trace gives the original log Pfaffian by accretivity and continuation. Split the trace into site diagonals. Differentiating the series up to order three costs a polynomial in its length; a nonzero term must reach every differentiated link from the site. This gives the same exponentially decaying two-link Hessian, and zero first derivative at flat. The rooted chord estimate consequently bounds the flat-subtracted logarithm by $C(E+V e^{-aN})$, with $E$ the original plaquette energy. The pure stiffness comparison and Jensen, exactly as in [the entropy proof][entropy], give mean energy $O(V/\beta)$ and entropy $O(V/\beta)$ relative to the pure law for the normalized positive Pfaffian law. Both laws have the same rooted Maxwell limit and uniform integrability of the scaled squared plaquette chords. Jensen in the pure law gives the lower log partition bound; the Pfaffian-law expectation of the log weight gives the upper bound. They give the same quadratic coefficient, uniformly for $m\ge d_0$ in the stated cap.

Represent the Maxwell tangent by periodic Gaussian link potentials in midpoint Fourier coordinates. Each color and each link direction has covariance $1/\widehat k^2$ at $k\ne0$, where $\widehat k^2=4\sum_{\mu\;{\rm axes}}\sin^2(k_\mu/2)$, and zero constant mode. Its curl has the required exact-face projection since the Fourier gradient is $2i\sin(k_\mu/2)$ up to the midpoint translation. The link variance is uniformly bounded by the four-dimensional lattice sum. In a fixed rooted box the linearized gauge transformation to the coordinate-ordered tree frame gives precisely the face tangents above. The Hessian of each gauge-invariant site logarithm kills infinitesimal periodic gauge changes in either slot at flat, since its first derivative there vanishes. Equivalently extend the finite rooted vertex rotation to the whole torus and then remove the distant links using the exponential Hessian bound. Root paths in its fixed coordinate chart cost at most a polynomial in distance in second moment, including for the finite periodic Gaussian. Thus the periodic Gaussian average of the flat Hessian per site has the same limit as the preceding pressure coefficient.

For every finite $N$ the curvature mask vanishes in an open neighborhood of flat, so the **summed** regular Hessian on the negative interval is exactly the physical Hessian there. Along a linearized link field implemented by the group exponential, let $D'$ and $D''$ denote the first two hopping derivatives at identity. If $S$ denotes the free inverse, the quadratic coefficient before Gaussian averaging is
$$
 \frac{1}{4V}\operatorname{Re}\operatorname{Tr}
                 [SD''-SD'SD'] .
$$
The factor $1/4$ includes the Majorana half determinant and the second Taylor coefficient.

## Momentum integral

Use $d^4p/(2\pi)^4$ and $d^4k/(2\pi)^4$ on $[-\pi,\pi]^4$, abbreviated below by $dp,dk$. Let $S(p)$ be the inverse of
$$
 D(p)=\left(m+\sum_{\nu\;{\rm axes}}(1-\cos p_\nu)\right)I
            +i\sum_{\nu\;{\rm axes}}\gamma_\nu\sin p_\nu .
$$
For the hopping derivatives write $H_\mu(p)=I\cos p_\mu-i\gamma_\mu\sin p_\mu$ and $X_\mu(v)=\gamma_\mu\cos v_\mu-i I\sin v_\mu$. The coefficient is
$$
 c(m)=6\int\frac{dk}{\widehat k^2}\int dp\,
 \sum_{\mu\;{\rm axes}}\operatorname{Re}\operatorname{tr}_{\rm spin}
 \left[S(p)H_\mu(p)+
 S(p)X_\mu(p+k/2)S(p+k)X_\mu(p+k/2)\right].                            \tag{2}
$$
Indeed the forward and backward first variations of $-P_\mu^-T_\mu-P_\mu^+T_\mu^\dagger$ have opposite signs. Their spin sum with the midpoint phase is $X_\mu(p+k/2)$. The second variation has spin factor $-H_\mu(p)$. In each Pauli direction the adjoint derivative acts by commutator with $-i\sigma_j$ and its squared color trace is $-8$. Summing the three directions gives $-24$. The minus sign of the second hop and the minus sign of the two first hops in the log Hessian both produce the coefficient $6$ in (2).

The free squared denominator is $m^2+2(1+m)\sum_\mu(1-\cos p_\mu)+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)$, where the sums are over lattice axes. It is bounded below by $d_0^2$. The periodic gauge mesh and the thermal spin mesh therefore give (2) by Riemann summation; the excluded ball $|k|<\epsilon$ costs $C_{d_0}\epsilon^2$ in the upper limit. In the continuous $p$ integral the $k=0$ bracket is the integral of $\partial_{p_\mu}^2\log\det D(p)$ and vanishes by periodicity. This follows from $\partial_{p_\mu}D=iX_\mu(p)$ and $\partial_{p_\mu}^2D=H_\mu(p)$. Subtracting this bracket and averaging $k$ with $-k$ gives a bounded integrand at small $k$. The subtraction is made after the continuous spin-momentum integral.

## Strict sign

For a fixed axis put the antiperiodic seam in that direction and vary only the links in that direction. The other three directions have identity links. The fixed-field [coherent gluing identity][gluing] writes the Pfaffian, up to the same positive constant as at flat, as the ordinary Fock trace of the product of the positive $F_\kappa(I)$ on all slices and the unitary actions of the temporal links. The gauge projector appears on integration of the holonomy. Schatten Hölder bounds the modulus of this fixed-field trace by $\operatorname{Tr}F_\kappa(I)^N$. The flat log Hessian restricted to any real link variation in this axis is therefore negative semidefinite. Changing the antiperiodic axis changes only the spin mesh used for that summand of (2); the gapped limiting integrals agree. This proves the sign for each axis on its own thermal mesh, before summing the limits.

On nonconstant gauge modes $1/\widehat k^2\ge1/16$. For a negative semidefinite Hessian the Maxwell average is bounded above by $1/16$ of its white-link average on that subspace. The omitted constant mode costs $O(1/V)$ per color in this normalized Hessian trace: the flat two-link Hessian has bounded operator norm by exponential decay of the free inverse and the bounded stencil. It suffices to compute one diagonal link variation of unit length in one Pauli direction in the infinite-volume limit.

Put $h$ equal to the projected nearest-neighbor inverse on either end of that hop. The coincident free inverse is a spin scalar by momentum parity. At separation one along the chosen axis the inverse has only the scalar and that axis's gamma component. The two projections on each returning hop give the same scalar $h$. In the single-link first-derivative square the opposite projectors at a coincident inverse give zero. Each projector has spin rank two. The color trace $-8$ hence gives
$$
 \operatorname{Tr}(SD'')=32h,\qquad
 \operatorname{Tr}(SD'SD')=-32h^2 .
$$
To evaluate $h$, use time component $p_0$ in that axis and define $B=1+m+\sum_{i\;{\rm spatial\ axes}}(1-\cos p_i)$ and $s^2=\sum_{i\;{\rm spatial\ axes}}\sin^2p_i$. The spatial sums are over the three other axes, so $B>0$. The projected inverse is
$$
 h=\int dp\,\frac{B\cos p_0-1}{1+B^2+s^2-2B\cos p_0}
 =-\frac12+\frac12\int\frac{d^3p}{(2\pi)^3}
 \frac{B^2+s^2-1}{\sqrt{(B^2+s^2-1)^2+4s^2}} .
$$
The identity follows from $\int_{-\pi}^{\pi}(u-v\cos z)^{-1}dz/(2\pi)=(u^2-v^2)^{-1/2}$ for $u>|v|$. The ratio in the spatial integral has magnitude less than one where $s^2>0$. Thus $-1<h<0$. Accounting for twelve axis and color choices gives $c(m)\le6h(1+h)$.

Finally let $\langle\cdot\rangle$ be the normalized spatial momentum integral and set $\Delta=(B^2+s^2-1)^2+4s^2$. Jensen and weighted Cauchy–Schwarz imply
$$
 6h(1+h)\le -6\langle s^2/\Delta\rangle
       \le -6\,\frac{\langle s^2\rangle^2}{\langle s^2\Delta\rangle}.
$$
Here $\langle s^2\rangle=3/2$. Expanding $B=4+m-\sum_{i\;{\rm spatial\ axes}}\cos p_i$, the product measure has odd cosine moments zero and $\langle\cos^{2l}p_i\rangle=\binom{2l}{l}/4^l$. It gives
$$
 \langle s^2\Delta\rangle
 =\frac32\big[(4+m)^4+9(4+m)^2+13\big].
$$
The bracket is at most $413$ for negative $m$ and strictly below $414$ on the full cap. This proves (1). The mass range keeps a positive distance from zero; the signed lower pressure at fixed negative mass and the clover-inserted Ward numerator remain open.

## Mass insertions and the full two-loop susceptibility

At positive valence mass $u$ let $p_u(U)$ denote the physical Wilson–Majorana Pfaffian before integration. For any fixed integer $j\ge1$ its $j$ mass insertions on the same fermion loop give
$$
 \partial_u^j\log p_u(U)=\frac{(-1)^{j-1}(j-1)!}{2}
                 \operatorname{Re}\operatorname{Tr}D_u(U)^{-j}.
$$
At positive sea mass $m$ take the physical probability $\nu_m$ proportional to $p_m(U)e^{-\beta E}dU$. At fixed negative sea mass one may instead use any of the three positive laws in [the entropy theorem][entropy]. For any one of these probabilities, here denoted by $\nu$,
$$
 \frac{\beta}{V}\,\mathbb E_\nu
       \partial_u^j\log\frac{p_u(U)}{p_u(I)}-c^{(j)}(u)\longrightarrow0       \tag{3}
$$
uniformly for $d_0\le u\le1/2592$ and $d_0\le |m|\le1/2592$ in its specified sea law. Indeed $j$ derivatives of the positive-valence hop series cost at most a polynomial in the path length. The summable two-link Hessian, bounded fixed-patch third derivatives and zero first link derivative at flat persist. Apply the same rooted Maxwell expectation and uniform integrability to this differentiated *insertion* at fixed sea law. Its flat Hessian coefficient is the $j$th derivative of (2), since $\partial_u^l S=(-1)^l l!S^{l+1}$ and the positive fixed gap bounds all differentiated integrands.

At $u=m>0$ the $j=1$ case gives the scaled first derivative of the actual log partition ratio in (1). Two physical mass insertions on the common sea also have a contribution from two fermion loops coupled by the gauge field. On every fixed interval $0<d_0\le m_1<m_2\le1/2592$,
$$
 \frac{\beta}{V}\int_{m_1}^{m_2}
   \operatorname{Var}_{\nu_m}\!\left(\partial_m\log p_m(U)\right)\,dm
       \longrightarrow0 .                                                  \tag{4}
$$
At each cutoff direct differentiation of the positive finite-volume integral gives $\partial_m^2\log Z_m=\mathbb E_{\nu_m}\partial_m^2\log p_m(U)+\operatorname{Var}_{\nu_m}(\partial_m\log p_m(U))$. Integrate the identity after subtracting $\partial_m^2\log p_m(I)$. The integrated second derivative on the left, scaled by $\beta/V$, converges to $c'(m_2)-c'(m_1)$ by (3) at the two endpoints. The integrated same-loop term converges to $\int_{m_1}^{m_2}c''(m)\,dm$ by (3) with $j=2$. Their difference proves (4). The variance is nonnegative, so the full susceptibility satisfies
$$
 \int_{m_1}^{m_2}
 \left|\frac{\beta}{V}\partial_m^2\log\frac{Z_m}{p_m(I)Z_{\rm g}}-c''(m)\right|dm
 \longrightarrow0 .                                                       \tag{5}
$$
Both loops and their common dynamical gauge field enter (5). The variance control is integrated over the indicated positive sea masses.

## Massive probes in the original running negative sea

For the absolute physical measure the [full-cap entropy bound, equation (5)](endpoint_pfaffian_pressure.md) gives $H(\nu_{\rm abs}\mid\mu)/V\to0$ uniformly for $|m|\le1/2592$, where $\mu$ is pure Wilson probability. The rooted Maxwell limit and the uniform-integrability estimate (3) of [the entropy proof][entropy] therefore apply throughout this cap. They suffice for the local positive-valence Hessian used to prove (3) above. Let $R=Z_{\rm abs}/Z_m$. The signed physical density relative to $\nu_{\rm abs}$ is $R\,\mathrm{sgn}(p_m)$; the mean sign is $1/R$. Its integrated absolute difference from density one is exactly $R-1/R$. For $m\ge-b/\beta$, $0<b<77/100$, [all-degree normalization, equation (1)](all_period_clipped_normalization.md) bounds $R-1$ by $C_b e^{-c_b\beta^2}$. The modulus of the scaled, flat-subtracted $j$th positive-valence reading is at most $12(j-1)!\beta/u^j$ since $D_u$ has singular floor $u$ and dimension $12V$. Hence (3) holds in the **original signed vacuum** for every sea mass on this running interval, uniformly for valence mass bounded away from zero. In particular it holds at $m=-12/(25\beta)$ for all sufficiently large admitted $N$.

The right side of (2) has a common twice continuously differentiable extension across zero mass. To see this, let $w(p)=1+\operatorname{dist}(p,0)^{-1}$ using periodic momentum distance. The free denominator identity yields $\|S(p)\|\le C/(|m|+\operatorname{dist}(p,0))$ on the bare cap, off the point $(p,m)=(0,0)$. The spin factors of both vertices are bounded. At second derivative order the tadpole is dominated by $Cw^3$, integrable in four dimensions. In the bubble with three resolvents on one leg and one on the other, convolution of $\widehat k^{-2}\in L^{3/2}$ with $w\in L^3$ is bounded, and $w^3\in L^1$. With two resolvents on each leg, the triple integral is finite by Young's inequality with all three exponents $3/2$. These mass-independent majorants also cover the lower derivatives. Dominated convergence proves the extension. In particular $c(0)\le-9/413$.

The third derivative at $m\ne0$ costs at most $C(1+|\log |m||)$. Four resolvents on one leg give the radial integral of $(|m|+|p|)^{-4}$, with the other leg integrated against $\widehat k^{-2}$ as above. For three and two resolvents on different legs use $w^3\in L^{5/4}$ and $w^2,\widehat k^{-2}\in L^{5/3}$. Integrating this bound three times about the common derivatives at zero gives
$$
 \left|c(m)-c(0)-m c'(0)-\tfrac12m^2c''(0)\right|
       \le C|m|^3(1+|\log |m||).
$$
In the signed negative sea $m=-12/(25\beta)$ the two ordered valence limits of (3), first $N\to\infty$ at fixed $u>0$ and then $u\downarrow0$, are consequently $c'(0)$ and $c''(0)$ for $j=1,2$. This order keeps the positive valence probe distinct from the mass in the sea Pfaffian. Estimating the same-mass physical Ward current still requires the signed long-time cofactor.

[Simultaneous cutoff and valence limit](simultaneous_pressure_curvature.md) · [Physical pressure across zero mass](running_signed_pressure_curvature.md)

[Exact finite determinant and moment checks](check_endpoint_pressure_curvature.py). Independent internal OpenAI Codex AI reviewer `scope_review` verified the two rooted gauges, Majorana factor, vertices, fixed-link trace, single-link Hessian and both mass domains, and derived the rational bound in (1). The reviewer also checked the same-loop derivatives and the integrated two-loop identity (4), the signed running-sea transfer and the twice differentiable zero-mass extension.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c2934dfa1f6f9c671adf2ac97829dd509df3372c
[entropy]: endpoint_reference_entropy.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[maxwell]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/full_absolute_curvature_law.md
[gluing]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md#L240-L273
