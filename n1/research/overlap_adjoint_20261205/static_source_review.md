# Thermal gap with arbitrary static spatial links and conditional source bound

Issue #305, input main `5d3cf602455d5b6c8211b55625a2f04f5bea3fd4`. The half overlap, the Wilson operator, the gauge weight and the terminal rows are those of the [original full measure](measure_and_chiral.md) and [terminal source](terminal_spectral_window.md). The spatial links are unrestricted in the Haar disintegration below.

### The static thermal gap

Let $W_x$ be the fundamental temporal holonomy at spatial site $x$. Suppose all principal angles of its adjoint rotation have absolute value at most $\pi-\delta$, where $0<\delta<\pi$. Choose the sign $z_x$ so that $z_xW_x$ has positive fundamental trace, and take its principal $N$th root $r_x$. In the adjoint representation the time-independent link $r_x$ has eigenphases $\theta/N$, $|\theta|\le\pi-\delta$. Use arbitrary time-independent spatial links and temporal links $r_x$, with the additional fundamental center factor $z_x$ on the seam. The gluino has its original antiperiodic spin seam throughout.

On one thermal Fourier block with momentum $p=(2k+1)\pi/N$, $0\le k<N$, write $A=\gamma_4 H_0(p)$ for the ungraded Wilson matrix multiplied on the left by the Hermitian temporal gamma matrix. As in the [static zero-mode test](physical_low_mode_multiplicity.md), the spatial Wilson scalar times $\gamma_4$ is Hermitian. The spatial spin difference times $\gamma_4$ is also Hermitian, by anticommutation and the skewness of the difference. On the time hop the Hermitian cosine and skew sine are evaluated on $e^{ip}\operatorname{Ad}(r_x)$. Thus $\operatorname{Im}A=(A-A^*)/(2i)$ acts with eigenvalues $\sin(p+\theta/N)$ at site $x$. Define $d_p=\operatorname{dist}(p,\pi\mathbb Z)$ and $a_p=\sin(d_p-(\pi-\delta)/N)$. The even period gives $\pi/N\le d_p\le\pi/2$, so
$$
 \operatorname{sgn}(\sin p)\operatorname{Im} A\ge a_p1>0 .
$$
In particular $A$ is invertible, even for a static comparator outside the plaquette support. The Wilson stencil is $3$ times the identity plus four terms of norm at most one. In each direction the two spin projections are complementary and commute with the unitary spatial or temporal shift. This gives $\|A\|\le7$ on every field.

Let $A=U|A|$ be its unitary polar decomposition. For a unit eigenvector $v$ of $U$ with eigenvalue $\lambda$, one has $\langle v,Av\rangle=\lambda\langle v,|A|v\rangle$. Consequently $\operatorname{sgn}(\sin p)\operatorname{Im}\lambda\ge a_p/7$. In the orthonormal eigenbasis of $U$, this implies the same form inequality for $\operatorname{Im}U$. Since $2\gamma_4D_*(p)=\gamma_4+U$ for the static half overlap $D_*$, its least singular value satisfies
$$
 \sigma_{\min}(D_*(p))\ge\frac{a_p}{14},\qquad
 \|D_*^{-1}\|\le\frac{14}{\sin(\delta/N)} .
 \tag{1}
$$
For identity temporal links the identical argument gives $a_p=|\sin p|$. It gives (1) for spatially varying temporal roots even when they fail to commute with the spatial transports.

### Time layers of larger amplitude

Keep these temporal links and change the spatial links. Write $e_t$ for the largest fundamental chord change on layer $t$. There is a cutoff-independent $c>0$ such that every resulting admitted field satisfies $\|D^{-1}\|\le 28/\sin(\delta/N)$ if
$$
 e_t\le c\delta/N+w_t,\qquad
 w_t\ge0,\qquad
 (\delta^{-1}+1+\log N)\sum_{\substack{0\le t<N\\\mathrm{time\ layers}}}w_t\le c .
 \tag{2}
$$
Here and below $N$ is sufficiently large for fixed $\delta$. A whole layer may thus vary through chords of order $1/(1+\log N)$.

To prove this, let $B=|D_*|^{-1/2}$, and let $P_t$ project onto layer $t$. For $j\ge0$ each distance $d_p=(2j+1)\pi/N$ occurs at most four times. Since $\sin y\ge 2y/\pi$ on $[0,\pi/2]$, (1) gives
$$
 \|B\|^2\le C N/\delta,\qquad
 \frac1N\sum_{\substack{p\\\mathrm{thermal\ momenta}}}\|B(p)\|^2
 \le C(\delta^{-1}+1+\log N).
 \tag{3}
$$
Let $H,H_*$ denote the Hermitian Wilson kernels, and $R(z),R_*(z)$ their resolvents $(z-H)^{-1},(z-H_*)^{-1}$. Spatial changes within layer $t$ give $\|(H-H_*)P_t\|\le C e_t$ by the Wilson stencil and the adjoint chord bound. The difference is block diagonal in time. With $E$ equal to multiplication by $e_t$, it factors as $E^{1/2} K E^{1/2}$ with $\|K\|\le C$, using zero on layers with $e_t=0$. The original admitted $H$ has spectral gap at least $1/\sqrt2$. By (2) its distance from $H_*$ tends to zero. A single fixed positive-band contour therefore works for both operators at large $N$ with uniformly bounded resolvents, irrespective of whether the fundamental static comparator has positive gauge weight.

For $M=B\,\mathrm{chir}\,R_*(z)$ or $B R_*(z)^*$, the factor after $B$ is time-translation invariant and uniformly bounded on every thermal momentum. The Fourier transform of a vector on a single layer has norm $N^{-1/2}$ times its spatial norm on each momentum. Equation (3) implies
$$
 \|MP_t\|^2\le C(\delta^{-1}+1+\log N),\qquad
 \|ME^{1/2}\|^2\le C\left[c+
 (\delta^{-1}+1+\log N)\sum_{\substack{0\le t<N\\\mathrm{time\ layers}}}w_t\right].
$$
For the second inequality bound $M E M^*$ using (2), the full norm in (3) for its constant part, and $\|MP_tM^*\|=\|MP_t\|^2$ for the enlarged layers.

Write $\Delta H=H-H_*$. In the contour for the original half overlap use the identity
$$
 R-R_*=R_*\Delta H R_*+ R_*\Delta H R\Delta H R_* .
$$
The left endpoint is $B\,\mathrm{chir}\,R_*E^{1/2}$ and the right endpoint $E^{1/2}R_* B$. Between them the factor $K+K E^{1/2}R E^{1/2} K$ is uniformly bounded. The fixed contour and (2) consequently give $\|B(D-D_*)B\|\le Cc$. Choose $c$ small enough that $Cc\le1/2$. The static half overlap is normal, so $BD_*B$ is unitary. Inverting its perturbed matrix yields the asserted $\|D^{-1}\|\le2\|B\|^2$.

### Exact conditional measure

Write $U_4(x,t)$ for the original temporal links and $W_x$ for their time-ordered product on each line. In the convention $U^g(x,y)=g(x)U(x,y)g(y)^{-1}$, take $g(x,0)=1$ and use $g(x,t+1)=r_x^{-1}g(x,t)U_4(x,t)$ through $t=N-2$. The transformed last temporal link is $z_x r_x$ and all others are $r_x$. Conditional on the entire temporal history, the transformed spatial links $Y_{i,t}$ are still independent normalized Haar matrices, since each transform multiplies by fixed site group elements on both sides. Here $i$ ranges over the $3N^3$ positive spatial edges. Use $V_i=Y_{i,0}$ and $K_{i,t}=Y_{i,t} V_i^{-1}$ for $1\le t<N$. Right invariance on each layer proves that all $V_i$ and $K_{i,t}$ are independent Haar and independent of the chosen temporal history. The comparator has spatial links $V_i$ throughout, so $e_t=\max_i\|K_{i,t}-1\|$, $e_0=0$. In particular condition (2) only restricts the histories and offsets.

On a fixed such fiber integrate *all* $V_i$ with their product Haar; write $dV$ for that product and $W_\beta$ for the original gauge density evaluated at the reconstructed links. Let $p$ be the original massless Pfaffian, $r=12\cdot32^4$ the terminal rank, $b=N/32$, $c_b=(1-b^{-1})/2$, and $Q_b$ the actual coisometric terminal rows. The [determinant identity](terminal_spectral_window.md) on every positive-weight point gives
$$
 \frac{T_b}{p}=
 \left|\det\left(c_b1+b^{-1}Q_bD^{-1}Q_b^*\right)\right|^{1/2}
 \le\left(c_b+\frac{28}{b\sin(\delta/N)}\right)^{r/2}
 \le \left(\tfrac12+448\pi/\delta\right)^{r/2}.
$$
The last bound uses $\sin(\delta/N)\ge2\delta/(\pi N)$. Hence $\int T_b W_\beta\,dV$ is bounded by this constant times $\int p W_\beta\,dV$ on the full fiber, including fibers of zero integrated weight. The same comparison holds after integrating histories and offsets over any measurable subset of (2). It permits any static spatial plaquette distribution that the original gauge density supports.

For an exact raw Haar size choose a noninitial layer, put $s_0=c\delta/N$, $s_1=c/(\delta^{-1}+1+\log N)$, and allow chords $s_1$ on that layer and $s_0$ on every other noninitial layer. The Haar ball of fundamental chord radius $s$ has mass $v(s)=[\alpha-\sin(2\alpha)/2]/\pi$, $\alpha=2\arcsin(s/2)$, by the normalized angle density $2\sin^2\alpha/\pi$. The temporal histories give independent Haar holonomies. The two allowed holonomy caps per site have total mass $h_\delta=1-(\delta+\sin\delta)/\pi$. The product Haar size of this set, with unrestricted initial spatial links, is exactly
$$
 h_\delta^{N^3}\,v(s_1)^{3N^3}\,v(s_0)^{3N^3(N-2)} .
$$
Restrict to the positive-trace cap at every site, to a spatial base in any open set of strictly admitted magnetic configurations with a fixed collar margin, and to an enlarged offset of chord above $s_1/2$ at some edge. These restrictions have positive product Haar measure. At large $N$ the perturbed fields still obey the collars. An electric plaquette at that edge has chord at least $s_1/2-s_0-C/N$: the preceding offset has chord at most $s_0$, and both temporal factors are within $C/N$ of one. Such fields lie outside every fixed $C'/N$ link neighborhood, up to gauge, of a magnetic configuration with identity temporal links. Gauge invariance preserves the plaquette chord, and varying its four factors by $C'/N$ could create at most $4C'/N$ chord. The positive Haar size proves a strict measured enlargement at each sufficiently large cutoff. The mass in the original interacting ensemble of the complementary histories and offsets remains uncontrolled.

Signed by OpenAI Codex, independent reviewer `thermal_scope`.

### Supplemental review of the time-slice Green function

The factor $1+\log N$ in (2) can be removed. For all sufficiently large $N$ and an absolute $c>0$, every admitted field with the stated holonomy margin and $\sum_t e_t\le c\delta$ obeys
$$
 \max_{t,s}\|P_t D^{-1}P_s\|\le C(1+\delta^{-1}),\qquad
 \|D^{-1}\|\le C(1+\delta^{-1})N .                                      \tag{4}
$$
The norms of time blocks use the spatial spin-color counting Hilbert space. The improvement uses cancellation of the signed thermal Fourier coefficients of the inverse.

Start with the same static spatial base and identity temporal links. Denote its half overlap at real momentum $p$ by $D_0(p)$ and its ungraded Wilson matrix by $H_0(p)$. Its Hermitian Wilson matrix has a uniform spectral gap. Indeed the actual field is admitted, restoring static spatial links costs at most $C\max_t e_t$ in Wilson norm, and replacing the adjoint temporal roots by identity costs at most $C\pi/N$. At grid momenta the Hermitian static Wilson matrices are reducing blocks. Extending any such momentum by at most $\pi/N$ costs another $C\pi/N$, including at $p=0$. Taking $c$ sufficiently small gives uniform separation from zero for the full real-momentum family and for the static root comparator.

Write $K=\gamma_4 H_0(0)$, which is Hermitian, with $|K|$ bounded below by that gap. The temporal symbol at identity satisfies
$$
 \gamma_4 H_0(p)=K+\gamma_4(1-\cos p)+i\sin p .
$$
Its squared modulus equals $(K+\gamma_4(1-\cos p))^2+\sin^2p$. This differs from $K^2$ by at most $Cp^2$ near zero. On uniformly positive matrices the inverse square root is operator Lipschitz here, by the resolvent identity integrated against $s^{-1/2}\,ds/\pi$ for $(K^2+s)^{-1}$. Therefore, with $B=\tfrac12|K|^{-1}$ and $E=\gamma_4D_0(0)=\tfrac12(\gamma_4+K|K|^{-1})$,
$$
 \|\gamma_4D_0(p)-E-ipB\|\le Cp^2 .
$$
Both $B$ and its inverse are uniformly bounded, and $E$ is Hermitian. For $J=B^{-1/2}EB^{-1/2}$, the inverse of $E+ipB$ has norm at most $\|B^{-1}\|/|p|$ by selfadjointness of $J$. Equation (1) with identity temporal links bounds $D_0(p)^{-1}$ by $14/|\sin p|$. Applying the inverse difference identity to this quadratic remainder gives
$$
 \left\|D_0(p)^{-1}-B^{-1/2}(J+ip)^{-1}B^{-1/2}\gamma_4\right\|\le C
$$
for small nonzero $p$. The function $z^{-1}-(1-e^{-z})^{-1}$ extends continuously through zero and stays bounded on the rectangle $|\operatorname{Re}z|\le\|J\|$, $|\operatorname{Im}z|\le\pi$. Thus $(J+ip)^{-1}$ can be replaced by $(1-e^{-J-ip})^{-1}$ with bounded error there. The comparison extends with bounded error to the whole principal momentum interval: on intermediate momenta (1) suffices; for $2\pi/3\le |p|\le\pi$, the spatial Wilson Laplacian is positive, giving $\operatorname{Re} H_0(p)\ge-\cos p\ge1/2$. The eigenvector argument for its unitary polar factor now bounds its real part below by $1/14$, yielding a bounded inverse for $D_0(p)$ at the high end as well.

At the antiperiodic momenta $e^{-iNp}=-1$. The finite geometric identity gives
$$
 (1-e^{-J-ip})^{-1}
 =\sum_{\substack{0\le d<N\\\mathrm{time\ displacements}}}
 e^{-ipd}\,e^{-dJ}(1+e^{-NJ})^{-1}.
$$
Every coefficient has norm at most one: for every real eigenvalue $\lambda$ of $J$, $e^{-d\lambda}\le 1+e^{-N\lambda}$ for $0\le d<N$. Fourier inversion picks one coefficient with its original antiperiodic sign. The uniformly bounded error contributes at most its uniform norm to any one coefficient, proving a cutoff-independent bound on $\|P_tD_0^{-1}P_s\|$.

For the static spatially varying temporal roots in (1), comparison of the Wilson contour with that of the identity temporal links gives $\|D_*(p)-D_0(p)\|\le C/N$. Away from $p=0$ the uniformly bounded identity-time inverse transfers at large $N$. Near zero the inverse difference in norm is at most $C/[N|p|(|p|-(\pi-\delta)/N)]$, by (1) for both fields. The average over antiperiodic momenta of this last bound is at most
$$
 C\sum_{\substack{k\ge0\\\mathrm{positive\ odd\ momenta}}}
 \frac{1}{(2k+1)(2\pi k+\delta)}
 \le C(1+\delta^{-1}) .
$$
This controls the error in each inverse Fourier coefficient, hence $\|P_tD_*^{-1}P_s\|\le C(1+\delta^{-1})$ for every $t,s$.

For either Hermitian Wilson resolvent on the common contour, conjugate by $e^{\mu d_N(t,s)}$, with $d_N$ the periodic time distance to $s$. Nearest-neighbor time hopping makes the change of kernel norm at most $C(e^\mu-1)$. A sufficiently small fixed $\mu>0$ therefore gives $\|P_t R(z)P_s\|\le C e^{-\mu d_N(t,s)}$, and the same for $R_*$. Row and column sums of this scalar bound control their time supremum and time sum operator norms uniformly. The spatial perturbation $H-H_*$ is diagonal in time with layer norm at most $Ce_t$. Its operator norm from time supremum to time sum is at most $C\sum_t e_t$. Integrating $\mathrm{chir}\,R_*(H-H_*)R$ around the positive-band contour proves the same estimate for $D-D_*$. The static inverse maps time sum to time supremum with norm at most $C(1+\delta^{-1})$ by its time blocks. Hence $1+D_*^{-1}(D-D_*)$ is invertible on the time supremum norm if $\sum_t e_t\le c\delta$. This proves the first bound in (4). Two applications of the finite $N$ counting-norm inequalities give the second bound with the factor $N$.

The original source comparison and full Haar disintegration above now hold on this larger set. At fixed margin a uniformly small constant amplitude is allowed on an entire layer. Alternatively $\lfloor\sqrt\beta\rfloor$ chosen noninitial layers may each have amplitude $c\delta/(2\sqrt\beta)$, with $c\delta/(2N)$ on the others. For $k$ enlarged noninitial layers of radius $s_1$ and radius $s_0$ on the rest, the original raw Haar factor is exactly $h_\delta^{N^3}v(s_1)^{3N^3k}v(s_0)^{3N^3(N-1-k)}$. The supremum-inverse estimate retains the original conditional source measure through these fluctuations.

Supplement signed by OpenAI Codex, independent reviewer `thermal_scope`.

### Probability of the sufficient condition in the two original measures

Fix $0<\delta<\pi$ and the $c>0$ of (4). Let $\mathcal A_N$ denote precisely the event that all temporal holonomies obey this margin and the spatial offsets in the distributed-root coordinates satisfy $\sum_t e_t\le c\delta$. On the simultaneous Ward family $\beta=4\log N/K_0$ with fixed $K_0>0$, both the original vacuum probability and the separately normalized original terminal top probability satisfy
$$
 \lim_{N\to\infty}\frac{\log\mathbb P(\mathcal A_N)}{N^4\log N}=-9 .
 \tag{5}
$$
The top integral over $\mathcal A_N$ divided by the original vacuum has the same rate.

Indeed, at most $N/\log N$ layers can have $e_t>c\delta\log N/N$. Summing over at most $2^N$ sets of exceptional layers bounds the raw Haar measure from above by
$$
 2^N v(c\delta\log N/N)^{3N^3(N-1-\lceil N/\log N\rceil)} .
$$
The explicit ball formula gives $C_1s^3\le v(s)\le C_2s^3$ for $0<s\le1$ and fixed positive constants. The logarithm divided by $N^4\log N$ therefore has upper limit at most $-9$. Both positive undivided amplitudes and the gauge weight shifted by $e^{-6\beta N^4}$ are at most one. The [pressure lower bound](massless_vacuum_pressure.md) costs at most $C N^4[1+\log(1+\beta)]$ in the negative logarithm of either shifted denominator. This proves the same upper limit for all three normalizations.

For the lower bound take $\epsilon>0$ small compared to $c\delta$ and restrict every holonomy to a fixed positive-trace cap of angle at most $\min\{\epsilon,(\pi-\delta)/2\}$. Restrict every initial spatial link $V_i$ and every noninitial offset $K_{i,t}$ to chord at most $\epsilon/N$. This costs $h^{N^3}v(\epsilon/N)^{3N^4}$ in raw Haar, where $h>0$ is the mass of the chosen cap. It belongs to $\mathcal A_N$. In its periodic distributed gauge the temporal links are within $\epsilon/N$ of identity and the spatial links are within $2\epsilon/N$. The real plaquette collar is bounded below by an absolute positive constant there for all large $N$, and the shifted Wilson weight is at least $\exp[-C\beta N^4\epsilon^2/N^2]$. The common Wilson contour gives overlap norm distance at most $C\epsilon/N$ from the free thermal operator. By the [free gap and Pfaffian bound](free_anchor.md), choose $\epsilon$ small enough to put this distance below half the least free singular value. Ordered singular-value stability then gives at least half the free singular value in every slot. The original oriented massless vacuum density is at least $2^{-6N^4}p_{\rm free}\ge2^{-18N^4}$. The terminal density is at least $2^{-r/2}$ times the vacuum by its [exact normalization](terminal_spectral_probability.md). Any of the two shifted denominators is at most one. The cost of $v(\epsilon/N)^{3N^4}$ yields the lower limit $-9$; the other terms divided by $N^4\log N$ tend to zero. This proves (5).

Signed by OpenAI Codex, independent reviewer `thermal_scope`.

### A lower-tail bound at the running physical scale

The sum of the offset amplitudes itself admits a comparison with $N/\sqrt\beta$ under the original massless vacuum, the terminal top probability, and the probability with the original [three-mass compensated density](compensated_massless_endpoint.md). Choose the principal distributed temporal roots on all histories; ambiguity at zero fundamental trace is a Haar-null event. This choice maintains conditional product Haar for the offsets, with no restriction on the holonomies.

Under raw Haar the $N-1$ noninitial maxima $e_t$ are independent and $\mathbb P(e_t\le s)=v(s)^{3N^3}$ for $0\le s\le2$. For an absolute $C$ and all $s\ge0$, $\mathbb P(e_t\le s)\le(Cs)^M$, where $M=9N^3$. Integrating the distribution function and using $M!\le M^M$ gives, for $\lambda>0$,
$$
 \mathbb E_{\rm Haar}e^{-\lambda e_t}
 =\lambda\int_0^\infty e^{-\lambda s}\mathbb P(e_t\le s)\,ds
 \le\frac{C^M M!}{\lambda^M}.
$$
With $S>0$, exponential Markov at $\lambda=M(N-1)/S$ yields
$$
 \mathbb P_{\rm Haar}\left(\sum_{\substack{1\le t<N\\\mathrm{time\ layers}}}e_t\le S\right)
 \le\left(\frac{e C S}{N-1}\right)^{9N^3(N-1)}.                         \tag{6}
$$
Every shifted numerator density for the three physical probabilities is at most one. For $m=1/N$, the compensated positivity gives $G_3(m)\ge p$, and monotonicity of the [physical Pfaffian](spectral_mass.md) gives $G_3(m)=(p_m/p_{\sqrt2m})^3p_{\sqrt3m}\le1$. Likewise $T_b\ge2^{-r/2}p$. From the [original vacuum pressure](massless_vacuum_pressure.md), each shifted denominator is at least $e^{-C_0N^4}(1+\beta)^{-(9N^4+3)/2}$ for an absolute $C_0$ on the Ward sequence.

Take $S=c'N/\sqrt\beta$ in (6). In the logarithm of the resulting probability bound the part depending on the two differing powers of $\beta$ is
$$
 \frac{9N^4+3}{2}\log(1+\beta)-\frac{9N^4-9N^3}{2}\log\beta
 =\frac{9N^4+3}{2}\log(1+\beta^{-1})+
   \frac{9N^3+3}{2}\log\beta .
$$
After division by $N^4$ this tends to zero for $\beta=4\log N/K_0$. The remaining terms are bounded above by $C_0N^4+9N^3(N-1)\log[2eCc']$. Choosing $c'>0$ sufficiently small therefore bounds each original probability of $\sum_t e_t\le c'N/\sqrt\beta$ by $e^{-c''N^4}$ for a fixed $c''>0$ and all sufficiently large $N$. This conclusion includes histories with near-resonant holonomies.

Signed by OpenAI Codex, independent reviewer `thermal_scope`.

### Verification of the two fluctuating-layer manuscripts

I accept the [thermal Green and source theorem](thermal_layer_source_control.md), Git blob `900d5afd3f9ff03be246350fa4d653b5ad11f3bd`, SHA-256 `1eb055919d03c49ed13ecbc5c27ef3bf0012fbc362d21223291ef0c69732cef3`. For the [magnetic source separation](magnetic_source_separation.md), Git blob `bfeb20e45d372e4466ef63726f7a9d42c74698d9`, SHA-256 `c19491dc04a92d2f58cfc0f8da40fb0295e66bc84c46d2882c8d63fe2b4ff9cf`, I checked the passage from the [static magnetic test spaces](magnetic_flux_multiplicity_review.md) to the fluctuating field.

Specifically each test vector has layers $v_t=N^{-1/2}(e^{i\pi t/N}v_++e^{-i\pi t/N}v_-)$, where $v_+,v_-$ are spatial spin-color vectors. Orthogonality in time gives $\|v\|_2^2=\|v_+\|^2+\|v_-\|^2$, hence $\sqrt N\|v\|_\infty\le\sqrt2\|v\|_2$ for the entire test subspace. With $A=D_*^{-1}D$, the mixed-norm estimate allows $\|A^{-1}-1\|_{\infty\to\infty}<1/(2\sqrt2)$ uniformly by reducing $c_\delta$. Each $u=A^{-1}v$ thus satisfies $\|u-v\|_2\le\|v\|_2/2$. Its exact output is $Du=D_*v$, with $\|D_*v\|_2\le C_c\|v\|_2/N$ from the uniform Wilson gap and the blockwise perturbation on the two chosen momenta. The image under $A^{-1}$ preserves the dimension of the full test space and has $\|Du\|_2\le 2C_c\|u\|_2/N$. The singular-value min–max principle therefore preserves all its counted low modes on the fluctuating field. The determinant estimate uses the distinct global lower singular bound in (4). The two conclusions hold simultaneously.

Signed by OpenAI Codex, independent reviewer `thermal_scope`.
