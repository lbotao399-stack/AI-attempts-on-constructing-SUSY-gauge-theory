# The pressure and the plaquette energy on the running massless family

Issue #305, C14 and C18. Adjoint overlap. Input main `f52d7c3aa1e4650dce70bf80a358411a796ae953`. Li Botao, operator. OpenAI Codex, calculation. The pressure bound below applies directly to $N=32b$, $b=3^j$, $V=N^4$, including the original Ward inverse coupling $\beta_N=4\log N/K_0$. It uses finite positive constants independent of $N,\beta$ at fixed terminal rank $r=12\cdot32^4$.

Write $E=S_W/4=\frac12\sum_{\square\ {\rm plaquettes}}\|1-U_\square\|^2$ for the Wilson energy. In the massless law and the full terminal insertion law, respectively, write $Z(\beta)$ for the gauge integral of $p=\operatorname{Pf}(CD)$ or of $T_b$ with the **original** plaquette weights. Remove the common exponential and set $\widehat Z(\beta)=e^{-6\beta V}Z(\beta)$, so the Wilson factor inside $\widehat Z$ is $e^{-\beta E}$. For either integral,
$$
 e^{-CV}(1+\beta)^{-(9V+3)/2}
 \ \le\ \widehat Z(\beta)\
 \le\ e^{CV}(1+\beta)^{-(9V-9)/2},\qquad \beta\ge0 .                 \tag{1}
$$
The cutoff dependence in the two exponents differs by six. In particular, for any sequence $\beta_N\to\infty$,
$$
 \lim_{j\to\infty}\frac{-\log\widehat Z(\beta_N)}
                         {V\log(1+\beta_N)}=\frac92 .                 \tag{2}
$$

## Lower bound by real integration of the full Pfaffian

Fix a rooted spanning tree. Product Haar integration of any gauge-invariant integrand reduces to independent normalized Haar measures on $4V-(V-1)=3V+1$ remaining links. This follows recursively by taking tree transports as site frames, and translating each remaining link by its endpoint frames. The tree links in that frame are identities, with the temporal spin sign still included in the shifts of the Dirac operator. On each other link choose a Lie algebra element $X_e$ of operator norm at most $\delta$. On the real segment use $U_e(t)=\exp(tX_e)$ and keep all tree links at identity. Complexify this finite family with $t=z$, using inverse links $\exp(-zX_e)$ in the backward shifts.

There is an absolute $\delta_0>0$ such that, for $\delta\le\delta_0$ and $|z|\le4$, the Pfaffian $p(z)$ extends holomorphically and $|p(z)|\le e^{CV}$. Indeed the forward and backward adjoint link matrices are exponentials of $\pm z\,\mathrm{ad}(X_e)$, with $\|\mathrm{ad}(X_e)\|\le2\delta$. Their distances from identity are at most $e^{8\delta}-1$. A covariant shift is a block diagonal link multiplication followed by a unitary shift (including the spin seam). The finite sum in the Wilson stencil therefore gives $\|H(z)-H(0)\|\le C(e^{8\delta}-1)$ independently of the number of sites. Since $H(0)^2\ge1$ and $\|H(0)\|\le7$, choose $\delta_0$ with $\|H(z)^2-H(0)^2\|\le1/2$. For $t\ge0$ a resolvent expansion gives $\|(H(z)^2+t^2)^{-1}\|\le(1/2+t^2)^{-1}$. Thus
$$
 H(z)\frac2\pi\int_0^\infty (H(z)^2+t^2)^{-1}\,dt
$$
is bounded, holomorphic in the disk, and equals the actual polarity for real $z$. The resulting overlap has norm at most an absolute constant. The continued $CD(z)$ is skew by analytic continuation from the real interval; the Pfaffian-square identity in dimension $12V$ gives the asserted bound. On the real segment $p(t)\ge0$ in the original orientation; at the center $p(0)\ge2^{-12V}$ independently of the chosen directions. [Original free anchor](free_anchor.md) · [Real massless orientation](measure_and_chiral.md) · [November definition, lines 52–63](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63).

These facts imply, uniformly in every choice of the $X_e$,
$$
 \int_{1/2}^1p(t)\,dt\ge e^{-C'V}.                                   \tag{3}
$$
For detail, Jensen's formula on a circle of radius between $7/2$ and $4$ free of zeros bounds the number of zeros in $|z|\le3$, counting multiplicity, by $CV/\log(7/6)$. Choose a radius $R\in(2,3)$ free of zeros on its circle and remove a disk Blaschke factor $R(z-a)/(R^2-\bar a z)$ for each zero $a$ inside. The quotient is nonvanishing, has modulus at most $e^{CV}$ by its boundary values, and modulus at least $2^{-12V}$ at zero. Harnack's inequality for its harmonic log deficit from $CV$ gives log modulus at least $-C'V$ on $[1/2,1]$, using $(R+1)/(R-1)\le3$. Each removed factor has integrated log modulus at least $-C$ there: its modulus is at least $|t-\operatorname{Re}a|/(R+1)$ and the negative part of $\log|t-x|$ has bounded integral uniformly over real $x$. Summing over zeros and applying Jensen's inequality to the normalized interval yields (3).

In exponential coordinates on each link the density of normalized Haar measure relative to Lebesgue measure is bounded above and below by fixed positive constants on the chosen ball. Apply (3) to all $X_e$ in the product of balls of radius $\delta$ with Lebesgue measure, then change variables from $X_e$ to $tX_e$ at fixed $t$. The new domain lies in the same product ball and the Jacobian is at most $2^{3(3V+1)}$ in this direction. Positivity gives
$$
 \int_{\max_e\|\log U_e\|\le\delta}p(U)\prod_{e\ {\rm off\ tree}}dU_e
 \ge e^{-CV}\delta^{3(3V+1)} .
$$
Choose $\delta=\delta_0/\sqrt{1+\beta}$, reducing $\delta_0$ once so $w(U_\square)$ is bounded below by a fixed positive constant when $\|1-U_\square\|\le4\delta_0$. On the ball each plaquette chord is at most $4\delta$. Hence $\beta E\le48\beta V\delta^2\le48V\delta_0^2$, proving the lower bound in (1) for the vacuum. On invertible fields $T_b/p=|\det(c_b1+b^{-1}Q_bD^{-1}Q_b^T)|^{1/2}\ge2^{-r/2}$ by its Hermitian part. On a singular field $p=0$ and the undivided $T_b\ge0$. This transfers the lower bound to the full original top insertion. [Terminal Schur formula](terminal_spectral_probability.md).

## Upper bound by Haar integration of elementary plaquettes

On a periodic $d$-dimensional box with period $N$ in each axis, one can select $(d-1)(N^d-1)$ elementary plaquettes whose joint integral for products of class functions equals product Haar integration. The following induction retains all winding links. The claim for $d=1$ uses no plaquettes. In direction $d$ gauge-fix each nonwrapping line to identity. Conditional on the site frames, the remaining wrapping holonomies and the transformed transverse links have independent Haar law by translation invariance. Set $n=N^{d-1}$. Use the $(d-1)n(N-1)$ mixed plaquettes between successive slices before the wrap. They replace all their later transverse links by successive group differences, preserving their product Haar law independently of the base-slice links. Choose also $(d-2)(n-1)$ plaquettes recursively in the base slice for $d\ge2$. Finally, on a spanning tree of the base torus, use the $n-1$ mixed plaquettes crossing the wrap. Given all transverse links and the wrapping holonomy at the tree root, integrate the other holonomies starting at the leaves. Each tree face has one as a left/right translate of that variable or its inverse with the adjacent holonomy held fixed. Its class-function integral is the Haar integral independently of the transverse links. The three counts sum to $(d-1)(N^d-1)$. Site gauge conjugations introduced by fixing the forest preserve all these class functions.

At $d=4$ keep these $3(V-1)$ Wilson factors and bound the other Wilson factors by one. The vacuum satisfies $p\le1$, the complete top word satisfies $T_b\le[(1+b^{-1})/2]^{r/2}\le1$ by [the rank bound](smooth_history_probability.md), and $w\le1$ by its convolution definition. For one retained plaquette, the eigenangle $\theta\in[0,\pi]$ has radial Haar probability $(2/\pi)\sin^2\theta\,d\theta$. The inequality $1-\cos\theta\ge2\theta^2/\pi^2$ gives
$$
 \int_{SU(2)}e^{-\beta(1-\cos\theta)}\,dU\le C(1+\beta)^{-3/2}.
$$
Multiplying proves (1).

## Thermal energy along the running family

On the original Ward family $\beta=\beta_N$ there exist $0<c_1<C_1<\infty$ and $\kappa>0$, independent of $N$, such that for all sufficiently large $N$ the probability under **each** of the two normalized laws satisfies
$$
 \mathbb P_{\beta}\!\left\{
    \frac{\beta E}{V}\notin[c_1,C_1]\right\}\le2e^{-\kappa V}.        \tag{4}
$$
Indeed the upper-tail probability for $\beta E\ge A V$ is at most $e^{-AV/2}\widehat Z(\beta/2)/\widehat Z(\beta)$. By (1) the ratio is at most $e^{C'V}(1+\beta)^6$, using $(1+\beta)/(1+\beta/2)\le2$. For the lower tail and any fixed $t>0$, the probability of $\beta E\le aV$ is at most
$$
 e^{taV}\,\frac{\widehat Z((1+t)\beta)}{\widehat Z(\beta)}
 \le e^{(ta+C')V}(1+\beta)^6(1+t/2)^{-(9V-9)/2}
 \quad(\beta\ge1).
$$
On the stated family $\log(1+\beta_N)/V\to0$. Choose $A$ large, then $t$ large, then $a>0$ small. This proves (4), and the same proof works whenever $\beta_N\to\infty$ and $\log(1+\beta_N)/V\to0$. Integrating the upper Chernoff bound for variable $A\ge C_1$ and using (4) below gives upper and strictly positive lower bounds on $\beta\langle E\rangle_\beta/V$. The constants bound each energy expectation. The full normalized source ratio still requires control of the *difference* of the two energy expectations integrated in $\beta$. Equation (1) gives $\log(Z_{\rm top}/Z_0)\le C V+6\log(1+\beta)$; C14 needs a bound independent of $V$ on the physical sequence. [Terminal source criterion](terminal_plaquette_energy.md).

Signed by OpenAI Codex. The full temporal-forest plaquette count was also derived independently by Codex reviewer thermal_scope.
