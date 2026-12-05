# The thermal inverse-square moment and its first weak-coupling correction

Issue #305, C14. Adjoint overlap, input main `f52d7c3aa1e4650dce70bf80a358411a796ae953`. Li Botao, operator. OpenAI Codex, calculation. On the thermal torus of period $N=32b$, $b=3^j$, $j\ge1$, write $D$ for the original massless half-normalized overlap, $s=s_{\min}(D)$ and $p=\operatorname{Pf}(CD)$ for its positive-or-zero vacuum density. The November operator and its Ginsparg–Wilson identity use the gapped Hermitian Wilson kernel $H$. Here $H^2\ge1/2$ on the entire closed support. [Donor, lines 52–63](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63) · [Gauge weight and gap](gauge_weight.md).

## Exact kernels in the gauge integral

The gauge energy in the weight is $S_W/4$ at $\beta=4/g^2$. Write $Z_0$ for the integral of $p$ against the full gauge weight. After removing the common factor $\exp(6\beta N^4)$ this is
$$
 e^{-6\beta N^4}Z_0
 =\int dU\,e^{-\beta S_W(U)/4}p(U)\prod_{\square\ {\rm plaquettes}}w(U_\square)>0 .
$$
The link measure $dU$ is product Haar probability. All flat fields belong to one connected component of the open set $\det H\ne0$. Indeed maximal-tree gauge identifies flat classes with commuting fundamental holonomies. Simultaneously diagonalize the four holonomies, represent them by constant diagonal roots, and move the angles to zero. Gauge changes also admit a path since the product of site groups is connected. Along the flat path the Fourier shifts commute, and the free symbol has $H^2\ge1$ at all shifted momenta. This argument uses periodic fundamental links and the antiperiodic spin seam.

On that component $H(H^2)^{-1/2}$ is real analytic by positive matrix functional calculus, and so is $p$. At identity $p>0$. The zero set of a nonidentically zero real analytic function on a connected real analytic manifold is null for Haar measure. Locally at a zero choose an axis along the first nonzero homogeneous Taylor term. Weierstrass preparation gives a monic polynomial along this axis times a nonvanishing factor. Each line has only finitely many zeros, so Fubini and a countable chart cover suffice. Thus even a bounded **undivided** source coefficient supported on $s=0$ integrates to zero inside this component.

The remaining closed support outside the component is compact and contains no flat field. If nonempty, let $\Delta_N>0$ be its minimum of $S_W/4$. There is a neighborhood of identity with $S_W/4<\Delta_N/2$ and $p\prod w$ bounded below there by a positive number. For any bounded raw source density of supremum at most one before the gauge weight, its absolute integral restricted to $s=0$, divided by $Z_0$, is at most $C_N\exp(-\beta\Delta_N/2)$. If the complement is empty the integral vanishes. This includes the saturated four-mode coefficient of [the quadratic response](terminal_quadratic_response.md), up to its finite supremum. It includes the other components in the original integral.

## Near a thermal zero

The overlap is normal with $\|D\|\le1$. Each nonreal eigenvalue and its conjugate have equal, even multiplicity. Thus at an invertible field with $s<1$ at least four singular values equal $s$, and
$$
 0<p=\prod_{\sigma\ {\rm singular\ values\ with\ multiplicity}}\sigma^{1/2}\le s^2 .
$$
At $s=1$ this holds as well. [Quartet and orientation](spectral_mass.md).

Along the flat path with fundamental temporal link eigenvalues $\exp(\pm i(\pi-\theta)/(2N))$, eight singular values are $|\sin(\theta/(2N))|$. All others stay positive near $\theta=0$. The Pfaffian therefore has a zero of order exactly four on that analytic path. The product of the other singular values is continuous and has a strictly positive limit, which suffices to determine the Taylor order. [Thermal path](terminal_thermal_holonomy.md).

Straighten the path as one real analytic coordinate $\theta$ in the product link manifold, shrinking to a bounded box with bounded Haar Jacobian. Weierstrass preparation writes $p$ as a unit of modulus bounded below times a monic degree-four polynomial in $\theta$. If $p\le\eta$, at least one of the four complex roots is within $(C_N\eta)^{1/4}$ of the real coordinate. Each root cuts a real interval of length at most $2(C_N\eta)^{1/4}$. Integrating the section bound gives Haar volume at most $C'_N\eta^{1/4}$. The massless vacuum probability restricted to this box then satisfies, for $0<x\le1$,
$$
 \mathbb P_{0,\beta}\{0<s\le x,\ U\ {\rm in\ box}\}
 \le C_{N,\beta}\,x^2(x^2)^{1/4}=C_{N,\beta}x^{5/2}.
$$
Layer integration gives a finite local inverse moment for every positive exponent below $5/2$. The exact pole of the inverse has infinite essential supremum at every fixed finite $\beta$.

## First correction under the full compact law

At the sixteen center-valued flat orbits the adjoint spectrum equals the free thermal spectrum. Write $s_*=\sin(\pi/(2N))$ and $p_*=p(1)>0$. To see that $s(1)=s_*$, use the free overlap singular value squared $(1+(B-1)/R)/2$, with $B$ the sum of $1-\cos k_\mu$ over the four axes and $R$ the free Wilson norm. When $B\ge1$ the value is at least $1/2$. When $B<1$, $R\ge1$ gives a lower bound $B/2\ge(1-\cos(\pi/N))/2$. Equality holds at zero spatial momentum and temporal momentum $\pi/N$. [Free symbol](free_anchor.md).

On invertible fields the massless expectation of $(bs)^{-2}$ is well defined for every finite $\beta$ by $p/s^2\le1$. Set the raw integrand to zero on singular fields. In the centered numerator the amplitude multiplying $e^{-S_W/g^2}$ is
$$
 F(U)=b^{-2}\prod_{\square\ {\rm plaquettes}}w(U_\square)
       \,p(U)\big[s(U)^{-2}-s_*^{-2}\big]\quad(s>0),
 \qquad F=0\quad(s=0).
$$
Extend by zero off the collar. It is bounded everywhere and Lipschitz near the central flat orbits, where it vanishes. The least singular value is Lipschitz in operator norm, and the kernel gap gives a smooth matrix $D$ there.

Use the regular flat angular density $h_N(\alpha)$, Gaussian prefactor $C_{\rm reg}$ and periodic scalar Laplacian eigenvalues $s(k)$ in equations (2)–(3) of the [compact gauge calculation](../wilson_thermal_mass_root/README.md). The symbol $s(k)$ in that source denotes a scalar Laplacian eigenvalue, distinct from $s(U)$. There are $V=N^4$ sites. At a regular flat orbit the normal dimension is $9V-3$. On compact regular charts, dilate normal coordinates by $g$. A bounded amplitude is dominated by a Gaussian, and $F$ is continuous at all nonresonant flat fields. A charged zero requires all three spatial holonomy angles to vanish modulo $2\pi$ and the temporal angle to equal $\pi$ modulo $2\pi$. This finite set of angular points has zero angular measure. Dominated convergence therefore applies in the entire regular chart. At a center the Lipschitz bound is $|F|\le C_N(r+\|Y\|)$ in the source's central coordinates. Its central ball of radius $\delta$ costs at most $C_Ng^{9V-3}(\delta+\sqrt g)$ by the same radial and Gaussian integrations as equation (2). Off the flat neighborhoods the positive action minimum suppresses the bounded amplitude. Dividing the resulting regular angular integral by the logarithmic residue of the positive vacuum gives
$$
\begin{aligned}
 &\lim_{g\downarrow0}\log(1/g)
 \left[\left\langle(bs)^{-2}\right\rangle_{0,4/g^2}
                  -(b s_*)^{-2}\right] \\
 &\quad=
 \frac{\displaystyle\int_{[0,4\pi)^4}h_N(\alpha)\,
 p(U_\alpha)\,b^{-2}\,[s(U_\alpha)^{-2}-s_*^{-2}]\,d^4\alpha}
 {16\pi^2 V\,p_*\,\displaystyle\prod_{\substack{k\ne0\\{\rm periodic\ momenta}}}s(k)^{-3}}
 >0 .                                                        \tag{1}
\end{aligned}
$$
The common $C_{\rm reg}$ and $w(1)^{6V}$ cancel. Assign zero to the integrand at the isolated resonances. Each flat field has a neutral Cartan color with the complete free spectrum, hence $s(U_\alpha)\le s_*$. At an invertible point on the displayed resonant path with $0<\theta<\pi$, $s(U_\alpha)\le\sin(\theta/(2N))<s_*$. The integrand is strictly positive on an open angular neighborhood. Thus the mean approaches its endpoint from above at fixed period. In particular,
$$
 \lim_{j\to\infty}\lim_{g\downarrow0}
       \left\langle(bs)^{-2}\right\rangle_{0,4/g^2}
 =\left(\frac{64}{\pi}\right)^2,\qquad N=32b,\quad b=3^j .
$$
The first correction admits [bounds uniform in the period](thermal_flat_determinants.md). Evaluating (1) along the Ward family requires control of the remainder as both $N$ and $\beta$ change.

Signed by OpenAI Codex.
