# The complete terminal Majorana insertion on all thermal flat fields

Issue #305, C14 and C18. Li Botao, operator. OpenAI Codex, derivation. Keep the terminal volume $32^4$ and the complete terminal word of rank $r=12\cdot32^4$. At every depth $b=3^j$, $j\ge1$, its undivided density $T_b$ at **every** flat field $U_\alpha$ satisfies
$$
 0<c_r\ \le\ \frac{T_b(U_\alpha)}{p(1)}\ \le\ C_r<\infty .           \tag{1}
$$
The denominator is the fine central massless Pfaffian. The constants may depend on the fixed terminal rank. Both the original temporal spin seam and the physical scaling $N=32b$ are used.

## The eight resonant modes

Write $\tau=(0,0,0,\pi)$ and $\rho=d(\alpha+\tau)$ with the periodic distance in [the determinant comparison](thermal_flat_determinants.md). That comparison gives
$$
 c\rho^4\le p(U_\alpha)/p(1)\le C\rho^4 .
$$
For $\rho>0$ let $M=c_b1+b^{-1}Q_bD^{-1}Q_b^T$ on the terminal spin/color/site space, with $c_b=(1-b^{-1})/2$ and the actual tree average $Q_b$. The determinant lemma and the orientation of the full tilted Pfaffian give
$$
 T_b(U_\alpha)/p(U_\alpha)=|\det M|^{1/2},
 \qquad \operatorname{Re}M=(c_b+b^{-1})1\ge\tfrac12\,1.
$$
Here $\operatorname{Re}$ is the Hermitian part. In particular every singular value of $M$ is at least $1/2$. [Original undivided terminal insertion](fixed_resolution_saturation.md) · [Schur identity](terminal_spectral_probability.md).

For $0<\rho\le1$, one combined momentum for each charged color has magnitude $\rho/N$. These two spin spaces have total complex dimension eight. Every other combined momentum is at distance at least $1/N$ from zero modulo $2\pi$, including the neutral antiperiodic color. The comparison of $4A$ to $L$ in the scalar determinant proof bounds the fine singular values on the eight-dimensional space above and below by fixed positive multiples of $\rho/N$ and those on its orthogonal complement below by $c/N$. These spaces reduce $D$ by the flat Fourier transform. After compression and division by $b$ the contribution of the complement, together with the scalar contact, has operator norm at most $C$.

On either soft charged momentum $q$, the coisometry maps the normalized fine wave to a normalized terminal wave times a scalar of modulus
$$
 \prod_{\mu\ {\rm axes}}
 \left|\frac{\sin(b q_\mu/2)}{b\,\sin(q_\mu/2)}\right|
 \ \ge\ (2/\pi)^4 .
$$
The factors with $q_\mu=0$ equal one. Indeed on a flat field parallel transport in the original composed tree depends only on the displacement inside the cell. Each coordinate sum is the normalized finite geometric sum, and $|bq_\mu/2|\le1/64$. The two images are orthogonal by color and the four spin components map identically. Thus the compression of the soft part of $b^{-1}D^{-1}$ has rank eight and all eight nonzero singular values between $c/\rho$ and $C/\rho$. This follows by factoring the restricted $Q_b$ and its adjoint on the two spin blocks, where they multiply the fine inverse by the squared modulus of the geometric sum. It keeps the Dirac spin matrices, including their phases.

Adding the norm-bounded complement shifts each singular value by at most $C$. For all sufficiently small $\rho$ the largest eight singular values of $M$ are consequently between $c'/\rho$ and $C'/\rho$, and the other $r-8$ lie between $1/2$ and $C'$. Hence
$$
 c_r\rho^{-4}\le |\det M|^{1/2}\le C_r\rho^{-4}.
$$
Multiplication by $p(U_\alpha)/p(1)$ proves (1) near a resonance. On the rest of the angular torus the full inverse has norm at most $C N$, so the upper and lower bounds for $M$ and the vacuum determinant comparison prove (1) there. At $\rho=0$ take the continuous limit of the **undivided** $T_b=c_b^{r/2}\operatorname{Pf}(C[D+(bc_b)^{-1}Q_b^TQ_b])$. The exact saturated density obeys the same two inequalities.

## First correction to the full normalized top word

Write $R_N(\beta)$ for the original gauge integral of $T_b$ divided by the vacuum integral $Z_0$ at inverse coupling $\beta=4/g^2$. Its weak endpoint is $R_N(\infty)=T_b(1)/p(1)$. Applying the compact gauge equations (2)–(3) to the centered undivided amplitude $\prod w\,[T_b-R_N(\infty)p]$ gives
$$
 \lim_{g\downarrow0}\log(1/g)\,[R_N(4/g^2)-R_N(\infty)]
 =
 \frac{\displaystyle\int h_N(\alpha)
  \,[T_b(U_\alpha)-R_N(\infty)p(U_\alpha)]\,d^4\alpha}
 {16\pi^2 V p(1)\displaystyle\prod_{k\ne0}L(k)^{-3}} .             \tag{2}
$$
The integral covers $[0,4\pi)^4$ with the full original angular density; the product ranges over nonzero periodic fine momenta. The smooth centered amplitude vanishes on all sixteen central orbits. Thus the radial bound and normal dilation apply directly at every fixed $N$. [Compact gauge residues](../wilson_thermal_mass_root/README.md) · [Original terminal normalization](terminal_plaquette_energy.md).

The absolute value of the right side of (2) is bounded by a constant depending only on $r$. Away from the centers divide both terms by $p(1)$ and apply (1) and the vacuum determinant bound. The remaining Gaussian angular factor divided by $V\prod_{k\ne0} L(k)^{-3}$ is at most $C\,d(\alpha)^{-4}$ by the scalar determinant comparison.

Near a center write the reduced angle as $u$, $|u|=d(\alpha)$. Center changes and periodic site gauges preserve the terminal determinant, so use uniform diagonal links and compare to $u=0$. In the fixed unshifted Fourier basis the fine spin symbols differ by at most $C|u|/N$ by bounded first derivatives. Their inverse norms are at most $CN$ here. The inverse resolvent identity consequently bounds the variation of $b^{-1}D^{-1}$ by $C|u|$. Each tree transport from a fine site to its cell root varies in norm by at most $C b|u|/N$, since the links commute and the displacement has at most $b-1$ steps in each direction. The normalized disjoint-cell average thus varies in operator norm by at most $C|u|$, using Cauchy–Schwarz in each cell. These estimates give $\|M(u)-M(0)\|\le C|u|$ and a common bound for both norms. The singular values individually obey the same difference bound and are bounded below by $1/2$. Taking their product to the power $1/2$ costs at most $C_r|u|$. Accordingly,
$$
 \frac{|T_b(U_\alpha)-R_N(\infty)p(U_\alpha)|}{p(1)}
 =\frac{p(U_\alpha)}{p(1)}
       \left||\det M(u)|^{1/2}-|\det M(0)|^{1/2}\right|
 \le C_r\, d(\alpha).
$$
The remaining angular singularity is at most $C_r d(\alpha)^{-3}$, integrable in four dimensions. This proves a cutoff-uniform bound for the first correction to the full terminal normalization after the compact gauge integral. To evaluate the terminal normalization at $g_N^2=K_0/\log N$ one still needs a bound on the interacting remainder on that sequence.

Signed by OpenAI Codex.
