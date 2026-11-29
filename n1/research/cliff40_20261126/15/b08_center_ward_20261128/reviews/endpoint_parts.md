# Independent review of the two sign-part integrals at physical endpoints

Human operator Li Botao. Distinct AI reviewer OpenAI Codex, scope_review. Original Wilson–Majorana B08.3, Issue 149. Scientific input `6e6b8a885167a7d4005d531344b4b8f713c34380`. Reviewed November 28, 2026, Los Angeles. The two [quantized magnetic and electric witnesses](../cartan_fields.md) and the ball argument are due to the coordinating author. I verified the constants below and supply the sharper Wilson weight and Pfaffian product estimates.

Take $3\mid N$, $N\ge36$, $t=N/3$, $m\in\{-1/2592,1/2592\}$, $\beta=4\log N$. Divide the original six rows on each witness by that history's own oriented Pfaffian. The Pfaffians are positive on the witnesses by the [separate spin and orientation check](cartan_fields.md). Each reduced scalar is real. Indeed in the thermal spin frame the antiunitary given by complex conjugation followed by $\operatorname{diag}(i\sigma_2,i\sigma_2)$ fixes every $\gamma_\mu$ and every real adjoint transport. It fixes the factors in the reduced traces $-\operatorname{tr}(\Gamma P D_W^{-1}Q)$ of the [source calibration](../../b08_numerator_conditioning/mass/full_ward_numerator_calibration.md). These traces therefore equal their complex conjugates. The corresponding oriented Berezin polynomials extend across zeros of the vacuum Pfaffian. Equivalently one can continue in real bare mass from invertible values, since the vacuum determinant is monic there.

The magnetic amplitude $b=2\sin(2\pi/N^2)$ obeys $|b|\ge8/N^2$. The two nonzero electric amplitudes have magnitude $\sin\epsilon_N\ge1/(32N)$, using $\sin(\pi/(2N))\ge1/N$, $\epsilon_N=\sin(\pi/(2N))/16$, and $\sin\epsilon_N\ge\epsilon_N/2$. For $a=1+m$ one has $|\log a|\le1/2591$. The geometric-series expression $G_+(u)=a^{N-u-1}/(1+a^N)$ is at least $e^{-2N/2591}/2$ at either endpoint. The two negative $G_-$ values have positive product. The symmetrized reduced determinant thus has magnitude at least
$$
 2\frac{64}{N^4}\frac1{1024N^2}\frac{e^{-4N/2591}}4
 =\frac{e^{-4N/2591}}{32N^6}.
$$
The numerator is this determinant times $L=(a-a^{-1})/2$. Since $|L|=|m|(2+m)/(2a)\ge1/5184$, both magnitudes exceed $e^{-4N/2591}/(2^{18}N^6)$. The pulse choice gives each sign for each kernel separately.

For the magnetic witness the time block $\gamma_0D_W=H+i\sin p_0$ with Hermitian $H$ has smallest singular value at least $|\sin p_0|\ge2/N$ on all nonexceptional modes. On the exceptional odd-period mode $p_0=\pi$, $\operatorname{Re} D_W\ge(2+m)I$. The free smallest singular value is at least $2\sqrt{1+m}\sin(\pi/(2N))$; the pulse costs at most $4\sin\epsilon_N\le\sin(\pi/(2N))/4$. Both witnesses consequently have smallest singular value at least $1/N$.

Use a product of per-link Euclidean quaternion balls of radius
$$
 r=\frac{e^{-4N/2591}}{2^{48}N^{15}}\le\frac1{32N}.
$$
The operator norm change of an adjoint link is at most $2r$ by telescoping unitary conjugation. Each of the eight Wilson hops has projector of norm one. Thus $\|D'_W-D_W\|\le16r$, $\|(D'_W)^{-1}\|\le2N$, and the inverse difference has norm at most $32N^2r$. A four-link holonomy changes by at most $4r$. The original half-sum of four quaternion vectors in each clover plane has color norm at most two and changes by at most $8r$. An entire source or sink spin row therefore has operator norm at most 12 and changes by at most $48r$. With the four-dimensional spin trace, $N^3$ spatial sites and absolute centered weights summing to one, every reduced scalar is bounded by $2^{11}N^4$. Replacing each of its three factors in turn bounds its variation by
$$
 4N^3[48r\,(2N)\,12+12(32N^2r)12+12N(48r)]
 \le 2^{15}N^5r .
$$
The signed product differences involve two terms with two factors each. Hence their variations are at most $2^{28}N^9r$, including after symmetrization. Both required balls retain the respective signs and magnitude at least $e^{-4N/2591}/(2^{19}N^6)$.

The normalized $SU(2)$ radial measure is $(2/\pi)\sin^2\theta\,d\theta$. On $0\le\theta\le r$ the quaternion distance is $2\sin(\theta/2)\le r$, and the ball's measure is at least $8r^3/(3\pi^3)>r^3/16$. There are $8N^4$ independently integrated links across the two histories. The Pfaffians stay positive along the radial paths in the balls. Taking the square root of the product of the $12N^4$ singular values gives each the lower bound $(2N)^{-6N^4}$. The total action $S_W/4$ across both histories is at most $24N^4$. For each of the two signs of either original symmetrized kernel, integration of its positive or negative part against the actual two-history Wilson weight therefore gives at least
$$
 \frac{e^{-4N/2591}}{2^{19}N^6}\left(\frac{r^3}{16}\right)^{8N^4}
 (2N)^{-12N^4}e^{-24\beta N^4}.
$$
Here the positive and negative parts mean $\max(x,0)$ and $\max(-x,0)$. The common physical normalization $Z_N^2$ is positive and at most $13^{12N^4}$, since $\|D_W\|\le4+|m|+8<13$ and the pure Wilson factor is at most one. Dividing the displayed bound by $13^{12N^4}$ is valid if physical normalization is requested.

## Sharper factors on the same balls

At the witnesses the two values of $S_W/4$ are $N^4(1-\cos(2\pi/N^2))\le2\pi^2$ and $4N^3(1-\cos\epsilon_N)\le\pi^2N/512$. The second field has exactly four nonzero temporal plaquette layers, all in plane $01$. The half-trace of an arbitrary plaquette changes by at most $4r$ inside its ball. Thus the exponential factor in the bound can be replaced by
$$
 \exp[-\beta(2\pi^2+\pi^2 N/512+48N^4r)] .
$$

For the nonexceptional magnetic frequency use the lower singular value $|\sin p_0|$ mode by mode; for $p_0=\pi$ use one. Each frequency occurs in $12N^3$ spin-color-spatial dimensions. Multiplying the elementary factors $|1-e^{2ip_0}|/2$ gives $2^{2-N}$ at even $N$ and $N2^{1-N}$ at odd $N$ after replacing the exceptional factor by one. For even $N$ the roots of $z^{N/2}=-1$ occur twice; for odd $N$ the nonidentity $N$th roots each occur once. The actual magnetic minimum is at least $2/N$, so the $1/(2N)$ norm perturbation preserves at least $3/4$ of every ordered singular value. The magnetic Pfaffian is therefore at least $(3/8)^{6N^4}$.

For the electric ball, the combined pulse and ball perturbations from the free matrix are at most $(3/4)\sin(\pi/(2N))$, below half its smallest singular value. Every ordered free singular value retains at least one half. The free lower bound at each temporal frequency is $2\sqrt{1+m}|\sin(p_0/2)|$, and the product of $2|\sin(p_0/2)|$ over all antiperiodic frequencies is two by $z^N+1$ at $z=1$. The electric Pfaffian is at least $2^{6N^3}(\sqrt{1+m}/2)^{6N^4}\ge(3/8)^{6N^4}$. Accordingly the product factor $(2N)^{-12N^4}$ in the stated integral lower bound may be replaced by $(3/8)^{12N^4}$ as well.

For a real symmetrized kernel $K$, write $L_N$ for either of the two proved positive lower bounds and integrate against its unnormalized two-history Wilson weight. Before restoring the unitary charge-conjugation matrix on the local spin space, each entry of a local $12\times12$ block of the raw Pfaffian propagator is, up to sign, a complementary Pfaffian with two variables deleted. Multiplication by the charge-conjugation matrix preserves the block operator norm. The complementary skew matrix has operator norm at most 13 and dimension $12N^4-2$, so its Pfaffian magnitude is at most $13^{6N^4-1}$. Bounding the block norm by twelve times its largest entry and retaining both spin rows as above gives $|\widehat\Phi(U)|\le2^{13}N^3 13^{6N^4-1}$. Consequently
$$
 \int |K|-\left|\int K\right|=2\min\{\int K_+,\int K_-\}\ge2L_N,\qquad
 \frac{|\int K|}{\int |K|}\le1-\frac{2L_N}{2^{27}N^6 13^{12N^4-2}} .
$$

These are lower bounds on two separately integrated nonnegative parts at the actual endpoints, with the entire physical signed integrand and independent histories. Their difference is the sought first moment. A lower bound on each part alone leaves its sign and root admissibility open. The previous Cartan witness supplied strict signs on open sets; these estimates give explicit integrated masses for them. No B08.3 scoring leaf is completed.
