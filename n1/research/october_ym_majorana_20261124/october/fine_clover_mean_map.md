# The signed mean map of the original fine clovers

Issues 85 and 149, Wilson–Majorana B08/C14. Li Botao and OpenAI Codex, input `8005d7a`. At $m=-12/(25\beta)$, $g^2=4/\beta=K_0/\log N$ with fixed $K_0>0$, insert arbitrary real sources for **all six original fine clovers at all sites**. The source is coupled to $B/g$ with the original fine clover $B$. One may also insert the [centered outgoing clovers](centered_clover_source_bounds.md) on any number of subsequent October steps of sides at least three. Use the square-sum norm of the fine sources plus the stiffness-weighted squared norm for the outgoing sources, so $W=\|J\|^2$ denotes their sum. On all sufficiently large admissible periods the normalized signed generating function $Z$ has
$$
 D^2\log Z(0)[J,J]\ \ge\ \|J\|^2/60.
$$
It has positive Hessian throughout a real source ball of radius $c\beta$, with $c>0$ independent of the number of sites, levels and outgoing stiffnesses.

**Original fine normalization.** Fix one site and color. Each of the four equally oriented leaves contributes half its imaginary quaternion to $B$. Thus $B/g$ tends to the average of the four Maxwell face variables in the [absolute-law local curvature theorem](../wilson/signed_window/full_absolute_curvature_law.md), which uses $\sqrt\beta$ times each imaginary quaternion. The four based paths use the same root, including the short transports of the leaves. Let $h_c$ assign $1/4$ to the four plaquettes of plane $c$ and zero elsewhere, with the same positive orientation. In the lattice Maxwell inner product its covariance is obtained by projecting onto the closed span of lattice curls. Write $d$ for the lattice curl on square-summable edge cochains and $\Pi$ for that projection on face cochains.

The adjoint $d^*h_c$ has eight entries, of magnitude $1/4$, on the exterior edges of the two-by-two square. All interior edges cancel. Boundary edges of different coordinate planes at the same site are disjoint. Indeed the edge direction and the unique nonzero transverse coordinate fix the plane. The curl symbol is exterior multiplication by the vector with entries $e^{ik_\mu}-1$ at lattice momentum $k$, so $\|d\|\le4$ in four dimensions. Since $d^*=d^*\Pi$, for any real plane coefficients $J_c$ in one Maxwell color,
$$
 \frac1{32}\sum_{c\;\mathrm{planes}} |J_c|^2
 =\frac1{16}\left\|d^*\sum_{c\;\mathrm{planes}}J_ch_c\right\|^2
 \le\left\|\Pi\sum_{c\;\mathrm{planes}}J_ch_c\right\|^2
 \le\frac14\sum_{c\;\mathrm{planes}} |J_c|^2 .
$$
The three Maxwell colors are independent. The [all-orientation exponential estimate](divided_clover_sources.md) gives uniform integrability of every quadratic entry at this fixed site under the absolute fine law. Hence its finite eighteen-dimensional real covariance converges entrywise and in operator norm. The finite-volume fine law is invariant under independent site gauge rotations and translations. Two different sites have zero covariance exactly, and every site has the same block. Consequently at all sufficiently large cutoffs the covariance of **every** fine source under the absolute probability is bounded below by $\|J\|^2/40$, with onset independent of support. The signed one-site moments differ from the absolute ones by at most $C\beta\varepsilon$, since each site's six divided clovers have squared norm at most $6\beta$ and the normalized negative variation is $\varepsilon$. Translation and local gauge invariance give the same $1/40$ bound eventually for all fine sources in the signed vacuum, by the strict Maxwell margin $1/32>1/40$.

**The limiting susceptibility.** In the Maxwell law reflection through the common root in a single coordinate reverses an oriented clover exactly when its plane contains that axis. Two distinct planes therefore have zero mixed covariance. Axis permutations give the same diagonal in all six planes. Write $\kappa$ for that diagonal in one color. At zero source, the signed fine covariance consequently converges **in operator norm on the whole fine source space** to $\kappa I$ along the prescribed family. The cutoff-dependent source space can grow because translation gives identical local blocks and independent site gauge rotations kill every off-site entry exactly.

With $k$ integrated against normalized Lebesgue measure on the four-dimensional Brillouin torus, let $c_i=\cos^2(k_i/2)$, $S=\sum_{i\;\mathrm{axes}}(1-c_i)$ and $T=1-S/4$. For the first two axes the squared clover averaging factor is $c_1c_2$. The diagonal of the projection onto curls is $(2-c_1-c_2)/S$, from exterior multiplication by the curl symbol. The point $S=0$ has measure zero. Thus
$$
 \kappa=\int c_1c_2\,\frac{2-c_1-c_2}{S}\,dk,\qquad
 85581968929<10^{12}\kappa<85581974969 .
$$
To check the enclosure, retain the terms numbered $0$ through $K-1$ in $1/S=(1/4)\sum_{n\ge0\;\mathrm{geometric\ series}}T^n$. Denote the retained integral by $A_K$ and put $p_K=\int T^Kdk$. Permutation symmetry gives $\int T^K(2-c_1-c_2)/S\,dk=p_K/2$. The missing factor satisfies $0\le1-c_1c_2\le2-c_1-c_2$ and the projection diagonal is at most one. Hence
$$
 A_K+p_K/2-2(p_K-p_{K+1})\le\kappa\le A_K+p_K/2 .
$$
Here $\int (2-c_1-c_2)T^Kdk=2(p_K-p_{K+1})$ by symmetry. Every term is rational because $\int (4c_i)^n dk_i=\binom{2n}{n}$ with the normalized one-dimensional measure. The [integer convolution replay](check_fine_clover_covariance.py) uses $K=1024$ and checks the stated endpoints. The limiting electric and magnetic **fine clover** variances are equal at this common site. The Ward endpoint instead uses the two clover–gluino sources at physical separation.

**Including the sampled levels.** The centered outgoing increments have zero conditional expectation against every fine mark and every earlier increment, in either sign component. Their absolute-law covariance is at least $1/30$ in the weighted norm by the [gauge-averaged conditional variance](outgoing_clover_susceptibility.md). The signed lower bound $1/60$ for these levels gives the asserted joint zero-source bound. For the normalized absolute probability the joint variance is at least $1/40$. If $X$ is the total source exponent and $C=768$, the fine exponential bound and the outgoing conditional bound together give
$$
 \mathbb E_{\rm abs}e^{sX}\le2 e^{Cs^2W}\qquad(s\in\mathbb R).
$$
The fine factor uses $1+6\log 2<C$ and its signed-to-absolute prefactor is at most two eventually. Each exponent has mean zero by the fine site rotations and the centering of outgoing increments.

**Two independent absolute histories.** In an arbitrary unit source direction let $Y$ be the directional derivative of $X$. Primes denote the second independent history. The same moment estimate gives $\Pr(|Y-Y'|>u)\le8e^{-u^2/(8C)}$. Integrating yields
$$
 \mathbb E|Y-Y'|^4\le1024C^2,\qquad
 \mathbb E|Y-Y'|^8\le8\cdot24(8C)^4 .
$$
The squared difference has mean at least $1/20$. Cauchy–Schwarz gives $\mathbb E[(Y-Y')^2e^{-(X+X')}]\le64Ce^{4CW}$. Pairing the two opposite exponential weights therefore gives
$$
 \tfrac12\mathbb E[(Y-Y')^2e^{X+X'}]\ge e^{-4CW}/(51200C).
$$
Under the absolute probability the fine signs differ with probability at most $2\varepsilon$. Multiplying the pair integrand by their sign product subtracts the entire opposite-sign integral from this half integral. Applying Hölder with exponents $2,4,4$ to the event, the squared difference and the exponential, respectively, bounds the subtraction by $64C\sqrt\varepsilon e^{8CW}$.

In units of the absolute vacuum mass $1+2\varepsilon$, the signed partition is at most $2e^{CW}$ and at least $1-2\sqrt{2\varepsilon}e^{2CW}$ by Jensen and Cauchy–Schwarz. Thus whenever
$$
 6553600 C^2\sqrt\varepsilon\,e^{12CW}\le1,
 \qquad D^2\log Z(J)[U,U]\ge
 \frac{e^{-6CW}}{409600C}\|U\|^2
$$
for every real source direction $U$ and $Z(J)>0$. The factor $(1+2\varepsilon)^2$ from the two signed measures cancels against the squared vacuum normalization. With the [original comparison](inhomogeneous_angular_frame_tails.md) $\varepsilon\le C_0e^{-c_0\beta^2}$ the condition holds on $\|J\|\le c\beta$ for any fixed $24Cc^2<c_0$, eventually. The mean map is injective throughout that ball. As in the [radial minimization argument](tilted_clover_susceptibility.md), every real target of dual norm strictly below $(409600C)^{-1}\int_0^{c\beta} e^{-6Cs^2}ds$ has a unique source in the ball. Taking zero outgoing steps gives the claim directly for the original fine clovers. Their source Hessian measures gauge response. The separated fermionic Ward fit still requires its own sign estimate.
