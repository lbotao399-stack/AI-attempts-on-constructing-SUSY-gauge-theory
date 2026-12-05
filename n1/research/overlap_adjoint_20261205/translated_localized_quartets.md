# Localized chiral quartets below the physical inverse length

Issue #305, input main __6cbc514f__. Take the original thermal adjoint overlap $D$, $N=32b$, $b=3^j$, volume $V=N^4$, terminal rank $r=12\cdot32^4$, physical strength $x_b=2/(b+1)$ and $\beta=4\log N/K_0$. The following estimates apply to the original fixed terminal grid and every deterministic translation of it. Fix $\delta>0$ and restrict the singular value $\sigma$ to
$$
 \frac{1}{N\beta^\delta}\le \sigma\le \frac1N .                      \tag{1}
$$
Count all multiplicities. The site $\ell^1$ norm of a unit fine vector $\psi$ is $\sum_{z\,{\rm sites}}\|\psi(z)\|_2$, summing spin-color norms.

### The original probability of many low quartets

Let $M$ count all quartets at $\sigma\le1/N$, including exact zero quartets. With $\eta=\beta^{-1/30}$ put $p_\eta^{\rm cap}=\prod_{i\,{\rm fine\ coordinates}}\max(\sigma_i,\eta)^{1/2}$. The [capped pressure](massless_relative_pressure.md) gives $\int p_\eta^{\rm cap}d\mu_\beta/Z_0\le e^{C V\beta^{-1/40}}$, where $Z_0$ is the original vacuum integral and $d\mu_\beta$ its gauge factor. Restoring each small vacuum singular value costs at most $(N\eta)^{-1/2}$ relative to the cap. For the physical top density $T_b$, [the finite-rank bound](running_uncapped_logarithmic_spectrum.md) allows deletion of the smallest $r$ fine singular coordinates, and its scalar prefactor is at most one. Restoring at least $(4M-r)_+$ small factors therefore gives
$$
 p_0\le (N\eta)^{-2M}p_\eta^{\rm cap},\qquad
 T_b\le\eta^{-r/2}(N\eta)^{-(4M-r)_+/2}p_\eta^{\rm cap}.
$$
The second inequality holds for every choice of grid origin. Since $\log(N\eta)/\beta\to K_0/4$, for sufficiently large fixed $C_0$ the event $M>C_0 V\beta^{-41/40}$ costs at most $e^{-c V\beta^{-1/40}}$ in *original vacuum units* for either density. Indeed the upper bound for the top integral on $M\ge L$ in those units is $N^{r/2} e^{C V\beta^{-1/40}}(N\eta)^{-2L}$. The top probability obeys the same tail after multiplication by $2^{r/2}$ because $\int T_b\,d\mu_\beta\ge 2^{-r/2} Z_0$. This controls a count independent of the blocking paths. [Top normalization](terminal_spectral_probability.md)

### Removing a group of localized positive modes

At links for which the kernel is detected, let $d=\dim\ker D$ and project terminal outputs onto the orthogonal complement of $Q_b\ker D$ before taking chirality components. At invertible links this is simply the original $Q_b$. On an undetected kernel the undivided source vanishes; both original and modified weighted polynomials are set to zero there. For each positive squared singular value $0<u<1$, the plus-from-minus block of $D^+-(1-\Pi_0)$ is $\sqrt{(1-u)/u}\, V_u$, where $\Pi_0$ is the exact kernel projection and $V_u$ is unitary between its two chirality spaces. Use a quaternionic-line decomposition on the negative side (two complex dimensions per line) and transport it by $V_u$ on the positive side. A unit vector $\psi_-$ and its spin-antiunitary partner span one line; put $\psi_+=V_u\psi_-$. Their site norms are independent of the unit generator of this line: the local antiunitary partner is orthogonal to it at every site and has the same norm. There are as many such pairs of lines as fine quartets. [Paired chiral formula](terminal_paired_visibility.md)

Allow any measurable selection of these line pairs satisfying (1). On repeated eigenspaces a decomposition must be specified; the estimates are uniform over every permitted decomposition and selection. One may instead restrict to whole eigenspaces for which all chosen pairs satisfy the hypothesis, or to multiplicity-four eigenvalues, whose pair of lines is intrinsic. Delete each selected contribution from the plus-from-minus block of the terminal inverse, and its negative adjoint from the opposite block. Write $K,\widehat K$ for the full terminal skew matrices before and after deletion. The retained matrix preserves the chiral and spin reality conditions; both the full zero-mode residue and the vacuum factor are unchanged.

For one quartet the two spin partners give the same compressed norm, and their compressed images are orthogonal. Thus its plus-from-minus transfer before multiplication by $\sqrt{(1-u)/u}$ has trace norm at most $2\|Q_b\psi_-\|_2\|Q_b\psi_+\|_2$. The terminal kernel-image subtraction can only decrease this bound. The actual tree paths are unitary and each site has coefficient $b^{-2}$, so
$$
 \|Q_b\psi\|_2^2
 \le b^{-4}\sum_{\substack{B\\\mathrm{terminal\ cells}}}
                  \left(\sum_{\substack{z\in B\\\mathrm{fine\ sites}}}\|\psi(z)\|_2\right)^2
 \le b^{-4}\|\psi\|_1^2 .
$$
If $\|\psi_-\|_1\|\psi_+\|_1\le B_N$ for each selected quartet, the full scaled trace-norm error has the following bound when $M\le C_0V\beta^{-41/40}$:
$$
 x_b\|K-\widehat K\|_1
 \le 4x_b N\beta^\delta\,M b^{-4} B_N
 \le C B_N\beta^{\delta-41/40}.                                     \tag{2}
$$
This bounds the sum before taking its norm, with arbitrary relative phases between transfers. If **only one** of the two chiral vectors per selected quartet has $\|\psi\|_1\le B_N$, partition the selected pairs by the localized chirality. On the other side $\sum_i\|Q_b\psi_i\|_2^2\le r$ by orthonormality and coisometry, even across different $u$. On the localized side the sum of the squared row norms is at most $M b^{-4} B_N^2$. Applying Cauchy–Schwarz to the sum of products on each part now gives
$$
 x_b\|K-\widehat K\|_1\le C_r B_N\beta^{\delta-41/80}.               \tag{3}
$$
On the exceptional event the coisometry bound on both sides always gives $x_b\|K-\widehat K\|_1\le C_r\beta^\delta$. For every fixed $1\le p<\infty$ the $L^p$ error under either original normalized measure is at most the respective bound (2) or (3) plus $C_{r,p}\beta^\delta e^{-cV\beta^{-1/40}/p}$. For instance bounded products and $\delta=1$ give a vanishing error $C_r\beta^{-1/40}$ on an interval reaching $1/(N\beta)$. This statement applies only to the selected localized pairs and is valid regardless of how many of the other pairs occur.

### Relative partition error and joint source degree

On detected fields the centered physical polynomial $F_U(x)$ at $x=x_b$ is a common kernel factor times $\prod_i(1+x^2k_i^2)$, where $k_i$ lists one singular value per quartet of $K$ including possible zeros. The altered polynomial $\widehat F_U(x)$ uses the same factor and the quartet list of $\widehat K$. Its weights are nonnegative. Since $|\partial_k\log(1+x^2 k^2)|\le x$ and the trace-norm singular-value comparison counts each quartet four times, the absolute log ratio of these products is at most $x\|K-\widehat K\|_1/4$. Conditional on the field, the original source degree is $d/4$ plus independent Bernoulli occupations with probabilities $x^2k_i^2/(1+x^2k_i^2)$. Coupling the sorted lists with identical uniform draws changes the degree with probability at most $x\|K-\widehat K\|_1/4$ by the same Lipschitz bound. [Joint degree construction](terminal_filtered_degree_law.md)

Suppose the right side of (2), or respectively (3), tends to zero. The relative change of the density on the good count event is bounded by a constant times that right side. On its complement it is bounded by $e^{C_r\beta^\delta}+1$. At $x_b$ the centered $F_U(x_b)$ differs from $T_b$ by a fixed-rank scalar bounded above and below by positive constants. The absolute tail estimate from the first section therefore bounds the integrated complement change, **in vacuum units**, by $e^{-c' V\beta^{-1/40}}$. Combining the two events and coupling the degrees at physical strength gives three bounds.

* The relative change of the full top partition integral is bounded by a constant times (2) or (3), plus $e^{-c'V\beta^{-1/40}}$.
* The total variation distance of the gauge and degree laws, each normalized by its own partition integral, has the same bound.
* The good-event absolute error in units of $Z_0$ has the extra factor $Z_{\rm top}/Z_0$. The estimate on localized quartets does not supply a uniform upper bound for this factor.

### Exact average over a common translation of the physical grid

Let $a\in\{0,\ldots,b-1\}^4$ be a uniformly chosen grid origin and write $Q_{b,a}$ for the translated physical row map with its original paths. For one coordinate and two sites define $I(z_\mu,w_\mu)$ to be the residues $a_\mu$ for which $z_\mu,w_\mu$ lie in the same translated length-$b$ interval on the $N$-circle. Its cardinality is $(b-d_N(z_\mu,w_\mu))_+$, where $d_N$ is the shorter circular distance, since $N=32b$. For any fine unit vector with site norm $h(z)$ the average of the first scalar upper envelope in the row estimate is exactly
$$
 b^{-4}\sum_{\substack{z,w\\\mathrm{fine\ sites}}}
 h(z)h(w)\prod_{\mu=1}^4
 \left(1-\frac{d_N(z_\mu,w_\mu)}{b}\right)_+ .                       \tag{4}
$$
For the product of two such envelopes with profiles $h_-,h_+$ on the *same* grid, the exact average is
$$
 b^{-8}\sum_{\substack{z,w,z',w'\\\mathrm{fine\ sites}}}
 h_-(z)h_-(w)h_+(z')h_+(w')
 \prod_{\mu=1}^4
 \frac{|I(z_\mu,w_\mu)\cap I(z'_\mu,w'_\mu)|}{b}.                   \tag{5}
$$
These are upper bounds on the actual transported squared norms and their product. They follow by expanding the block sums, averaging their indicator functions, and using independence of the four *coordinate* origins. The two cell events in each coordinate share the same origin and need not be independent. Spatial separation between the two chiral packets is insufficient for a bound on the full terminal Hilbert–Schmidt norm in terms of that separation alone: for trial spinors supported on two individual sites, the two terminal projected norms are both exactly $b^{-2}$ at any separation, even when the endpoints are in different terminal cells. This is a geometric example about the row map.

The massless vacuum and homogeneous positive-mass gauge laws are microscopically translation invariant, with a scalar site conjugation when the thermal seam moves. For gauge and translation-covariant selections or statistics the expectation of the actual grid reading equals its expectation after an independent uniform grid translation. For an anchored terminal top law the density itself depends on the grid: translating both its density and statistic preserves the expectation after a change of gauge variables by lattice translation. Sampling a new grid after drawing links from a fixed-origin top law gives a different prescription. Estimates (2) and (3) are deterministic on the same good count event simultaneously for all grids, so their top-law applications require no translation invariance.

Signed by OpenAI Codex, independent calculation __source_review__.
