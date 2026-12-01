# Small singular energies in the full thermal Wilson measure

Input [3a1ef24](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3a1ef24ce9aa14136449c3935b159c9be1332f9c), PR #8. Use its compact Wilson action, single adjoint Majorana field, periodic gauge links, spatially periodic and temporally antiperiodic spinors on $N^4$ sites. The canonically normalized Wilson operator is $D_W(m)$, $H=\gamma_5D_W(m)$ is Hermitian, and $m$ is the dimensionless Wilson bare mass. The previously proved decoupling estimate covers bounded physical gluino rows; the result here controls the low inverse in operator norm, separated curvature-current rows with polynomial cutoff factors, and the average sign on an explicit negative-mass interval.

## Covariant scalar form on overlapping cubes

Write $K=\operatorname{Re}D_W(0)=\frac12\sum_\mu(T_\mu-1)^\dagger(T_\mu-1)$, using the four covariant differences and the physical spin seam. For $2\le L<N$, use **all** $N^4$ translates of the cube with $L$ vertices on each axis. Let $\lambda_L$ be the lowest eigenvalue of its free-boundary internal form, with all adjoint colors. The four spin components are identical copies. Each site occurs in $L^4$ cubes and each edge in $(L-1)L^3$ interior-edge lists. The time seam inside a crossing cube can be removed by multiplying the spinors on its two lifted sides by opposite signs. Exactly the same cube spectrum results. Therefore

$$
\lambda_{\min}(K)\ \ge\ \frac L{L-1}\min_{\mathrm{translated\ cubes}}\lambda_L .
$$

The positive physical Pfaffian law for $0\le m\le1/2592$ and the absolute-Pfaffian law for $-1/2592\le m<0$ each obey the single-link conditional density bound

$$
M(g)=\frac{e\pi^2\,4^{27}49^6}{32}
\left(1+\frac{48\sqrt3}{g^2}\right)^3 .
$$

Conditional densities on the $4(L-1)L^3$ internal links are bounded by its corresponding power, independently of the exterior. Under independent Haar the cube tail is at most $(1024L^6u)^{p_L}$ for $\lambda_L\le u$, with $p_L=L^3(3L-4)$. These local proofs apply to any translated nonwrapping cube on the periodic cover. Their earlier global tiling assumed $L\mid N$; the displayed overlapping-cube identity supplies the global step here. The union bound gives, under either stated law for $u>0$,

$$
\Pr(\lambda_{\min}(K)\le u)
\le N^4 M(g)^{4(L-1)L^3}(1024L^6u)^{p_L}.
\tag{1}
$$

[Conditional density and Haar cube tail, §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3a1ef24ce9aa14136449c3935b159c9be1332f9c/n1/research/stage35_followup_20261124/sources/conditional_density_and_full_sources.md) · [Absolute-Pfaffian extension at negative mass](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3a1ef24ce9aa14136449c3935b159c9be1332f9c/n1/research/stage35_followup_20261124/sources/negative_mass_density_boundary.md)

## All positive inverse moments in the low band

For a unit spinor $v$, $\|H v\|=\|D_W(m)v\|\ge\operatorname{Re}\langle v,D_W(m)v\rangle\ge m+\lambda_{\min}(K)$. Thus for $m\ge0$ the distribution of the smallest singular energy is bounded by (1); its zero set has probability zero. For every real $0<r<p_L$ and dimensionless cutoff $b>0$ the full normalized gauge expectation satisfies

$$
\mathbb E_{\mu_m}
  \|H^{-1}\mathbf1_{\{|H|\le b\}}\|^r
\le
\frac{p_L}{p_L-r}N^4 M(g)^{4(L-1)L^3}(1024L^6)^{p_L}
 b^{p_L-r}.
\tag{2}
$$

Indeed the norm is the reciprocal smallest singular energy on the event that this energy is at most $b$, and zero otherwise. If $F(u)$ denotes its smallest-energy distribution function, integration gives $b^{-r}F(b)+r\int_0^b u^{-r-1}F(u)\,\mathrm du$. The boundary at zero vanishes by $r<p_L$. This uses the full normalized Pfaffian density throughout. At fixed cutoff the unnormalized source coefficients are the actual polynomial Majorana minors; on their Haar-null exact-kernel set the inverse formula need not be used. The full massless Pfaffian is analytic in the links and nonzero at the identity because of the thermal spin boundary condition.

Take $g_N^2=K_0/\log N$ for fixed $K_0>0$ (the coupling constant called $K$ in the current-subtraction note), $0\le m\le1/2592$, and $b=N^{-1/8}$. For every $P>0$ and $r>0$, choose a fixed integer $L$ with $(p_L-r)/8>P+5$. Since $M(g_N)\le C_{K_0} (1+\log N)^3$, (2) is at most $C_{P,r,K_0}N^{-P}$ for sufficiently large $N$. All constants are independent of $m$ on its stated interval. Bounds with $b=N^{-\delta}$ for arbitrary fixed $\delta>0$ follow by replacing $1/8$ by $\delta$.

## Physical separated gluino-current coefficients at finite coupling

At physical spacing $a=\ell/N$ and fixed physical side $\ell$, the actual current–spectator pairing before gauge averaging is $a$ times the double lattice-site sum of a clover row, $D_W^{-1}$, and a clover row. The canonical current has an additional $1/g_N$. Each local clover matrix is uniformly bounded on all compact links. In the stated source convention the low part of $D_W^{-1}$ is $H^{-1}(1-\chi(H/b))\gamma_5$, where $\chi$ is smooth, zero on the inner half band and one outside the full band. Its operator norm is bounded by the norm in (2). The finite physical test, complete finite set of spinor and color contractions, and the two sums cost at most $C a N^8/g_N$. Even this crude bound times (2) with $r=1$ vanishes faster than every prescribed inverse power of $N$. The force-side pairing has its own polynomial prefactor and obeys the same conclusion.

For the complementary spectral inverse the published finite-range polynomial approximation has degree $\lceil N^{1/2}\rceil$ in the range-one thermal Wilson matrix. Its operator norm error is bounded by $C_PN^{-P}$ for every fixed $P$, by choosing the Fourier-tail moment in equations (16)–(17) of that proof. This is the approximation to the high **inverse itself** at derivative order zero. If the two test supports have fixed positive separation in the physical periodic distance, the finite-range polynomial pairs them to zero for sufficiently large $N$. Increasing $P$ absorbs all the above profile and normalization powers. Combining both terms proves a $C_P N^{-P}$ bound for the absolute gauge expectation of the **full** unnormalized-by-source current–spectator contraction relative to the normalized vacuum law, including any bounded gauge spectator of supremum norm one. The original fermion measure is integrated exactly by its Pfaffian and minors. The same separated estimate applies to two clover-supercurrent rows with their actual coupling factors. Overlapping tests have local contact contributions, and this conclusion only gives their low-band bound. [Exact normalization, high spectral split and operator approximation, §§1–2 and 6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3a1ef24ce9aa14136449c3935b159c9be1332f9c/n1/research/stage35_20261124/currents/local_high_energy_subtraction.md)

## The signed Wilson normalization on a negative-mass window

Use the absolute-Pfaffian probability in (1) at a fixed $m\in[-1/2592,0)$. Its normalization is positive, and the oriented Pfaffian is real. When $\lambda_{\min}(K)>|m|$, the real part of $D_W(t)$ is positive for every $t\in[m,0]$. The Pfaffian therefore keeps its positive mass-zero sign along this interval. It follows that

$$
1\ \ge\ \frac{Z_m}{Z_{\rm abs}(m)}
=1-2\Pr_{\rm abs}(\operatorname{Pf}(C D_W(m))/\operatorname{Pf}(C)<0)
\ \ge\ 1-2N^4 M(g)^{4(L-1)L^3}(1024L^6|m|)^{p_L}.
\tag{3}
$$

Consequently $1-Z_m/Z_{\rm abs}(m)\le C_{P,\delta,K_0}N^{-P}$ uniformly over $|m|\le N^{-\delta}$ for any fixed $\delta,P>0$. There is also a logarithmic window. Take $L=\lceil(\log N)^{1/4}\rceil$ and $|m|\le(\log N)^{-\sigma}$ with $\sigma>11/2$. In the logarithm of the error bound in (3), divided by $\log N\,\log\log N$, the upper limit is at most

$$
4\cdot3+3(6/4-\sigma)=33/2-3\sigma<0 .
$$

Here $4(L-1)L^3/\log N\to4$, $p_L/\log N\to3$, and $\log L/\log\log N\to1/4$. The $N^4$ factor contributes zero to this quotient. This again implies $C_{P,\sigma,K_0}N^{-P}$ for every fixed $P$. The same argument in (2) gives a low positive-mass band $b=(\log N)^{-\sigma}$ with superpolynomially small inverse moments for each fixed $r$. Equation (3) does not control inverse moments of the signed theory near negative-mass crossings, and the physical critical-mass trajectory has not been located in this window. All bounds use the nonzero coupling $K_0/\log N$ in the actual compact law.

## Saturated current coefficients in the negative window

Let $J(U)$ be one matrix component of the full two-source physical current–spectator polynomial at the original thermal Wilson cutoff, after Majorana integration, *including* the unnormalized oriented Pfaffian minor, both clover rows and their physical spacetime test weights. We control its absolute integral without dividing by a Pfaffian at a crossing. If $\int |J|e^{-S_W/g^2}\,\mathrm dU=0$, the conclusion holds directly. Otherwise normalize this positive finite integral to a probability. At any one link the complementary Pfaffian in $J$ has degree at most 24 in the four real quaternion coordinates: only the 24 endpoint site-spin-color rows can enter a term depending on this link, and each affected matrix pair uses two such rows. A single clover entry is linear in a link and its inverse when that edge is present, hence polynomial of degree at most one on the unit quaternions. The sum over all positions does not increase the maximal single-link degree. Degree $d=28$ is a conservative common upper bound including both clovers. The possible complex coefficients pose no restriction.

The single-link Legendre estimate used for equation (1) applies verbatim to $|J|$. In the stereographic chart, multiplying the degree-$d$ polynomial by $(1+|z|^2)^d$ gives degree at most $2d$ in each coordinate. The tensor product Legendre kernel bounds the point evaluation by its supremum times the integral of the absolute polynomial on the cube. Haar density, action change, and chart radius are identical to the original proof. Thus the conditional density is bounded by

$$
\frac{e\pi^2\,4^{d+3}(2d+1)^6}{32}
\left(1+\frac{48\sqrt3}{g^2}\right)^3 .
$$

The same argument for the product with a gauge spectator is unnecessary: take its supremum after bounding the absolute source integral. Vanishing conditional normalizers represent zero exterior marginal mass. Equation (1) now applies with this degree-dependent constant to the $|J|$ probability. Put $b=N^{-1/8}$. For $|m|\le(\log N)^{-\sigma}$ with $\sigma>11/2$, the fraction of the **absolute source integral** on $\lambda_{\min}(K)\le |m|+b$ is at most $\epsilon_N$, where for every $P>0$ there is $C_P$ such that $\epsilon_N\le C_PN^{-P}$. This follows using $L=\lceil(\log N)^{1/4}\rceil$ as in (3): the extra constant in the density and the factor $2$ in $|m|+b\le2(\log N)^{-\sigma}$ leave the limiting logarithmic quotient unchanged. All estimates are uniform in the eligible physical test coefficients, since the Legendre evaluation bound is homogeneous in the full polynomial.

On the complementary event $\lambda_{\min}(K)>|m|+b$, the entire spectrum of $|H|$ lies above $b$. The Pfaffian has positive orientation, and the *full* source contraction on that event uses the high inverse exactly. For physically separated test supports the polynomial approximation above bounds its normalized absolute value by $C_PN^{-P}$, uniformly in the gauge field and $m$; the operator norm bound $\|H\|<9$ also holds for these negative masses. Absorbing the exceptional event on the source side gives

$$
\frac{\int |J|e^{-S_W/g_N^2}\,\mathrm dU}{Z_m}
\ \le\ \frac1{1-\epsilon_N}\,
\frac{\int_{\lambda_{\min}(K)>|m|+b}|J|e^{-S_W/g_N^2}\,\mathrm dU}{Z_m}
\ \le\ \frac1{1-\epsilon_N}\frac{Z_{\rm abs}(m)}{Z_m}\, C_PN^{-P}.
$$

The ratio in the last expression is controlled by (3). This extends the separated interacting current–spectator bound to the signed negative-mass window, with every saturated source coefficient retained. It also applies to two clover supercurrent rows with their full coupling factors. The construction bounds normalized minors in this window without asserting that inverse moments themselves exist at negative-mass crossings. It makes no critical-mass location or full supersymmetry Ward claim.

## A wider signed window and separated odd clusters

Three changes give the final range $\sigma>11/4$. First, at one variable link the Wilson action is a constant minus $A\cdot q$, where $q$ is its unit quaternion and $|A|\le24$ from the six unitary staples. At a chosen $q_0$, the translated stereographic chart has scalar coordinate $(1-|z|^2)/(1+|z|^2)$ and tangent part $2z/(1+|z|^2)$. Rotate its tangent coordinate axes so the tangent part of $A$ has nonnegative pairing with $z$ on the half-cube $0\le z_1\le r,\ |z_2|,|z_3|\le r$. Thus the action increase there is at most $48|z|^2\le144r^2$. Take $r=(1+12/g)^{-1}$ so the Boltzmann cost is at most $e$. Legendre evaluation at the endpoint of the first coordinate costs an extra factor two over the symmetric cube. The bound for a degree-$d$ polynomial link section, including absolute complex minors, becomes

$$
M_d(g)=\frac{e\pi^2\,4^{d+3}(2d+1)^6}{16}(1+12/g)^3 .
$$

Second, condition first on the cube tree links and on the exterior. Only its $p_L+1$ nontree chords must be compared with independent Haar measure. The fixed tree is taken to the identity by tree-frame changes, which act on each Haar chord by left and right translations. The eigenvalue and Haar cap estimate are independent of the conditioned tree. Conditioning on subsets in any chord order preserves the single-link upper bound by the tower property.

Third, in a normalized lowest cube eigenvector the root has norm at least $1/(2L^2)$ provided $u\le(900L^5)^{-1}$. This follows from the maximal site norm $L^{-2}$ and the tree-path error $\sqrt{8(L-1)u}$. The proof of equation (16) of the cube estimate gives each chord's movement of this normalized root direction at most $2\sqrt 2 L^2(4\sqrt{L-1}+1)\sqrt u\le15 L^{5/2}\sqrt u$. Write this latter bound as $\delta$. The Haar sphere net estimate in the same proof is $16\delta^{-2}(9\delta^2/4)^{p_L+1}$. At $u=(900L^5)^{-1}$, $\delta=1/2$ and $64(9/16)^{p_L+1}<1$ for $L\ge2$. Rescaling in $u$ and using probability at most one above this threshold gives the cube Haar bound $(900L^5u)^{p_L}$. Combining yields

$$
\Pr(\lambda_{\min}(K)\le u)
\le N^4 M_d(g)^{p_L+1}(900L^5u)^{p_L}.
$$

Choose $L=\lceil(\log N)^{1/4}\rceil$ as before. For $u\le2(\log N)^{-\sigma}$ the upper limit of the logarithm of the last bound divided by $\log N\log\log N$ is at most $3(3/2+5/4-\sigma)=33/4-3\sigma$. Consequently (2) with its improved constants, the signed normalization estimate (3) and the saturated-minor result all extend to $\sigma>11/4$. The upper bound $1/2592$ on $|m|$ and the stated thermal/source domains are still imposed.

More generally take any fixed even number of gluino source rows split into a fixed number of clusters with positive physical distances between different clusters. Each row is supported in its cluster, has fixed polynomial degree in each individual link, and has norm bounded by a fixed power of $N$. These conditions admit the local Wilson clover current factors and their physical normalization. If a cluster has an odd number of rows, every Wick pairing crosses from that cluster at least once. On $\lambda_{\min}(K)>|m|+b$, every inverse has norm at most $b^{-1}$; the contracted crossing inverse has the separated polynomial-approximation bound to any prescribed power. The fixed number of terms and remaining row norms cost only fixed powers of $N$. The complete unnormalized polynomial minor has single-link degree at most 24 plus the sum of the individual row degree bounds. The same absolute-minor probability and absorption prove that its normalized absolute integral decays faster than each inverse power of $N$ on the stated signed interval. Bounded gauge spectators multiply the estimate by their supremum norm. If every cluster has even fermion number, internal contractions can avoid every crossing, and this conclusion does not follow.

**A necessary condition for a nonzero reconstructed current.** Put the compact support of a smooth time smearing strictly inside $0<t<\ell/2$. Consider any fixed finite linear combination $S_N(f)$ of the covered odd current rows with coefficients bounded by a fixed power of $N$. The reflected rows have the same degree and norm bounds: conjugation, the fixed spin reflection matrix, reflection of the link paths, and ordering of odd variables only conjugate the coefficients, reverse orientations, or change fixed signs. The two support clusters have a positive physical separation for all sufficiently large $N$, also for the link reflection displaced by one lattice unit. For every $P>0$ the result above implies

$$
\big|\langle(\Theta S_N(f))S_N(f)\rangle_m\big|
\le C_{P,f}N^{-P}
$$

uniformly throughout the signed window. Here $\Theta$ denotes the physical antilinear Majorana reflection and the displayed product keeps its reflected order. If a proposed reflection-positive continuum reconstruction identifies this limit on a subsequence with the norm squared of the state $S(f)\Omega$ created from its cyclic vector, then $S(f)\Omega=0$. In particular a current with a nonzero such state for one covered smearing cannot arise from these rows along that subsequence. This statement is at fixed physical period. It leaves open the critical bare mass, more general renormalized representatives, and other limiting trajectories.
