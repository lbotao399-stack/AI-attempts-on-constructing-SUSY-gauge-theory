# Recovering the signed physical Ward fit from shorter separations

Issue 149, Wilson–Majorana B08.3, Li Botao (human operator), OpenAI Codex (calculation). Input `59fe687ba2e730bd4742da2fcfe4ff9501881384`. Take the two original temporal-spin Gram matrices $G_\sigma(u)$ of the electric and magnetic clovers, divided by the original thermal vacuum $Z_N$, on the same side-$N$ torus for every time $u$. Keep the original fit at $t=N/3$, its two neighbors, and $\beta=4\log N/K$ with one fixed $K>0$. The formulas below give signed approximants to both $P/Z_N^2$ and $\widehat\delta/Z_N^2$ using only separations $3,\ldots,3+d$. They require full matrix moments on that torus. [Thermal Gram and projection][gram] · [Signed fit identities][fit]

**Finite matrix bound.** Put $v=\lfloor N/2\rfloor-2$, $b=v-3$, $k=u-3$ for $u=t-1,t,t+1$, and take $0\le d<k<b$. Use $M=\log(2593/2592)$ at $m=1/2592$ and $M=0$ for the running-mass estimate below. Denote $e^{M(s-3)}G_\sigma(s)$ by $H_s$ within each spin projection. In an arbitrary unit source direction the positive transfer measure at lag three has moments $H_{3+j}$ in the variable $x=e^{M-E}$, where $E$ is the signed transfer energy. This holds for both thermal orientations. All equations for $H$ before choosing a direction are in Hermitian quadratic-form order.

Let $T_j$ be the ordinary Chebyshev polynomial with $T_j(\cos\theta)=\cos(j\theta)$. Expanding $\cos^{2k}(\theta/2)$ in the exponentials of $\theta$ gives the polynomial identity
$$
 x^k=\sum_{\substack{0\le j\le k\\\mathrm{Chebyshev\ degrees}}} a_{k,j}T_j(2x-1),\qquad
 a_{k,j}=(2-\mathbf1_{j=0})4^{-k}{2k\choose k-j}.
$$
Retain the degrees through $d$. Evaluate the resulting polynomial on the short moments by replacing each $x^i$ by $H_{3+i}$, and denote the resulting matrix by $\widetilde H_u$. Define the ordinary binomial tail $A=\sum_{\substack{d<j\le k\\\mathrm{Chebyshev\ degrees}}}a_{k,j}$ and the ratio $B=a_{k,d+1}/a_{b,d+1}$. Then exactly
$$
 -A H_3\ \preceq\ H_u-\widetilde H_u\ \preceq\ A H_3+B H_v.                 \tag{1}
$$
For $0\le x\le1$ each omitted Chebyshev value has modulus at most one. For $x\ge1$ every value is nonnegative. The ratio $a_{k,j}/a_{b,j}$ decreases with $j$ since its consecutive quotient is $(k-j)(b+j+1)/[(k+j+1)(b-j)]<1$ for $j<k<b$. Thus on $x\ge1$ the omitted terms are bounded above by $B x^b$. Integrate these pointwise inequalities in each direction. Only an upper bound for $H_v$ is required to use (1).

For $s\ge1$, the successive factors of $4^{-k}{2k\choose k-s}$ relative to its central value are $(k-s+1)/(k+s)$. Their logarithms are $-2\operatorname{artanh}[(s-1/2)/(k+1/2)]$. The derivative of $\operatorname{artanh}$ is at least one on $[0,1)$. Summing $2(s-1/2)$ from one through $j$ gives $j^2$. The central probability for $b$ is at least $1/(2b+1)$ as the largest of $2b+1$ probabilities. Hence
$$
 A\le 2k\exp[-(d+1)^2/(k+1/2)],\qquad
 B\le (2b+1)\exp\!\left[-(d+1)^2\left(\frac1{k+1/2}-\frac1{b+1/2}\right)\right].  \tag{2}
$$
For data with operator-norm error at most $\epsilon$ in each scaled short matrix, the error in $\widetilde H_u$ increases by at most $6^d\epsilon$. Indeed the roots of $T_j(2x-1)$ lie in $(0,1)$ for $j>0$, so its monomial coefficient absolute sum equals $|T_j(-3)|=T_j(3)\le(3+\sqrt8)^j$. The nonnegative $a_{k,j}$ sum to one. Both (1) and the precision bound are finite-cutoff statements. [Exact rational coefficient and two-history replay](check_physical_cut_short_moments.py)

**Positive endpoint.** For fixed $0<p<1/72$ set $\ell=\lfloor\beta^p\rfloor$ and $d=\lceil3N/\sqrt\ell\rceil$. Eventually $d<t-4$ and $d/N\to0$. At earlier cutoffs one may use the exact expansion through $k$ for each required $u$. The massive sheet inverse and the mean-square norms of the two spatially normalized clovers bound $\|G_\sigma(s)\|\le C_m g^2 e^{-Ms}$ at $s=3,v,t,t\pm1$, with $g^2=4/\beta$. Thus (1)–(2) give upper log error rate $-9$ at speed $N/\ell$ in units $g^2e^{-Mu}$, for each of the three original matrices in each spin. Indeed $N/(k+1/2)\to3$ and $N/(b+1/2)\to2$. [Massive sheet and clover bounds](positive_mass_temporal_spin_bound.md) · [Sheet inverse at separated lags][spin]

Undo the displayed scale at each lag before taking the centered differences. Evaluate the two original independent-history fitting products with these matrices. Each row or centered row has size at most $C_mg^2 e^{-Mt}$. Telescoping the two factors in each product costs this scale times the row error plus its square. For $\lambda$ the smaller least Gram eigenvalue at $t$, the physical floor is $c_mg^2\ell^{-6}e^{-Mt}160^{-(t-\ell)/\ell}$. Consequently
$$
 \limsup_{\substack{N\to\infty\\3\mid N}}\frac{\ell}{N}
 \log\frac{|P-\widetilde P|+|\widehat\delta-\widetilde\delta|}
                 {Z_N^2\lambda^2}
 \ \le\ -9+\frac23\log160 < -5 .                                       \tag{3}
$$
Here the tildes are the raw products with original vacuum factors restored. The proof retains the off-diagonal electric–magnetic entries and the sign of each centered difference. The input precision needed for a sign certificate follows from (1) and the $6^d$ bound. Existing fixed-lag convergence by itself supplies no such precision. [Least eigenvalue at the prescribed cut](positive_mass_curl_entropy.md)

**Running masses.** At $m=\pm12/(25\beta)$ take $M=0$ and $d=\lceil N/\beta^{1/3}\rceil$. For all sufficiently large compatible $N$ the original one-row cofactor bound in signed vacuum units is $C\beta$ for every separated lag, by the all-period strict angular estimate. The clover spin projections and both normalized spatial sums have bounded source norm product. In particular (1) requires only $\|G_\sigma(3)\|+\|G_\sigma(v)\|\le C\beta$ here. The transfer representation for the integrated matrix still has a positive measure even at the negative bare mass. Equations (1)–(2) and the same bilinear telescoping give
$$
 \limsup_{\substack{N\to\infty\\3\mid N}}\frac{\beta^{2/3}}{N}
 \log\frac{|P-\widetilde P|+|\widehat\delta-\widetilde\delta|}{Z_N^2}
 \le -1 .                                                              \tag{4}
$$
This is smaller than $e^{-aN/\beta}$ for every fixed $a>0$. On the compatible even strict-subpole refinements the original projected least Gram has $\log\lambda=o(N)$ uniformly on $-h/\beta\le m\le0$ for fixed $0<h<b_{\rm pole}$. There one can also choose a common $d=o(N)$ giving error $o(\lambda^2)$ in physical vacuum units: choose $d^2/N$ growing faster than $1+\log N+\sup_m|\log\lambda|$, with $d/N\to0$. The explicit degree in (4) gives the stated absolute error without requiring a rate for that floor. [Original signed cofactor bound](observed_temporal_ward_signs.md) · [Subpole physical floor][gram]

**The entire mass search and its derivatives.** Keep the scale $M=0$ on the whole cap $|m|\le1/2592$. In (1) now take $v=N-3$ and $b=N-6$. The original undamped two-order mass, summed over the four outputs per unit spatial volume, is bounded by $C g^2$ for each complex unit plane direction, uniformly on the cap. Retaining just one temporal spin reduces this positive sum. For each ratio $R$ of transfer eigenvalues and $0\le s\le N$, $R^s\le1+R^N$. Multiplying by the exact input thermal weight makes the right side the sum of the two orders. Thus $\|G_\sigma(s)\|\le Cg^2$ at every separated lag, uniformly even at $s=N-3$. In particular no long-lag measurements are needed. Now $N/(k+1/2)\to3$ and $N/(b+1/2)\to1$. With the same $d=\lceil N/\beta^{1/3}\rceil$, (1) and bilinear telescoping improve the right side of (4) to $-2$, uniformly on the entire mass cap. [Total two-order bound and the two spin projections][band]

At fixed $N,\beta$, the approximation has the same coefficients for every mass. For either raw fitting error $Q=P-\widetilde P$ or $Q=\widehat\delta-\widetilde\delta$, cancellation of the *same* $Z_N^2$ as in the exact rows leaves a polynomial in $m$ of degree at most $12N^4$. Each bare row is an integrated Pfaffian cofactor with mass-independent clover factors; each summand in the fit uses two independently integrated rows. $Z_N$ is a polynomial of degree at most $6N^4$ with $0\le\partial_m\log Z_N\le6N^4/(1+m)$ on the real cap by the original thermal transfer comparison. [Thermal mass derivative][vacuum]

At any real $m_0$ in the cap, take an interval of length $N^{-4}$ inside the cap having $m_0$ as an endpoint. On it $Z_N/Z_N(m_0)\le\exp(6/(1-1/2592))$. Iterating the real polynomial Markov inequality on that interval gives $\sup |Q^{(j)}|\le(288N^{12})^j\sup|Q|$; the same bound applies to $Z_N$. Taylor expansion at $m_0$ bounds $|Q(z)|$ by $e^{288c}\sup |Q|$ for $|z-m_0|\le cN^{-12}$. On the same disk $|Z_N(z)-Z_N(m_0)|\le(e^{288c}-1)\exp(6/(1-1/2592)) Z_N(m_0)$. Fix $c>0$ so the last factor is less than $1/2$. The disk is then free of vacuum zeros. Cauchy's inequality for $Q/Z_N^2$ costs only $j!(N^{12}/c)^j$ times the uniform real error, up to a constant. For every sequence of orders $j\ge0$ with $j\log N=o(N/\beta^{2/3})$, this proves
$$
 \limsup_{\substack{N\to\infty\\3\mid N}}\frac{\beta^{2/3}}{N}
 \log\sup_{|m|\le1/2592}\left|\partial_m^j(Q/Z_N^2)\right|\le-2 .       \tag{5}
$$
These are derivatives at fixed bare coupling. A fixed-output coupling graph would also require its coupling response. For use in (1), the exact rational implementation accepts this second comparison horizon as well as the near-midpoint one.

**October integration.** Each short moment has the same physical vacuum and bare action as the long-lag fit. For each independent history, multiply the undivided short rows by their polynomial coefficients and push the sum and the vacuum through the original normalized October kernels. At any compatible depth the integrals agree with the bare integrals by the [recovered marked push identity](../../october/OctoberMarkedPushIntegral.lean) with final mark one, iterated separately on the two histories. This equality also applies at bare fields with singular fermion matrix by using the polynomial cofactors before integration. The positive spectral measure used in (1) is that of the unrestricted thermal integral. The signs of the unrestricted short-moment combinations at the required masses remain open.

[gram]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_projected_spectrum.md
[fit]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_spin_derivatives.md

[band]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/full_current_fixed_band.md#relative-time-differences-on-the-physical-cut
[vacuum]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_actual_tuning_20261128/inputs/physical_mass_convexity.md
