# Independent review of the endpoint sign-part integral

Human operator Li Botao. Independent AI reviewer OpenAI Codex, scope_review. Original Wilson–Majorana B08.3, issue 149, scientific input `6e6b8a885167a7d4005d531344b4b8f713c34380`. I checked the [two-history proof](../absolute_weight.md) against the prescribed point probe, original Wilson measure and thermal partition normalization. The two-star first-moment bound below is an additional reviewer calculation.

At either fixed mass $m=\pm1/2592$, let $K$ be the real symmetrized original numerator or determinant kernel, with its two raw Berezin coefficients. Use $V=N^4$, the lattice volume, and $\beta=4\log N$ on multiples of three with $N\ge36$. The signs denote $K_+=\max(K,0)$ and $K_-=\max(-K,0)$. All integrals below use two independent histories with the original unnormalized Wilson weights unless otherwise stated.

**Exact orbit comparison.** Acting at the common point probe in either history by the four specified center transformations multiplies each of its 24 plaquette leaves by a nontrivial character of this four-element group. The other source is separated even for the shifted sink times. The complete fermion coefficient is center invariant by the adjoint representation, including for a singular Wilson operator. Thus the sum of $K$ over either star is zero for each fixed point of the other. Of the sixteen ordered pairs of star transformations four coincide and the other twelve reverse exactly sixteen incident plaquettes. This gives oscillation at most $32\beta$ in either log density.

Condition on the two orbits. For $i=1,2$ let $w_i$ be the Wilson weights on the four configurations in history $i$, with extrema $a_i$ and $b_i$. Set $c_i=2a_i b_i/(a_i+b_i)$. Then $|w_i-c_i|/w_i\le(b_i-a_i)/(b_i+a_i)\le\tanh(16\beta)$. The two vanishing marginal sums give the exact identity

$$
 \sum_{\substack{z_1,z_2\\\mathrm{star\ transformations}}} w_1w_2K
 =
 \sum_{\substack{z_1,z_2\\\mathrm{star\ transformations}}}(w_1-c_1)(w_2-c_2)K .
$$

Taking absolute values and averaging over the two orbits yields

$$
 \left|\int K\right|\le\tanh^2(16\beta)\int|K|,
 \qquad
 \int K_\pm\ge\frac{1-\tanh^2(16\beta)}{2}\int|K|
 =\frac{2N^{128}}{(1+N^{128})^2}\int|K| .
$$

**Point evaluation.** In either history each term is linear in that history's signed two-gluino coefficient. A single-link hopping exponential has cross rank six, with two copies of the same adjoint rotation. The exterior powers of either copy have entries of fundamental angular degree at most two. Each clover leaf uses the varied link at most once. Degree six therefore covers the complete kernel for every fixed exterior configuration, also on odd periods. The [degree calculation](angular_variance.md) gives the separated refinement. In the [weighted one-link inequality](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2144f6f88e5c2a404dcf7083e29d1a7f72432c86/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/finite_inertia/ward_residues/patch_moments.md), the shifted degree-fourteen Legendre sum is exactly $928200$. The Haar Jacobian in $x=\tan(\theta/2)$ is $16x^2/[\pi(1+x^2)^3]$. Favorable axes occupy at least one half of the direction sphere, and the radius $h=1/\sqrt{6+8\beta}$ gives exactly $e^{3/2}$ for the exponential cost. Iteration applies the inequality pointwise in the remaining links before integrating the link just released. It requires no degree bound for a partially integrated absolute value.

Gauge fixing uses a spanning tree in each of the two four-tori. Conditional on tree links the other links undergo fixed Haar-preserving endpoint multiplications, so all $6V+2$ chord links remain independent. All terms including the sink sum and spin contractions are gauge invariant. The [magnetic and electric witness](endpoint_parts.md) has logarithmic weighted absolute value at least $-C V$ for a constant $C$ independent of $N$. The angular costs have logarithm $(6V+2)[\tfrac32\log(6+8\beta)+O(1)]$. Together with the orbit comparison this gives

$$
 \log\int K_\pm\ge -9V\log\beta-O(V).
$$

**Upper bound and physical normalization.** With the temporal links fixed, the retained $3N^3$ chains use disjoint spatial variables. The last spatial link of each chain enters once in its last plaquette, multiplied by fixed group elements on the left and right, up to Haar-preserving inversion. Its integral is the one-plaquette Haar mass. Induction removes $3(N-1)N^3$ faces per history. By $\sin^2\theta\le\theta^2$ and $1-\cos\theta\ge2\theta^2/\pi^2$ on $[0,\pi]$, each such factor is at most $C\beta^{-3/2}$. The [uniform cofactor estimate](endpoint_parts.md) costs $O(V)$ in the logarithm. For the pure gauge partition $Z_{\rm g}$ this gives

$$
 \log\int K_\pm\le 2\log Z_{\rm g}+O(V)
 \le-9V\log\beta+9N^3\log\beta+O(V).
$$

Since $N^3\log\beta=o(V)$ and $\log\beta=\log\log N+\log4$, the lower and upper inequalities establish the asserted limit $-9$. The same upper bound on $Z_{\rm g}^2$ combined with the proved lower bound on either sign part gives $\log[(\int K_\pm)/Z_{\rm g}^2]\ge-CV$. The upper comparison is already explicit. The exact thermal transfer lower bound $Z_N\ge(1+m)^{6V}Z_{\rm g}$ holds through the negative endpoint and the absolute Pfaffian gives $Z_N\le13^{6V}Z_{\rm g}$. Thus $|\log[(\int K_\pm)/Z_N^2]|\le CV$ with a possibly larger constant. [Physical normalization, equation (12)](../../b08_numerator_conditioning/mass/sources/original_ward_running_domains.md)

**Action carried by each sign part.** Write $S$ for the sum of the two original Wilson actions divided by four. With $h_p=\operatorname{tr}_{\mathbf2}(U_p)/2$ the normalized plaquette trace in its own history, this is

$$
 S=\sum_{\substack{p\\\mathrm{plaquettes\ in\ both\ histories}}}(1-h_p).
$$

For one fixed choice of endpoint, kernel and sign, let $I(b)=\int K_\pm e^{-bS}\,dH$, where $dH$ is product probability Haar. Only the Wilson weight is tilted from $\beta$ to $b$; all coefficients of the original kernel remain at their physical values. Let $\mathbb P_\beta$ have density $K_\pm e^{-\beta S}/I(\beta)$.

There is a fixed $A\ge1$ such that for each fixed $k>1$ and all sufficiently large admissible $N$, uniformly on $\beta/2\le b\le k\beta$,

$$
 |\log I(b)+9V\log b|\le A V .
$$

Indeed the lower estimate above costs $(9V+3)\log(6+8b)$, the constant prefactors to power $6V+2$, the two witness Pfaffians, the witness signal, the witness action at most $b(2\pi^2+\pi^2 N/512)$ and the orbit cost at most $32b+\log2$. For $b\ge1$, $\log(6+8b)-\log b\le\log14$. On the upper side the omitted time cut costs $9N^3\log b$ in addition to fixed $O(V)$ factors. The terms $k\beta(1+N)$ and $N^3\log(k\beta)$ are $o(V)$ for each fixed $k$. Hence $A$ is independent of $k$; the threshold in $N$ may depend on $k$. Take the maximum $A$ for the two endpoints, two kernels and two signs.

Set $k=\exp[(2A+2)/9]$, $c=1/(k-1)$ and $C=2(9\log2+2A+1)$. Multiplying the density on each tail by the appropriate exponential of $S$ gives

$$
 \begin{aligned}
 \mathbb P_\beta(S\ge CV/\beta)
 &\le e^{-CV/2}\frac{I(\beta/2)}{I(\beta)}
 \le e^{(-C/2+9\log 2+2A)V}=e^{-V},\\
 \mathbb P_\beta(S\le cV/\beta)
 &\le e^{(k-1)cV}\frac{I(k\beta)}{I(\beta)}
 \le e^{((k-1)c-9\log k+2A)V}=e^{-V}.
 \end{aligned}
$$

Thus $cV/\beta\le S\le CV/\beta$ with probability at least $1-2e^{-V}$ in each original normalized sign part for every sufficiently large admitted period. In particular any family confined to $S=o(V/\beta)$ has mass at most $e^{-V}$ in each; this includes configurations with nontrivial plaquettes on a fixed number of time sheets and all other plaquettes flat. [Original Wilson action, equation (1)](../../../../stage30_20261124/wilson/ward/current_and_ward.md)

**Independent sampling with the temporal plaquette weight.** For one history retain the $r=3(N-1)N^3$ temporal plaquettes in the upper bound. Write $q$ for their common single-plaquette Haar mass. Draw all temporal links and all spatial links on time zero independently from normalized Haar. For each spatial bond, let $L$ and $L'$ be its links on successive time slices and $A,B$ the forward temporal links at its initial and final spatial vertices. With the plaquette orientation $P=A L'B^{-1}L^{-1}$, sample $P$ with density $e^{-\beta(1-\operatorname{tr}_{\mathbf2}P/2)}/q$ against Haar and set $L'=A^{-1}P L B$. Use independent plaquette draws for every bond and every step from time zero through time $N-2$. Conditional on past slices and on the temporal links, the update is a left and right Haar translation. Its law therefore has product-Haar density equal to the retained Wilson factors divided by $q^r$. Across the omitted last time cut the next spatial link equals its sampled value at time zero by periodicity. The corresponding plaquette weight enters in reweighting. The original antiperiodic temporal hopping sign remains in $K$.

For a single plaquette, $z=1-\operatorname{tr}_{\mathbf2}P/2$ under Haar has density $2\sqrt{z(2-z)}/\pi$ on $[0,2]$ and uniform independent quaternion axis. Draw $z$ from the gamma law with shape $3/2$ and rate $\beta$ and accept with probability $\sqrt{\max(0,1-z/2)}$. Its accepted density is proportional to $e^{-\beta z}\sqrt{z(2-z)}$ on $[0,2]$. The acceptance function is at least $1-z/2$ on the full proposal domain. Its expectation is therefore at least $1-3/(4\beta)>0$ for all the prescribed cutoffs. Sampling a uniform axis completes the exact probability law.

Draw two independent histories this way. Let $X_\pm$ be $K_\pm$ times the product of all omitted plaquette weights in both histories, including the spatial plaquettes and both final time cuts. Its proposal mean is $I(\beta)/q^{2r}$ for the chosen sign. The earlier bounds give $0\le X_\pm\le M=2^{27}N^6 13^{12V-2}$. For an explicit lower bound $m_0$ on its mean, divide the displayed weighted witness lower bound in [the main proof](../absolute_weight.md) by the product of the one-link evaluation constant to power $6V+2$, the sign-orbit loss $1+e^{32\beta}$, and $q^{2r}$. In particular $I(\beta)\ge e^{-9V\log\beta-O(V)}$ and $q^{2r}\le \exp[-9(V-N^3)\log\beta+O(V)]$ imply $\mathbb E X_\pm\ge e^{-CV}$ with a cutoff-independent $C$. The same estimate holds for the explicit $m_0$, since its stated witness obeys the logarithmic lower bound used in that calculation. Finite smaller admitted periods can be included by enlarging $C$ using their strictly positive witness values.

For the mean $\overline X_\pm$ of $n$ independent proposal pairs, $X_\pm^2\le M X_\pm$ gives

$$
 \frac{\mathbb E[(\overline X_\pm-\mathbb E X_\pm)^2]}{(\mathbb E X_\pm)^2}
 \le\frac{M}{n\,\mathbb E X_\pm}\le\frac{M}{n m_0}.
$$

Thus $n=\lceil M/(m_0\varepsilon^2)\rceil\le\lceil e^{C'V}/\varepsilon^2\rceil$ independent pairs suffice for relative root mean square error $\varepsilon$, for a fixed constant $C'$. For the signed difference take $X=X_+-X_-$ on the same pair and $\mu=\mathbb E(X_++X_-)=q^{-2r}\int |K|e^{-\beta S}dH$. Then $\operatorname{Var}(X)\le M\mu$ and $|X-\mathbb E X|\le2M$. The ordinary two-sided Bernstein bound for independent averages gives

$$
 \Pr(|\overline X-\mathbb E X|\ge\varepsilon\mu)
 \le 2\exp\!\left[-\frac{n\varepsilon^2\mu}{2M(1+2\varepsilon/3)}\right].
$$

Multiplying the signed estimator and its error by $q^{2r}$ restores the original unnormalized physical integral. The guaranteed error is measured against the absolute integral. These are upper bounds on sufficient sample counts; every sample still requires evaluating the complete two-history signed Majorana observable.

These bounds leave the orientation of the integrated physical numerator and the admissibility of its crossing open. I recommend zero additional Map 1.5.0 credit.
