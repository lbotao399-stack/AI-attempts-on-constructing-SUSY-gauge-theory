# Exact leading volume rate of both sign parts

Li Botao, human operator. OpenAI Codex, calculation for issue 149; input `6e6b8a885167a7d4005d531344b4b8f713c34380`. Write $V=N^4$ for the lattice volume. At either endpoint $m=\pm1/2592$ on $3\mid N$, $N\ge36$, $\beta=4\log N$, take $K$ to be the symmetrized two-history integrand of the original Ward numerator $P$ or determinant $\widehat\delta$. Its two oriented Berezin factors are included. Denote the two original unnormalized pure Wilson weights together by $w$ and product probability Haar by $dH$. For $K_+=\max(K,0)$ and $K_-=\max(-K,0)$,
$$
 \lim_{\substack{N\to\infty\\3\mid N}}
 \frac{\log\int K_\pm w\,dH}{N^4\log\log N}=-9 .
$$
With $Z_N$ the actual signed thermal partition there is a constant $C$ independent of $N$ such that, at both endpoints and for both kernels,
$$
 e^{-C N^4}\ \le\ Z_N^{-2}\int K_\pm w\,dH\ \le\ e^{C N^4}.
$$

## Relative weight of the two signs

On the eight links incident to the first point probe assign the same center sign to both bonds of each coordinate axis. Use the four sign vectors $(+,+,+,+),(+,+,-,-),(+,-,+,-),(+,-,-,+)$. The four columns are mutually orthogonal. Each oriented probe leaf contains two distinct axes, so its average over this group vanishes. Every other factor in that history is invariant under the flips, except the sum of the probe leaves itself. In particular every clover-stripped signed Berezin minor is invariant under each individual center flip, including on the singular strata. The other history stays fixed. Both orders in the symmetrization remain linear in a complete row of the first history. Hence the uniform orbit mean of $K$ vanishes pointwise. The uniform orbit sums of $K_+$ and $K_-$ are equal.

Any two distinct elements differ on two axes. Precisely 16 of the 24 faces through the probe change sign, and each normalized plaquette trace lies in $[-1,1]$. The maximum-to-minimum ratio of the original positive Wilson weight on this orbit is at most $e^{32\beta}$. Thus each weighted sign sum is at least $1/(1+e^{32\beta})$ times the weighted absolute sum. Haar invariance gives the actual finite-mass first-moment bounds
$$
 \int K_\pm w\,dH\ \ge\ \frac{1}{1+N^{128}}\int |K|w\,dH,
 \qquad
 \left|\int Kw\,dH\right|\le\frac{N^{128}-1}{N^{128}+1}\int|K|w\,dH.
$$
The orbit argument also holds at any real bare mass at the prescribed coupling.

The two probe stars can be used together. On the product of their four-element sign groups the uniform sum of $K$ in either variable vanishes with the other held fixed. Let $a_i,b_i$ be the least and greatest Wilson weights on the orbit of history $i$, and subtract $2a_i b_i/(a_i+b_i)$ from its weight. Expanding the product of the two subtractions preserves the orbit sum of $w K$, by both zero-marginal identities. The absolute ratio of each centered weight to the original is at most $(b_i-a_i)/(b_i+a_i)$. This gives the stronger relative bounds
$$
 \frac{|\int Kw\,dH|}{\int|K|w\,dH}\le\tanh^2(16\beta),\qquad
 \frac{\int K_\pm w\,dH}{\int|K|w\,dH}\ge\frac{2N^{128}}{(1+N^{128})^2}
$$
whenever the denominator is positive. The Cartan witnesses prove positivity at the two endpoints.

## Lower bound from a single physical configuration

As a function of one link on its fundamental quaternion circles, each signed complementary Pfaffian has degree at most four. A single link can occur in at most one of the two separated clovers, adding at most one to this degree. For an arbitrary link the conservative degree-six estimate suffices. For fixed exterior links and any value $U_*$ of the varied link the weighted point-evaluation inequality gives
$$
 w(U_*)|K(U_*)|\le
 \frac{\pi\,928200\,e^{3/2}}8(6+8\beta)^{3/2}
 \int w(U)|K(U)|\,dH(U).
$$
Indeed along at least half the radial axes the Wilson density ratio is at least $\exp[-6\beta(1-\cos\theta)]$. For $x=\tan(\theta/2)$, multiplying the degree-six trigonometric polynomial by $(1+x^2)^6$ gives an ordinary polynomial of degree at most twelve. Apply the degree-fourteen endpoint derivative bound to $x^2$ times this polynomial on $[0,h]$, keeping the radial Haar Jacobian $16x^2/[\pi(1+x^2)^3]$. Taking $h^2=3/[2(9+12\beta)]$ gives the displayed factor. Linearity before taking the absolute value permits its application to the complete signed integrand. The [one-link proof and constants](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2144f6f88e5c2a404dcf7083e29d1a7f72432c86/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/finite_inertia/ward_residues/patch_moments.md) apply on odd as well as even periods here: each affected plaquette contains its chosen link once and the local Grassmann degree uses only the two distinct endpoints.

Fix a rooted spanning tree independently in each history to the tree-link values of the quantized magnetic and pulsed electric witnesses. Successive Haar changes of variables at the vertices preserve the other links' product Haar measure. The full contracted kernel and the Wilson action are gauge invariant. Iterating the one-link inequality on the $6V+2$ remaining links lower-bounds $\int|K|w\,dH$ by its value at that witness divided by the displayed factor to the power $6V+2$. The [witness bounds](reviews/endpoint_parts.md) give there
$$
 w|K|\ge
 \frac{e^{-4N/2591}}{2^{18}N^6}
 (3/8)^{12V}
 \exp[-\beta(2\pi^2+\pi^2 N/512)].
$$
This proof uses the ordinary point probe even after tree fixing. Apply the sign-group inequality on the original full Haar integral. Since $\log(6+8\beta)=\log\log N+O(1)$, each sign part has logarithm at least $-9V\log\log N-O(V)$.

## Upper bound from the original temporal plaquettes

Every raw kernel satisfies $|K|\le2^{27}N^6 13^{12V-2}$ by the complementary Pfaffian norm bound. Let $Z_{\rm g}$ denote the pure Wilson partition. Discard the factors from spatial plaquettes and the temporal plaquettes on the last time cut; all discarded factors are at most one. Hold all temporal bonds fixed. At each spatial position and in each of the three spatial directions the surviving temporal faces form a chain connecting the $N$ corresponding spatial links. Integration from the end of the chain gives the same single-plaquette Haar mass for each of the $N-1$ faces. Multiplying over the $3N^3$ chains gives
$$
 Z_{\rm g}\le
 \left(\frac2\pi\int_0^\pi\sin^2\theta\,
                  e^{-\beta(1-\cos\theta)}\,d\theta\right)^{3(N-1)N^3}
 \le (C\beta^{-3/2})^{3(N-1)N^3}.
$$
The last inequality follows from $\sin^2\theta\le\theta^2$ and $1-\cos\theta\ge2\theta^2/\pi^2$. Hence each sign part is at most $2^{27}N^6 13^{12V-2} Z_{\rm g}^2$. Its logarithm is at most $-9V\log\log N+O(V)$. This proves the limit. In particular dividing the sign-part lower bound by this upper bound on $Z_{\rm g}^2$ costs at most $e^{CV}$: the unpaired $N^3\log\log N$ term is $o(V)$.

Finally $(1+m)^{6V}Z_{\rm g}\le Z_N\le13^{6V}Z_{\rm g}$. The lower bound uses the original positive thermal transfer even at negative endpoint mass; the upper bound uses the absolute vacuum Pfaffian. Substitution gives the stated physical normalization. The sign parts have the same leading exponent. Determining which part is larger at each endpoint and proving admissibility at a crossing remain open. [Original partition comparison, equation (12)](../b08_numerator_conditioning/mass/sources/original_ward_running_domains.md) · [Distinct review](reviews/absolute_weight.md)


The tilt in the [review](reviews/absolute_weight.md) gives a common energy range in both sign sectors. Here $S$ is the total plaquette price over the two histories. For fixed positive constants $c,C$ and all sufficiently large admitted $N$, the probabilities obtained by normalizing $K_+w$ or $K_-w$ both satisfy
$$
 \Pr\{cV/\beta\le S\le CV/\beta\}\ge 1-2e^{-V}.
$$
The matching upper and lower logarithmic bounds have an $O(V)$ error with the same constant under each fixed multiplicative change of the coupling, once $N$ exceeds its corresponding threshold. An exponential tilt to half the coupling bounds the upper tail. Tilting to a sufficiently large fixed multiple bounds the lower tail. Thus configurations supported on a fixed number of nontrivial time layers carry an exponentially small share of either sign part. The relative weight of the two signs within the common energy range remains to be determined.

## Independent samples of the original sign-part integrals

Retain the same temporal chains as in the partition upper bound. Draw the temporal links and the initial spatial slice independently with probability Haar. For each subsequent spatial link draw the corresponding retained $0i$ plaquette with density $e^{-\beta(1-w_p)}/q$, where $w_p$ is its half trace and $q$ the one-plaquette integral above. Solve the based plaquette equation for the next link in its actual multiplication order. Left and right invariance give unit Haar Jacobian. Thus the resulting independent-field proposal has precisely the retained weight divided by $q^{3(N-1)N^3}$. Two independent copies supply the two histories. Multiply $K_\pm$ by the omitted Wilson factors in both histories. Its proposal expectation is the original sign part divided by $q^{6(N-1)N^3}$, a common positive factor for both signs.

The same estimates above put each such expectation between $e^{-CV}$ and $e^{CV}$. The sample itself is nonnegative and at most $e^{CV}$. For $n$ independent samples the relative mean squared error of either sample average is therefore at most $e^{C'V}/n$. Subtracting the two estimates measures the signed numerator in units of its original absolute first moment. A sign certificate still requires resolving its margin, including arithmetic uncertainty. The finite-dimensional sampling identity, the variance estimate, and the [distinct review](reviews/absolute_weight.md) retain every original Pfaffian and separated source. [SU(2) proposal implementation](temporal_proposal.py) · [Finite tests](verify_proposal.py)
