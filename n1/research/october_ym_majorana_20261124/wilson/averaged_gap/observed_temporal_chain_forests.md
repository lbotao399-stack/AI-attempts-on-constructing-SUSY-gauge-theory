# Prescribed spatial links between all temporal cycles at the physical Ward cut

Issue 149, original Wilson–Majorana B08. Prescribe every temporal output link at a viable October depth with side $n=N/L$ and last noise stiffness $z\le C\beta$, and any collection of spatial output links. All fine fields are integrated. Contract each temporal cycle to its spatial site. The prescribed spatial links form a multigraph on the $k=n^3$ sites, retaining their multiplicities. Choose a spanning forest with $s$ edges; let $r$ be the number of other edges, including loops. These are the cycle rank and forest size of this spatial graph alone. Isolated sites remain present.

**Density at every prescription.** On temporal chain $i$ mark the distinct attachment sites of its chosen forest edges. Between consecutive marks choose a longest oriented segment, of length $l_i$; if there are zero or one distinct marks use the whole cycle with one root. With $d_i$ the degree of the spatial site in the forest,
$$
 l_i\ge n/\max(1,d_i),\qquad d_i\le6,\qquad \sum_i d_i=2s .
$$
The degree bound uses the six spatial neighbors and the exclusion of parallel edges from a forest. Suppress the interior of each chosen segment. Deleting its ordered product from the reduced graph opens that temporal cycle into a tree. The remaining temporal trees are joined by exactly the chosen spatial forest edges, so the whole remainder is a forest. The $r$ extra raw spatial noises are bounded first, before suppressing any vertex they might touch.

For every nonnegative gauge-invariant fine mark, the integral with the prescribed outputs lies between $a$ and $b$ times its unrestricted integral. Here $a$ is the product of the minima, and $b$ the product of the maxima, of the $r$ single-bond densities $K_z$ and the $k$ path densities $K_z^{*l_i}$. Indeed the single-bond comparison holds at fixed prior fields and fixed shared final tags. Inside the reduced graph, gauge rotations at the suppressed vertices preserve the marked law and remove every raw coordinate there except the ordered path product. The pushed Haar prior on each product is Haar. At the same fixed fields and tags the disjoint path noises are independent central convolutions translated by their predicted products. After bounding those factors, every retained link is on the remaining forest, whose marked raw marginal is constant by site-gauge transitivity. Continuity gives the comparison at every assignment. The [twisted bridge inequality (2)](observed_temporal_holonomies.md) gives
$$
 \log(b/a)\le 2zr+\frac{\pi^2z}{2}\sum_i l_i^{-1}
 \le 2zr+\frac{\pi^2z}{2n}(n^3+2s)
 \le 2zr+\frac{3\pi^2}{2}zn^2 .                                      \tag{1}
$$
All comparisons hold for every gauge-invariant nonnegative spectator, so the marginal change on invariant fine variables has a density between these same constants. In a two-history raw fitting polynomial $B$ let $M_B$ be its integrated absolute integrand. With $a_j,b_j$ for each graph, midpoint centering of that product density gives
$$
 \left|\frac{2B(T_1,T_2)}{b_1b_2+a_1a_2}-B\right|
 \le \tanh\!\left[\tfrac12\log\frac{b_1b_2}{a_1a_2}\right] M_B .    \tag{2}
$$
Reciprocation gives the reverse comparison using the observed absolute integral and reciprocal interval. Either strict relative margin in (2) transfers the sign. Each vacuum at positive mass remains positive.

**Actual signed windows with a spatial forest.** Take $r=0$. The same global temporal twist as in [the center calculation](observed_temporal_center_twist.md) acts on the final raw forest by a central sign on each edge. Choose site signs recursively on that forest to make every retained sign positive, and extend them to a periodic site gauge on the whole last lattice. This periodic central gauge lifts to the preceding levels by arbitrary extension at each embedded set of sites. The product of the global twist with this lifted gauge preserves every fine mark and tag mass in the cited calculation. On every removed segment the resulting sign product is $-I$: the complementary path in the same temporal cycle has only retained edges and the complete winding still has sign $-I$. The same argument applies to a whole cycle at a single root. Thus the retained bond likelihoods are fixed at every tag, whereas all removed predicted products change sign together.

Put $q_i=\exp[-l_i\operatorname{arsinh}(3/(2z))]$ for $z>0$. After pairing these histories, (4) of the center calculation on each removed segment shows that its product likelihood averaged over the two signs differs from one by at most $C'(\sum_i q_i)^2$ when the sum tends to zero. Indeed the two logarithms are opposite in their linear fundamental character sums, of size at most $4\sum_i q_i$, with errors at most $C'\sum_i q_i^2$. Integrating the positive remaining forest likelihood gives exactly the unrestricted absolute comparator. For two independent histories one sums their two error bounds. At $z=0$ all graph marginals are identically the unrestricted mass.

Consequently the two actual running-mass Ward signs on the subpole and all-period strips of the center calculation hold at each fixed noncontact triple, and on its common diagonal growing window, if $\sqrt\beta\sum_i q_i\to0$ on each graph. The fixed positive mass $m=1/2592$ has both signs and the limiting quotient $\sinh(\log(1+m))$ on $u\to\infty$, $u^4\log\beta=o(\beta^{1/12})$, if $u^4\sum_i q_i\to0$. The first quotient correction there also survives when $u^5\log\beta=o(\beta^{1/12})$ and $u^{9/2}\sum_i q_i\to0$. These follow from the respective absolute-to-signed ratios $O_{b,u}(\beta)$ and $O_m(u^8)$ in that calculation. Uniform sufficient conditions at $z\le C\beta$ and $n\ge d\beta\log\beta$ are $d>14C$ for the running signs and $d>37C/3$ for the whole positive-mass sign window, using $l_i\ge n/6$. For a spatial forest on one common time layer every $l_i=n$, giving $d>7C/3$ and $d>37C/18$ respectively. A spanning tree of all spatial sites on that layer is allowed.

**Restriction of the physical fitting polynomials at $t=N/3$.** At $m=1/2592$, impose the [midpoint curvature note's sheet events (4)](positive_mass_midpoint_curvature.md) in each fine history, for all chosen rooted spatial two-plaquette tests and all six orientation prices on all layers. Each event uses spatial averages and is gauge invariant. Under the positive unrestricted vacuum the probability of their union of failures is at most a fixed polynomial in $N$ times $\exp[-N^3\beta^{-1/12}]$. Denote by $\epsilon_j$ its probability in the $j$th prescribed positive vacuum. Applying (1) to the event and the vacuum separately gives
$$
 \log\epsilon_j\le -N^3\beta^{-1/12}
 +2z_jr_j+\tfrac32\pi^2z_j n_j^2+O(\log N).                         \tag{3}
$$
Since $n_j\le N$ and $\beta=4\log N/K$ at fixed $K>0$, $z_jn_j^2=o(N^3\beta^{-1/12})$ at every depth. Thus the error has upper logarithmic rate at most $-1$ at speed $N^3\beta^{-1/12}$ whenever $z_jr_j=o(N^3\beta^{-1/12})$. This includes arbitrary prescribed temporal links and any spatial forest, and includes the entire outgoing gauge field if $L/(N^{1/4}\beta^{13/48})\to\infty$, since $r_j\le3n_j^4$.

Use $B_T$ for either original two-history fitting polynomial divided by its own observed vacuum product and $B_{T,G}$ for the same polynomial divided by the observed vacuum product restricted to these events. For large $N$ in this range both restricted vacua are positive. The spatial point source and the summed sink have a fieldwise bound $C_m N^{3/2}e^{-M(t-1)}$ per row in the massive positive measure, $M=\log(1+m)$. Conditioning the two independent probability measures changes the expectation of either ordered difference by at most twice its supremum times $\epsilon_1+\epsilon_2$. With $\lambda$ the smaller of the two unrestricted least spin-plane Gram eigenvalues at $t$, the [relative Gram bound](positive_mass_ribbon_window.md) from the [entropy window](positive_mass_curl_entropy.md) has $\log(e^{-Mt}/\lambda)=O_m(N/l+\log N)$, $l=\lfloor\beta^p\rfloor$, $0<p<1/72$. Therefore
$$
 \limsup_{N\to\infty}\frac{\log(|B_{T,G}-B_T|/\lambda^2)}
                                  {N^3\beta^{-1/12}}\le-1 .          \tag{4}
$$
In particular (4) applies to each numerator and each determinant under its own observed positive divisions. If $\Delta$ bounds both absolute differences and $|\widehat\delta_T|>\Delta$, ordinary division gives
$$
 \left|\frac{P_{T,G}}{\widehat\delta_{T,G}}-\frac{P_T}{\widehat\delta_T}\right|
 \le \frac{\Delta(1+|P_T/\widehat\delta_T|)}
               {|\widehat\delta_T|-\Delta}.
$$
The physical determinant margin and the signs at $N/3$ remain open.
