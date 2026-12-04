# Signed clover transport on the spatial restriction at the fixed negative endpoint

Wilson–Majorana B08.3.3, [issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107), input [7e805648](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7e80564807241fbb305bed882a710ab1d81151fb). Take the [magnetic slice indicator](ward_exterior_clover_rank.md#a-positive-spatial-restriction-at-every-disjoint-clock) $B$ and let $Q=1-B$. On each of the 27 spatial site classes at least half the roots must pass the three-magnetic-clover test for $B=1$. The physical lattice has $N=3t\ge36$, spatial volume $N^3$, four-volume $V=N^4$ and $\beta=4\log N$. The fermion seam is antiperiodic. The November comparison passes positivity on eligible reflected tests through two limits. Here the restricted and original signed readings are compared at the same Wilson cutoff. [November SU(5), `Praise.lamp` and `Praise.matrix`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Praise.lean#L41-L72)

For any fixed $D,L>0$ there is a **single** threshold $\epsilon_{D,L}>0$ such that, throughout the full bare cap $|m|\le1/2592$, for all sufficiently large $N$,
$$
 \max_{\substack{0\le j\le L N^3/\log N\\\mathrm{mass\ derivative\ orders}}}
 \left|\partial_m^j(\mathcal O^B-\mathcal O)\right|\le e^{-DN^3}. \tag{1}
$$
Here $\mathcal O$ is either original Ward determinant in squared signed-vacuum units, or an entry of either physical spin Gram at any disjoint separation in signed-vacuum units. Its restricted version $\mathcal O^B$ uses the same marks, the restriction on every time slice, and its own signed partition. At derivative order zero (1) also holds for the entries of the two-history current Wronskian at every clock with both neighboring cuts disjoint. This includes the prescribed lower mass $-1/2592$ at fixed running coupling. The error is additive in physical vacuum units.

## Repeating an open marked block at the same spatial volume

Use the spatial gauge–Fock transfer $T=A^{1/2}K_\beta A^{1/2}$ on the gauge-invariant Hilbert space, with $\operatorname{Tr}T^N=Z_m$. The positive spatial density $A$ includes the spatial Wilson weight. A spin matrix entry is a trace with two [complete two-step marked kernels](../../stage41_physical_20261125/mass/physical_ward_reflection_and_spectrum.md) and the ordinary transfer on every other step, with the spatial sheet normalizations. Open kernels use the original plaquette products on the adjacent steps, the central Fock insertion and the ordinary spatial half densities on the boundaries. Inserting $B$ on a slice multiplies the spatial configuration there. A shared boundary indicator can be assigned to either neighboring block; an interior multiplier is inserted before composing the marked block. Time adjunction reflects every such multiplier. The trace contains the gauge projection and the usual thermal trace over fermions.

For each term in the telescoping sum below, if the exceptional $Q$ lies at a shared boundary, join the two adjacent blocks into one. At the periodic seam rotate the trace first. This places $Q$ in the strict interior of a block of length at most four. The joined block contains at most two original marked centers. For a block $X$ of length $1\le r\le4$ use $p=2\lfloor N/(2r)\rfloor$. The Schatten norm is the $\ell^p$ norm of the singular values at exponent $p$. Monotonicity gives
$$
 \|X\|_{N/r}\le\|X\|_p
 =\left[\operatorname{Tr}(X^*X)^{p/2}\right]^{1/p}.
$$
The last trace glues alternating reflected open blocks on spatial volume $N^3$ and a time circle of length $rp$. Each spatial half weight joins the neighboring half weight, hence every spatial and temporal plaquette of this rectangular torus carries the original Wilson weight. If $X$ is odd there are an even number of odd blocks. The ordinary trace gives the antiperiodic fermion seam. Marked centers lie strictly inside their original slabs and are distinct after gluing. In a joined block the exceptional slice is interior, hence occurs at $p$ distinct times even when its offset in the reflected copy changes. All other indicator factors have magnitude at most one.

In the rectangular integral put $V'=rpN^3$. With the original Wilson weight kept outside, the complete undivided fermion coefficient costs at most $\exp(CV')$ uniformly on the mass cap. Indeed each elementary Berezin coefficient is a complementary Pfaffian minor of a matrix of norm at most nine, also on singular fields. Expanding the sheet at each marked time costs at most a polynomial in $N$ per copy, since the clover is bounded and the sum has $N^3$ sites. The fixed spin projection and these factors together cost at most $\exp(Cp\log N)$, which is absorbed by $\exp(CV')$. The same estimate follows from the canonical open factors by retaining the spatial Boltzmann factors before bounding their finite-dimensional Fock parts. Reflection of a marked kernel gives the adjoint source with the same bounds.

For the pure Wilson probability on that rectangle, with the other spatial slices and all temporal links fixed, the one-slice bad-event bound is at most $\exp(-K N^3)$ for arbitrarily prescribed $K>0$ on shrinking $\epsilon$. The [private-link proof](ward_exterior_clover_rank.md) uses only the spatial torus, the three complete magnetic clovers, and the upper bound $6\beta$ for the staple strength. Conditioning successively gives the product of these bounds at distinct slices. Thus the absolute rectangle integral is bounded by
$$
 e^{CV'} Z_{\rm g}(N^3,rp)
 \begin{cases}
 1,&\text{unmarked by }Q,\\
 e^{-K N^3p},&\text{one prescribed }Q\text{ in }X .
 \end{cases}
$$
Here $Z_{\rm g}$ is the pure Wilson partition. The [triangular plaquette upper bound and tree lower bound](ward_reducible_gauge_volume.md#a-triangular-set-of-plaquettes-on-the-periodic-lattice) hold for the rectangular periodic torus as well: the elimination keeps four cycles and assigns one new face to each of the other $3V'-3$ nontree links. The one-link integral costs at most $C\beta^{-3/2}$. On the original torus the signed mass comparison gives $Z_m\ge(1+m)^{6V}Z_{\rm g}(N^3,N)$. Consequently
$$
 \log Z_{\rm g}(N^3,rp)\le -\tfrac32(3V'-3)\log\beta+CV',\qquad
 \log Z_m\ge -\tfrac32(3V+1)\log\beta-CV .
$$
The terms proportional to $N^3\log\beta$ cancel in $\log[Z_{\rm g}(N^3,rp)^{1/p}/Z_m^{r/N}]$, since $V'/p=rN^3$. All marked or exceptional blocks therefore satisfy
$$
 \|X\|_{N/r}/Z_m^{r/N}\le e^{C N^3}
 \begin{cases}
 1,&\text{unmarked by }Q,\\
 e^{-K N^3},&\text{one prescribed }Q .
 \end{cases} \tag{2}
$$

## Every separated spin reading on the fixed negative mass

Telescope the spatial multipliers from the identity to $B$, one slice at a time. Each difference has one $Q$ in or beside an original block. Apply Schatten Hölder with exponents $N/r$ along the time circle, whose reciprocals sum to one. At each ordinary, nonexceptional step use the **exact** ideal norm bound $\|B_1 T B_2\|_N\le\|T\|_N=Z_m^{1/N}$ for $B_1,B_2$ each $I$ or $B$. Only the two marked blocks and the single block with $Q$ ever pay the factor $e^{C N^3}$ in (2). The $N$ telescoping terms together cost at most $N e^{(3C-K)N^3}Z_m$. The same proof without marked blocks gives $|Z_m^B/Z_m-1|\le N e^{(C-K)N^3}$. The uncut and restricted rows themselves, in $Z_m$ units, are bounded by $e^{2C N^3}$. Choosing $K$ to pay these factors proves (1) at order zero including after division by $(Z_m^B)^2$ and multiplication of the rows from the two independent histories. This argument applies directly to signed rows. The separate errors in the two sign weights use [the absolute-mark argument](ward_exterior_clover_rank.md#the-two-original-sign-masses-on-the-exterior), each in units of that sign weight.

## Thermal state and low transfer energies

Use the electric representation on one common physical Hilbert space. Here $T-T_B=K_\beta^{1/2} A Q K_\beta^{1/2}$ is positive. The trace of its $N$th power inserts $Q$ on every slice. The preceding pure Wilson bound at all $N$ bad slices and the signed vacuum floor give
$$
 \|T-T_B\|_N\le e^{-H N^3} Z_m^{1/N}
$$
for any prescribed fixed $H$, by decreasing $\epsilon$. Eigenvalue order gives $\|T_B\|_N\le\|T\|_N$. Hölder applied to the telescoped $N$th powers bounds their trace-norm difference by $N e^{-H N^3} Z_m$. In particular, with $\|\cdot\|_1$ the trace norm, the normalized thermal states obey
$$
 \left\|T^N/Z_m-T_B^N/Z_m^B\right\|_1\le 2N e^{-H N^3}. \tag{3}
$$
This controls every bounded physical operator on that slice in the same electric representation.

Let $\lambda_i$ and $\lambda_i^B$ be the decreasing transfer eigenvalues with multiplicity, starting at $i=0$. On doubling the temporal extent with the same spatial box, coupling and mass, $\lambda_0^N\ge\operatorname{Tr}T^{2N}/\operatorname{Tr}T^N$. The signed mass floor, the uniform Pfaffian upper bound and the preceding tree estimates at extents $N,2N$ give $Z_m^{1/N}/\lambda_0\le e^{C N^3}$: the $N^4\log\beta$ terms in $2\log\operatorname{Tr}T^N-\log\operatorname{Tr}T^{2N}$ cancel. Operator order and min–max thus give $0\le\lambda_i-\lambda_i^B\le e^{-(H-C)N^3}\lambda_0$ for every $i$. In particular for any fixed $D,L'>0$ select $H>C+D+L'+1$. For all levels with $\lambda_i/\lambda_0\ge e^{-L'N^3}$ the normalized transfer energies satisfy
$$
 \left|\log(\lambda_i^B/\lambda_0^B)-\log(\lambda_i/\lambda_0)\right|
 \le e^{-D N^3}
$$
eventually. The same mass-independent spatial projection works throughout the cap.

## Differentiation on the entire mass cap

Allow a scalar shift $\delta_y$ of the bare mass at each spacetime site $y$. Use the same shift on both histories of a determinant. Keep each source and its position fixed while varying the mass, including the translated insertions in any sheet average. For real $|\delta_y|\le1/N$, the spatial Fock density on a slice is bounded above by its value at the constant mass $m+1/N$. Indeed, adding a positive diagonal to the one-particle matrix increases every complementary exterior power in quadratic-form order. For positive matrices $H\le H'$, tensoring the order one factor at a time gives $H^{\otimes k}\le H'^{\otimes k}$ and compression gives the exterior-power order. The fixed pairing congruence preserves it. The scalar mass comparison then bounds the perturbed spatial gauge–Fock density $A_t$ on slice $t$ by
$$
 A_t\le \left(1+\frac{1}{N(1+m)}\right)^{6N^3} A .
$$
Thus $A_t^{1/2}A^{-1/2}$ has norm at most $\exp(CN^2)$ on the physical space. An ordinary step between two different profiles is $A_t^{1/2}K_\beta A_{t+1}^{1/2}$. Factor out the two bounded operators on its ends to recover $T$. All ordinary steps together cost at most $\exp(CN^3)$ beyond the constant-mass estimate. Rectangular repetition of a marked or exceptional block now repeats its site profile in reflected order. At each join the two identical half densities give the full density for that boundary slice. Every resulting mass is in $[-1/2,1/2]$ for the periods considered. Each complete cofactor is bounded with the same constant, since the Wilson matrix is the sum of the uniformly bounded shifts and a bounded diagonal. The pure Wilson weight and the bad-slice bound are independent of the profile. This proves the undivided comparisons on the **whole real box**, in units of the constant $Z_m$ at its center. These comparisons also cover boxes centered at either cap endpoint.

For any undivided quantity $I$ with $q=1,2$ histories, its polynomial degree at a single site is at most $6q$: a mass insertion there uses two of the twelve Majorana generators per history. For a polynomial $f$ of these shifts let $\|f\|$ be its supremum on the real box. The univariate Markov inequality on $[-1/N,1/N]$, applied successively with the other coordinates fixed, bounds each partial derivative there by $144N\|f\|$. Reapply the inequality to the resulting polynomials and sum the finite Taylor series at zero. For complex shifts $w_y$ this gives
$$
 |f(w)|\le \exp\!\left(144N\sum_{y\;\mathrm{sites}}|w_y|\right)\|f\| .
$$
Apply this bound separately to $I$, $I-I^B$, $Z$ and $Z-Z^B$. The [canonical local scalar-source bound, (13)–(15)](../../team_20261124/c14/canonical_source_metric_20261125/continuation/physical_ward_compiler/inputs/pr93_mass_sources.md) gives
$$
 \left|\frac{Z(m+w)}{Z_m}-1\right|
 \le \prod_{y\;\mathrm{sites}}\left(1+\frac{|w_y|}{1+m}\right)^6-1
 \le \exp\!\left(\frac{6}{1+m}\sum_{y\;\mathrm{sites}}|w_y|\right)-1 .
$$
For total absolute shift at most $c=1/32$ this is less than $1/2$. The continued vacuum difference gives $|Z^B(m+w)|\ge Z_m/3$ for sufficiently large $N$. Subtract $I/Z^q$ from $I^B/(Z^B)^q$ on this ball. The real-box bounds, continuation and normalization together cost at most $\exp(CN^3)$ times the bad-slice probability. This estimate is uniform over the profiles and disjoint spacings. The entries at nonconstant mass are the specified ordered marks; the thermal spin interpretation is used at constant real mass.

For $j\ge1$ let $h_i$ be complex site profiles with $\sum_{y\;\mathrm{sites}}|h_i(y)|\le1$, and set $w_y=\sum_{i=1,\ldots,j\;\mathrm{directions}}z_i h_i(y)$. Cauchy's integral over $|z_i|=c/j$ bounds the mixed derivative, once in each direction at zero, by $(j/c)^j$ times the supremum of the normalized difference on the ball. This includes repeated insertions at the same site. For a uniform mass change the one-variable radius is $c/V$ and the derivative cost is $j!(V/c)^j$. For $j\le LN^3/\log N$ the latter logarithm is at most $(7+o(1))LN^3$. Choosing the bad-slice exponent $K$ larger than this cost in $N^3$ units and all fixed normalization costs proves (1).

## One prescribed threshold and its rate

Take $\epsilon_N=N^{-1/2}$ in the three-magnetic-clover test. For each shifted color-line test, project a private leaf onto the two-dimensional imaginary normal plane. The Haar projection onto **any** two-plane is uniform on the unit disk. Before averaging the staple tilt its density relative to Haar is at most $C(1+6\beta)^{3/2}$, also with the degree-five absolute mark. The effective disk radius is $2(1+\sqrt2)\epsilon_N/\sqrt{1+\beta}$, so each test costs at most $C\sqrt{1+\beta}\,\epsilon_N^2$. Testing the other two clovers with the largest clover fixed gives at most $C(1+\beta)\epsilon_N^4$ per bad root. A bad slice has conditional probability at most $27\cdot2^M[C(1+\beta)/N^2]^{M/2}$, where $M=N^3/27$. Its upper logarithmic rate in $N^3\log N$ units is thus $-1/27$. The bound for a single time slice under the original absolute marked law is the same, so either lost fixed-probe sign weight divided by its own total has upper rate $-1/27$. The union over two histories and all slices and the polynomial sign-odds cost leave this coefficient unchanged.

The joined exceptional block has a bad slice in every reflected copy, giving the same upper rate $-1/27$ for the normalized signed error at order zero. All remaining block and vacuum comparisons cost $\exp[O(N^3)]$. For either determinant or spin entry, let $j$ range over the nonnegative integers up to $\ell N^3$. The uniform-mass derivative obeys
$$
 \limsup_{\substack{N\to\infty,\,3\mid N\\\mathrm{thermal\ periods}}}
 \frac{\log\sup_{|m|\le1/2592,\ 0\le j\le\ell N^3}
       |\partial_m^j(\mathcal O^B-\mathcal O)|}{N^3\log N}
 \le -\frac1{27}+7\ell .
$$
For the mixed derivative in the preceding unit profiles the corresponding bound, also uniform over their choice, is $-1/27+3\ell$. Indeed the two Cauchy costs have logarithms bounded by $7j\log N+O_\ell(N^3)$ and $3j\log N+O_\ell(N^3)$, respectively. The prescribed restriction excludes the calibrated event: its transverse clover size is at most $C d^5/\sqrt N$, where $d=12/(25\beta)$, so its square times $1+\beta$ is at most $C'\beta^{-9}/N$.

The endpoint orders can also be included while still excluding the entire calibrated event. Take $\epsilon_N=N^{-1/2}(1+\beta)^{-4}$. Then $C'\beta^{-9}<(1+\beta)^{-8}$ eventually. The bound per failing root is at most $C N^{-2}(1+\beta)^{-15}$. The union over subsets of at least half a class gives the following logarithmic upper bound for the normalized difference throughout the complex mass ball:
$$
 -\frac{N^3}{27}\log N-\frac{15}{54}N^3\log(1+\beta)+C N^3 .
$$
At every uniform order $j\le N^3/189$, or every mixed order $j\le N^3/81$ in the unit profiles, the first term pays the entire $j\log N$ cost above. In either case the error is at most $\exp[-(15/54)N^3\log(1+\beta)+C' N^3]$. All constants are independent of the derivative directions and of the real center.

On the running strip the [thermal band floor](full_spatial_physical_clock.md) supplies a relative Wronskian comparison. At fixed $-1/2592$ (1) transfers a negative retained margin exceeding its error; the sign of that retained reading remains unknown. All comparisons use the complete original clover–gluino insertions.

Li Botao, human operator. OpenAI Codex, derivation. Internal OpenAI Codex reviewer `transfer_review` independently checked rectangular gluing, both Wilson half weights, the exceptional-slice count, the site-dependent transfer comparison, the complex mass ball and both endpoint derivative orders. [Finite incidence, order and exponent checks](check_ward_exterior_clover_rank.py)
