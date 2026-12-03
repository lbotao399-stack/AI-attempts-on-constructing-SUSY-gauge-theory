# The small kinetic eigenvalue test in the full Ward measure

Wilson–Majorana B08, [Issue 107][issue], input [0d15ff0b][input]. Use the absolute marked norm of the [November QCD source][qcd] and the separate partition in the [chiral SU(5) marked reading][su5]. Let $F$ be any nonzero original undivided Ward row, numerator, denominator, real contrast of the two determinants, or oriented vacuum. Write $\Pr_{|F|}$ for probability proportional to its absolute value times the original Wilson weight on one or two histories. Its one-link quaternion degree is at most five. Both histories retain their own antiperiodic time seam and complete clovers. The theorem below applies to any fixed one-link degree $D$.

Let $\lambda_1(W)$ be the smallest eigenvalue of one real adjoint color copy of the covariant Wilson half-Laplacian. For $V=N^4$, $N=3t\ge36$, $\beta=4\log N$, there are constants $c>0$, $C_D>1$ such that, in either history, whenever $0<d\le1/64$ and $C_D(1+\beta)d\le1/2$,
$$
 \Pr_{|F|}\{\lambda_1(W)\le d\}
 \le C_D V d^{-1}
    \exp\!\left[-c\min(V,d^{-2})
           \log\!\left(\frac1{C_D(1+\beta)d}\right)\right].             \tag{1}
$$
The constants do not depend on the mass used in the polynomial, its coefficients or their cancellations.

## Connected superlevel set of a low eigenfield

For a real normalized eigenfield $\phi$ of energy at most $d$, let $a_x=|\phi_x|$ and $n_x=\phi_x/a_x$ wherever $a_x>0$. Write $R_e$ for the adjoint transport with the sign of the spin seam included. For an edge $e=(x,y)$ the squared difference is
$$
 |\phi_x-R_e\phi_y|^2=(a_x-a_y)^2+a_xa_y|n_x-R_e n_y|^2.
$$
The last term is zero at a zero amplitude. The sum of the squared differences over the positive links is at most $2d$. Integrate the connected components $S$ of $\{x:a_x^2>h\}$ over $h\ge0$, weighting each by $k=|S|$. The total weight is one. The integrated edge boundary is $\sum_{e\;\mathrm{links}}|a_x^2-a_y^2|\le4\sqrt{2d}$, since $\sum_{e\;\mathrm{links}}(a_x+a_y)^2\le16$. The integrated sum of internal squared direction errors is at most $2d$ since each internal link has level length $\min(a_x^2,a_y^2)\le a_xa_y$. Markov's inequality gives one component with
$$
 |\partial S|\le16\sqrt d\,k,\qquad
 \sum_{e\;\mathrm{internal\ links}}|n_x-R_e n_y|^2\le8dk .
$$
The sum of the two failure probabilities is at most $\sqrt2/4+1/4<1$.

For each coordinate projection $\pi_i$ that drops coordinate $i$, at most $k/N$ full coordinate lines occur. Every other nonempty line has at least two boundary edges. The discrete Loomis–Whitney inequality gives $\prod_{i\;\mathrm{axes}}|\pi_i S|\ge k^3$. For instance, for a uniform site in $S$ the chain rule for entropy in coordinate order bounds the sum of the four projected entropies below by three times the joint entropy: omitting an earlier conditioning coordinate can only increase conditional entropy. Each projected entropy is at most $\log|\pi_i S|$. Thus $|\partial S|\ge8(k^{3/4}-k/N)$ and $k\ge(2\sqrt d+1/N)^{-4}$. Of the $4k-|\partial S|/2$ internal edges, at least $2k$ remain after removing a spanning tree.

## Conditioning on the tree and the original marked links

The [one-link absolute-mark estimate](ward_full_haar_plaquette_response.md) bounds the conditional density relative to Haar by $C_D(1+s)^{3/2}e^{-s(1-x)/2}$, where $0\le s\le6\beta$ is the staple strength and $x$ is its real quaternion coordinate. For the image of one fixed unit color direction the Haar fibers are great circles with uniform angle. On any fiber $x=R\cos(\theta-\theta_0)$ with $R\le1$. Averaging the exponential around that circle costs at most $C(1+s)^{-1/2}$: the mean of $e^{sR\cos\theta/2}$ increases with $R$ by its even power series, and $1-\cos\theta\ge2\theta^2/\pi^2$ for $|\theta|\le\pi$. Hence the image density relative to sphere probability is at most $C_D(1+\beta)$. A seam sign preserves this bound. Conditioning on fewer links averages the same bound. This argument also permits freezing the entire other history.

For each candidate connected set fix a rooted spanning tree using the underlying graph only. Freeze its transports. Round every site direction to a fixed maximal $\sqrt d$-separated net on the unit sphere; every site lies within $\sqrt d$ of the net. The total rounded error on all internal edges is at most $2(8dk)+8d(4k)=48dk$. There are at most $C/d$ root choices. For every prescribed rounded parent direction, the sum over child net points of $\exp(-|\nu-R_e\nu'|^2/d)$ is bounded by an absolute constant. Indeed disjoint caps of radius $\sqrt d/2$ show that at most $C(j+2)^2$ points lie within chord $(j+1)\sqrt d$ of any direction. Sum the annuli with weights $e^{-j^2}$. Eliminating tree leaves and paying $e^{48k}$ for the tree error cutoff leaves at most $d^{-1}C^k$ possible assignments, uniformly in the frozen transports.

For each such assignment fix $2k$ of the other internal links by graph order. Under uniform sphere probability the squared chord to a given unit target is uniform on $[0,4]$. The conditional expectation of the exponential of its negative divided by $d$ is at most $C_D(1+\beta)d/4$. Iterating the conditional bounds on the chosen links and paying $e^{48k}$ bounds the probability of their required total rounded error. A connected set of size $k$ admits a traversal of length $2(k-1)$ by doubling its tree; there are at most $V8^{2(k-1)}$ such walks. Summing the resulting geometric series for $k\ge(2\sqrt d+1/N)^{-4}$ gives (1) after enlarging $C_D$. This counts the orientations using measured tree transports before testing the independent Haar coordinates of the other links. The latter conditional estimates allow the full marked law to couple all links.

## Physical Pfaffian

At $-d\le m<0$, a negative Pfaffian forces a zero at an intermediate mass by continuity from mass zero, whose Pfaffian is almost surely positive. The real part at the zero gives $\lambda_1(W)\le d$. The [zero set is Haar-null](zero_sea_mass_boundary.md) also under an integrable absolute mark. In the two histories multiply the undivided kernel by their two Pfaffian signs to change to the absolute sea at the same valence mass. The absolute change in the integrated kernel is at most four times the right side of (1) times its own integrated absolute norm. For one history the factor is two. Normalized readings use their respective vacua; apply (1) also with $F=p_m$ to compare those vacua.

For sufficiently small fixed $b>0$ and $d=b/\beta$, (1) is at most $e^{-c_b\beta^2}$ eventually. This comparison is in the total variation of the actual contrast, all the way through its internal cancellations. At the fixed endpoint $d=1/2592$ the [absolute contrast pressure](absolute_ward_contrast_pressure.md) gives the opposite limit for the necessary kinetic event. At that endpoint the orientation of the integrated Ward numerator remains open.

[Exact coarea and graph checks](check_marked_kinetic_lower_tail.py). Human operator Li Botao. OpenAI Codex calculation. Independent OpenAI Codex reviewer **transfer_review** checked the angular disintegration, coarea constants, torus isoperimetry, tree entropy and conditioning.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/0d15ff0ba131b68b6a2e18f86a4c9bd35c9328d7
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
