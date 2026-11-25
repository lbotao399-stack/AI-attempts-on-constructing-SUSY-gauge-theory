# A Wilson twist sweep inside a mass interval of width $A/\sqrt\beta$

On the compatible cubic lattices and at the fixed margins of [the shrinking-mass sweep](critical_mass_twist_mass_sweep.md), its valence conclusion and [the matched positive first-approach theorem](critical_mass_matched_first_approach.md) both hold with
$$
                             \delta=A/\sqrt\beta                         \tag{1}
$$
for a sufficiently large fixed $A$. This includes the first complementary comass, the event-conditioned microscopic Maxwell law, and the fifteen thermal signed normalizations of the matched theorem. The argument uses only the pure law or the positive strict-subpole comparison at the *starting* sea, including zero.

**Local averaging.** Use $n=\lceil\sqrt{\log\beta}\rceil$ steps of [the six-staple update (2)](critical_mass_smoothed_dirac_count.md). Write $k_n$ for the $n$-step scalar lattice kernel with Fourier multiplier $(1-2W/16)^n$. It is a probability on the radius-$n$ ball: the one-step law has probability $1/2$ of staying and $1/16$ for each of the eight steps. Since $2W$ is bounded below by $c|k|^2$ on the centered Brillouin zone, Fourier integration gives $\max k_n\le C/(1+n)^2$. Use the infinite kernel inside charts of radius $O(n)=o(N)$.

Partition each periodic coordinate into intervals of lengths from $n$ to $2n$; the Cartesian cells have side lengths in that range. For each cell test every plaquette in its fixed-width enlargement. Around the cell take a concentric box enlarged by $10n$ in each coordinate. Mark the cell under either of the following conditions, writing $e_p=1-\operatorname{tr}_{\mathbf2}U_p/2$ for the fundamental defect.

* Some plaquette in the larger box has fundamental chord exceeding $\beta^{-2/5}$.
* For some tested face $p$, the sum of the fundamental defects at parallel translated faces weighted by $k_n$ exceeds $D^2/\beta$, with $D$ fixed sufficiently large below.

If a cell is unmarked, at every tested face
$$
 \|I-\operatorname{Ad}U_p^{(n)}\|\le C D/\sqrt\beta+o(\beta^{-1/2}),
 \qquad
 \|\operatorname{Ad}U_e^{(n)}-\operatorname{Ad}U_e\|^2
                          =o(\beta^{-1/2})                             \tag{2}
$$
on the tested bonds as well. All errors are uniform across unmarked cells. To prove this, choose a coordinate tree gauge in the larger rectangular chart. Each off-tree link loop fills by at most $Cn^2$ plaquettes by commuting coordinate steps, so every initial link in the chart is within $C n^2\beta^{-2/5}$ of identity in that frame. Choose its local Lie logarithm. In the maximum norm of the finitely many links used by one update, a Taylor expansion near the identity has a fixed linear operator bound $C$ and quadratic remainder $C\max_e|\log U_e|^2$. The same constants work at every location because the stencil is fixed. The domain needed for $n$ steps fits in the larger chart, shrinking by a fixed number of lattice layers at each step. After $j\le n$ steps the logarithms are bounded by $C^j n^2\beta^{-2/5}$, which tends to zero uniformly. Iterating the remainder bound (enlarging $C$) costs at most $C^n n^4\beta^{-4/5}=o(\beta^{-1/2})$ in the final curvature expansion. The squared displacement of the links obeys the same bound.

In this single gauge the initial linear curls differ from the corresponding initial plaquette imaginary vectors by at most $C n^4\beta^{-4/5}$. On exact lattice two-cochains $dd^*$ equals the scalar Hodge Laplacian in each orientation, since the complementary $d^*d$ term vanishes. One can extend the potentials arbitrarily to the infinite lattice to obtain this identity and then use finite propagation on the tested faces. Thus the linearized final curvature is $k_n$ applied componentwise to the initial linear curls. Jensen's inequality and $|\operatorname{Im}U_p|^2\le2e_p$ give its norm at most $\sqrt{2}D/\sqrt\beta$ plus the stated Taylor error. This proves (2), with the factor two from the adjoint chord.

**Sparse marks.** Any $j$ distinct specified cells have a subset of at least $c_0j$ with mutually disjoint larger charts: the graph of overlapping charts has bounded degree by the cell side lower bound. For the simultaneous mark probability choose for each such cell either a raw violating face or the center of a violating convolved test, in at most $(Cn^4)^{j}$ total choices including the types. Retain at least half the witnesses of one type. For $k$ retained raw witnesses the half-stiffness electric test in an axis incident on at least $k/2$ faces costs at most $C^k$. Markov gives $C^k e^{-c k\beta^{1/5}}$ since the squared fundamental chord is twice $e_p$.

For $k$ retained convolved witnesses choose the most frequent face orientation, leaving at least $k/6$ witnesses. Take a transfer axis of that orientation. Every translated parallel plaquette in these tests is then electric. Weight the defects by the combined coefficients of the chosen kernels times $\beta n^2/C_1$, for a fixed $C_1$ large enough that each coefficient is at most $\beta/2$; this uses disjoint charts and the $k_n$ maximum bound. For electric coefficients $0\le t_p\le\beta/2$ the [temporal kernel comparison](temporal_plaquette_transfer.md) costs at most
$$
 \prod_{p\;\mathrm{tested\ faces}}(1-t_p/\beta)^{-3/2}
                   \le \exp[3\sum_{p\;\mathrm{tested\ faces}}t_p/\beta].
$$
The last exponent is at most $C n^2 k$, while the exponential Markov threshold is at least $D^2 n^2 k/(6C_1)$. In the positive common lift these expectations differ from the all-antiperiodic signed expectations by at most $C\exp[-c\beta^2+C\beta n^2 j]$, since the tested exponential has supremum at most $\exp(2\sum_p t_p)$. This holds as well for the raw tests. In pure gauge the transfer comparison is direct with no such error. Choose $\eta>0$ sufficiently small, independent of $D$, so the discrepancy is at most $e^{-c'\beta^2}$ for $j\le 2\eta\beta/\log\beta$. Since $\log(Cn^4)=o(\log\beta)$, increasing the fixed $D$ gives for any desired fixed $Q$ the upper bound $\beta^{-Qj}+(Cn^4)^j e^{-c'\beta^2}$ for the simultaneous marks at all sufficiently large $N$.

In particular with probability tending to one the marked-cell site fraction is at most $\beta^{-50}$ by the one-cell estimate and Markov. Join cells if their vertex sets are within $10R$, with $R=D_1\beta/\delta^2$ and $D_1$ fixed sufficiently large. Each connected $j$-set has a rooted depth-first traversal with at most $2j$ steps, each with at most $C R^4$ choices, and at most $V$ roots. Set $h=\lfloor\eta\beta/\log\beta\rfloor$. Since $\log V=K\beta$ and $R\le\beta^3$ eventually, taking $Q$ sufficiently large compared with $1+K/\eta$ excludes connected sets of $h+1$ cells with probability tending to one. Constants are selected in this order: $\eta,Q,D$, then the constant $A$ in (1) sufficiently large compared with $D$. Adding a fixed number of site layers to each marked cell changes the total volume by only a constant factor. Write $B$ for their enlargement, chosen large enough to capture every nearest-neighbor error term in the following square bounds. Components have diameter $O(hR)$, their adapted phase collars are disjoint and their total enlarged collar fraction is at most $CR^4\beta^{-50}$.

**Gap away from marks.** Use the same distributed spin twists for the original links $U$ and smoothed links $U'$. For a unit vector $v$ put $s=\|D_{-t}(U)v\|$ and $b=\|\mathbf1_Bv\|$, at any $\delta\le t\le t_0$ for a fixed sufficiently small $t_0>0$. The positive quadratic Wilson energy is one half the sum of the squared covariant forward differences. Comparing those differences using (2) on the unmarked sites and the uniform bound two elsewhere gives
$$
 \langle W(U)\rangle_v\le 2\langle W(U')\rangle_v
                              +o(\beta^{-1/2})+Cb^2 .
$$
The same pointwise link estimate on the eight hops gives
$\|D_0(U')v\|\le s+t+o(\beta^{-1/4})+Cb$. The [local Wilson square (2)](../mass_root/wilson_curvature_singular_rank.md) on $U'$ at zero mass implies
$$
 2\langle W(U')\rangle_v\le \|D_0(U')v\|^2+
                           C D/\sqrt\beta+o(\beta^{-1/2})+Cb^2 .
$$
The bad-site weights in these estimates are bounded by $b^2$ since all their endpoints lie in the fixed enlargement of the marked cells. Taking the real part of $D_{-t}(U)$ now gives
$$
                 t\le s+\langle W(U)\rangle_v
                       \le s+C(s^2+t^2+b^2)+C D/\sqrt\beta+o(\beta^{-1/2}).
$$
Choose $t_0$ so that $Ct^2\le t/4$ and $A$ so that the last two terms are at most $t/4$. Since the Wilson matrix is bounded in norm by nine, this implies $s+b^2\ge c t$ and hence $s^2+Cb^2\ge c' t^2$. For $t_0\le t\le1$ the raw chord cutoff outside the same cells and the [fixed $-1$ local square and mass perturbation](critical_mass_sparse_twist_index.md) directly give $s^2+Cb^2\ge c_{t_0}>0$: the original raw chords there are $o(1)$ and the mass shift away from $-1$ is at most $1-t_0$. Therefore on the entire reference cylinder
$$
        (\gamma_5D_{-t,z}(U))^2+C\mathbf1_B\ge c\delta^2 I ,
                       \qquad \delta\le t\le1,\quad z\in U(1)^4.      \tag{3}
$$
It holds as an operator inequality since the constants above are uniform in the unit vector. At $t=1$ the fixed-width form from the raw square also holds.

With a transition supported on $|H|\le c'\delta$ for sufficiently small fixed $c'$, (3) gives the same rank bound $12|B|$ and Combes–Thomas rate $c''\delta^2$ used in the mass-sweep theorem. The choice of $D_1$ in $R$ absorbs the exponential volume factors. The normalized mass-cylinder error remains at most $C(|B|/V)h^4\delta^{-5}=o(1)$, and the fixed-width endpoint trace error from removing the adapted derivative weights remains at most $Ch^4R^2\beta^{-25}=o(1)$. The reference at $-1$ is unchanged. Its free four-form has absolute integral three, using $E/V\to0$ on a further event of probability tending to one. Thus the original twist, valence mass mesh and all-seam signed comparisons prove (1) with the same singular-value bounds. At the matched first approach the original mass-zero count through $3\delta$ is still $o(V/\beta)$ in probability by the smoothed singular-count theorem. The positive-Pfaffian stopping argument, its product estimate and its conditioning proof therefore apply at this improved mass width.
