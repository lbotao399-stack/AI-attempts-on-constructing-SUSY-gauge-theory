# Four-dimensional filling estimate for the physical blocking rows

Issue #305, input main __0dc1e61d__. Write $V=N^4$, $N=32b$, $b=3^j$, $r=12V/b^4$. Use the massless adjoint overlap $D$, its [physical hierarchical row map](uv20_exact_blocking.md) $Q_b$, and the Wilson energy $E=S_W/4$. All constants below are independent of $j$ and of the field. On the admitted support,
$$
 \frac{\|DQ_b^*\|_{\rm HS}^2}{r}
       \le C\left[b^{-1}+(E/V)^{1/5}\right].                         \tag{1}
$$
Here the squared Hilbert–Schmidt norm sums the squared fine norms of all the actual rows. The exponents $1/5$ in (1) and $1/4$ in its translation-invariant mean variant below are sharp consequences of the indicated energy hypotheses.

### Hole-free fillings of a carry loop

For two neighboring fine sites in the same terminal cell, let $\ell$ be the side of their smallest common ternary parent. Prefixes of the hierarchical paths down to this parent are identical. Append the fine joining edge to the shorter site's root path inside that parent. It and the other root path are positive coordinate-monotone paths with the same endpoints and length at most $4\ell$. Their difference is a closed loop $\gamma$. Use a lift to $\mathbb Z^4$ with periodic links. The thermal signs define a flat line, so every elementary square in the following homotopies has unit spin holonomy. For a fundamental plaquette $p$ write $w_p=\|1-U_p\|_{\rm op}$; $w_p^2=2(1-\operatorname{Tr}U_p/2)$. We claim
$$
 \|1-U_\gamma\|_{\rm op}^{\,2}
   \le C\ell\sum_{\substack{p\\\mathrm{faces\ within}\ C\ell\
                 \mathrm{\ of\ the\ parent}}}w_p^2 .                  \tag{2}
$$

An elementary adjacent step interchange changes the path transport by at most the corresponding face chord, by multiplication on both sides with unitaries. To move any closed loop one unit in a coordinate direction, slide each of its edges over that direction, conjugating the loop by the connecting edge at its base. Consecutive endpoint connectors cancel. Each nonparallel edge uses one square, and a parallel edge uses none, including backtracking and negatively oriented edges. This constructs a strip with the two loops as opposite boundaries up to the base conjugation. Concatenating strips and a terminal filling gives an actual based contraction. Taking chords, which are invariant under unitary conjugation and inversion, bounds the original chord by the sum of the chords of all square occurrences, including repetitions.

For dyadic $s=1,2,4,\ldots$, start the scale with an integer translation $X_s$ of the original loop. Its maximum norm is at most $Cs$ and its atom probabilities are at most $Cs^{-4}$. These hold at $s=1$ with $X_1=0$. Draw $Y_s$ independently and uniformly from $\{0,\ldots,2s-1\}^4$. Sweep the current loop along the coordinate-ordered path for $Y_s$ to obtain $X_{2s}=X_s+Y_s$. Convolution with that cube gives atom probabilities at most $(2s)^{-4}$; the sum of the preceding maximal displacements bounds the support by $C(2s)$. End at the first dyadic side $S\ge\ell$.

Let $I_s(p)$ be the expected number of times plaquette $p$ is used in this sweep, recording orientation or reversal as the same underlying face. The whole strip has at most $C\ell s$ occurrences. For one fixed face and fixed $Y_s$, the original source-loop edge must lie in a cube of side $Cs$ about that face. A positive coordinate-monotone path has at most $Cs$ edges there: its coordinate increments telescope between the first and last visit. The reverse path has the same property. For each eligible oriented edge and each of at most $Cs$ sweep steps, at most a constant number of values of $X_s$ put that face at $p$. Independence and the atom bound now give
$$
 \|I_s\|_1\le C\ell s,\qquad
 \|I_s\|_\infty\le C s^{-2},\qquad
 \|I_s\|_2\le C\sqrt{\ell/s}.
$$
At side $S$ contract the translated loop by sorting each of its two monotone paths to the same coordinate-ordered path. Each original step crosses at most $4\ell$ others, so the deterministic filling has at most $C\ell^2$ occurrences before translation. For each target plaquette and each occurrence at most one translation puts that occurrence on the target. Thus the expected terminal filling multiplicity has $\ell^1$ norm at most $C\ell^2$ and supremum at most $C\ell^2 S^{-4}$, hence $\ell^2$ norm at most $C$. The total expected multiplicity has $\ell^2$ norm at most $C+C\sqrt\ell\sum_{k\ge0}2^{-k/2}\le C'\sqrt\ell$. All squares used lie within $C\ell$ of the original parent. Taking expectations in the chord triangle inequality and applying Cauchy–Schwarz proves (2), including fields with noncommuting links and loops with repeated edges. Projecting the enlarged parents back onto the torus counts each face a bounded number of times at each scale, since the parents have disjoint interiors and $\ell\le b\le N$.

### The norm of the full row map

For $L$ the sum of the four covariant directional lattice Laplacians, the donor comparison gives $D^*D\le 162L$. The quadratic form of $L$ sums half the squared forward covariant differences. Each site block in $Q_b^*$ is $b^{-2}$ times a unitary spin-color transport out of its single terminal site. On an internal edge the squared Hilbert–Schmidt difference, divided by $2r$, is bounded by $C\|1-U_\gamma\|^2/V$: the adjoint chord is at most twice the fundamental chord. On an edge across two terminal cells the two terminal input sites are distinct and the bound is $C/V$. There are $4V/b$ such edges. [Overlap form comparison](two_sided_low_mode_count.md)

Inside a side-$\ell$ parent its children have side $\ell/3$. For each of four coordinate directions there are two internal separating faces, each with $\ell^3$ edges crossing. This counts exactly the carry edges at that parent. At each scale there are $V/\ell^4$ parents. Unitarity bounds the resulting normalized carry contribution by $C/\ell$. Applying (2) on each parent bounds the same contribution by $C\ell^4 E/V$, since a plaquette belongs to at most $C$ enlarged parents. Thus
$$
 \frac{\|DQ_b^*\|_{\rm HS}^2}{r}
 \le C\left[\frac1b+
 \sum_{\substack{\ell=3,9,\ldots,b\\\mathrm{ternary\ sides}}}
      \min\{\ell^{-1},\,\ell^4 E/V\}\right].
$$
The geometric sums below and above $(V/E)^{1/5}$ give (1); when $E=0$ only the exterior cell faces contribute. Under either the normalized original vacuum or the full terminal top law the [running energy law](running_energy_law.md) gives $\langle E/V\rangle\le C/\beta$ on $\beta=4\log N/K_0$. Jensen's inequality gives a joint mean bound $C(b^{-1}+\beta^{-1/5})$. The exponential upper tail of the energy also gives this bound outside a set of probability at most $e^{-cV}$ under both laws, increasing $C$.

Under the vacuum, microscopic translations preserve the law, including the compensating site sign for the shift of the flat thermal seam. More generally suppose $\sup_p\mathbb E w_p^2\le C\eta$ with $0<\eta\le1$. This holds in any microscopically translation-invariant law at $\eta=\mathbb E(E/V)$ since the six positive orientations contribute nonnegative terms to the same sum. For a single carry loop use the untranslated sorted filling with at most $C\ell^2$ square occurrences. Cauchy–Schwarz in that list bounds the expected squared chord by $C\ell^4\eta$, allowing all correlations and repetitions. Counting the edges as above gives
$$
 \mathbb E\frac{\|DQ_b^*\|_{\rm HS}^2}{r}
 \le C\left[b^{-1}+
 \sum_{\substack{\ell=3,9,\ldots,b\\\mathrm{ternary\ sides}}}
       \min\{\ell^{-1},\,\ell^3\eta\}\right]
 \le C'(b^{-1}+\eta^{1/4}).                                         \tag{3}
$$
In particular the original vacuum mean obeys (3) with $\eta=C/\beta$. The top-law energy theorem controls the mean at a uniformly sampled plaquette. A fixed-origin top-law estimate (3) would require a further bound on the plaquettes used by the actual anchored paths.

### Sharpness for the energy hypotheses

Take $\ell=3h\to\infty$ dividing $b$ with $b/\ell\to\infty$, on the original thermal torus. Within each side-$\ell$ cell use local coordinates from zero. Put the only nonidentity links on the first $h$ successive first-direction edges on the root axis, with first coordinate $0,\ldots,h-1$ and the other coordinates zero. Set each to $\exp(i\alpha\sigma_3/h)$ with $\alpha=\pi/4$ and $\sigma_3=\operatorname{diag}(1,-1)$. There are $6h$ nonidentity plaquettes per cell, each of angle $\pm\alpha/h$. Thus $E/V=6h[1-\cos(\alpha/h)]/\ell^4$, between fixed positive multiples of $\ell^{-5}$. The local donor error $W(x)$ is thirty times the largest adjoint chord on nearby plaquettes. In each cell it is supported on at most $Ch$ sites, counting contributions from adjacent cells, and bounded by $C/h$. Hence $V^{-1}\sum_x W(x)\le C\ell^{-4}$. The collars are strictly positive at large $h$.

Select the $\ell^2 h$ first-direction edges crossing from local first coordinate $h-1$ to $h$, with second coordinate between $h$ and $2h-1$. In the parent stage the path to the second endpoint traverses the active $h$-edge line first. The path to the first endpoint leaves that axis in the second direction before its fine first-direction steps. All later fine paths, and the joining edge, have second coordinate at least $h$. Their loop has angle $\pm\alpha$. The full spin trace of the squared adjoint discrepancy is a fixed positive constant on each selected edge. Therefore $\operatorname{Tr}(Q_b L Q_b^*)/r\ge c/\ell$. The donor converse $L\le14D^*D+W$ and the site-uniform diagonal trace of $Q_b^*Q_b$ give
$$
 \frac{\|DQ_b^*\|_{\rm HS}^2}{r}
 \ge\frac1{14}\left[\frac{\operatorname{Tr}(Q_b LQ_b^*)}{r}
 -\frac1V\sum_{\substack{x\\\mathrm{sites}}}W(x)\right]\ge c'/\ell .
$$
This excludes any power greater than $1/5$ in (1) from a deterministic total-energy estimate, by choosing for example $b=\ell^2$. [Local donor converse](plaquette_low_mode_count.md)

For (3), instead use homogeneous diagonal $12$ flux of plaquette angle $\phi=2\pi/\ell^2$. On each periodic $\ell$-cell put second-direction links $\exp(i\phi x_1\sigma_3)$, first-direction wrap links $\exp(-2\pi i x_2\sigma_3/\ell)$ and all other links identity. The resulting nonidentity faces all have the same angle $\phi$; $E/V=1-\cos\phi$ is between fixed positive multiples of $\ell^{-4}$, and $W(x)\le C\ell^{-2}$ everywhere. On the selected carry edge the path to the second endpoint traverses its parent first-direction segment of length $h$ before all second-direction hops. Its first coordinate stays $h$ thereafter. The path to the first endpoint starts its parent second-direction segment of length $h$ at first coordinate zero, and its remaining second-direction hops occur at first coordinates between zero and $h-1$. The joining edge adds no second-direction hop. Subtracting the two discrete line sums of $x_1\,dx_2$, the oriented $12$ area of the closed loop lies in $[h^2,2h^2]$. The diagonal loop angle therefore lies in $[2\pi/9,4\pi/9]$ up to orientation, giving again a fixed positive squared adjoint discrepancy. Constant curvature ensures the same holonomy magnitude after translating the entire field even when the cell seams move. The uniform law over all its lattice translates is microscopically translation invariant. The same converse proves a mean at least $c'/\ell$, excluding any power greater than $1/4$ under translation invariance and the mean plaquette-energy hypothesis alone. The examples establish no lower rate for either particular interacting probability law.

Signed by OpenAI Codex, independent reviewer __source_review__.
