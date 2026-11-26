# Direction-dependent pressure for the October Wilson measure

Fix any October `Gauge` $G$ and put $d=G.\mathrm{lieDim}$. Its selected faithful unitary representation has dimension $G.\mathrm{repDim}$. The source Wilson price and chord are

$$
G.\mathrm{price}(u)=1-\frac{\operatorname{Re}\operatorname{tr}(G.\mathrm{mat}(u))}{G.\mathrm{repDim}}
=\tfrac12 G.\mathrm{chord}(u)^2,\qquad
G.\mathrm{chord}(u)=\frac{\|G.\mathrm{mat}(u)-I\|_{\mathrm{HS}}}{\sqrt{G.\mathrm{repDim}}}.
$$

Here $\|\cdot\|_{\mathrm{HS}}$ is the Hilbert–Schmidt norm. On the periodic four-torus of side $n$ there are $V=n^4$ sites. For each of the six coordinate planes $ij$ prescribe a bounded nonnegative Riemann-integrable function $w_{ij}$ of all four rescaled coordinates. Let $Z_n(\beta;w)$ be the partition against the source product probability Haar measure, with the Wilson coefficient at the positive $ij$-face based at $x$ replaced by $\beta\epsilon^{-2w_{ij}(x/n)}$. The denominator $Z_n(\beta;0)$ is precisely the submitted `Wilson.partition`. [Price and chord](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean#L112-L169) · [Wilson energy, prior and partition](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Wilson/Law.lean#L29-L76)

Take $n\to\infty$, $D=\log(1/\epsilon)\to\infty$, $\beta\ge1$ and $\log\beta/(nD)\to0$. The maximum runs over the sixteen spanning trees on the four coordinate directions. Then

$$
\lim\frac{\log[Z_n(\beta;w)/Z_n(\beta;0)]}{VD}
=-d\int_{[0,1]^4}\max_T\sum_{\substack{ij\in T\\\text{tree edges}}}w_{ij}(z)\,d^4z .
\tag{1}
$$

The group may be disconnected or zero-dimensional. For simple groups on the successful funded family the source trial band gives $\beta\le C_G(1+\log n)$ uniformly in the physical period and coarse target at large cutoff. This satisfies the hypotheses for every $D\to\infty$. [Funded bare band and side](tuned_wilson_plaquette.md) · [Haar shell theorem](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/RANK/Haar.lean#L140-L174)

**One-link integral.** For all $s>0$ the source gives $H(s)\le b s^d$ for the Haar probability of chord at most $s$, and $H(s)\ge a s^d$ for $0<s\le1$. For $t>0$, integrate the positive identity $e^{-t c^2/2}=\int_{t c^2/2}^\infty e^{-y}\,dy$ at $c=G.\mathrm{chord}(u)$. With $\Gamma$ the Euler gamma function,

$$
\int e^{-tG.\mathrm{price}(u)}\,dG.\mathrm{probHaar}(u)
=\int_0^\infty H(\sqrt{2y/t})e^{-y}\,dy
\le\min\{1,\ b\,2^{d/2}\Gamma(1+d/2)t^{-d/2}\}.
\tag{2}
$$

Lean checked the shell identity and gamma bound at every positive stiffness, and both sides of the one-link power estimate for every October gauge group. The direction-tree and spatially varying pressure limits below are analytic derivations. [Wilson Haar theorem](OctoberWilsonHaarPrice.lean) · [Kernel receipt](october_wilson_haar_price_replay.json)

**Upper bound.** Partition the coordinate torus into $L^4$ half-open equal cubes for a fixed positive integer $L$. In each choose a tree maximizing the sum of the six plane infima over its three edges. Root the tree at one direction. Conditional on its parent's links, each child-direction link beyond the first on its open parent line is replaced by the intervening child-parent plaquette. The one-variable change has the form $u\mapsto A u^{\pm1} B$ and preserves probability Haar. Integrate leaf directions first. This makes all selected faces independent in the prior. Different cubes use disjoint internal links. In a cube with $n_i$ vertices along direction $i$ the number of selected faces per tree plane is $(n_i-1)(n_j-1)\prod_{k\ne i,j}n_k$. Dropping all other positive prices and applying (2) leaves one factor $C_G\beta^{-d/2}e^{-dD\inf w_{ij}}$ for every selected face. The difference from three factors per site is bounded by $C L n^3$ for $n\ge 2L$. [October triangular plaquette integration](axial_haar_coordinates.md)

**Lower bound.** Write every direction-$i$ link on a nonclosing straight line as $h_i(x)h_i(x+e_i)^{-1}$, with its initial frame fixed to $I$. Insert one free group element between the two frames on each closing link. Recovering frames successively and then the closing element preserves product Haar. At a site away from the cuts keep one frame unrestricted and replace the other three by parent-to-child relative frames $h_i(x)^{-1}h_j(x)$ on a maximizing tree of the cube's six suprema. Restrict each relative chord to $\beta^{-1/2}e^{-D\sup w_{ij}}/16$. Every edge on the tree path from $i$ to $j$ has weight at least $\sup w_{ij}$, by the single-edge tree exchange. The source product triangle inequality and inversion invariance therefore bound the relative chord between these two frames by three times their prescribed plane radius.

At vertices within one lattice step of a cut use $\beta^{-1/2}e^{-D\max_{ij}\sup_z w_{ij}(z)}/16$ for all three relative frames. If an initial frame is fixed there, restrict each available frame directly to this radius. Use the same radius for all closing elements. The exceptional coordinates number at most $CLn^3$. A face word contains four corner frame changes and at most four closing elements, up to conjugation. Consequently its chord is at most $\beta^{-1/2}e^{-Dw_{ij}(x/n)}$, including at a cut. The enhanced total action costs at most $3V$. The shell lower bound on every restricted coordinate gives one factor $c_G\beta^{-d/2}e^{-dD\sup w_{ij}}$ per interior site and tree edge. The unrestricted root frame integrates to one. [Product, conjugation and inversion of the source chord](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean#L146-L170) · [Exact finite frame and face-word replay](check_directional_small_curvature.py)

Apply both bounds also at $w=0$. The common term $-(3d/2)V\log\beta$ cancels in the ratio. If $0\le w_{ij}\le M$, the absolute difference between the left side of (1) before taking the limit and its stated right side is bounded by

$$
C_G\left[\frac1D+\frac{L}{n}\left(1+M+\frac{\log\beta}{D}\right)\right]
+d\sum_{\substack{i<j\\\text{planes}}}
\sum_{\substack{Q\\\text{partition cubes}}}|Q|\,\big(\sup_Q w_{ij}-\inf_Q w_{ij}\big).
\tag{3}
$$

Rounding cube vertex counts to their volume fractions costs at most the displayed $L/n$ term. Taking the lattice limit and then $L\to\infty$ proves (1). Bound (3) also proves uniformity over families of profiles with a common bound and uniformly vanishing integrated cube oscillations. All constants here are for the fixed source group.

**Bounded real weights.** For arbitrary $\beta>0$ put $b_n=(\log\beta)/(2D)$ and write $u_+=\max(u,0)$. When some weights can be negative, the finite-limit expression on the right side of (1) becomes the possibly $n$-dependent quantity

$$
-d\int_{[0,1]^4}\left[\max_T\sum_{\substack{ij\in T\\\text{tree edges}}}
(b_n+w_{ij}(z))_+ - 3(b_n)_+\right]d^4z .
$$

The difference tends to zero if $(\log\beta)_+/(nD)\to0$. Indeed (2) prices a tree edge at most $C_G e^{-dD(b_n+w_{ij})_+}$. For the lower bound replace each relative radius by $e^{-D(b_n+\sup w_{ij})_+}/16$. This still bounds every price times its coefficient by $1/2$, even when that coefficient is below one. Clipping has Lipschitz constant one and the boundary cost is bounded by (3) with $M=\max_{ij}\sup |w_{ij}|$ and $(\log\beta)_+$ in place of $\log\beta$. If $d=0$, $H(s)\ge a$ at every positive small radius. Continuity from above gives the Haar atom at $I$ mass at least $a$. Setting every link to $I$ bounds both partitions between $a^{4V}$ and one for all positive couplings, giving rate zero without any condition on $\log\beta$.
