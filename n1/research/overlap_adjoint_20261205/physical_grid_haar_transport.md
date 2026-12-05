# Haar coordinates for rotating a physical intermediate grid at fixed terminal links

Issue #305, adjoint overlap C14. Input main `af483e688aa8d02af447e4aa864f995092bcb720`. Human operator Li Botao, OpenAI Codex `/root/phase_review` (derivation). Use the [fixed-grid quartet calculation](physical_grid_quartet_volume.md) with $N=32b$, intermediate spacing $\ell=b/k$, and $1\le w\le\ell$ fine bonds at the end of each intermediate straight edge. The reference measure on fine links is product normalized fundamental $SU(2)$ Haar; the gauge and Majorana weights are restored below. Orient each stored line from $Y$ to $Z$ so that its product $W_{YZ}$ transforms as $g_Y W_{YZ}g_Z^{-1}$. All terminal root frames are fixed to one.

### Exact coordinates on every prescribed terminal fiber

First change coordinates on the mutually edge-disjoint intermediate lines. On each line keep its first $\ell-w$ fine links and their ordered product $A$ (empty product one). On its last $w$ edges let $P_j$ denote the product of the first $j$ of these suffix links, $P_0=1$. Replace the last suffix prefix by the whole intermediate link $W=AP_w$. Successive left translations by the preceding prefix, then by $A$, turn the fine product Haar into independent Haar for the unchanged initial links, $P_1,\ldots,P_{w-1}$ and $W$. Fine links off the grid are untouched. Shared endpoint vertices do not identify fine *edges*. All straight terminal links are products of these intermediate $W$'s with the original orientation, including the periodic wraps.

Choose a forest of intermediate vertices rooted exactly at the terminal vertices. Include first all but the last intermediate segment on each positive straight terminal edge. These chains meet only at terminal roots; their interiors contain no other terminal root. Complete the forest by attaching uncovered vertices to covered vertices without joining two trees. Fix its oriented edge values to those of a chosen seed, with inversion for a backwards forest edge. Write $\bar W$ for the representative with these fixed forest values. Every intermediate configuration has unique coordinates
$$
 W_{YZ}=g_Y\bar W_{YZ}g_Z^{-1},\qquad g_R=1\quad(R\text{ a terminal root}).
$$
For example on an away-oriented forest edge $Y\to Z$, $g_Z=W_{YZ}^{-1}g_Y\bar W_{YZ}$, which recursively determines all other frames. Forest products disintegrate into independent Haar $g_Y$ at the nonterminal roots, by successive inversion and translation on each new edge. Conditional on them, the nonforest representatives are independent Haar by left and right translation. On each straight terminal line its unique reserved last edge is nonforest. The fixed forest segment products times that single representative equal the prescribed terminal link. The terminal endpoint frames are one. Replacing each reserved representative by the terminal product is again a Haar translation with distinct solved variables. This gives a version of the reference conditional Haar law for **every** prescribed set of terminal products. The nonterminal $g_Y$ and the remaining nonforest representatives are still independent product Haar in that fiber.

For each intermediate edge put
$$
 X=\log[(A^{-1}W)(A^{-1}\bar W)^{-1}],\qquad
 \bar P_j=e^{-jX/w}P_j\quad(1\le j<w),\qquad
 \bar P_0=1,\quad \bar P_w=A^{-1}\bar W .
$$
Choose the principal traceless anti-Hermitian logarithm except at $-1$, where a Borel traceless logarithm of operator norm $\pi$ is chosen. Thus $\|X\|\le\pi$ and $e^X A^{-1}\bar W=A^{-1}W$ at all inputs. Conditioned on the initial fine links and all grid $W$ coordinates, the changes of the first $w-1$ prefixes are independent Haar translations. Consequently the complete jointly stored variables are independent Haar on their product spaces: the off-grid links, the initial fine links, the free nonforest representatives, the stored suffix prefixes $\bar P_j$, and all nonterminal frames $g_Y$. Prescribing terminal links only fixes the solved nonforest entries. Write $z$ for the collection other than the frames, and $d\nu(z)$ for its product Haar law. Each terminal fiber now has the exact reference law $d\nu(z)\prod_Y dg_Y$ over free frame vertices.

For fixed $z$, reconstruct with $P_j=e^{jX/w}\bar P_j$ also at $j=w$, and take successive prefix ratios. The $j$th modified suffix link relative to its value $\bar U_j$ at all frames one is exactly
$$
 U_j(g,z)=\bar P_{j-1}^{-1}e^{X/w}\bar P_{j-1}\,\bar U_j.
$$
Every changed link thus has geodesic distance $\|X\|/w\le\pi/w$ from the representative, and the target $W$ holds exactly. Off the logarithm cut this agrees with distributing the endpoint logarithm by conjugation with the representative suffix transports used in [the seed construction](physical_grid_quartet_volume.md). Indeed $X$ is the conjugate of $\log(\bar W^{-1}W)$ by $\bar P_w$. At the cut, taking the conjugate of a fixed endpoint choice also yields an allowed Borel logarithm. Distinct choices there have the same displacement bound.

In particular for any assigned frames $h_Y$ fixing the terminal roots, $(z,g)\mapsto(z,hg)$ is a measurable bijection with inverse $(z,g)\mapsto(z,h^{-1}g)$. Its fine realization sends every $W_{YZ}$ to $h_YW_{YZ}h_Z^{-1}$ and preserves reference Haar on the exact terminal fiber. A fine bond moves by at most $2\pi/w$ comparing two arbitrary frame values at the same $z$. Starting at the representative improves this to $\pi/w$. These statements include all fine-link inputs, even ones of zero original gauge weight. A field on the boundary of the plaquette support need not remain admitted.

### Disintegration of the actual densities

For a fixed terminal fiber let $a(U)$ denote any nonnegative original density relative to its Haar reference, and $f$ any bounded measurable test. On a transverse point with positive conditional mass, the exact conditional reading is
$$
 \mathbb E_a[f\mid z]=
 \frac{\int f(U(g,z))a(U(g,z))\prod_Y dg_Y}
      {\int a(U(g,z))\prod_Y dg_Y}.
$$
The factors $a$ are essential. A left translation of frames need not preserve their physical law. At a fixed $z$ the actual mass of a translated set is exactly the integral of $a(U(hg,z))$ over its original Haar coordinates; no Jacobian or assumption that the original density is positive on the inverse image enters this identity.

For the charged four-mode reading, use $a(U)=\mathcal W_\beta(U)p_{\rm red}(U)$ on configurations with four zero modes of the specified single chirality and zero elsewhere. Here $\mathcal W_\beta$ is the original plaquette density and $p_{\rm red}$ the product of square roots of all nonzero fine singular values. The rank-four anomalous coefficient from this sector has density $a(U)g(U)$ with $g(U)$ the physical four-volume in the [grid theorem](physical_grid_quartet_volume.md); the argument $g$ in $U(g,z)$ labels the frames and $g(U)$ is the scalar volume. Both densities use the actual fine overlap at the reconstructed links. The original massless vacuum density vanishes on this sector. An expectation with respect to $a$ is a reading in the reduced four-mode sector.

Choose the forest values from the smooth detected seed so that its coordinates are $(1,z_*)$. On this fiber the deterministic construction at $z_*$ reproduces the equal-spread perturbation for every regular frame. At its parameters $k=3^{\lfloor j/14\rfloor}$, $w=k^8$, $b=3^j$ of the grid theorem, its original gauge estimate and reduced-Pfaffian estimate give uniformly in these frames
$$
 e^{-\epsilon_N}a(U(1,z_*))\le a(U(g,z_*))\le
 e^{\epsilon_N}a(U(1,z_*)),\qquad
 \epsilon_N\le C[(1+\beta)k^4(w^{-1}+N^{-2})+k^4/N+k^5w^{-3/4}] .
$$
At its logarithmic coupling $\epsilon_N\to0$. The physical volume has Haar frame mean at most $C k^{-8}$ by the four-mode estimate. Consequently at the seed transverse coordinates the **weighted** conditional mean is at most $C e^{2\epsilon_N}k^{-8}$, with strictly positive denominator. Markov's inequality also bounds the weighted conditional probability of $g(U)>M k^{-8}$ by $C e^{2\epsilon_N}/M$ for $M>0$.

These ratios extend with any strictly positive slack to a nonempty open transverse neighborhood at each fixed sufficiently fine cutoff. To see this, fix $z_*$ and vary $z$ in the product coordinates with the terminal links held fixed. For almost every frame, none of the finitely many relative logarithms at $z_*$ has argument $-1$: any edge having a free endpoint has a Haar endpoint factor after fixing the other endpoint, while an edge with both frames one has identity relative product. Thus $U(g,z)$ is continuous in $z$ at $z_*$ for almost every $g$. There the smooth-seed construction has a strictly open gauge collar, a positive fifth gap and unchanged index. These imply exactly the same four chiral zeros locally; the isolated kernel projection, its measured four-volume, and the reduced Pfaffian are continuous. On the full finite fiber the two densities extended by zero off the stated sector are bounded: the nonzero singular values are at most one, $0\le g(U)\le1$ and $\mathcal W_\beta$ is bounded at fixed $N,\beta$. Dominated convergence along every sequence $z\to z_*$ proves continuity of both frame integrals at $z_*$. The positive denominator then gives, for example, an open set $O_N$ of positive transverse Haar measure and positive reduced mass with
$$
 \int_{z\in O_N} a(U)g(U)\,dU_{\rm fiber}
 \le 2C e^{2\epsilon_N} k^{-8}
        \int_{z\in O_N}a(U)\,dU_{\rm fiber}.
$$
The same inequality holds on every measurable subset of $O_N$, since the conditional estimate holds there pointwise. It concerns the terminal links of the given smooth seed; applying it uniformly to other prescribed fibers would require uniform seed hypotheses there. The Haar coordinates themselves work on all fibers. The size of $O_N$ in the unrestricted four-mode or vacuum normalization is uncontrolled, and the conditional mean under the anomalous density $a g$ would require the ratio of the second to the first volume moment instead.
