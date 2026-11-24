# Spatial propagation with the terminal gluino pinned

Li Botao, human operator. OpenAI Codex. At depth $j\ge1$ put $b=3^j$, the fine side length of a terminal cell, and $p=2/(b-1)$, the coefficient of the true terminal pin. Let $Q=Q_{(j)}$ be the repeated forest coisometry and $P=Q^\dagger Q$ its orthogonal projection. Each fine site belongs to exactly one row block of $Q$. The associated spin-color matrix is $b^{-2}$ times a unitary parallel transport. At a fixed compact history the unpinned precision is $D=D_W(m)$ and the pinned one is $L=D+pP$. Write $r$ for the fine graph distance between sites $x,y$.

On any history with $\operatorname{Re}D\ge hI$, $0<h\le1$, there are numerical constants $C,c>0$ independent of depth, volume, links and mass such that

$$
\begin{aligned}
\|(D^{-1})_{xy}\|&\le 2h^{-1}e^{-chr},\\
\|(L^{-1}-D^{-1})_{xy}\|&\le C h^{-11} b^{-5}
                    e^{-cr\min(h,1/b)},\\
\|(L^{-1})_{xy}\|&\le C h^{-11}\{e^{-chr}+(1+r)^{-5}\}.
\end{aligned}                                                       \tag{1}
$$

For $h>1$ one can use $h=1$. Multiplication on the right by the unitary site-diagonal charge inverse preserves the entry bounds.

**Conjugation and projection.** For any real site function $f$ of graph Lipschitz constant one, let $W$ multiply by $e^{tf}$ at fine sites and let $W_c$ multiply by the same weight at the root of each terminal cell. Within a cell the oscillation of $f$ is at most $4b$. Set $Q_t=W_cQW^{-1}$ and $R_t=WQ^\dagger W_c^{-1}$. Their norms are at most $e^{4bt}$ and their differences from $Q,Q^\dagger$, respectively, are at most $e^{4bt}-1$. This follows by factoring out the root weight separately on each disjoint cell. Thus $\|WPW^{-1}-P\|\le e^{8bt}-1$. The eight unitary projector hops of $D$ give $\|WDW^{-1}-D\|\le8(e^t-1)$. For $0\le t\le\min(h,1/b)/256$, use $p b\le3$ and $e^s-1\le2s$ for $0\le s\le1/2$. The combined error is at most $64t\le h/4$. The inverses of $WDW^{-1}$ and $WLW^{-1}$ have norm at most $2/h$. For $D$ alone use $t=h/32$ in the eight-hop bound; applying $f(z)=\operatorname{dist}(z,y)$ gives the first line of (1) with exponent $h/32$.

Write $G=WD^{-1}W^{-1}$ and $G_L=WL^{-1}W^{-1}$. For $t\le h/256$ each entry of $G$ is bounded by $2h^{-1}\exp[-h\operatorname{dist}(x,y)/64]$. A ball on the four-torus lifts into an integer lattice ball, so the sum of this exponential in any row or column is at most $C h^{-4}$, by summing on the covering lattice. Summing individually over the fine sites in each cell gives

$$
\|(G R_t)_{x,\cdot}\|,\quad \|(Q_tG)_{\cdot,y}\|\le C b^{-2}h^{-5}.
$$

Here the first norm maps the whole coarse Hilbert space to the spin-color space at $x$, and the second acts in the opposite direction at $y$. The sum of the block norms bounds each operator norm. The factor $e^{4bt}$ in each transported row is bounded by two. The two-sided resolvent identity is exact even when $D$ is nonnormal:

$$
G_L-G=-p\, G R_t (I-pQ_tG_L R_t)Q_t G .
$$

The middle factor has norm at most $1+8p/h$. Undo conjugation with $f(z)=\operatorname{dist}(z,y)$ and $t=\min(h,1/b)/256$. This proves the second line of (1). For the third line use $e^{-\min(s,u)}\le e^{-s}+e^{-u}$ and $b^{-5}e^{-cr/b}\le C(1+r)^{-5}$.

**On the signed conditional law.** Use $d,e$ and the volume restrictions of the [prescribed-terminal proof](prescribed_terminal_sources.md). Take $h=\min(1,m+d)>0$. Its good set has probability at least $1-e$ separately for every absolute source tensor norm, including the vacuum. For $2k$ unit original rows at individual sites, partitioned into two groups of odd size at distance $r$, $k\ge1$, the modulus of the pinned coefficient integrated in absolute value and divided by its own physical signed partition is bounded by

$$
\frac{C(2k-1)!!\,h^{-(k+10)}}{1-2e}
\bigl[e^{-chr}+(1+r)^{-5}\bigr]
+\frac{e h^{-k}}{(1-e)(1-2e)} .                                   \tag{2}
$$

Every matching crosses the separation. Bound one pair by (1) and each other by $h^{-1}$. On the exceptional set use its own $F_k$ probability and signed partition comparison. These estimates hold for arbitrary terminal links, and also after multiplying by any gauge spectator of supremum one. For integrated terminal gluino the corresponding bound uses only the first line of (1), so the good-set term is $2(2k-1)!!h^{-k}e^{-chr}/(1-2e)$.

In particular for $g_N^2=K/\log N$, fine spacing $a=\ell/N$, $m\ge-(1-\eta)d$, $0<\eta<1$, $r\ge s/a$ with $s>0$ fixed, the two-row coefficient ($k=1$) in (2) times $a^{-3}$ tends to zero uniformly over depth and terminal gauge field. This is the engineering factor for two dimension-$3/2$ gluino fields. Smearing at this normalization with uniformly summable quadrature weights preserves the conclusion. Additional current or operator renormalizations require their own powers in (2).

**A sharp power with the original pinned density.** On a fine isotropic $b^4$ torus with one terminal cell use identity spatial terminal links and temporal holonomy $i\sigma_3$. Use temporal antiperiodic spin and the [flat staircase](../intrinsic/iterated_cycle_body.md). On the two color directions perpendicular to the holonomy axis the seam acts as identity on spin-color fields. After transporting endpoints by their actual nested forest to their common terminal frame, $P$ is the projection onto constants on that plane. On constants, $D=D^\dagger=mI$. Thus for every $m>0$ and all $x,y$ the difference restricted to this plane is exactly

$$
(L^{-1}-D^{-1})_{xy}=-\frac{p}{b^4m(m+p)}I .                       \tag{3}
$$

This also occurs as the fixed-volume $g\downarrow0$ limit of the difference of the two *separately normalized* physical conditional two-point coefficients, with their common charge factor removed. Indeed a zero-cost history must have flat fine links and every outgoing link exactly equal to the common transported path. In simultaneous tree frames, successively lifting the prescribed flat links gives the unique zero-cost history: internal tree links are identity, flatness forces every internal link to be identity, and every boundary-crossing spatial or temporal link equals its specified coarse link. Iterate over the finite depth; any remaining root rotation stabilizing the data preserves the plane and (3). The exact positive gauge measures concentrate there, since the continuous tree cost has a positive minimum off each neighborhood and the normalized kernel error is bounded by $C_b g^2[1+\log(1/g)]$ on this fixed compact space. Compare to a fixed smaller neighborhood of positive Haar mass and lower cost. Both physical Pfaffians are continuous, strictly positive at the minimum and bounded on the whole space for $m>0$. The transported two-point tests are continuous there and all inverses have norm at most $1/m$. Concentration gives (3) for the difference of their limiting expectations. Components may equivalently be contracted by the normalized trace on the transported spin-color plane.

Take sites with $r=(b-1)/2$ and fix $0<m\le1$. Then $b^5$ times the scalar magnitude in (3) tends to $2/m^2$ as $j\to\infty$. In the same nested limit the unpinned inverse is bounded by $2m^{-1}e^{-mr/32}$. Hence even the physically integrated pinned coefficient admits no uniform estimate $o(r^{-5})$ over depth and weak coupling at this prescribed flat terminal field. A signed critical-mass source bound still requires control outside the proved window.
