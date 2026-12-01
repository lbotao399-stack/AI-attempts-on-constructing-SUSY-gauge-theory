# Uniform compact coercivity of the complete gauge history

Human operator Li Botao. OpenAI Codex, Wilson agent, 24 November 2026. Take any sequence of gauge fields $U_0,\ldots,U_j$ on compatible periodic side-three block lattices. Write $v_{i,e}=V_g(U_{i,e},U_{i-1})$ for the nonnegative dimensionless potential of its actual normalized $81$-path kernel, relative to the exact common-path scalar $K_0(g)$. The [complete compact filling inequalities (5)–(10)](../../stage40_20261124/compact/averaged_compact_coercivity.md) give the inputs below. For any fields, depth $j$ and positive kernel widths,

$$
 S_W(U_j)\le C\left[S_W(U_0)+\sum_{i=1}^j\sum_e v_{i,e}\right]. \tag{1}
$$

One may take $C=27^4\,48\cdot448\,(189\sqrt2/2)^2$. The same estimate holds locally in the backwards boxes in (9). This uses every normalized compact block and the original Wilson energy. The constants do not depend on volume, depth, curvature or coupling.

## A translated closed contour in one block

At one coarse edge let $T=P_0$ be the thin transport and $M=81^{-1}\sum_r P_r$ the arithmetic quaternion mean of the complete paths, with $r\in\{0,1,2\}^4$. Write $t=\sqrt{\det M}$, $q=\operatorname{Tr}(V^{-1}M)/2$ for prescribed output $V$, $v=V_g(V,U)$, and $d=81^{-1}\sum_r\|P_r-T\|^2$ in the fundamental operator norm. Quaternion norm and scalar product are Euclidean. With normalized discrete average $\mathbb E_r$, the exact identities and the filling bound give

$$
\begin{split}
 \|V-M\|^2&=(1-t)^2+2(t-q), &4(t-q)&\le v,\\
 1-t&\le d/2, &\mathbb E_r\|P_r-M\|^2&=1-t^2\le d,\\
 \sum_e d_e&\le14\sum_p\|I-U_p\|^2=7 S_W(U). \tag{2}
\end{split}
$$

For a reversed oriented edge use $V^\dagger,P_r^\dagger,M^\dagger$. Each estimate is unchanged. In the last inequality one may restrict the edges and retain only the plaquettes in their complete certified fillings. Those fine plaquette bases lie within distance six in the coordinate maximum norm of three times the coarse edge base. Indeed every original step word goes from $0$ to $r$ to $r+3\hat\mu$ to $3\hat\mu$ and then back to $0$. Sorting an adjacent inverted pair swaps *distinct* axes, preserving the order of the steps in each axis. Every coordinate of every intermediate vertex is therefore a coordinate value of a prefix of the original one-axis subsequence, and lies between $0$ and $5$. Cancellations only remove adjacent inverse steps.

Let a coarse closed contour have $L$ oriented edge occurrences. For its common-offset ordered fine product, replace each of the $L$ paths by its own arithmetic mean. Telescoping the product first around the means, then telescoping the changed prefix of each linear term, gives

$$
 \left\|\mathbb E_r\prod_{a=1}^L P_{a,r}-\prod_{a=1}^L M_a\right\|
 \le \sum_{a<b}\mathbb E_r\big[\|P_{a,r}-M_a\|\,\|P_{b,r}-M_b\|\big]
 \le\frac{L-1}{2}\sum_{a=1}^L d_a . \tag{3}
$$

The expectation of the terms linear in the deviations vanishes; intervening factors in the remainder are paths or means of norm at most one. This holds also for repeated edges. Replacing $V_a$ by $M_a$ costs at most $\sum_a[\sqrt{v_a/2}+d_a/2]$. At common $r$ the root connectors on adjacent edges cancel, leaving a conjugate of the translated fine contour dilated by three. For a square of side $n$ with holonomy $W_n(V)$ this proves

$$
 \|I-W_n(V)\|\le\mathbb E_r\|I-W_{3n}(U;3X+r)\|
       +\sum_{e\in\partial W_n}\left[\sqrt{v_e/2}+2n d_e\right]. \tag{4}
$$

Here $X$ is the base of the coarse square, $\partial W_n$ includes its $4n$ ordered edge occurrences, and the fine square has the same orientation. Taking an expectation after multiplying all four sides at a common offset is essential for (3)–(4).

## Summable boundary errors under all previous blocks

After expanding a final plaquette to side $n=3^s$, its offsets are uniform in $\{0,\ldots,n-1\}^4$ by base-three digits. For an edge function $a_e$, let $B_n a$ sum its absolute boundary occurrences for a side-$n$ square and average over these $n^4$ offsets at each base $nX$ and each of six positive orientations. This is a nonnegative matrix acting on nonnegative edge values. It has exact row sum $4n$ and column sum $6/n^3$. In each of three transverse plane orientations the given edge occurs on the two parallel sides of $n$ square translates each. The decomposition of starts as $nX+r$ is a bijection before counting occurrences. Consequently, including quotient tori with repeated edge occurrences,

$$
 \|B_n\|_{2\to2}\le\frac{\sqrt{24}}{n},\qquad
 \|B_n\|_{1\to2}\le\|B_n\|_{1\to1}=\frac6{n^3}. \tag{5}
$$

For the original side-$b=3^k$ square use the exact ordered filling by $b^2$ elementary plaquettes in its plane. One can append tiles in rows, canceling the internal edges and conjugating each tile by the boundary prefix. Unitarity gives the sum of elementary chords. Averaging these sums over $b^4$ offsets gives row sum $b^2$ and column sum $b^{-2}$: each fine plaquette occurs in exactly $b^2$ starts of its plane. This matrix has $\ell^2$ norm at most one. No large square is repeatedly filled by the smaller squares while propagating the link errors in (4).

For the global estimate temporarily set $x_i=\sqrt{S_W(U_i)}$, $z_i=\sum_e v_{i,e}$ and $E=x_0^2+\sum_{i=1}^j z_i$. Iterate (4), apply the original filling only at the last stage, then use (2) and (5). The Wilson norm is $\sqrt2$ times the $\ell^2$ norm of the plaquette chords. For each $1\le k\le j$ one obtains

$$
\begin{split}
 x_k&\le x_0+\sqrt{24}\sum_{i=1}^k 3^{-(k-i)}\sqrt{z_i}
       +84\sqrt2\sum_{i=1}^k9^{-(k-i)}x_{i-1}^2\\
 &\le \sqrt{28E}+\frac{189\sqrt2}{2}\max_{0\le i<k}x_i^2. \tag{6}
\end{split}
$$

Indeed $1+24\sum_{s\ge0}9^{-s}=28$, and $84\sqrt2\sum_{s\ge0}9^{-s}=189\sqrt2/2$. Define $D=189\sqrt2/2$. If

$$
 E\le\frac1{448D^2},
$$

then $4D\sqrt{28E}\le1$. Starting from $x_0\le\sqrt{28E}$, (6) gives $x_k\le2\sqrt{28E}$ for every $k$. This argument needs a small energy only on the backwards box for the chosen output site, as follows.

## Local energy and arbitrary compact configurations

Fix one site $X$ of the level-$j$ lattice. At level $i$ let the plaquette base box $B_i(X)$ have center $3^{j-i}X$ and coordinate maximum radius $12(3^{j-i}-1)$, with periodic projection. Use $B_i'(X)$ for the edge base box with radius increased by two. Write

$$
 x_i^2=2\sum_{p:\,\mathrm{base}(p)\in B_i(X)}\|I-U_{i,p}\|^2,
 \quad z_i=\sum_{e:\,\mathrm{base}(e)\in B_i'(X)}v_{i,e},
 \quad E_X=x_0^2+\sum_{i=1}^j z_i . \tag{7}
$$

For (6) started from all plaquettes in $B_k(X)$, a side-$n=3^{k-i}$ expanded square at level $i$ has edge bases within distance $2n$ of $n$ times its original base. For $n=1$ the extra two in $B_i'$ suffice. For $n\ge3$ the extra margin from $nB_k$ to $B_i$ is $12(n-1)\ge2n$. All fillings of these level-$i$ edges are in $B_{i-1}$, since $3(R_i+2)+6\le R_{i-1}$ for $R_i=12(3^{j-i}-1)$. At the original level a side-$b=3^k$ filled square uses bases at displacement at most $2b-2$ from $b$ times its original base, within its $12(b-1)$ margin. Thus all positive matrices used in (5) and (6) can be restricted to those boxes, with their unrestricted norm bounds. The same statements on projected boxes follow by lifting each path with its multiplicity and counting matrix rows and columns on the period quotients. In particular (6) applies to the entire list (7) with $E=E_X$.

There are exactly six final plaquettes based at $X$ counted by orientation, each of Wilson energy at most eight. Combining saturation and the small-energy bound gives, at arbitrary local energy,

$$
 2\sum_{p:\,\mathrm{base}(p)=X}\|I-U_{j,p}\|^2
 \le \max\{112,48\cdot448D^2\}\,E_X=48\cdot448D^2 E_X. \tag{8}
$$

At a given scale put $n=3^{j-i}$. The centers $nX$ are spaced by $n$ sites, and each interval of radius $12(n-1)+2$ contains at most $27$ such centers per coordinate, including periodic projection. Thus for any set $A$ of final sites,

$$
 \begin{split}
 S_W(U_j;A)&\le 48\cdot448D^2\sum_{X\in A} E_X,\\
 \sum_{X\in A}E_X&\le 27^4\left[S_W\!\left(U_0;\bigcup_{X\in A}B_0(X)\right)
 +\sum_{i=1}^j\sum_{e:\,\mathrm{base}(e)\in\bigcup_{X\in A}B_i'(X)}v_{i,e}\right]. \tag{9}
 \end{split}
$$

This proves (1) and its local form. The backwards boxes have bounded radii in terminal lattice units. Most original sites can belong to an individual box when $j$ is large; (9) counts its original energy with its actual support.

## Outgoing staircase chords

For a further arbitrary coarse field $V$, the original full-coordinate compact filling theorem gives

$$
 \sum_{e\ \mathrm{nonforest}}\|U_{j,e}'-E(V)_e\|^2
 \le1704\,\bigg[S_W(U_j)+\sum_e V_g(V_e,U_j)\bigg]
 \le 1704C\bigg[S_W(U_0)+\sum_{i=1}^{j+1}\sum_e v_{i,e}\bigg]. \tag{10}
$$

The primes refer to its exact compact forest coordinates. To localize to selected outgoing nonforest links, retain the plaquette and outgoing-edge occurrences in their original residual and path fillings (12) of that theorem. Apply (9) to the bases of the retained plaquettes. This gives (10) with precisely the union of those backwards boxes and the outgoing kernel edges used by the fillings. For common $g$ the full history scalar divided by $g^2$ is the negative logarithm of the gauge weight relative to the retained product of exact $K_0(g)$'s. For unequal widths the corresponding lower bound uses their maximum squared together with the original Wilson coupling squared. Every color, rough gauge field, winding and normalized denominator remains present. The estimate controls the unshifted physical gauge integrand through all scales. Curved-exterior relative action subtraction, a normalized history integral with its fine volume factors and its Majorana/source logarithm are additional questions. This argument makes no assumption about the sign of the separate ordered-path reference $S_j$.
