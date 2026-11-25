# The October stress-trace coefficient at two Wilson lattice sites

Fix a positive input penalty and an extraction order for the October $SU(2)$ Wilson family $C$. The construction supplies a refinement, a physical table $S$ on that refinement and a final witness $F$. There exists one lattice operator label $v$ with $S.\mathrm{classTokens}(v)=(4,\mathrm{center}(F))$, the degree-four stress trace centered in the designated phase. The insertion $C.\mathrm{insertion}(N,p,v)$ is evaluated with its prescribed dependence on the mesh index $N$ and period index $p$. [Funded theorem](OctoberWilsonTraceSites.lean)

For separation $r>0$, October's $\mathrm{timePair}(r)$ has time coordinates $-r/2,r/2$ and zero spatial coordinates. At lattice spacing $a_N$ the map $\mathrm{address}(a_N,x)$ takes each coordinate of $x$ to $\lceil x/a_N\rceil$. The source's $\mathrm{wrap}$ projects both addresses onto the periodic lattice. With $p(k)$ the extracted period order, the result is

$$
\lim_{r\downarrow0}\lim_{k\to\infty}\lim_{N\to\infty}
 r^8\log^2(r^{-1})\,
 C.\mathrm{finiteMoment}\!\left(N,p(k),(v,v),
 \mathrm{wrap}\circ\mathrm{address}(a_N,\mathrm{timePair}(r))\right)
 =\frac{9}{\pi^4}.
$$

At fixed separated positions, the physical ceiling addresses converge to those positions. The full mesh limit gives the smooth finite-period row. Its outer limit at the same positions is the unselected correlation. For each $\varepsilon>0$, the final bound holds for every sufficiently small $r>0$, then every sufficiently large $k$ at that $r$, then every sufficiently large $N$ at that $(r,k)$. [Position limits](OctoberWilsonRawSites.lean) · [Ceiling-address estimate](OctoberWilsonCeilingSites.lean)

For a pair of grade-four fields, the degree-zero OPE bounds the difference of the designated and unselected readings by $2r^{-15/2}$ for sufficiently small $r>0$. Thus the absolute weighted difference is at most $2r^{1/2}\log^2(r^{-1})$, which tends to zero. Both readings give the designated trace coefficient $3\dim_{\mathbb R}\mathfrak{su}(2)/\pi^4=9/\pi^4$. [Phase transfer](OctoberUnselectedTraceTransfer.lean) · [Dimension calculation](SU2Dimension.lean) · [Kernel receipt](raw_trace_sites_replay.json)
