# Connected scalar mass coefficients in the physical signed Wilson trace

On the thermal adjoint Wilson–Majorana lattice, shift the original bare mass $m$ by $\delta_y$ at each marked spacetime site $y$. The spacetime periods are at least four. The coefficient
$$
 [\prod_{y\in S}\delta_y^{k_y}]\, Z(m+\delta)/Z(m)
$$
uses the original signed thermal vacuum $Z(m)$ and the factorials of its Grassmann exponential. Here $S$ is the set of marked sites and $1\le k_y\le6$. In particular $k_y=6$ saturates all twelve fine Majorana coordinates at that site. The pure gauge coupling is positive and arbitrary.

**The one-site Gram bound.** On a spatial slice let $B_m$ be the canonical coherent one-particle matrix, with diagonal $z=4+m$ and nearest-neighbor entries minus half the unitary adjoint hops, including the spatial spin seams. For $m>-1$, the one-slice coefficient for a fixed subset $I$ of marked coherent modes is positive semidefinite and bounded relative to the full Fock density by $\det[(B_m^{-1})_{I,I}]$. This is the Gram determinant of the corresponding half-conjugated annihilation rows, as in equations (4)–(8) of the [complete local mass calculation](../../intrinsic_covariance_20261125/local_mass_sources.md). The time-ordered contraction there bounds the physical normalized coefficient by the product of the slice bounds via Schatten Hölder. At a common time the coefficient itself is nonnegative.

Each diagonal matrix element of $B_m^{-1}$ is at most
$$
 c(m)=\frac1{V_s}\sum_{\substack{p\\\mathrm{periodic\ spatial\ momenta}}}
          \frac1{z-\cos p_1-\cos p_2-\cos p_3},
$$
where $V_s$ is the spatial site count. In fact $z>3$ and the absolutely convergent Neumann series expands every entry into spatial walks with weight $2^{-n}z^{-n-1}$ for length $n$. Each closed walk has a diagonal matrix element of its unitary transport of modulus at most one. The flat, periodic scalar walk gives exactly the displayed bound. Hadamard's inequality on the positive Gram matrix therefore gives a bound $c(m)^{|I|}$. There are $\binom{6}{k_y}$ choices of coherent modes for $k_y$ marks at $y$. Consequently
$$
 \left|[\prod_{y\in S}\delta_y^{k_y}]\frac{Z(m+\delta)}{Z(m)}\right|
 \le\prod_{y\in S}\binom6{k_y}c(m)^{k_y}.
 \tag{1}
$$
The same estimate holds with bounded physical spatial gauge multipliers at any chosen times, at the cost of the product of their suprema. In the one-slice transfer each such multiplication commutes with the pointwise positive coefficient and gauge density. The resulting coefficient factors through two unmarked half transfers with a bounded middle operator, so the same time-ordered Hölder proof applies.

**Uniform constant.** For a periodic axis of length $n$ its heat factor at parameter $t>0$ is
$$
 n^{-1}\sum_{\substack{j=0,\ldots,n-1\\\mathrm{periodic\ momenta}}}
 e^{t\cos(2\pi j/n)}
 =I_0(t)+2\sum_{\substack{l\ge1\\\mathrm{positive\ windings}}}I_{ln}(t).
$$
Here $I_j$ is the modified Bessel function of integer order $j$. The Fourier series follows by expanding $\exp[t(w+w^{-1})/2]$ and projecting onto powers divisible by $n$. For $t>0$ one has $0<I_{j+1}(t)/I_j(t)<1$. Indeed the series derivative of $t^{-j}I_j(t)$ equals $t^{-j}I_{j+1}(t)$, and the logarithmic derivative of its integral representation is the mean of $u$ in the positive density proportional to $e^{tu}(1-u^2)^{j-1/2}$ on $(-1,1)$. Thus the heat factor decreases with the axis length. Integrating the product of the three factors against $e^{-zt}\,dt$ shows that $c(m)$ is largest on the $4^3$ box. There each cosine has values $1,0,-1$ with multiplicities $1,2,1$. Therefore
$$
 c(m)\le\frac1{64}\sum_{\substack{j=0,\ldots,6\\\mathrm{binomial\ multiplicities}}}
 \binom6j\frac1{1+m+j}.
$$
At $m=0$ the right side equals $127/448$ by integrating $(1+s)^6/64$ on $[0,1]$. Throughout $|m|\le1/2592$ it is bounded by $(2592/2591)(127/448)<2/7$. [Bessel recurrence and integral](../wilson/signed_window/temporal_plaquette_transfer.md) · [Transfer normalization](wilson_majorana_transfer_compression.md)

**Summing connected supports.** Join two distinct sites at periodic max-distance at most one, the graph in the original October cover definition. Its maximal degree is $3^4-1=80$. For each connected $S$ of size $s$ through a fixed site, take its rooted depth-first spanning tree with any fixed ordering of the neighbor offsets. The plane rooted tree shape and its edge offsets reconstruct $S$, including on the torus. The number of such shapes is the Catalan number $\binom{2s-2}{s-1}/s\le4^{s-1}$. At most $320^{s-1}$ such supports contain the root. Traverse the tree edges twice, obtaining $2s-1$ successive vertices. Partition this list into consecutive groups of at most $2B+1$ vertices; the middle vertex of each group is within distance $B$ of all vertices of the group. The max-balls about consecutive centers contain adjacent group endpoints and their union is connected. Thus for the original positive integer cover radius $B$,
$$
 \operatorname{coverNumber}(B,S)
 \le \left\lceil\frac{2s-1}{2B+1}\right\rceil
 \le 1+\frac{s-1}{B}.
$$
The middle group vertices use the original torus sites. [Native connected cover](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Support.lean#L51-L72)

For full site saturation (1) costs at most $(2/7)^{6s}$. More generally include all scalar powers on $S$ with at most $s/3$ missing pairs, namely $\sum_{y\in S}(6-k_y)\le s/3$. Insert the weight $(1/64)^{6-k_y}$ at each site and remove at most $4^s$. Summing (1) over all allowed degrees costs at most $a^s$ where
$$
 a=4(2/7+1/64)^6,\qquad
 320a=\frac{30267225703125}{31581162962944}<\frac{97}{100}.
$$
For the [October early exponent $103$](funded_wilson_minor_jets.md), the sum of these absolute physical coefficients times $\exp[103\operatorname{coverNumber}(B,S)]$, over all connected $S$ through the root with $s\ge R\ge1$, is at most
$$
 e^{103}a\,
 \frac{[320a\exp(103/B)]^{R-1}}{1-320a\exp(103/B)}
 \qquad\bigl(320a\exp(103/B)<1\bigr).
 \tag{2}
$$
The same formula for full saturation alone uses $a=(2/7)^6$. The actual paid radius $B=\lceil(\log x)^2\rceil$ diverges for calendar inverse coupling $x$. Eventually $320a\exp(103/B)\le99/100$. Taking $R\ge1+(2/\log(100/99))\log x$ in (2) leaves at most $100e^{103}a\,x^{-2}$. The original regular forecast is at least $8x^{-11/10}/\log x$. The ratio of this connected-support tail to the forecast tends to zero. Smaller supports in (2) have a finite total. These coefficients are physical scalar-source moments after signed integration. The estimates below extend this bound to individual Grassmann coordinates. The connected coefficients of the logarithm and the pointwise coarse-field derivatives needed for the nonlinear step remain open.

**Physical probability on one slice.** For sources all on a common slice write $h=1+m>0$. In the hole representation of the coherent Fock density the degree blocks are exterior powers of $B_m^T$. With a variable mass at site $y$, this matrix is the positive spatial half-Laplacian plus the site projections with coefficients $h+\delta_y$. Factor the half-Laplacian as a matrix times its adjoint and use the six orthonormal coherent coordinate columns at each $y$ for its site projection. Cauchy–Binet in each exterior power gives a sum of rank-one positive semidefinite operators times monomials $\prod_y(h+\delta_y)^{n_y}$, $0\le n_y\le6$. The pair-creation shear is independent of the mass. Congruence by this shear, the Wilson spatial weight and the electric half transfer preserves the order of each coefficient. Grouping by the site counts is gauge invariant. Insert also any nonnegative bounded function of the spatial links on this slice. Tracing against the other $N_t-1$ positive unmarked steps and normalizing by $Z(m)$ gives a joint probability of the counts $n_y$ and the spatial field: weight each count coefficient by $\prod_y h^{n_y}$ and set $\delta=0$ to see that the weights sum to one. Its spatial marginal is the original physical one-slice marginal. For all complex site shifts,
$$
 \frac{Z(m+\delta)}{Z(m)}
 =\mathbb E\prod_y(1+\delta_y/h)^{n_y}.
$$
Consequently on this slice the probability that all sites of a specified $S$ have $n_y=6$ is exactly $h^{6|S|}$ times the full saturation coefficient in (1). Inserting any bounded nonnegative, gauge-invariant spatial test in the one-slice positive matrix order proves also
$$
 \Pr(n_y=6\ \text{for every }y\in S\mid\text{spatial gauge orbit})
 \le[h\,c(m)]^{6|S|}
$$
almost everywhere in the original physical spatial marginal. This conditioning uses the full unmarked trace at the same time and allows singular strata of the four-dimensional Wilson operator. For $|m|\le1/2592$ one has $h\,c(m)<(2593/2592)(2/7)<1/3$. Even with the four-dimensional counting bound, the conditional probability of a connected spatial cluster of such sites through a specified root having at least $R$ sites is at most $320^{R-1}(1/3)^{6R}$. Indeed every such cluster contains a connected subset of exactly $R$ sites through that root. The probability refers to these one-slice source occupation counts.

**All original coordinate monomials near local saturation.** Use the twelve original dimensionless spin and color coordinates at each site. Insert any ordered subset of $j_y\in\{1,\ldots,12\}$ distinct coordinates at every site $y\in S$, and no fields elsewhere. The integrated coefficient is its signed physical expectation with the inherited Grassmann orientation. For $j_y=12$ the product is the sixth site-mass coefficient up to a fixed unit-modulus factor, since the site charge matrix is unitary. Such a site costs $c(m)^6$ in (1).

For the other sites use the complete coincident coherent map of the physical Wilson regulator. Given a coherent annihilation row $f$ at a single site, its half-conjugate has squared norm bounded by the quadratic form $fB_m^{-1}f^*$ from the exact canonical anticommutator. The entire on-site block of $B_m^{-1}$ is at most $c(m)I$: in the previous return walk argument the matrix element in any unit on-site vector is bounded by one for each closed transport. The creation rows on the opposite side of the Fock density are bounded by taking adjoints. A unit original Majorana coordinate row splits into two coherent halves with squared norms summing to one in the original canonical source normalization. Its two terms in the normal-ordered map therefore cost in total at most $\sqrt{2c(m)}\le19/25$, since $4/7<(19/25)^2$.

At each common time expand all imperfect-site rows into their halves, reorder them with their Grassmann signs, and put the coefficient of the fully saturated site masses in the middle of each resulting map. This is the mixed coincident map (18)–(19) of the [local mass theorem](../../intrinsic_covariance_20261125/local_mass_sources.md); all half-conjugations use the same unmarked density. The resulting operator norm relative to that density is at most the product of the preceding row and full-site bounds. A fixed coordinate monomial can be replaced by its average under independent spacetime-site gauge rotations before the physical trace. Invariance of the original integral gives the same coefficient; the rotation of any row at its site preserves its norm, and the average makes the polynomial on each slice gauge invariant. A bounded gauge-invariant spatial spectator at each time costs its supremum. The time-ordered Schatten bound then yields this product bound for the original signed normalized expectation. [Complete coincident map and row normalization, (2) and (8)](../../stage35_20261124/sources/physical_resolution_transfer_bound.md)

Now sum over all these coordinate subsets satisfying $\sum_{y\in S}(12-j_y)\le s/6$. A site of degree $j<12$ has $\binom{12}j$ choices. Weight every missing coordinate by $u=1/4096$. Removing this weight costs at most $4^s$. Including $j=0$ only in the nonnegative upper bound and retaining the exact full-site price separately gives the per-site bound
$$
 a_*=4\left[(2/7)^6+(19/25+1/4096)^{12}-(19/25)^{12}\right],
 \qquad 320a_*<89/100 .
$$
The sum over all covered connected supports and all such original source monomials is bounded by (2) with $a=a_*$. In particular its tail from $R\ge1+2\log x/\log(100/99)$ is at most $100e^{103}a_*x^{-2}$ eventually. The support may be sparse in the ambient lattice. This estimate sums absolute values after physical integration of each coefficient. The full variation of these coefficient measures with arbitrary spacetime gauge tests is a stronger quantity.

In the original product basis of four spin and three adjoint color coordinates the same conclusion holds with up to $s/3$ missing coordinates. At each individual site, a gauge rotation by $\pi$ in the adjoint about a color axis flips both other colors. A coefficient with nonzero physical expectation must therefore have the three missing color multiplicities all even or all odd. With row cost $w=19/25$ and missing-coordinate weight $v=(4/19)^3$, summing the four spin choices per color separately and charging a full site at its original price gives
$$
 a_{\rm color}=\frac{19}4\left[(2/7)^6+
 (w^4+6w^2v^2+v^4)^3+(4w^3v+4wv^3)^3-w^{12}\right],
 \qquad 320a_{\rm color}<99/100 .
$$
Indeed $v^{-s/3}=(19/4)^s$. The same sum (2) applies with $a=a_{\rm color}$; since the last upper bound is strict, $320a_{\rm color}\exp(103/B)\le99/100$ eventually. [Exact constants and periodic covers](check_connected_scalar_saturation.py)
