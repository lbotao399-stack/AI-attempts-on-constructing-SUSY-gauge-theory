# A reflection-positive plaquette restriction for the one-third-period Ward fit

Use the original thermal regulator and the three undivided polynomials at $t=N/3$ in the [Ward zero comparison](physical_ward_plaquette_zeros.md). Take the even refinements $N=M3^j$ with $M$ fixed and even, $V=N^4$, $\beta=4\log N/K$, and $K>0$. Choose $A_N\to\infty$ with $A_N/\beta\to0$. There exists a restriction of the original fine links with the following simultaneous properties:

- every translated box at a shrinking physical scale has small mean plaquette price;
- the thermal functional retains reflection positivity for every temporal bond cut on a grid of vanishing physical mesh, wherever the original transfer theorem applies and the restricted vacuum is nonzero;
- the restricted Ward mass polynomials retain the full complex zero counts with multiplicity in sets of diameter at most $8e^{-A_N/2016}$ in every fixed bounded mass disk.

**Construction.** Let $L$ be the largest power of three at most $N(A_N/\beta)^{1/8}$. At large $j$ it divides $N$, since $M(A_N/\beta)^{1/8}<1$. Thus $N/L$ is even and
$$
 \frac{N}{3}(A_N/\beta)^{1/8}<L\le N(A_N/\beta)^{1/8}.
$$
Tile the fine torus by coordinate boxes of $L^4$ sites. In each tile require that the sum of prices of plaquettes with all vertices in that tile is at most $2L^4(A_N/\beta)^{1/2}$. Multiply the original gauge integrand by the product of these indicators. Every translated box of $L^4$ sites intersects at most sixteen tiles. Its internal plaquettes whose vertices lie in a single tile cost at most $32L^4(A_N/\beta)^{1/2}$. For each of four positive axes there is at most one internal interface separating two successive tiles. For each of three transverse directions at most $L^3$ internal plaquettes cross that interface, including periodic interfaces. Each costs at most two. Therefore its total price per site is at most
$$
 32(A_N/\beta)^{1/2}+24/L ,
$$
which tends to zero. The restriction commutes with translations by $L$ fine lattice units. At fixed physical period their spacing tends to zero.

**Reflection.** Fix any temporal bond midplane between consecutive layers of tiles. Its opposite plane is another such interface since the number of layers is even. Every included tile lies entirely in one open half, and reflection exchanges the two tile families. The fundamental plaquette price is invariant under reversal and cyclic permutation. The cutoff is exactly $G\,\Theta G$, where $G$ is the product of the indicators in the positive half and $\Theta$ is the original antilinear bond reflection. No crossing link enters $G$. For any even gauge-invariant positive-half polynomial $F$ with the original spin seam, the restricted unnormalized reflection form is the original reflection form applied to $GF$. It is nonnegative by the original thermal transfer argument at real $m>-1$, which permits bounded measurable gauge coefficients. The same substitution preserves the reflected Gram matrix for any finite list of such polynomials. At real $|m|\le D_0/\beta$ for fixed $D_0$, the restricted vacuum is strictly positive by the estimate below. This proves the normalized statement there. [Thermal time cut and spin seams](../signed_window/critical_mass_terminal_cell_reflection_review.md) · [Original half-kernel proof](../signed_window/critical_mass_all_ap_reflection.md)

**Complex comparison.** On each tile the deterministic surface and logarithmic terms in the [pure conditional price bound](all_mass_source_spectra.md) total at most $(A_N/\beta)^{1/2}$ at sufficiently large $j$. The probability of failure on any tile is therefore at most
$$
 (N/L)^4 \exp[-\beta L^4(A_N/\beta)^{1/2}]\le \exp(-VA_N/82).
$$
This uses $L^4>V(A_N/\beta)^{1/2}/81$ and $4\log N=o(VA_N)$. Each undivided integrand on a fixed complex mass disk is bounded by $\exp(C_R V)$ by the same finite cofactor estimate as in the [original comparison](physical_ward_plaquette_zeros.md). The vacuum and all three polynomials thus change by at most $e^{-VA_N/83}$ on that disk, enlarging it to include the unit circle. For the vacuum the signed physical pressure gives $Z_m/Z_{\rm g}\ge e^{-CV}$ at the preceding real masses; subtraction of $e^{-VA_N/83}$ preserves strict positivity.

The tile restrictions are independent of mass. The hopping-path degree bounds apply on every history, and Cauchy's formula on the unit circle bounds the change of every leading coefficient by the same error. The original coefficients have absolute logarithm $o(N)$. For each of the three original polynomials of degree $d\le12V$, divide by its leading coefficient and take a regular lemniscate level $\epsilon^d$ with $e^{-A_N/2016}\le\epsilon\le2e^{-A_N/2016}$. On that boundary the original polynomial has modulus at least $\exp[-o(N)-VA_N/168]$, greater than its change. The [projected Chebyshev bound and Rouché argument](physical_ward_plaquette_zeros.md) bound component diameter by $4\epsilon$ and preserve every zero count with multiplicity for components meeting the disk. Outside those sets all three true and restricted real signs agree, with relative error at most $e^{-VA_N/200}$ at sufficiently large $j$. The real exceptional sets for the three polynomials together have length at most $12e\,e^{-A_N/2016}$ by the real sublevel estimate. These implications require a physical numerator crossing and a nonzero fitting determinant to locate a tuned trajectory.

[Independent AI scope review of the tile geometry, reflection and complex zero counts](reflection_positive_ward_cut_review.md) · [All real masses and the full source hierarchy](all_real_tiled_sources.md)
