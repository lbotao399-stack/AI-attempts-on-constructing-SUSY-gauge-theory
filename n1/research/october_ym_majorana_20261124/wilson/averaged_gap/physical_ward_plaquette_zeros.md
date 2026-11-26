# The signed Ward zeros after restricting plaquette prices at one third of the period

Use the original thermal Wilson–Majorana lattice, $3\mid N$, $V=N^4$, physical running $\beta=4\log N/K$ with $K>0$, and separation $t=N/3$. Write $Z_{\rm g}$ for the pure gauge partition and $Z_m$ for the signed vacuum at bare mass $m$. The three undivided mass polynomials are $(Z_m/Z_{\rm g})\tau_1$, $(Z_m/Z_{\rm g})^2B$, and $(Z_m/Z_{\rm g})^2D$, with $B=s_2\tau_1-s_1\tau_2$ and $D=c_1\tau_2-c_2\tau_1$ in the full two-current fit.

Choose any $A_N\to\infty$ with $A_N/\beta\to0$. In **every** translated open cube of side $L=\lfloor N(A_N/\beta)^{1/8}\rfloor$, require its internal plaquette price per lattice site to be at most $2(A_N/\beta)^{1/2}$. The fraction $L/N$ and the allowed price both vanish. Restrict each original gauge integral to the intersection of these requirements, retaining its original division by $Z_{\rm g}$. On each fixed bounded complex mass disk, the zeros of each of the three full polynomials and its restricted counterpart can be grouped in common sets of diameter at most $C e^{-c A_N}$. Within each such set the two numbers of zeros agree, including multiplicities. A set meeting the real axis and containing an odd number of zeros of the full polynomial contains a real zero of the restricted polynomial.

**Pure probability and complex mass.** Use (1) of the [conditional plaquette estimate](all_mass_source_spectra.md) for the unmarked pure gauge measure, which has degree zero. Its boundary and cap costs $C/L+C[1+\log(1+\beta)]/\beta$ are at most $(A_N/\beta)^{1/2}$ at large $N$. The remaining price allowance gives pure probability at most
$$
 N^4\exp[-\beta L^4(A_N/\beta)^{1/2}]
 \le \exp[-V A_N/2]
$$
for the union of failed tests, by $L/[N(A_N/\beta)^{1/8}]\to1$.

At any fixed $R>1$ the bare precision at $|m|\le R+1$ has operator norm at most $R+13$, by the triangle inequality for its eight contraction-valued hopping terms and its diagonal. The absolute vacuum and every two-row coordinate cofactor are bounded by $(R+13)^{6V}$ by the determinant bound on their skew compressions. Finite local clover and spin sums have fixed length per endpoint, the spatial sum has $N^3$ terms, and any divided clovers cost at most $C(1+\beta)$ per pair. Hence every undivided full or restricted column is bounded in this disk by $\exp(C_RV)$. Removing the failed configuration from a single column costs at most $\exp(C_RV-VA_N/2)$. For a product, expand the difference into the two linear errors times the other full or restricted column. Thus each full polynomial $P_N$ and its restriction obey
$$
 \sup_{|m|\le R+1}|P_N(m)-P_N^{\rm cut}(m)|\le e^{-VA_N/3}
$$
for all sufficiently large $N$, and the same holds for the vacuum polynomial $Z_m/Z_{\rm g}$.

**Degree and coefficient.** At each gauge history, a two-row cofactor across $l<N/2$ time steps has degree at most $6V-l-1$. Indeed for large $|m+4|$, the expansion of the inverse in powers of the hopping matrix requires at least $l$ hops, and multiplication by the original Pfaffian gives the cofactor polynomial. The central difference at $t$ has degree at most $6V-t$. The undifferenced column has degree at most $6V-t-1$. Restrictions independent of $m$ preserve these bounds. In the order $\tau_1,B,D$, the full exact degrees and their leading coefficients $a_N$ obey
$$
 d=6V-t,\quad 12V-2t,\quad 12V-2t-1,\qquad
 |\log|a_N||=o(N).
$$
These are the [one-column hopping theorem](../signed_window/critical_mass_true_mixing_hopping.md) and the [two Ward leading coefficients](../signed_window/critical_mass_true_ward_leading_polynomials.md). Circle integration on $|m|=1$ shows that the restricted degree-$d$ coefficient differs from $a_N$ by at most $e^{-VA_N/3}$, giving the same exact degree at large $N$.

**Complex roots.** Divide the full polynomial by $a_N$ to make it monic. Choose $\epsilon$ in $[e^{-A_N/96},2e^{-A_N/96}]$ such that $\epsilon^d$ avoids the finitely many absolute critical values of $P_N/a_N$. Every connected component of $|P_N/a_N|<\epsilon^d$ has diameter at most $4\epsilon$. To verify the bound, rotate and translate the line through any two points of a component to the real axis. Project all $d$ roots onto this axis with multiplicity. At every real coordinate between the two points the component contains a preimage. The monic polynomial with projected roots has absolute value at most $\epsilon^d$ there because orthogonal projection decreases each distance. The monic Chebyshev minimum for an interval of length $\ell$ is $2(\ell/4)^d$, giving $\ell\le4\epsilon$.

Each component meeting $|m|\le R$ has its closure inside $|m|\le R+1$ at sufficiently large $N$. On its regular boundary,
$$
 |P_N|=|a_N|\epsilon^d\ge e^{-o(N)-VA_N/8}>e^{-VA_N/3}.
$$
Rouché's theorem gives equality of the two counts on the component. A zero of the restricted polynomial in the disk must belong to such a component, by the same strict inequality off the union. Both polynomials have real coefficients. A component meeting the real axis is invariant under conjugation, so its nonreal roots occur in pairs for each polynomial. This proves the odd-count statement. It leaves open the existence of an isolated real physical Ward root with a nonzero fitting determinant.

Outside the components the relative error in each undivided polynomial is at most $e^{-VA_N/6}$ at large $N$. On real masses $|m|\le D_0/\beta$ with fixed $D_0$, the [signed vacuum pressure](../signed_window/fermion_pressure_comparison.md) gives $Z_m/Z_{\rm g}\ge e^{-CV}$. Its restricted counterpart is positive and differs relatively by at most $e^{-VA_N/4}$. The physical fit $B/D$ thus retains its sign off the exceptional components for its two polynomials. At the [prescribed-mass anchor](../signed_window/critical_mass_true_ward_mass_anchor.md), $m=-b_N/\beta+c/\beta^p$ on $N=M3^j$ with bounded real $b_N$ and fixed $p\ge1$, the published lower on the signed columns and the vacuum lower imply the same relative agreement for almost every fixed real $c$, even if the mass belongs to a component of a chosen larger lemniscate.

**Total length of the exceptional real masses.** Let $S$ be the real sublevel set $|P_N/a_N|\le\epsilon^d$ intersected with a compact interval, and write $s$ for its Lebesgue length. For $s>0$ choose $d+1$ ordered points in this closed set at equally spaced quantiles of its Lebesgue measure, including its endpoints. Interval length dominates the measure between two quantiles, so the separation of points $i,j$ is at least $|i-j|s/d$. The leading coefficient divided-difference identity for the monic polynomial gives
$$
 1\le\epsilon^d(d/s)^d
 \sum_{\substack{0\le i\le d\\\mathrm{interpolation\ nodes}}}
          \frac1{i!(d-i)!}
 =\epsilon^d(d/s)^d\frac{2^d}{d!}.
$$
Since $d!\ge(d/e)^d$, one has $s\le2e\epsilon$ independently of degree. Taking the union for the three polynomials bounds its total length by $12e\exp(-A_N/96)$. At every remaining real mass in the disk the undivided numerator and denominator retain their signs, and their ratio, wherever used as the signed Ward fit, changes by a relative $O(e^{-VA_N/6})$. This total-length estimate does not require the individual roots to be separated. [Independent AI review of the measure and spectral estimates](all_mass_ward_weyl_review.md)

On the even cofinal refinements the price restriction can be chosen to retain the original reflection Gram forms at temporal boundaries of a tiling whose physical spacing vanishes. [Reflection-positive comparison](reflection_positive_ward_cut.md)
