# Multigraded high-order angular extraction for the N48 scanner

In the [matched three-link scanner](WARD_N48_SCANNER_THREE_BRIDGE_CANCELLATION.md), fix one source leaf \(a\), one reader leaf \(b\), and spectator \(c\). After including the explicit clover degrees and independent sphere averaging, exponents of \(a,b\) are even and at least two. Total degree six tests only \((4,2,0),(2,4,0),(2,2,2)\); degree eight tests only \((6,2,0),(4,4,0),(2,6,0),(4,2,2),(2,4,2),(2,2,4)\).

For a degree-two per-link polynomial use coordinate axes with weight \(1/3\) on each of three antipodal representatives. At degree four use axes and body diagonals, total orbit weights \(2/5,3/5\), seven representatives. At degree six use axes, face diagonals and body diagonals with total weights \(2/7,16/35,9/35\), thirteen representatives. Signs and permutations give all required moments: \(x_1^2=1/3,\ x_1^4=1/5,\ x_1^6=1/7\) globally under the matching rules, and other even monomials follow from permutations and \(\sum x_i^2=1\); terms odd in any coordinate average to zero. One representative per antipodal pair suffices only after each link degree is even. The resulting degree-six and eight budgets are 69 and 316 direction tuples, before enumerating actual distinct leaf placements.

Let \(D_{\ell,k}\) be the coefficient of the Wilson perturbation in the radius on link \(\ell\), found from \(\operatorname{Ad}U=I+(2z-z^3-z^5/4+\cdots)J+2z^2J^2\). Through total degree eight of the rows, the multigraded boxes after the two explicit clover powers need no \(k>5\). On the compressed physical support compute the formal propagator \(G_m\), log-Pf coefficients \(\lambda_m\) and relative Pfaffian \(p_m\) by
\[
 G_m=-G_0\sum_{\ell,k\le m_\ell}D_{\ell,k}G_{m-k e_\ell},\quad
 |m|\lambda_m=\frac12\sum_{\ell,k\le m_\ell} k\operatorname{Tr}(G_{m-k e_\ell}D_{\ell,k}),\quad
 |m|p_m=\sum_{0<n\le m}|n|\lambda_n p_{m-n}.
\]
For each recurrence use \(m\ne0\), \(p_0=1,\lambda_0=0\), and the actual AP-compressed free \(G_0\). The trace includes original spin and color; the half is the Majorana factor. Convolve \(p_m\) and \(G_m\), then apply the complete source/sink insertions and spin reader, shifting by the explicit clover degrees. Euler differentiation gives the recurrences without numerical differencing or treating the Pfaffian as a product of single-link weights. This specifies tractable exact angular coefficients, not measured new higher-order N48 signs.

An independent exact replay used 84 multidegrees through degree six of a three-variable \(4\times4\) skew polynomial. Its Pfaffian and six cofactor coefficients agreed against direct formulas in 588 integer assertions. The per-degree orbit rules also matched all 34 tested even monomials by rational sphere moments. These exact checks validate the algebra, not a native higher-order coefficient yet.
