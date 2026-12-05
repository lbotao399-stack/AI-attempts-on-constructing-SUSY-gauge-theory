# A contact-free later-clock certificate for native AP low-gap weight and a positive-gap annulus

Use the same interacting, Gauss-projected positive one-step transfer \(T\), AP trace \(Z=\operatorname{Tr}T^N\), and actual Hermitian gauge-dressed odd insertions \(A_i\) as in AP_NATIVE_ODD_AP_MATSUBARA_GAP_CERTIFICATE. The real symmetric matrix \(C(n)\), for \(0<n<N\), is the original fine-clock \(Z^{-1}\operatorname{Tr}(T^{N-n}A_iT^nA_j+A_jT^nA_i)/2\). All clocks below are strictly separated (so no coincident-source rule or seagull is evaluated). No bare comparison, contact denominator, \(T^{-1}\), subsector projection of the native fields, or reflection-positive replacement is used.

## Tilting by the target's actual thermal weight

Let \(n=N/3\) at the prescribed 3-divisible cutoff, and write \(a=N/2-n=N/6\), possibly half-integral. Choose an integer \(r\ge1\) with \(2r\le a\), e.g. \(\lfloor N/24\rfloor\) at \(N\ge36\). For positive \(T\)-eigenvalues \(t_u,t_v\), set \(g=|\log(t_u/t_v)|\), with paired real matrix weight
\[
 \frac{(t_ut_v)^{N/2}\cosh(ag)}{Z}\,\operatorname{Re}\big[(A_i)_{uv}\overline{(A_j)_{uv}}\big].
\]
Summation over ordered pairs defines a positive matrix-valued measure \(G_n\). The original expression symmetrized in the two thermal orientations is \(C(n)=\int dG_n\); more generally
\[
 C(n+jr)=\int R_j(g)\,dG_n(g),\qquad
 R_j(g)=\frac{\cosh((a-jr)g)}{\cosh(ag)},\quad j=0,1,2.
\]
This follows by averaging \(t_u^{N-n}t_v^n\) with its reverse. Every summand with either \(T\)-eigenvalue zero vanishes in each separated clock; the formula retains exactly what is present at separation, with no artificial subtraction of its nonzero spectrum. Trace convergence is inherited from bounded insertion rows as in the AP frequency result: each original time weight is bounded by a convex combination of \(t_u^N,t_v^N\), which is summable with bounded insertions by Cauchy–Schwarz.

## Two later clocks directly certify the low-gap part of the target

For \(g>0\), \(R_1\) strictly decreases from one to zero, since \(\partial_g\log R_1=(a-r)\tanh((a-r)g)-a\tanh(ag)<0\). For \(G=\Lambda/N>0\) put \(\kappa=R_1(G)\). The scalar function \((R_1(g)-\kappa)/(1-\kappa)\) is at most \({\bf1}_{[0,G]}(g)\) everywhere. Hence in Loewner order
\[
 G_n([0,\Lambda/N])\succeq
 \frac{ C(n+r)-\kappa C(n)}{1-\kappa}.
\]
In particular \(C(n+r)\succeq[\kappa+\epsilon(1-\kappa)]\,C(n)\) certifies this is at least \(\epsilon C(n)\). This does not assert that \(C(n)\) has the required absolute renormalized scale. With \(-E_j\preceq\widetilde C_j-C(n+jr)\preceq E_j\), the numerator's lower certificate is \(\widetilde C_1-\kappa\widetilde C_0-E_1-\kappa E_0\). At fixed \(\Lambda>0\), \(r/N\to1/24\) gives \(\kappa\to\cosh(\Lambda/8)/\cosh(\Lambda/6)<1\). All functions \(R_j\) are at most one: a UV transition cannot be amplified by using the later-clock comparison. For a scalar measuring only these two moments the supporting affine minorant is sharp as an infimum: a fixed ratio above \(\kappa\) can be realized by mixing \(g=0\) and a sequence tending to \(G\) from above, and a ratio below \(\kappa\) can be realized entirely above the band (or approached as \(g\to\infty\) at ratio zero).

## A bounded three-clock window excluding exact zero

Choose \(0<g_-<g_+\), or \(g_-=0\) if an open-end zero exclusion is sufficient. Use the column vector \(f(g)=(\cosh((a-2r)g),\cosh((a-r)g),\cosh(ag))\) and \(l=-f(g_-)\times f(g_+)\). Set \(S=|l_1|+|l_2|+|l_3|>0\). Then
\[
 \phi(g)=\frac{l\cdot f(g)}{S\cosh(ag)}
 \le {\bf1}_{(g_-,g_+)}(g),\qquad
 G_n((g_-,g_+))\succeq
 \frac{l_1 C(n+2r)+l_2 C(n+r)+l_3 C(n)}{S}.
\]
Indeed \(l\cdot f(g)\) is the negative determinant with rows at \(g_-,g_+,g\). For distinct nonnegative row gaps and distinct nonnegative column distances, the cosh determinant is positive for increasing order. Expand \(\cosh(xy)=\sum (x^2)^k(y^2)^k/(2k)!\) and use Cauchy–Binet: each term is a positive coefficient times a product of ordered generalized Vandermonde determinants (ordinary Vandermonde times a Schur polynomial with nonnegative coefficients). The terms are nonnegative even at zero and the ordinary \(k=(0,1,2)\) term is strictly positive. Convergence follows from polynomial truncation entrywise. The row order creates exactly one inversion for an interior gap and zero/two inversions outside, so \(\phi\) is strictly positive inside and strictly negative outside, with zeros at both boundaries. Each cosh ratio is at most one, hence \(|\phi|\le1\). Taking \(g_\pm=\Lambda_\pm/N\) at fixed distinct constants, cosh arguments and coefficients converge and \(S\) stays positive. Errors subtract \((|l_1|E_2+|l_2|E_1+|l_3|E_0)/S\). The certificate remains a true restricted band of the *actual* separated odd Gram, not an indicator of a single finite-box energy or a count of modes.

## Replay and missing physical input

The exact checker has 7,630 rational assertions, including odd and even cutoffs, the identity with both original thermal orientations, boundary/inside/outside annulus signs, all filter minorants, and application of the explicit cofactors. It uses rational \(\exp(g/2)\) so odd-clock half-integral hyperbolic arguments are checked without transcendental roundoff. The analytical statement applies to actual continuous spectral weights of the finite-cutoff transfer, not only the test bins. It gives a second operational route beyond the 01:12 frequency filter: two or three noncoincident physical fine clocks suffice, with no sum over UV/contact clocks. A genuine X3/X4 gain still needs a certified Loewner margin at those measured interacting clocks and an absolute lower bound at the physical renormalization scale along the same tuned history. No such numerical native evaluation or score credit is claimed.
