# Finite paired-transfer certificate for the reflected Ward shell

In the [reflected shell comparison](WARD_REFLECTED_SHELL_AND_ONE_SLAB.md) keep the midpoint-sandwiched amplitudes \(M_U,M_V\) of the two conjoined sources with their original padding and normalization. Let the positive transfer be \(B\) and use \(T=B/L\) with a common spectral upper bound \(L>0\), solely inside the test polynomial. For gap threshold \(a>0\), the left energy being at least the right energy plus \(a\) is \(T_L\le e^{-a}T_R\). The commuting self-adjoint contraction
\[
X_a=\tfrac12(1+e^{-a}T_R-T_L)
\]
represents this event by \(\mathbf1_{[1/2,1]}(X_a)\). On components of zero transfer weight the padding removes the indeterminate zero-over-zero case.

For \(0<d<1/2\) and positive integer \(m\), let \(p_\pm(x)=\Pr(\operatorname{Bin}(m,x)/m\ge1/2\pm d)\). These are monotone polynomials with literal integer rounding. With \(e_+=p_+(1/2)\) and \(e_-=1-p_-(1/2)\), both exact rational binomial sums,
\[
p_+(x)-e_+\le \mathbf1_{[1/2,1]}(x)\le p_-(x)+e_- .
\]
Below the threshold the lower bound follows by monotonicity; above it the upper bound follows by the same argument. The other two sides follow from \(0\le p_\pm\le1\). The errors have Hoeffding upper bound \(e^{-2md^2}\). Both bounds preserve polynomial comparisons at the threshold; no spectral smoothness is needed.

An interval \([a_1,a_2]\) has a uniform signed-tail lower bound
\[
D(a)\ge \langle M_U,(p_+(X_{a_2})-e_+)M_U\rangle-
\langle M_V,(p_-(X_{a_1})+e_-)M_V\rangle.
\]
Indeed each separate tail decreases with threshold, though the difference need not. All matrix moments on the right are ordinary transfer traces with nonnegative extra powers \(i,j\), \(i+j\le m\), on the two original arcs, with the factors \(L^{-i-j}\) only from the test operator. Both sources retain the spin order and every original term. Subdivide the threshold range and combine lower bounds against the positive layer-cake weights; a native clock tail bound handles the rest. The certificate still requires actual signed paired-transfer measurements at \(m=-1/2\). Its degree can be large when the relevant comparison sits close to \(X_a=1/2\); no resolution guarantee is claimed.
