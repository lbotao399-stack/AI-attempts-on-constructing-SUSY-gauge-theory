# The lowest physical quartet and the saturated sector normalizations

Keep the true periodic native massless probability and either gauge action at $\beta=\log N/K$, $V=N^4$, $a=\ell/N$. On its invertible support let $s_1$ be the least singular energy of the physical unshifted Dirac operator. Let $k_\pm$ count its exact positive- and negative-chirality kernel dimensions in complex units on any other field. In charge $q=\pm1$ define the original minimal-kernel partition by

$$
        Z'_{\pm1}=\lim_{m\downarrow0}m^{-2} Z_{m,\pm1},
$$

where $m$ is a fine-unit scalar mass and the limit is at fixed cutoff. On $(k_-,k_+)=(2,2)$ write $Z'_{2,2}$ for the analogous integral of the primed cell heat weight on just that locus. Its value can be zero. Then

$$
 \lim_N\frac1V\log\mathbb E_0\,s_1^{-p}=0\quad(0<p\le2),\qquad
 \lim_N\frac1V\log\frac{a^2 Z'_{+1}}{Z_0}
 =\lim_N\frac1V\log\frac{a^2 Z'_{-1}}{Z_0}=0 .                     \tag{1}
$$

**Sharp four-row comparison.** At physical operator norm at most one take four charge-compatible complex rows. On an invertible field their complete positive exterior norm is at most $\mathcal W(D)\,(1+t^2s_1^{-2})$ for one quaternionic output line per chirality. The two same-chirality-line choices each have norm $\mathcal W(D)$. The first bound follows from the quaternionic single-entry skew covariance and is attained by measuring a unit right singular quaternionic line of the least chiral energy together with its unit polar image in the other chirality. At a nonempty kernel, saturation by four rows requires complex dimension exactly four. Incompatible chirality counts yield zero, and at matching counts the maximal norm is $t^2a^2\mathcal W'(D)$, where the primed weight removes the four zero modes using the original fine scalar mass. It is attained by measuring the entire kernel isometrically. Indeed the four kernel rows have four-dimensional complex determinant modulus at most one in physical norms; each carries $\sqrt a$ in the original fine formula. Higher kernels cannot contribute. Therefore the integrated fieldwise maximum of all admissible chirality allocations, divided by the actual massless partition, is exactly

$$
       1+t^2\left[\mathbb E_0 s_1^{-2}
             +\frac{a^2}{Z_0}( Z'_{+1}+Z'_{-1}+Z'_{2,2})\right].    \tag{2}
$$

This maximum allows field-dependent choices. Its finiteness uniformly in $N$ suffices for every fixed compatible four-row test of bounded physical norm, by rescaling. The projection onto the entire matching kernel is intrinsic. In a degenerate least-energy subspace any unit quaternionic line gives the same maximal scalar. One can use a Borel choice of basis in a fixed site or countable continuum trial basis on the gauge slice, or average the unit line with invariant quaternionic probability. The resulting numerical maximum is a measurable function of the spectrum and the gauge field. Individual prescribed smooth local quartets can have smaller overlap than this maximum.

For the upper in (1) one does not need the chosen frames: at a fixed field use the low-band determinant argument (5) of the [native source pressure](native_massless_source_pressure.md) with a maximizer there. Its right side is bounded by the same scalar-mass expression for every rank-four contraction. All projected rows have fine singular values at most $\sqrt a$, so the two fixed-$m$ determinant costs are $o(V)$ uniformly. The rough-domain and weak-domain pressure uppers from that proof thus bound the integral of the pointwise maximum, including kernels and ties, by $Z_0e^{o(V)}$. The lower for the first inverse moment uses the [periodic family-index bound](../../../../physical_dirac_resolvent.md), $s_1\le2\pi/\ell$ on every invertible field, and for all $0<p<2$ the upper follows by Hölder. For $a^2 Z'_{+1}/Z_0$ the positive [fixed physical same-chirality quartet](physical_quartet_pressure.md) is bounded above by a fixed multiple of $a^2 Z'_{+1}$ before normalization, since the two tested kernel Grams are bounded. Its own positive normalized integral has logarithm $o(V)$. For $q=-1$ take the orientation-reversed smooth trial with two positive-chirality rows in each of its two balls and apply the prescribed-sector version of that proof to its new physical smears. This gives both separate lower bounds in (1). Each minimal-kernel sector partition has the same spatial-stiffness intensive pressure as the vacuum by the same argument with that stiffness. Consequently its separately normalized spatial action measure obeys the same natural-scale rate as the vacuum. The same holds for the probability tilted within the invertible vacuum by $s_1^{-p}$ for $0<p\le2$: the family-index lower and the maximum upper hold at each fixed positive spatial stiffness.

For any $\gamma>0$ and $0\le p<2$, (1) gives the actual vacuum estimate

$$
 \limsup_N \frac1V\log\mathbb E_0
    \left[s_1^{-p}\mathbf1_{\{s_1<e^{-\gamma V}\}}\right]
          \le -(2-p)\gamma .
$$

At $p=2$, or on the exact topological kernels, (1) gives a zero intensive upper. An order-one upper in (2) would require a further dynamical bound.
