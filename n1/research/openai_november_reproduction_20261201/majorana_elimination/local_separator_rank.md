# A separator-rank gain for fixed-mass local matched rows

Work at the fixed negative cap \(m=-d\), \(d\ge d_0>0\), of
[regular reference Ward moments](regular_reference_ward_moments.md),
and keep the undivided ordered physical coefficients divided
only by \(|p_*|\). Let \(S\) be the true active locations of that
reference and \(V=N^4\). This result applies to spatially local
site-matched source rows under a common spacetime origin average.
It does not apply to two coherent spatially summed Ward modes.

Fix a lag in \(\{N/3-1,N/3,N/3+1\}\) and partition the origin
clock into a bounded number of intervals of length at most \(N/32\).
For each interval its translate is the target interval. Choose cuts
in both intervening circular gaps, each constrained to a subinterval
of length comparable to \(N\) and macroscopic clearance from both
source intervals. For \(1\le R\ll N\), averaging over feasible
cut positions produces two temporal collars of width \(R\) whose
union \(D\) contains at most \(C(R/N)|S|\) active sites. Denote the
remaining active sites on opposite sides by \(A,B\), using each
site's complete even-sized skew block. The regular inverse estimate
and Schur's test give \(\|K_{AB}\|\le C e^{-aR}\) and
\(\|K_{AB}\|_1\le C|S|e^{-aR}\). Erase only these \(AB,BA\) blocks
and rescale by \(1+O(e^{-aR})\) to get a skew contraction \(L\).
The [saturated cut bound](saturated_active_cut.md) gives
\(\|\mathcal C(K)-\mathcal C(L)\|\le C |S|e^{-aR}\), including
at zeros of the physical reduced Pfaffian.

The saturated offblock \(P_A\mathcal C(L)P_B\) has rank at most
the full dimension of \(D\). Indeed for generic invertible blocks
on \(A,B\) and full \(L\), the \(AB\) inverse block factors
through \(D\) by first eliminating \(A,B\) in the block Schur
formula. Skew block sizes are even, so those invertible loci
are dense in the space with the \(AB,BA\) blocks absent.
The Pfaffian cofactor is polynomial, so all the rank minors
continue to singular cases. Its operator norm is at most
one by skew congruence, and the nuclear norm of this block is
therefore at most \(C\,\#(D\cap S)\).

For each source interval, arrange the complete source rows by
spacetime origin, and the other source rows with any fixed spatial
translation and the chosen temporal lag. For actual local bounded
row marks with fixed finite support, the two resulting column
matrices have uniformly bounded operator norm by bounded overlap
of their translated supports. After applying \(J^TA_*^{-1}\)
the norm is still bounded, and Schur's tail to the wrong side
or the collar is exponentially small in \(N\) by the clearances.
The sum of absolute values of the simultaneously indexed cross
entries is at most the nuclear norm of their sandwiched \(AB\)
cofactor: pair with the diagonal unit-modulus phases in trace
duality. The total error in replacing \(K\) by \(L\) and confining
the columns is at most \(CV(|S|e^{-a'R}+e^{-a'N})\).
The direct regular source term is also exponentially small.

Summing the bounded number of source intervals and dividing by
\(V\) yields the pointwise bound
\[
 \frac1V\sum_z\left|\frac{p_{12}(z,z+(\mathbf d,\ell))}{|p_*|}\right|
 \le C_{d_0}\left(\frac R N\frac{|S|}{V}
                  +|S|e^{-a'R}+e^{-a'N}\right).
\]
It applies to all three original lags and the genuine transported
AP seam. Choose \(R=C_{d_0,M}\log N\) and use the true
\(\nu_*\) active fraction mean \(O(\beta^{-2})\) to get
\(O_{d_0}(\log N/(N\beta^2))+O(N^{-M})\) for each fixed target
power \(M\). This bound does not require the active graph to be
unlinked. It is a regular-reference normalized local result.
The original spatially coherent zero-momentum reader only has
one label per time and does not enjoy this trace-rank dilution.
Neither its signed expectation, a signed normalization lower bound,
nor a tuned-mass conclusion follows.

## Why a worst-exterior local defect test cannot replace the separator

At fixed \(d_0\), varying a fundamental link changes the regular
log-Pfaffian by a uniformly bounded amount. Along a unit group
path its derivative is
\(\frac12\operatorname{Re}\operatorname{Tr}
(A_*^{-1}\dot A_*)\), uniformly bounded because the local stencil
and local mask change bounded-rank blocks and the regular inverse
has its gap. Thus the regular reference changes a single-link
pure conditional by at most bounded density ratios.

There are frozen exterior fields with a target staple \(I\) and
the five other staples \(-i\sigma_3\), realized through the five
distinct opposite edges of their plaquettes while the other local
edges are fixed. Then the pure Wilson conditional is concentrated
as \(\beta\to\infty\) around
\(g=(I+5i\sigma_3)/\sqrt{26}\), the unique maximizer of the six
staples' summed real trace. The target plaquette is far from the
adjoint identity there, and the bounded tilt of the regular law
preserves this concentration. A uniform-in-all-exteriors bound
making each target plaquette's activation probability small is
therefore false. This is a conditional obstruction, not a claim
about the probability of those spectators in the bulk.
