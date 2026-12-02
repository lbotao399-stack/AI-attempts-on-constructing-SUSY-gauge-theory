# Row-weighted adjacent-slice leakage for exact covariant spectral sources

In [native adjacent-slice band transport](NATIVE_ADJACENT_SLICE_COVARIANT_BANDS.md), write \(D=(T_i-I)_i\) as a direct-sum gradient, \(D'\) for the temporally identified next-slice gradient, \(J=D'-D\), and \(W=D^\dagger D/2,\ W'=(D')^\dagger D'/2\). The exact difference is \(W'-W=((D')^\dagger J+J^\dagger D)/2\). The phases and mixed temporal plaquettes are those in the prior note. Fix \(a>d\ge0\) and \(P'=1_{[a,\infty)}(W')\). Let \(F\) commute with \(W\) and be supported on \(1_{[0,d]}(W)\) on both sides, allowing non-scalar matrices in each degeneracy space.

In the mixed spectral basis, with \(\lambda'\ge a,\ \mu\le d\), the matrix elements of \(P'F\) are obtained by dividing the corresponding element of
\[
 P'(W'-W)F=\tfrac12 P'[(D')^\dagger JF+J^\dagger DF]
\]
by \(\lambda'-\mu\). The two terms can be estimated separately in Hilbert–Schmidt norm. Factor the first by \((W')^{-1/2}P'(D')^\dagger\), of operator norm at most \(\sqrt2\), and use \(\sup_{\lambda'\ge a,\,\mu\le d}\sqrt{\lambda'}/(\lambda'-\mu)=\sqrt a/(a-d)\) entrywise. The second requires only \(1/(a-d)\). Thus
\[
 \|P'F\|_{\rm HS}\le
 \frac{\sqrt{2a}\|JF\|_{\rm HS}+\|J^\dagger DF\|_{\rm HS}}{2(a-d)}.
\]
There is no upper limit on the target band and no sup curvature bound. The first norm squares to the sum of complete local rows \((\operatorname{Ad}P_{0i}(x)-I)(T_i F)(x,\cdot)\); the second is bounded by \(\sqrt3\) times the square-root of the sum of the squared norms of \(J_i^\dagger D_i F\), again carrying curvature on the indicated rows.

For \(Q=1_{[0,d]}(W)\) the trace of each local diagonal is \(O(d^{3/2}+N^{-3})\) for \(0<d\le1\), and also at \(d=0\) by a limit. Indeed \(Q\preceq e e^{-W/d}\); expansion of the connection heat kernel into positive scalar random-walk path weights times unitary transports bounds its onsite trace by dimension times the ordinary scalar diagonal. The scalar diagonal is the product of three one-dimensional Fourier heat sums, each bounded by \(C(\sqrt d+N^{-1})\). Unitary shifts preserve these local diagonal bounds, while \(D_iQD_i^\dagger\) is bounded on each diagonal by twice the sum of its two endpoint \(Q\) diagonals after transport. Thus both squared curvature-row norms are bounded by \(C(d^{3/2}+N^{-3})\sum_{x,i}\|\operatorname{Ad}P_{0i}(x)-I\|^2\). These trace estimates do not supply the propagated physical denominator. A noncommuting complete source \(G\) could use this comparison if \(GG^\dagger\preceq c FF^\dagger\) on the same history, but that source-relative envelope is not known. No score effect.
