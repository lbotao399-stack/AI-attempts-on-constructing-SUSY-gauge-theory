# Relative pressure between two positive subthreshold clips

Keep the original Wilson matrix, mass \(m=-d\) fixed with \(0<d\le1/2592\), and both positive clipped laws of [the native pressure estimate](physical_clipping_pressure.md). Write \(0<a<b<d\) for the thresholds, \(Z_a,Z_b\) for the positive partitions, and \(D_0\) for the same flat comparison matrix after the tree gauge change in that estimate.

For a singular value \(s\), let \(f(s)=\log(\max(b,s)/\max(a,s))\). Then
\[
0\le f(s)\le\frac{\log(b/a)}{d-a}(d-s)_+ .
\]
The coefficient is pointwise best, attained at \(s=a\). For \(s\le a\) this is direct. For \(a<s<b\) the ratio \(\log(b/s)/(d-s)\) decreases because \(\log(b/s)\le(b-s)/s<(d-s)/s\). For \(s\ge b\) the left side vanishes. In particular this weights each subthreshold singular value by its deficit rather than bounding the count by dividing by \(d-b\).

Every singular value of the flat \(D_0\) is at least \(d\). Therefore Mirsky's inequality gives \(\sum_j(d-s_j)_+\le\|D-D_0\|_1\), counting all spin-color indices; the Pfaffian clipping ratio uses one half that sum when expressed by all singular values. Jensen in the law at \(b\) and the pinned clipped-law tree estimate give
\[
0\le\log(Z_b/Z_a)\le
\frac{\log(b/a)}{2(d-a)}\,\mathbb E_b\|D-D_0\|_1
\ \le\ C V\beta^{-1/4}\frac{\log(b/a)}{d-a}.
\]
This is independent of the pressure comparison to the original signed law. It sharpens the two-positive-reference estimate, not the first clipping cost. At fixed \(a,b,d\), even the improved right side is extensive up to logarithms and is too large to establish an \(o(N)\) endpoint normalization. Sending \(a\) to zero does not furnish a bound on the logarithmic tail of the original singular values.
