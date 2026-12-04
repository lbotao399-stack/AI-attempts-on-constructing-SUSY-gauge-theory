# Contact-free harmonic band bound from separated native AP clocks

Let \(T\ge0\) be the original gauge-projected physical transfer at one fixed spatial lattice and its actual parameters, and \(O=O^\dagger\) the same odd coherent operator (same strip, color/spin contractions, and source convention at each circumference). Take integers \(1\le a<k\), \(p=1-a/k\), \(Z_k=\operatorname{Tr}T^k\), \(\rho=T^k/Z_k\). Read
\[
 U_a=\operatorname{Tr}(\rho O\rho^{a/k}O),\qquad B=\operatorname{Tr}(\rho O\rho O).
\]
Both are genuinely separated AP traces, with no coincident local contact operator required. Their raw two-mark traces use bare arc lengths \((k,a)\) and \((k,k)\); keep all strip steps outside those counts and read their actual bare kernels. Divide the raw traces by \(Z_k^{1+a/k}\) and \(Z_k^2\), respectively, not by the partitions of the marked circumferences (or explicitly restore those ratios). Positivity here is transfer positivity, not a replacement of oriented Grassmann/Pfaffian contractions.

For each opposite-parity pair of weights \(x_i,x_j\) in the eigenbasis of \(\rho\), count the two orientations together. The pair moment ratio is
\[
 h=B_{ij}/U_{a,ij}=\frac{2}{x_i^{-p}+x_j^{-p}},\qquad
 U_{a,ij}=(x_i x_j^{a/k}+x_j x_i^{a/k})|O_{ij}|^2.
\]
Assign \(h=0\) when one weight is zero. Since \(x_i+x_j\le1\), the power-mean bound \(h^{1/p}\le (x_i+x_j)/2\) gives \(h\le H=2^{-p}\). If the logarithmic transfer gap exceeds \(\ell/N\), the ratio of weights exceeds \(c=\exp(k\ell/N)\) in its larger direction, so
\[
 h\le h_*=\frac{2c^p}{(1+c)^p(1+c^p)}.
\]
Indeed at fixed ratio the maximum uses total weight one, and on ratios \(c\ge1\) the derivative with respect to \(\log c\) has sign \(p/(1+c)-pc^p/(1+c^p)\le0\). This threshold is sharp in the unrestricted spectral model with two levels.

The original two-arc target may have any two bare powers \(A,B_0\ge k\), at circumference \(N\) including the same strips and original denominator \(Z_N\). Put \(D=(A+B_0)/k\), \(Q=Z_N/Z_k^D\), \(q=1+(D-2)/p\). The actual low-band contribution is at least
\[
 \frac{U_a}{Q}\,\Phi_{h_*,H,q}(B/U_a),
\]
where \(\Phi\) is the convex envelope of the function zero on \([0,h_*]\), \(h^q\) on \(h_*<h\le H\). If \(q>1\), its graph above \(h_*\) joins by a line to \(\min(H,qh_* /(q-1))\), then follows \(h^q\); if \(q=1\) the join is to \(H\). The estimate is read as zero if \(U_a=0\). To prove it, compare the raw target pair contribution relative to \(B_{ij}=h U_{a,ij}\). It is
\[
 \tfrac12(x_i^{A/k-1}x_j^{B_0/k-1}+x_i^{B_0/k-1}x_j^{A/k-1})
 \ge(x_i x_j)^{(D-2)/2}\ge h^{(D-2)/p}.
\]
The last inequality uses that the power mean of order \(-p\) does not exceed the geometric mean. Outside the target band \(\Phi(h)=0\); summing and Jensen gives the result. No pair is dropped due to the AP orientation; both target arcs are included. In the equal split construction \(a=k/2\), target \((k,2k)\), the exponent is \(q=3\). In the limit \(a=0\) this recovers the contact-based exponent \(q=2\), but no such use is required. Taking \(a\) closer to \(k\) reduces sensitivity: both \(H,h_*\to1\); no favorable noise inference at fixed readout is made.

The attached integer replay uses normalized Pythagorean-type four-level weights, rational \(h\), the gap ratio \((24/7)^2\), and a rational tangency \(3h_*/2<2^{-1/2}\). It checks 63,400 pair/convex inequalities, including 2,796 positive lower-bound fixtures. Actual separated AP traces at the same Ward-admissible mass have not been measured. No core gate or score changes.
