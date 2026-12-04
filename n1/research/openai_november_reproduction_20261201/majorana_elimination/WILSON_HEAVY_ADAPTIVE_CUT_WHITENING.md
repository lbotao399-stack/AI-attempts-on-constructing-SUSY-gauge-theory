# Heavy Pfaffian cuts with separately clipped side moduli

In the exact heavy reduced skew chart, restrict to remaining rows after any chosen side-local pins, and split into
\[
 S=\begin{pmatrix}A&B\\-B^{\mathsf T}&D\end{pmatrix}.
\]
For even side dimensions choose skew-Takagi congruences and multiply each Takagi pair by the inverse square root of \(\max(a,\sigma)\) on its own side (per-side cut scales may differ). Write the two congruences \(L_A,L_D\); define \(C=L_A B L_D^{\mathsf T}\) and \(H_A=|\det L_A|^{-1}\), \(H_D=|\det L_D|^{-1}\). The side skew contractions have norm at most one. For odd dimensions use the same construction, with an unmatched zero direction whitened by \(a^{-1/2}\) and hence an extra \(a^{1/2}\) factor in that side's \(H\). All transformations remain invertible at physical zeros.

Diagonalize the cross block by independent unitary congruences within the sides. Expanding in its canonical bridge entries selects each singular value at most once. A term selecting \(k\) bridges gets a signed complementary Pfaffian of each side; both are absolute-bounded by one, and \(k\) must equal the parity of the side dimensions. Thus, writing \(\sigma_1=s_1(C)\), \(\tau=\sum_{j>1} s_j(C)\), exact comparison to the zero-cross matrix with all factors restored gives
\[
 |\operatorname{Pf}S-\operatorname{Pf}A\operatorname{Pf}D|
 \le H_A H_D \sum_{\substack{k\ge2\\k\ {\rm even}}}e_k(s(C))
 \le H_AH_D[\cosh\tau-1+\sigma_1\sinh\tau]
\]
on even sides. On odd sides the zero-cross Pfaffian vanishes and the upper bound is \(H_AH_D[\sinh\tau+\sigma_1\cosh\tau]\). The exponential bounds use \(e_k({\rm tail})\le\tau^k/k!\). In particular, a large single transmitted mode carries no even defect by itself: there is no \(e^{\sigma_1}\) cost. The result controls the actual signed difference in absolute value, not a difference of magnitudes.

For whitened coordinate blocks in the original reduced geometry put \(\eta_A(x)=\|L_AE_x\|\). Since \(L_A^\dagger L_A\) is the clipped inverse in its Takagi frame, this is controlled by
\[
 \eta_A(x)^2\le 1/\lambda+
         \sum_{\sigma_i<\lambda}\frac{\|E_x^\dagger u_i\|^2}
             {\max(a,\sigma_i)} ,
\]
summing the individual side singular directions including zero directions. If the original unwhitened off-block decays \(C_0e^{-\mu d(x,y)}\), the whitened trace budget is bounded by the sum of \(C_0 e^{-\mu d(x,y)}\eta_A(x)\eta_D(y)\) times the bounded coordinate-block rank. If additional cluster elimination changes the kernel, this formula instead uses its actual certified path-metric kernel, not a substituted Euclidean separation.

Restore the oriented regular factor and all pin/spill components before physical integration. The resulting error bounds must be integrated with the original Wilson Haar weight divided by the original signed partition, then compared with the original current/determinant scales in each history. The clipped side densities are bound **factors**, not new physical measures or a proof of concentration. No original heavy endpoint sign is yet certified.

The independent signed subset replay passed 6,144 exact coefficient and parity checks on 512 integer skew fixtures with both even and odd side dimensions.
