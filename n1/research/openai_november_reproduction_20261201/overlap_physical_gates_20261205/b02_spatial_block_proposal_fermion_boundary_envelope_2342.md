# A sector-covering block proposal with a fermionic boundary envelope

Draft proposal, not a proven favorable acceptance rate. Partition the periodic lattice into disjoint boxes of side at most \(L\), cutting \(O(V/L)\) sites worth of nearest-neighbor boundary rows for regular boxes of side comparable to \(L\). Keep the Wilson and collar factors internal to each box and give remaining link coordinates independent Haar law. For the fermion factor in each box, use the principal Hermitian Wilson block \(H_b=P_b H_W P_b\), retaining the original spin convention on uncut bonds. This uses no sign gap on \(H_b\).

Choose \(M\) bounding all the Wilson norms and the odd bounded polynomial
\[
 p_k(z)=\frac zM\sum_{j=0}^k \frac{\binom{2j}{j}}{4^j}(1-z^2/M^2)^j .
\]
It has \(|p_k|\le1\) on \([-M,M]\), including \(p_k(0)=0\), and approximates \(\operatorname{sign}(z)\) with error \(C e^{-c k}\) on the fixed admitted kernel gap. Define \(\widetilde D_{b,m}=mI+(1-m)(I+\gamma_5p_k(H_b))/2\). Its Hermitian part is at least \(mI\), and its norm is at most one for \(m\in(0,1]\); the same is true on the full Wilson polynomial. Consequently the positive proposal fermion weight \(\prod_b|\det\widetilde D_{b,m}|^{1/2}\) never introduces a support restriction. The true physical fermion modulus is \(|\det D_m|^{1/2}\) with unitary charge form. No approximation to the Pfaffian phase is used here: the adopted native massive weight is the nonnegative oriented modulus.

The difference \(H_W-\bigoplus_b H_b\) has rank \(B=O(V/L)\) for regular boxes. For polynomial degree \(s=2k+1\), telescoping shows that the image of \(p_k(H_W)-p_k(\bigoplus H_b)\) lies in \(\sum_{j=0}^{s-1}H_W^j\operatorname{Im}(H_W-\bigoplus H_b)\), hence has rank at most \(sB\). Multiplication by \(\gamma_5\) does not increase this rank. Singular-value interlacing for a rank-\(r\) change between matrices with all singular values in \([m,1]\) bounds the absolute log-determinant modulus difference by \(r\log(1/m)\): integrate the difference of singular counting functions, bounded by \(r\), against \(ds/s\). Between the true \(D_m\) and the full polynomial approximation, every singular value changes by at most \(Ce^{-ck}\), and the log of each changes by at most \(Ce^{-ck}/m\). Together on the admitted domain,
\[
 \left|\log\frac{|\det D_m|^{1/2}}{\prod_b|\det\widetilde D_{b,m}|^{1/2}}\right|
 \le C\bigl(B k\log(1/m)+V e^{-ck}/m\bigr)
\]
for \(k\ge1\). At polynomial positive physical mass, choosing \(k\) a sufficiently large multiple of \(\log N\) gives a boundary-order \(O((V/L)\log^2 N)\) envelope. This comparison does not hold at \(m=0\) by the same argument.

Each finite box can in principle be sampled independently by ordinary bounded rejection from its own product Haar law. The full proposal then retains every positive-measure native index sector: every originally allowed field meets the internal collar requirements and every box determinant floor is positive. Restoration uses the actual overlap determinant and the omitted boundary Wilson/collar factors; on the original support the displayed envelope controls the fermionic ratio in both directions. The boundary collar can nevertheless kill most independently sampled face matchings. A quantitative interface stitching probability and a practical within-box sampler both remain open. Neither the envelope nor pointwise support coverage asserts efficiency or provides a native lower signal.
