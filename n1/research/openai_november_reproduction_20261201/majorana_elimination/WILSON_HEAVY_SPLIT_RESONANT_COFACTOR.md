# Opposite-group heavy cofactor stays small through physical zeros

At the original AP heavy endpoint \(m=-1/2\), use the [native clustered reduction](WILSON_HEAVY_NATIVE_DEFECT_CLUSTER_SCHUR.md). Its reduced skew matrix \(S=\mathcal C M\) on defect sites is a contraction, and \(G^{-1}\) transports original pins to the reduced variables with uniformly exponentially decaying blocks. For this estimate no inverse of \(M\) and no all-cluster invertibility are required. All cofactor magnitudes below are in units of the actual nonsingular regular \(|\operatorname{Pf} A_{\rm reg}|\), not in units of the potentially vanishing physical oriented Pfaffian.

## Two even groups, including resonances

Partition defect sites into two groups \(B_1,B_2\), each retaining complete site spin/color coordinates, hence each of even complex dimension. Let \(S_0=\operatorname{diag}(S_{11},S_{22})\), and put \(\eta=\|S-S_0\|\), the norm of the intergroup bridge. If all intergroup site distances are at least \(\ell\), the known exponential site-block estimates and lattice shell sum give \(\eta\le C e^{-c\ell}\), with no volume/defect-count factor. In particular the group split may divide unions of complete \(R\)-clusters.

Let \(0<a<1\), and let \(k\) be any certified lower bound on the number of skew singular-value pairs of \(S_0\) with value at most \(a\). Set \(r=\min(1,a+\eta)\) and \(\eta_0=\min(1,\eta)\). Define \(C_S(v,w)\) by the undivided Pfaffian border with two ordered pin columns \(v,w\) and zero pin–pin entry; its overall orientation is immaterial in this absolute estimate. If \(v\) is supported in \(B_1\) and \(w\) in \(B_2\), then
\[
   |C_S(v,w)|\le
   \eta_0 r^{(k-2)_+}\|v\|\|w\|.
\]
This is valid at exact physical Pfaffian zeros and does not analytically continue or replace the orientation of the original Pfaffian.

Proof: use separate unitary congruences in each group sending normalized \(v,w\) to their first basis vectors (under transpose congruence, take the transpose of the unitary with the appropriate adjoint action on the columns). The determinant factor has unit modulus. Border expansion leaves the skew compression obtained by deleting those two pin coordinates. The corresponding compression of \(S_0\) is a direct sum of two odd-dimensional skew blocks, each with at least one exact zero singular value. The compression of \(S\) differs by norm at most \(\eta\). Weyl's singular-value inequality therefore gives a smallest skew pair at most \(\eta_0\). For the additional soft count, intersect the right singular subspace of \(S_0\) at levels \(\le a\) with the codimension-two surviving domain. Its dimension is at least \(2k-2\), and output compression can only decrease the norm. Thus the unperturbed compression has at least \(2k-2\) singular values \(\le a\). After the perturbation these values stay \(\le r\); all singular values of the actual compression are \(\le1\). Nonzero singular values of a complex skew matrix occur in identical pairs by unitary skew normal form. At least one of the \(k-1\) soft pairs is paid for by the stronger forced-zero factor (or use just the forced pair if \(k\le1\)). Multiplication of the skew pair singular values proves the estimate. By the same argument without odd group parity, arbitrary two pins have the bound \(r^{(k-1)_+}\|v\|\|w\|\), reducing their span to an orthonormal frame and bounding the exterior volume by the norm product. The split estimate gains parametrically when \(\eta\ll a\).

The order of the extra bridge factor is sharp. Put a two-dimensional skew pair of value \(a\) in each of the two groups. Choose the first coordinate in each pair as a pin and a single bridge of value \(\eta\) between the other two coordinates. Add \(k-2\) unaffected soft pairs of value \(a\), and, if desired, untouched unit skew pairs. For \(a+\eta\le1\) this is a contraction and the absolute pin cofactor is exactly \(\eta a^{k-2}\). Exact integer replay on 4,096 opposite coordinate-pin deletions of 8-dimensional skew contractions with two 4-coordinate groups checked the bound. For the replay use denominator 32, independent skew pair numerators in \(\{1,2,8,16\}\), threshold numerator 4, a signed intergroup permutation bridge with numerator from 1 to 8, and the direct recursive complementary Pfaffian.

## Original source supports and bridge versus spill

For arbitrary reduced \(v=v_1+v_2,\ w=w_1+w_2\) resolved by the group projections, bilinearity gives
\[
 |C_S(v,w)|\le
  \eta_0 r^{(k-2)_+}
       (\|v_1\|\|w_2\|+\|v_2\|\|w_1\|)
 +r^{(k-1)_+}
       (\|v_1\|\|w_1\|+\|v_2\|\|w_2\|).
\]
The actual two-pin identity has in addition a direct regular contraction times \(\operatorname{Pf}S\), bounded in magnitude by \(r^k\) times that contraction (same min-max count before deleting pin coordinates). In particular, write \(f,g\) for original pin columns, supported respectively on sets \(X,Y\). If \(d_{\rm AP}\) denotes ordinary periodic geometric distance for the uniform exponential AP resolvent estimate, the norms of the spill projections obey
\[
  \|v_2\|\le C e^{-c d_{\rm AP}(X,B_2)}\|f\|,\qquad
  \|w_1\|\le C e^{-c d_{\rm AP}(Y,B_1)}\|g\|.
\]
These are operator-norm estimates by bounding the row and column sums of the exponential kernel between two sets, with no volume factors. Signs of the AP kernel are never discarded before forming the exact ordered source; the absolute value is taken only in the displayed bound. The direct regular contraction is bounded by \(C e^{-c d_{\rm AP}(X,Y)}\|f\|\|g\|\). Therefore the absolute original two-pin cofactor divided by regular Pf magnitude obeys
\[
 C\|f\|\|g\|\left[
      r^k e^{-c d_{\rm AP}(X,Y)}
     +r^{(k-1)_+}
      \big(e^{-c d_{\rm AP}(X,B_2)}
                    +e^{-c d_{\rm AP}(Y,B_1)}\big)
     +\eta_0 r^{(k-2)_+}
   \right].
\]
This can pay a split resonant sector where the two marks lie near different groups, not only an all-good physical corner. In particular a forced bridge factor remains when each pin is near some soft pair and the earlier unqualified soft-count bound would lose one entire soft factor.

The needed physical occupancy and normalization remain open: the probability of finding a useful split of defect groups and the weighted mean of the bound are not inferred from a pointwise cluster estimate. Dividing an integrated absolute estimate by the original signed partition still requires comparison to that partition (and a genuinely current-relative bound for the heavy Ward gate). No unrestricted Ward sign or proof-gate accounting follows.

## Multiple pins

For \(2p\) reduced pin columns each supported within its specified even-dimensional defect group, let \(2b\) be the number of groups receiving an odd number of columns. Let \(\eta\) bound the norm of the full off-group part, and count \(k\) soft pairs in the block-diagonal part as above. The absolute cofactor is bounded by
\[
 \min(1,\eta)^b\, r^{(k-p-b)_+}\prod_{i=1}^{2p}\|v_i\|.
\]
In each group use a frame for the pin span; linear dependence in a group gives zero and otherwise the exterior volume is at most the product of its column norms. The complementary block-diagonal compression has at least \(2b\) forced zeros by odd-dimensional skew parity and at least \(2k-2p\) singular values at most \(a\) by the same min-max restriction. After restoring the off-group part these give \(b\) singular pairs at most \(\min(1,\eta)\) and \((k-p-b)_+\) additional pairs at most \(r\). Expand mixed group allocations by multilinearity. In the original marked Schur expansion, count \(p,b\) on the defect-attached pins in each term, not on pins already paired in the regular contraction.
