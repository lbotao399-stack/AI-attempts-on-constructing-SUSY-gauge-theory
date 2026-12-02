# A matrix-moment enclosure for the fixed-negative physical clock

Use the native transfer Gram and precise original folded readout of [the magnetic clock](FOLDED_MAGNETIC_CLOCK_READINGS.md). This is an enclosure from certified **interacting** readings, not a substitution of free or short-clock endpoint signs.

Choose integer \(q\ge1\) smaller than the requested lags and set \(n=N-2q\). For one ordered transition with nonzero eigenvalues \(\lambda_r,\lambda_s\), let \(z=\lambda_s/\lambda_r\), \(x=z/(1+z)\). Multiply its \(q\)-clock matrix weight by \((1+z)^n\) and push to \(x\in[0,1]\). With all ordered pairs included, the resulting positive semidefinite matrix measure satisfies the exact identities
\[
H_{q+j}=\int_0^1 x^j(1-x)^{n-j}\,dM(x),\qquad 0\le j\le n.
\]
A transition with a zero eigenvalue vanishes at every included lag. The new measure is finite: its mass is \(\sum_{j=0}^n\binom{n}{j}H_{q+j}\). All current insertions, gamma insertions and time orientations that are represented as native marks are kept in a *single* block Gram, so mixed readings share the same moment variables. If a given source requires transfer conversion, retain its known lag-dependent combinations as linear constraints, rather than treating it as a new time-independent mark.

For \(N=36,q=4\), take \(n=28\) and \(M_k=\int x^k\,dM\). Necessary and sufficient constraints for these moments to have *some* positive matrix representing measure on \([0,1]\) are the even-order truncated matrix Hausdorff conditions
\[
 [M_{i+j}]_{0\le i,j\le14}\succeq0,\qquad
 [M_{i+j+1}-M_{i+j+2}]_{0\le i,j\le13}\succeq0.
\]
These follow from the univariate matrix positive-polynomial representation on the interval and its dual; for a conservative bound their necessity, by integrating polynomial vector squares, suffices. With four marks the block sizes are 60 and 56, and the lags \(11,12,13\) are linear maps of the same moments. This cone relaxes the actual Wilson transfer problem: its admissible moment vectors need not be realizable by the native gauge theory. Impose any certified actual short-clock intervals and native reflection relations as linear constraints. A dual certificate can be checked by rational positive semidefinite decompositions and exact coefficient identities; a floating-point SDP status alone is not a sign certificate.

In the original wedge write \(-P/Z_N^2=G L-dM_0'\), where \(G=(u,u)>0\), \(L=(u,K\Gamma b)\), \(d=(u,K\Gamma u)\) and \(M_0'=(u,b)\) (not a Hausdorff moment index). If on this common feasible set one certifies \(d-aG\ge0\) and \(b_*G-d\ge0\), it suffices to certify \(L-aM_0'\ge\epsilon\) and \(L-b_*M_0'\ge\epsilon\), all linear tests. Convex interpolation at the actual \(d/G\) then yields \(-P/Z_N^2\ge\epsilon G\). If a global interval is too wide, subdivide \(d/G\) and add its corresponding two linear constraints on each nonempty feasible slice. The sign-reversed tests are equally valid. The purpose is to avoid separate worst-case intervals for each wedge entry without dropping either independently integrated history. No actual interacting moment data or endpoint sign is asserted.
