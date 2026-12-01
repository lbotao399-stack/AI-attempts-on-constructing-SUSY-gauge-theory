# Neutral-defect pressure as a native charge-contact criterion

Use the original positive physical Wilson–Majorana AP transfer
\(X=K^{1/2}AK^{1/2}\), and write \(Z=\operatorname{Tr}X^N\),
\(\omega(B)=Z^{-1}\operatorname{Tr}X^NB\). Let \(Q_x\) be the
nonzero onsite Fock color-charge projection, i.e.
\(Q_x=\tfrac23\rho_x^2-\tfrac1{12}(\rho_x^2)^2\), from its
onsite Casimir eigenvalues \(0,2,6\). Write \(q=\omega(Q_x)\).
This is a bounded, even, gauge-invariant canonical mark commuting
with the electric convolution \(K\). In particular a charge
response refers to the actual Gauss-invariant thermal state, not
the global singlet projection in the flat reference.

For \(0\le t\le1\) put \(P_t=I-tQ_x\). For an integer \(k\)
dividing \(N\), define a normalized time-array neutral defect by
\[
 Z_{t,k}=\operatorname{Tr}
   \big(X^{N/(2k)}P_t X^{N/(2k)}\big)^k .
\]
This inserts the same onsite even canonical mark at \(k\)
equidistant native time positions; \(t=1,k=N\) suppresses nonzero
local charge at every position on one chosen spatial worldline.
This positive trace is an original canonical insertion, not a
positive-probability restriction on gauge fields. The marked AP
boundary is unchanged. For \(t=1,k=N\) this also equals
\(\operatorname{Tr}(P_1 X P_1)^N\), by cyclicity or by equality of
the nonzero spectra. Since \(P_1\) commutes with \(K\), it
compresses the spatial Fock factor to \(P_1 A P_1\) at each step.
The repeated projection is not a replacement bare mass.

Uniformly in the lattice regulator and in \(t,k\), one has
\[
  (1-tq)^k\ \le\ Z_{t,k}/Z\ \le            1-\big[1-(1-t)^k\big]q.                 \tag{1}
\]
For the lower bound apply Schatten duality to the positive
\(B=X^{N/(2k)}P_t X^{N/(2k)}\) with test
\(X^{N(k-1)/k}\). The dual norm is \(Z^{(k-1)/k}\), and the
trace pairing is \(Z(1-tq)\). For \(k=1\) the identity is
linear directly. For the upper bound use the trace-power
Araki–Lieb–Thirring inequality, which gives
\(\operatorname{Tr}B^k\le\operatorname{Tr}X^N P_t^k\);
the claimed coefficient follows from projection calculus.
These statements pass by trace ideal convergence from finite
spectral compressions, since \(0\le P_t\le I\) and \(X^N\)
is trace class. The original signed normalization is retained
throughout.

Thus any native comparison proving even a bounded nonvanishing
loss \(Z_{1,N}/Z\le e^{-c}\), with \(c>0\) independent of \(N\),
gives \(\omega(\rho_x^2)\ge 2q\ge 2(1-e^{-c/N})\).
More generally a power-law relative loss \(1-Z_{1,k}/Z\ge N^{-b}\)
gives \(q\ge N^{-b}/k\) by Bernoulli's inequality. Conversely
\(Z_{1,k}/Z\le1-q\), so polynomial contact and polynomial
relative loss of the neutral-defect partition are equivalent
up to one power of \(N\). This gives a positive canonical
pressure comparison as an alternative to a transfer-log
commutator lower bound. It does not make a pointwise comparison
of signed cofactor ratios or infer time-separated odd weight.

There is also a translation-friendly version. For any finite
spatial block \(S\), set \(P_S=\prod_{x\in S}(I-Q_x)\), a commuting
even local product. Apply (1) with \(Q_S=I-P_S\), and use
\(Q_S\le\sum_{x\in S}Q_x\). Under spatial translation invariance
a pressure loss \(Z_{S,1,k}/Z\le e^{-c}\) then implies
\(q\ge(1-e^{-c/k})/|S|\). In particular testing all spatial
sites is not logically required to provide a density-level
gap: an order-one gap on any polynomial-size block already
provides a polynomial single-site lower bound. The cost of the
comparison is to estimate the partition of the constrained
native positive transfer relative to the same unconstrained one.
The flat UV calculation shows contact but does not supply this
comparison for fluctuating gauge links; pressure loss remains an
open interacting estimate. Even if it is proved, the separate
native low-energy odd witness remains necessary.
