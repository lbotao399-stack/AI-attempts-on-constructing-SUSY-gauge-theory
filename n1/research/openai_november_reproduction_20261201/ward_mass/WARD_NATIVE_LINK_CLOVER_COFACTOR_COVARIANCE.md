# Nonzero conditional clover–cofactor covariance at a native link

Use one active spatial link in an \(N=48\) original Wilson configuration, with frozen exterior links identity. Its six staples coincide, so the actual conditional Wilson factor is \(e^{Aq_0}\) with \(A=24\log48\) and Haar \(q\in S^3\). Freeze the exterior only for this single gauge integration; keep the local ordered hopping coefficient in the Grassmann expansion. A single same-color hop in each of the two projected spin slots gives the genuine coefficient \(R_{33}(q)^2\). Choose a clover base at the transverse corner of one incident plaquette. On this frozen exterior exactly one of its four leaves in that plane contains the active link; the other three are identity. Its full oriented curvature component is \(\pm q_3/4\) in the four-leaf average, before any common color or curvature convention. The two clover factors in a squared or replicated coefficient then carry \(q_3^2/16\). The test compares retaining and freezing the hopping coefficient, not omitting the other exterior channels of the completed original insertion.

Before the common \(1/16\) factor, the exact conditional comparison is
\[
 \mathbb E_A[q_3^2 R_{33}^2]-\mathbb E_A[q_3^2]\mathbb E_A[R_{33}^2]
 \ \in\ (8.8468628320,\ 8.8525899000)\,10^{-6}.
\]
To reproduce, set \(s=q_0^2,\ z=q_3^2\), \(R_{33}=2s-1+2z\) and use \(\mathbb E[z^j\mid s]=(1-s)^j/(2j+1)\). Each mark is even in \(q_0\). Expand \(\cosh(A\sqrt s)\) through exponent 300 and use \(\mathbb E[s^{k+j}(1-s)^b]=(1/2)_{k+j}(3/2)_b/(2)_{k+j+b}\). The omitted mass is bounded by \(A^{302}/(302!\,[1-A^2/(303\cdot304)])\) for each of the four original \([0,1]\)-valued integrands, including vacuum. Directed BigInt interval arithmetic with scale \(10^{70}\), and \(92.9088242<A<92.9088243\) from the positive atanh log series, certify the displayed interval. The normalization is the same original one-link Wilson factor for all moments.

The strict difference rejects a frozen or separately averaged cofactor replacement coefficient by coefficient on an allowed original exterior. It does not sign the sum of all ordered coefficients or provide a positive-volume exterior bound. In particular this exterior test cannot be promoted to the negative-mass Ward endpoint sign.
