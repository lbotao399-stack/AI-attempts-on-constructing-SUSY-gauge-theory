# A full-AP clock adapter for the original odd mark

Write \(K_N(s,g)=\cosh((N/2-s)g)/\cosh(Ng/2)\) and absorb the \(s\)-independent normalization into the positive marked gap measure. For \(0\le s\le N/2\) this is a characteristic function: take Brownian motion with generator \(\partial_x^2\) starting at \(N/2-s\) in \((-N/2,N/2)\), let \(\tau\) be its first exit, and then sample \(u\) from a centered Gaussian of variance \(2\tau\). The equation \(v''=g^2v\) with \(v=1\) at both endpoints gives \(\mathbb E e^{igu}=K_N(s,g)\).

For the self-adjoint transfer Hamiltonian \(H\), define \(O_s=\mathbb E(e^{iuH}Oe^{-iuH})\). This is a contractive odd Hermitian mark when \(O\) is odd Hermitian and transfer preserves parity; it retains gauge invariance on the Gauss transfer space. It does not assert locality of the logarithmic generator. Diagonalization gives \(H_{O_s}(r)=\int K_N(r,g)K_N(s,g)^2\,d\mu\) with the unchanged original gap measure. For \(r+2s\le N/2\), \(1\le K_N(v,g)e^{vg}\le2\) on all three clocks, giving
\[
\tfrac12 H_O(r+2s)\le H_{O_s}(r)\le 8 H_O(r+2s).
\]
For \(s\ge1\), \(2(\cosh g-1)K_N(s,g)\le C/s^2\) by the exponential envelope (handle \(s=1\) directly; otherwise use \(g^2e^{-(s-1)g}\)). Thus the centered unit-step curvature relative to \(H_{O_s}(r)\), at admissible shifts, is at most \(Cs^{-2}H_O(r+s)/H_O(r+2s)\). A native bounded later-clock ratio would give a low-curvature adapted mark with at least half the later signal. An operator average cannot substitute for that original signal or justify changing the physical source in the Ward acceptance test.

In the distinct simultaneously diagonalizable comparator \(B=B^\dagger\ge0\), \(K\ge0\), \([B,K]=[O,K]=0\), the [endpoint interference](ODD_AP_PAIRED_PARITY_ENDPOINT_INTERFERENCE.md) has nonpositive overlap term by term. In a common parity eigenbasis it is \(\operatorname{Re}(X_{ij}X_{ji})=-b_i b_j k_i k_j(b_i-b_j)^2|O_{ij}|^2\). Positive compensation of those endpoint terms in the actual odd test must use noncommuting or non-self-adjoint dynamics, not this diagonal approximation.
