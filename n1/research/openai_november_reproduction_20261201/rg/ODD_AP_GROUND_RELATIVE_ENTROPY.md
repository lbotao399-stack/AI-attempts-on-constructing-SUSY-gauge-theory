# Ground-relative counting and the buffered odd AP certificate

In the full Gauss Hilbert space, subtract the same ground energy across both parities. Suppose \(\operatorname{rank}\mathbf1_{[0,E]}(H)\le AN^d e^{\kappa NE}\) for all \(E\ge0\), with \(\kappa<1/2\). Integration of the counting function gives \(Z(N/2)\le AN^d/(1-2\kappa)\); \(Z(N)\ge1\). The full Gibbs upper tail satisfies
\[
\pi_N(E>E_0)\le e^{-NE_0/2}\frac{Z(N/2)}{Z(N)}.
\]
Thus \(E_0=(2/N)[(d+p+\eta)\log N+O(1)]\) makes the tail \(O(N^{-p-\eta})\). The [buffered transfer cutoff](ODD_AP_BUFFERED_TRANSFER_CUTOFF.md) can then be taken at \(E_c=E_0+O(\log^2N/N)\) for clocks of order \(N/\log N\), or \(E_c=E_0+O(\log N/N)\) at clocks of order \(N\). The bound uses the original marked transitions across both arcs. This quantitative level-count hypothesis on the actual interacting transfer is open.

To see why marked data cannot by itself supply the absolute quantile, tensor a positive AP transfer with \(L=N^3\) parity-even qubits with energies \(0,1/N\), and the original mark with the identity. The partition factor cancels from every normalized marked clock, and all marked gaps are unchanged, because nonzero transitions conserve every qubit label. Yet the additional Gibbs energy is \(N^{-1}\operatorname{Bin}(L,(1+e)^{-1})\), typically of order \(N^2\). Its contribution to \(Z(N/2)/Z(N)\) is \(((1+e^{-1/2})/(1+e^{-1}))^L\). This exact check isolates the missing relative thermal entropy input for an absolute energy cutoff. A cutoff on marked gaps avoids the spectator contribution but needs separate control of actual marked window weights.
