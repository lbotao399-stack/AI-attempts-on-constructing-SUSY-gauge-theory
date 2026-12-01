# A native near-resonance criterion for the local odd frame

This is a criterion on the original positive canonical AP trace, not on the bare spatial covariant Laplacian. Work in the same onsite color decomposition and canonical slice as [the local matrix-unit reduction](LOCAL_ODD_NATIVE_PARITY_REDUCTION.md). The result is valid at finite cutoff on that frame before making any continuum field rescaling. In particular, it does not assert that the actual near-resonant mass is nonzero uniformly in \(N\).

Let \(U\) be any gauge-invariant onsite odd Hermitian involution, so \(U^2=1\), and let \(T\) be the positive native transfer, \(Z=\operatorname{Tr}T^N\). On the positive spectral support of \(T\) write \(E_i=-\log\lambda_i\), \(p_i=\lambda_i^N/Z\). The physical injective transfer discussed in the frame note has no kernel. For \(0<u<N\) define
\[
 C_U(u)=Z^{-1}\operatorname{Tr}(T^{N-u} U T^u U),\quad
 q_{ik}=\tfrac12(p_i+p_k)|U_{ik}|^2,\quad s_{ik}=|E_i-E_k|.
\]
The \(q\)'s sum to one on the complete Hilbert space. No parity or spin decomposition of \(T\) is used. For \(\theta=u/N\) and \(a=\min(\theta,1-\theta)>0\), symmetrizing the two original arcs gives
\[
 C_U(u)=\sum_{ik}q_{ik}
 \frac{\cosh((1/2-\theta)N s_{ik})}{\cosh(N s_{ik}/2)}.
\]
The kernel is exactly \((e^{-aNs}+e^{-(1-a)Ns})/(1+e^{-Ns})\). Hence for any \(L\ge0\)
\[
 \tfrac12 e^{-aNL}q(s\le L)\le C_U(u)
 \le q(s\le L)+2e^{-aNL}.
\]
At the midpoint it is \(\operatorname{sech}(Ns/2)\). For lags with both fractions bounded below, a polynomial lower bound on \(C_U\) is equivalent, in the existence-of-exponents sense and on the same subsequence, to a polynomial lower bound on the actual thermal strength of \(U\) at \(|\Delta E|\le K\log N/N\) for some fixed \(K\). In the reverse direction choose \(K\) large enough that the upper tail is smaller than half the assumed lower bound; in the forward direction use the displayed lower bound. The same low-gap condition supplies a polynomial lower for all macroscopic lags, possibly with a different exponent.

This criterion covers the entire matrix-unit frame with constants independent of \(N\). In each local color-\(j\) block let \(d_j\) be the common parity multiplicity (respectively \(4,6,2\)). Choose an independent uniform signed permutation \(W_j\) between its two multiplicity spaces, independently multiply by a uniform fourth root of unity \(\alpha_j\), and extend by identity on the color representation. Put \(U=A+A^\dagger\), \(A=\bigoplus_j\alpha_j W_j\) with \(A\) directed from local odd to local even. Then \(U\) is an onsite gauge-invariant odd Hermitian involution. The uniform phases kill cross-\(j\) and equal-orientation terms, even when \(T\) mixes local parity. The signed permutations satisfy \(\mathbb E[W_{ab}\overline{W_{cd}}]=\delta_{ac}\delta_{bd}/d_j\). Expanding the trace shows that \(\mathbb E_U C_U(u)\) is the original total frame signal with each color-block contribution multiplied by \(1/d_j\), thus between \(1/6\) and \(1/2\) times that signal. The ensemble is fixed and finite, so a polynomial lower for the frame implies one fixed involution along a subsequence. A lower bound for an involution implies one for the frame by finite Hilbert–Schmidt Cauchy–Schwarz on its expansion in the same matrix-unit basis.

An alternative sufficient condition at the midpoint, when the energy expectation is finite, is
\[
 C_U(N/2)\ge\exp[-N\omega(UHU-H)/2],\qquad H=-\log T .
\]
Use Jensen on the nonsymmetric probability \(p_i|U_{ik}|^2\), with variable \(E_k-E_i\). The mean is nonnegative, equal to \(\sum_{ik}q_{ik}s_{ik}\tanh(Ns_{ik}/2)\). An \(O(\log N/N)\) upper bound for this relative energy would suffice, but is stronger than a polynomial lower on just the low-gap weight. A contact CAR bound or mere total global parity balance does not bound that weight.

The new quantity to estimate is the original spectral near-resonance of a fixed local parity-flip with respect to physical time transfer at the same tuned masses. This is not a bare spinor Green estimate or a replacement of either AP arc. A separately renormalized nonzero odd limit, including common-history upper bounds and OS reconstruction, remains open.

## Why exact global parity balance is still insufficient

A finite-range structural counterexample keeps the four even and four odd onsite gauge singlets. Label them by a parity bit and an internal label of multiplicity four. On a periodic odd \(N\) with \(3\mid N\), put \(H_N=J_N D\), where \(D\) counts the unoriented nearest-neighbor disagreeing parity edges and \(J_N=1/\log N\). The simultaneous flip of all bits commutes with \(H_N\) and reverses total parity because \(N^3\) is odd. Thus the AP global even and odd thermal partition functions are equal at every \(N\). For every wall-edge set there are at most two compatible spin configurations on a connected graph. The internal multiplicity cancels against the two aligned ground sectors, so
\[
 p_{\rm ex}\le (1+e^{-NJ_N})^{3N^3}-1
             =O(N^3e^{-N/\log N}).
\]
Any odd matrix supported in a fixed proper subset cannot couple the two uniform ground sectors because it fixes the exterior; within either ground sector its matrix elements vanish by parity. Every ground-to-excited nonzero transition has \(|\Delta E|\ge J_N\). Applying the positive two-arc kernel to a bounded self-adjoint odd matrix \(A\) gives
\[
 C_A(u)\le \|A\|^2\big(p_{\rm ex}+2e^{-aNJ_N}\big).
\]
Here the total symmetric spectral mass is at most \(\|A\|^2\), and the excited-to-excited part has mass at most \(p_{\rm ex}\|A\|^2\). Consequently every such fixed-support diagonal decays superpolynomially at every macroscopic lag. This fixture is not Wilson--Majorana dynamics; it separates the near-resonance demand from global balance and finite range even under translation symmetry.
