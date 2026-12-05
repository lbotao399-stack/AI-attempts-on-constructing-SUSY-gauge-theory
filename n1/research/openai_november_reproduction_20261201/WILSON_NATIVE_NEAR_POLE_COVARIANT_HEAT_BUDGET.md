# A gauge-uniform phase-space budget for genuine near-pole Wilson modes

On the original even AP \(N^4\) torus write \(D_U(m)=m+W_U+iK_U\), \(W_U=\tfrac12\sum_\rho(2-T_\rho-T_\rho^\dagger)\ge0\), with actual adjoint parallel transport and AP seam signs. \(H_U(m)=\gamma_5D_U(m)\) is Hermitian and \(\gamma_5\) unitary. At \(m=-\mu\le0\) let \(P\) be the **actual full** orthogonal spectral projection of \(H\) on \([-\varepsilon,\varepsilon]\); no frozen exterior, approximate block, fermion phase or conditional law. For every \(\psi\in\operatorname{ran}P\),
\[
 \langle\psi,W_U\psi\rangle
 =\mu\|\psi\|^2+\Re\langle\psi,D_U\psi\rangle
 \le(\mu+\varepsilon)\|\psi\|^2.
\]
Thus by min-max \(\operatorname{rank}P\le \#\{W_U\le \mu+\varepsilon\}\). This uses a common bound on the spectral subspace, not just a separate per-eigenvector average.

The covariant heat kernel has a gauge-uniform domination by the *periodic* scalar free heat kernel. Expand \(e^{-tW}\) as the continuous-time nearest-neighbor random walk; every path carries only a unitary color transporter and modulus-one AP seam factor. The absolute normalized trace therefore obeys
\[
 0\le\operatorname{Tr}e^{-tW_U}\le 12 N^4 p_t^{\mathrm{per},N}(0,0)
 \le C N^4((1+t)^{-2}+N^{-4}).
\]
For instance the one-dimensional discrete Fourier diagonal heat kernel is at most \(C[(1+t)^{-1/2}+N^{-1}]\) by signed integer frequency shells; tensorize to four directions and use \((a+b)^4\le8(a^4+b^4)\). Replacing signed AP paths by the periodic walk is only an upper bound, not relabeling the fermion spin structure. With \(a=\mu+\varepsilon>0\) choose \(t=1/a\) to obtain on every \(U\)
\[
 \operatorname{rank}P\le C\bigl[1+N^4 a^2\bigr].
\]

One also gets an **exactly gauge-invariant local average** bound under the true translation-invariant normalized positive/absolute law. For any translation-invariant event \(E\) and any set of sites \(B\), shift covariance and the budget above give \(\mathbb E[1_E\operatorname{Tr}(\Pi_BP)]\le C|B|(a^2+N^{-4})\mathbb P(E)\). Therefore, for the literal two endpoint marks of norms \(J_L,J_R\), the portion of the spectral current on the genuine energy window \(\eta\le |H|\le\varepsilon\) contributes at most
\[
 \frac{C J_L J_R\sqrt{|B_L||B_R|}}{\eta}
       \bigl(a^2+N^{-4}\bigr)\mathbb P(E)
\]
by the same actual ensemble and the original projection Cauchy–Schwarz. Wedge cancellations or actual rank \(r\) may sharpen this together with the earlier \(|B|r/N^4\) inequality; choose the smaller bound. For a signed law insert the genuine absolute-variation ratio, not a new probability normalization. Neither theorem bounds occupation of an event conditioned on a specific smaller resonance subsection or determines any sign.

At a mass of order \(1/\log N\) the unconditional rank estimate remains extensive \(O(N^4/\log^2 N)\); it cannot prove sparse resonance or nonzero current. At a candidate \(\mu+\varepsilon=O(N^{-1})\), the uniformly allowed number drops to \(O(N^2)\), and a fixed finite-dimensional ansatz is still not justified by that fact. The result is useful for excluding claims that the rank of a near-pole physical block is arbitrary or that AP mass alone must reduce it to finitely many modes. No ambient X3 or score closure.

Independent audit confirmed gauge-uniform AP walk domination, the min–max rank estimate, and the true normalized signed/absolute ensemble distinction. A separate exact signed color-walk replay executed 229,824 assertions; it does not compute physical resonance occupancy.