# Detuned charged AP block: sparse-layer denominator at the native overlap clock

In the charged zero-spatial-momentum block of the coherent Cartan layer family, let \(T\) be temporal extent, \(M\ge1\) the number of active layers (arbitrary placement), \(\rho=M/T\), \(t\) their common signed link phase, and \(|\eta|\le\pi/2\) the actual charged temporal boundary phase measured from AP resonance. With transport gauge distributing that phase, write \(p=\eta/T\), \(u=|\sin(p/2)|\). There are numerical constants \(c_0,c_1>0\), independent of \(T,M\) and the placement, such that
\[
 0<|t|M\le c_0
 \quad\Longrightarrow\quad
 \sigma_{\min}(D_t)\ge c_1\big(u+\rho |t|\big).
\]
This uses the literal temporal twist and overlap polar operator. For a fixed number of layers its phase window need not shrink at scale \(1/T\). This is a coherent-block denominator, not an averaged estimate or full graded RP.

## Free time kernel with the carrier removed

Use the transport gauge and the signed shift convention in which on an eigenspace of \(\gamma_4\) the free overlap is \(D_0=(I-zS^{\pm1})/2\) for \(z=e^{\pm ip}\) and \(S^T=I\). Either conjugate or transpose choice gives the same bounds. Write \(E\) for the carrier projection (constant after transport) and \(Q=I-E\). On \(Q\), the free hard block inverse \(G=Q(QD_0Q|_Q)^{-1}Q\) exists even at \(\eta=0\). For \(0<|\eta|\le\pi/2\) its entry at cyclic separation \(r\in\{0,\ldots,T-1\}\) is
\[
 \frac{2z^r}{1-z^T}-\frac{2}{T(1-z)}
 =\frac{2(z^r-T^{-1}\sum_{j=0}^{T-1}z^j)}{1-z^T}.
\]
The numerator has magnitude at most \(4|\eta|\), and the denominator has magnitude at least \(2|\eta|/\pi\), so the entry is bounded by an absolute constant uniformly. The same bound at exact resonance follows by continuity on \(Q\), since the non-carrier modes stay invertible. 

For \(W(x)=\exp[-\mu\,\operatorname{dist}(x,A)]\), where \(A\) is the set of active time layers, fix a sufficiently small constant \(\mu>0\). The one-dimensional geometric sum gives \(\sum_x W(x)^2\le C M\). Thus the entrywise bound and Hilbert–Schmidt bounds imply
\[
 \|G\|\le CT,\quad \|WGW\|\le CM,\quad
 \max(\|GW\|,\|WG\|)\le C\sqrt{TM},\quad
 \|WE\|\le C\sqrt{\rho}.
\]
Spin dimension is fixed. The estimates do not require well-separated layers.

## A localized exact overlap perturbation

Here \(H_0^2=I\) in the charged time-only block. The change in \(H_t=\gamma_5X_t\) sits between the same two active-layer projections. The imaginary-axis sign resolvent identity and conjugation by \(W\) or \(W^{-1}\) give
\[
 D_t-D_0=W L(t) W,\qquad
 \|L(t)\|\le C|t|,\qquad \|L(t)-tL'(0)\|\le Ct^2 .
\]
For an explicit justification, temporal shifts under either conjugation change their stencil coefficients in norm by \(O(e^\mu-1)\). At \(t=0\) the resolvents therefore have norm at most \(C(1+y^2)^{-1/2}\) in both weighted spaces, and the same holds for \(t\) in a fixed small complex disk by Neumann. Use the actual analytic phases \(e^{\pm it}\) in the changed spatial Wilson stencil. The sign difference integral inserts \(H_t-H_0\) between these weighted resolvents; \(W=I\) on both ends of that insertion. The norm bound follows by integrating \(C|t|(1+y^2)^{-1}\). Cauchy in the complex \(t\) disk gives the quadratic remainder on a smaller disk, with no constant depending on the mask.

The exact hard Woodbury formula with \(J=WGW\) shows, for \(C|t|M<1/2\),
\[
 G_t=G-GW L(I+JL)^{-1}WG,
\]
where \(G_t\) is the embedded inverse of the true \(QD_tQ|_Q\); \(G\) already projects out \(E\). The same formula gives
\[
 \|G_t\|\le CT,\quad \|W G_t W\|\le CM,\quad
 \max(\|G_tW\|,\|WG_t\|)\le C\sqrt{TM}.
\]
For example the correction to the global inverse is \(O(|t|TM)\), and to the localized inverse \(O(|t|M^2)\). This is a support-sensitive comparison, not an assumption that \(\|D_t-D_0\|\ll1/T\).

## Clifford soft gap and the exact Schur comparator

At the carrier, \(H_{0,E}=-\gamma_5\cos p+i\gamma_5\gamma_4\sin p\) in one sign convention, and \(E H'_0 E=i\gamma_5\gamma_1\rho E\), where the derivative acts on the layer phase. The derivative of sign at an involution sends \(V\) to \((V-H_0VH_0)/2\), which also follows by integrating its differentiated resolvent. The kinetic insertion anticommutes with both terms in \(H_{0,E}\). Consequently
\[
 E(D_t-D_0)E=\tfrac i2\gamma_1\rho t + O(\rho t^2)
\]
in norm on \(E\), with no detuning error. The first-order Wilson scalar vanishes, and the quadratic estimate uses \(\|WE\|^2\le C\rho\). The free carrier block plus this derivative is a scalar real part plus anticommuting imaginary \(\gamma_4,\gamma_1\) terms. Its singular values are all exactly \(\sqrt{u^2+(\rho t/2)^2}\); detuning and coherent spatial phase cannot cancel linearly.

The exact two-sided Schur correction on \(E\) costs at most \(C\rho M t^2\), by the localized inverse estimate. Since \(M\ge1\), the total soft error has the same order. With \(c_0\) small enough the soft Schur singulars are therefore at least \(c(u+\rho|t|)\). Both triangular inverse factors in the exact block reduction are bounded by \(1+C|t|M\), using the one-legged estimates, and the hard singulars are \(\ge c/T\). As \(u+\rho |t|\le(|\eta|/2+c_0)/T\), recombination gives the stated result. If one reverses the carrier or charged-line convention the corresponding sine term changes sign but every singular estimate is unchanged.

This extends the small-phase coherent fixture at exact resonance by a support-sensitive hard inverse. It does not address the sign-changing longitudinal spatial channels, the ambient Pfaffian probability of such backgrounds, or the canonical score.
