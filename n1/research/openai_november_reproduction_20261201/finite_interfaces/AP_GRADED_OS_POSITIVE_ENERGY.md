# Native positive-energy reconstruction from the ordinary AP Gram

On the original Wilson–Majorana domain of graded reflected words, take a positive-time supported word whose complete marked slab is \([u,u+w]\), with all temporal leaves, contacts inside the slab, and original gauge projector retained. In physical time units write \(H=-a^{-1}\log(T/\|T\|)\) and \(g=N_t a/2-w\). As in the [AP collar estimate](AP_GRADED_GRAM_COLLAR_AND_BOUNDARY_TIGHTNESS.md), its normalized half amplitude is
\[
 B_u(M)=e^{-uH}M e^{-(g-u)H}/\sqrt{\mathcal Z},\qquad \mathcal Z=\mathrm{Tr}_{\mathrm{phys}}(T/\|T\|)^{N_t}.
\]
The marked operator \(M\) includes its own transfer normalization and every unmarked interval inside the slab. Use \(M^\dagger\) for the *complete* reversed coherent-adjoint slab padded to the same interval and placed at exactly the same \(u\); it is not a conjugation of single pins with ignored ordering or an auxiliary ensemble. The original coherent reflection result for full electric leaves, gauge links, and pin blocks shows \(M^\dagger\) is again a genuine supported word, with the same parity. For finite linear combinations of words of different widths/positions, choose a single common support slab and absorb all padding into \(M\); its adjoint reverses the padding. Thus the argument also applies to every finite test linear combination.

Put \(D=H_{\rm left}-H_{\rm right}\) on the physical Hilbert–Schmidt space, and let \(\mu_M\) be the spectral measure of \(D\) in \(B_u(M)\). With \(h=g-2u>0\), an exact finite-volume identity of positive measures is
\[
 d\mu_M(\lambda)=e^{2h\lambda}\,d\mu_{M^\dagger}(-\lambda).
\]
Indeed in an energy eigenbasis the \((i,j)\)-weight is \(|M_{ij}|^2e^{-2uE_i-2(g-u)E_j}/\mathcal Z\). The adjoint's reversed \((j,i)\)-weight has the same squared amplitude and ratio \(e^{2h(E_i-E_j)}\). This uses the original ordinary trace. No Gibbs gap, low-temperature ground-state domination, or lower bound for \(\mathcal Z\) is invoked. In particular for every \(\varepsilon>0\),
\[
 \|\mathbf 1_{D\le-\varepsilon}B_u(M)\|_2^2\le e^{-2h\varepsilon}\|B_u(M^\dagger)\|_2^2.
\]
On the negative half-axis it matters to bound the growth of the translated amplitude rather than just its mass. For \(0<t<h\), the original semigroup powers satisfy \(B_{u+t}(M)=e^{-tD}B_u(M)\). The negative-gap excess obeys
\[
\begin{aligned}
 \|B_{u+t}(M)\|_2^2-\|B_u(M)\|_2^2
 &\le \int_{\lambda<0}(e^{2t|\lambda|}-1)d\mu_M(\lambda)\\
 &\le \frac{t}{e(h-t)}\|B_u(M^\dagger)\|_2^2.
\end{aligned}
\]
Use \((e^{2tx}-1)e^{-2hx}\le2txe^{-2(h-t)x}\) and \(\sup_{x\ge0}xe^{-2(h-t)x}=1/[2e(h-t)]\). An even stronger comparison available for finite time intervals is
\[
 \big\|(e^{-tD}-e^{-tD_+})B_u(M)\big\|_2
 \le \frac{t}{e(h-t)}\|B_u(M^\dagger)\|_2,\qquad D_+=\max(D,0).
\]
Here the discrepancy lives only at negative gaps, and \((e^{tx}-1)e^{-hx}\le txe^{-(h-t)x}\). The cutoff mirror norm is measured at the same physical support position, with the same exterior gap and vacuum normalization. It can belong to the same fixed-local convergence family; a mesoscopically moved mirror test is unnecessary.

## Consequence on a common limit

Along any common native cutoff and volume sequence with \(h\to\infty\) in *physical* time units for every fixed supported slab, assume finite convergence of the original reflected Gram of these supported words, their full adjoint-reversed counterparts, and their translates at a dense set of physical nonnegative times, on the same sequence. Assume the local collar bounds of the preceding AP Gram note (or just convergent diagonal norms at two neighboring positive physical anchors for every local word, adjusted to nearby lattice sites). The all-finite Gram positivity and the strict-interior collar extension give the limiting Hilbert space and strong continuity of the translation of each word at \(t=0\) in its positive support interior. The charged Gibbs kernel need not converge to a vacuum projection.

For a fixed \(t\ge0\), time translation of tests obeys the contraction estimate above, so it descends through the reflected null vectors and extends by continuity. The exact finite identity
\[
 \langle B(F),B(\tau_t G)\rangle
   =\langle B(\tau_t F),B(G)\rangle
\]
uses the selfadjoint spectral multiplier \(e^{-tD}\), even when individual supports have different widths. Its quadratic form on a sum of words is nonnegative by the positivity of this multiplier. Therefore the limiting operators are commuting symmetric positive contractions with the semigroup law, inherited from actual rigid shifts, and a densely proved strong limit at zero extends to the full reconstructed Hilbert space. Hence they form a strongly continuous selfadjoint contraction semigroup with nonnegative generator. The original finite parity unitary descends because mixed-parity reflected overlaps vanish and shifts preserve parity; the semigroup commutes with it. The identity test gives an invariant zero-energy vector in the reconstructed sector, without asserting uniqueness. Near-cut literal coincident Grassmann contacts are still governed by the separate native obstruction and are not defined by the argument. At finite limiting physical temporal period \(h\not\to\infty\), thermal negative gaps can persist; this distinction is essential.

This proves a native conditional time-reconstruction estimate, not convergence of the underlying interacting hierarchy, rotation/Lorentz invariance, field reconstruction beyond the test sector, or closure of X4. For a full statement one still needs the actual common renormalized reflected-Gram limits (and separately the desired contact treatment), as well as the spatial and continuum covariance inputs.

An exact integer replay paired all matrix-entry weights of 512 distinct complex six-level transfer fixtures (6,408 negative-gap and 5,616 equal-gap entries). With eigenvalues powers of 1/2 and a common power-of-two denominator it checked the entrywise detailed balance and the full projected negative-gap upper bound at one gap unit. The semigroup estimates follow analytically from the displayed scalar inequalities.
