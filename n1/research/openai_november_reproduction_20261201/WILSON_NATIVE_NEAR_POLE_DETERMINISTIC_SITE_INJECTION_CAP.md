# Deterministic site injection cap for genuine near-pole Wilson modes

Use the AP Wilson conventions of the covariant heat-rank budget. For any finite gauge field, let \(P\) be the full spectral projection of the actual Hermitian Wilson \(H=\gamma_5 D\) at \(m=-\mu\) onto \(|H|\le\varepsilon\). Set \(a=\mu+\varepsilon\). Every unit vector in \(\operatorname{ran}P\) satisfies \(\langle W\rangle\le a\) uniformly. The exact random-walk heat expansion gives a **diagonal** gauge-independent estimate for any site \(x\) and unit spin-color vector \(u\):
\[
 \big|\langle \delta_x u,e^{-tW}\delta_xu\rangle\big|
 \le p_t^{\rm per,N}(0,0)\le C[(1+t)^{-2}+N^{-4}].
\]
Set \(\tau=N^{-4}\). Laplace transform gives \(\langle\delta_xu,(W+\tau)^{-1}\delta_xu\rangle\le C\) uniform, because \(\int_0^\infty(1+t)^{-2}dt=1\) and \(N^{-4}/\tau=1\). The small artificial resolvent shift is only in the inequality, not the physical inverse. Energy Cauchy–Schwarz, for every \(x,u\), gives
\[
 \|P\delta_xu\|^2=\sup_{\psi\in\operatorname{ran}P,\|\psi\|=1}|\langle\delta_xu,\psi\rangle|^2
 \le C(a+N^{-4}).
\]
Hence every membership event, invariant or not, has a deterministic bound \(\|\Pi_xP\Pi_x\|\le C(a+N^{-4})\); summing and capping by \(\|P\|\le1\) gives \(\|\Pi_BP\|^2\le\min(1,C|B|(a+N^{-4}))\). For actual microscopic literal clover-current marks \(j_L,j_R\) supported on \(B_L,B_R\), this bounds the energy-window contribution that uses \(\eta\le|H|\le\varepsilon\) by
\[
 \frac{J_LJ_R}{\eta}\min\bigl(1,C(a+N^{-4})\sqrt{|B_L||B_R|}\bigr),
\]
or the tighter product of separate square roots when only one support is microscopic. A positive normalized expectation restricted to an arbitrary selected, non-equivariant event \(E\) multiplies this by its actual occupancy; an original signed law instead incurs its exact absolute-variation normalization. Unlike translation averaging this remains valid after choosing a specific fixed native test pair or a localized resonance patch. The estimates are upper bounds: they do not imply actual injection, ambient sign or lower bound, and are not uniform at \(\eta=0\). This also does not assume Dirac positivity or a frozen gauge chart.

Independent review confirmed path domination, energy Cauchy and the original normalization even on non-invariant selections.