# Random-bin parity-changing readout of the native odd gap weight

For a gauge-invariant uniform odd mark \(O\) commuting with spatial translations, decompose the native transfer into momentum and parity sectors. For example, the normalized spatial sum of onsite Hermitian triple-CAR monomials built from unit canonical generators is a gauge-invariant involution: the color triple is invariant under adjoint rotations, each phase-adjusted monomial squares to 1, and odd monomials at distinct sites anticommute. Use this example only for its own marked channel.

For width \(\Delta>0\), take energy bin origin \(u\) uniformly on \([0,\Delta)\) and let \(I_k(u)=[u+k\Delta,u+(k+1)\Delta)\). The normalized sum of native Hilbert–Schmidt squares
\[
L_\Delta=\frac1{\Delta Z_N}\int_0^\Delta\sum_{k,p,\sigma}
\|P_{I_k(u),p,-\sigma} O P_{I_k(u),p,\sigma}B^{N/2}\|_{\mathrm{HS}}^2\,du
=\int(1-g/\Delta)_+\,d\mu(g)
\]
keeps opposite-parity transitions at equal momentum and both ordered Gibbs weights. The equality uses the probability that two energies at separation \(g\) share one randomly shifted bin. The positive gap measure \(\mu\) is the normalized AP-kernel measure with \(K_N(0,g)=1\) of [the full-clock adapter](ODD_AP_FULL_CLOCK_CONTRACTIVE_ADAPTER.md). A common energy shift, even one coming from a neutral conserved spectator, does not affect gap-bin pairing. For unit norm marks \(L_\Delta\le1\). There is no absolute energy cutoff.

For the same original odd source, \(H_O(t)\ge e^{-t\Delta}L_\Delta\), and \(H_{O_s}(r)\ge e^{-(r+2s)\Delta}L_\Delta\). Conversely the ordinary Laplace weight is
\[
J(t)=\int e^{-tg}\,d\mu=t^2\int_0^\infty u e^{-tu}L_u\,du,\qquad J(t)\le H_O(t)\le2J(t)
\]
for \(t\le N/2\). Tonelli proves the identity since \(t^2\int_g^\infty(u-g)e^{-tu}\,du=e^{-tg}\). Given \(L_{2^j\Delta}\le C2^{jp}L_\Delta\) over measured widths through \(2^J\Delta\), and \(r\Delta\) bounded below, sum over dyadic intervals to control \(H_O(r)\) by \(C_p L_\Delta\) plus at most \(2(1+r2^J\Delta)e^{-r2^J\Delta}\). A measured polynomial lower \(L_\Delta\gtrsim R^{-p}\) at \(\Delta\asymp R^{-1}\), with \(2^J\) a sufficiently large multiple of \(\log R\), makes this tail smaller than the signal. For \(t\asymp R\) the corresponding lower bound then pays the original two-clock ratio. Neither these native bin weights nor their growth assumptions have been established at \(R\asymp N/\log N\).
