# A volume-free local derivative for the actual slice Fock multiplier

Use the definitions in [the finite-link proof](finite_mass_link_cut_gate.md). Let \(X_e\) be an oriented spatial-link Haar derivative in a unit generator, with fundamental and adjoint generator norms at most one. For \(A=vF\), where \(v\) is the spatial Wilson factor, one has
\[
 -L A\preceq X_e A\preceq L A,\qquad L=4\beta+24/\alpha,\quad \alpha=2591/2592.
\]
Here every bound is on the complete Fock fiber. The link derivatives \(b'\) and \(A_{\rm can}'\) each have rank at most 12 and norm at most one: they are the two endpoint adjoint hopping blocks and their symmetric/skew combinations. Write \(M=\det(b)\Gamma(b^{-1})\). For \(S'=b^{-1/2}b'b^{-1/2}\), the normalized differential of \(M\) acts by sums of the unoccupied eigenvalues of \(S'\). Its norm is at most \(\|S'\|_1\le12/\alpha\).

The even pure annihilator \(R\) commutes with \(R'\), so
\[
 F'=e^{R}\bigl(R'M+M'+M(R')^\dagger\bigr)e^{R^\dagger}.
\]
The two pairing terms, normalized by \(M^{-1/2}\), each cost at most \(6/\alpha\) by the CAR nuclear-norm bound. The remaining four incident spatial plaquettes cost at most \(4\beta\) in \(X_e\log v\). This proves the relative bound above.

For the skew derivative \(D\) on the gauge Hilbert space and \(X=K^{1/2}AK^{1/2}\), centrality of \(K\) gives
\[
 [D,X]=K^{1/2}(X_e A)K^{1/2},\qquad -LX\preceq[D,X]\preceq LX
\]
on the smooth core. The relative form is bounded before projection and on the relevant mixed charge blocks. An individual color derivative is not a neutral gauge-invariant mark. This controls the exact local force commutator, not the full electric anticommutator, its contacts, or a long-time normalized sign.
