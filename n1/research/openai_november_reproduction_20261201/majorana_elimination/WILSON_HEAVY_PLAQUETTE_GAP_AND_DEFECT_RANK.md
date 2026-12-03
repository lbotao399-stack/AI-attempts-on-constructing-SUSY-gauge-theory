# Gauge-invariant heavy Wilson gap and a local bad-plaquette rank bound

A small neighborhood of a globally flat potential is not the only gap chart for \(m=-1/2\). Work on the actual finite adjoint Wilson lattice with AP time. Let \(U_\mu\) denote the unitary covariant shifts (including the AP sign), \(C_\mu=(U_\mu+U_\mu^\ast)/2\), \(S_\mu=(U_\mu-U_\mu^\ast)/2\), \(t_\mu=1-C_\mu\), \(W=\sum_\mu t_\mu\), and \(A=\sum_\mu\gamma_\mu S_\mu\) for Hermitian Euclidean \(\gamma_\mu\). Write \(D=m+W+A\). Let \(\epsilon\) be the largest \(\|\operatorname{Ad}(U_\square)-I\|_2\) over elementary plaquettes. This controls every commutator of different signed shifts, since its product with the inverse ordered shift is a translated/oriented plaquette. AP signs cancel on a plaquette. No single-link closeness or toron size occurs.

Using \(S_\mu^2=C_\mu^2-1\),
\[
 D^\ast D=m^2+(2m+2)W+\sum_{\mu<\nu}\{t_\mu,t_\nu\}
       -\sum_{\mu<\nu}\gamma_\mu\gamma_\nu[S_\mu,S_\nu]+[W,A].
\]
The last two operator terms cost at most \(6\epsilon\) and \(12\epsilon\), respectively: the commutators of \(C,S\) use signed shifts with absolute coefficient sum one; the same-direction terms vanish. For the anticommutators, \(B_\mu=1-U_\mu\) satisfies \(t_\mu=B_\mu^\ast B_\mu/2\), and
\[
 \{t_\mu,t_\nu\}=B_\mu^\ast t_\nu B_\mu
 +\tfrac12\big(B_\mu^\ast[B_\mu,t_\nu]+[B_\mu,t_\nu]^\ast B_\mu\big)
 \succeq-2\epsilon I.
\]
The positive first term is exact and the commutator costs at most \(\epsilon\) before multiplication by \(B_\mu\). Thus the configuration-wise operator bound is
\[
 D^\ast D\succeq (m^2-30\epsilon)I+(2m+2)W .
\]
In particular \(m=-1/2\) has a gap whenever \(\epsilon<1/120\), uniformly in the volume and even with a large or nontrivial flat holonomy. The bound extends to any \(m\ge-1\), but it is not a near-critical gap estimate as \(m\to0\).

## Separating bad plaquettes before Pfaffian or source comparison

Keep the same positive anticommutator terms. In each remaining commutator expand the shifts into local paths. Every monomial is a two-shift plaquette commutator times at most one other shift (or the identity), so has the form \(M(x)V_{\pi}\) where \(V_{\pi}\) is an isometric covariant path translation of length at most three. The matrix \(M(x)\) is a conjugate of a plaquette defect, possibly times a unit spin matrix; the total absolute coefficients are at most \(30\) as counted above. For its quadratic form, \(2|v^\ast M w|\le\|M\|(\|v\|^2+\|w\|^2)\) bounds the defect by local terms at path endpoints. Let \(\epsilon_{\rm loc}(x)\) be the largest plaquette defect whose lattice support comes within graph distance six of \(x\). This overcovers every plaquette attached to either endpoint in the expansion. Then
\[
 D^\ast D\succeq m^2 I+(2m+2)W -30\,\epsilon_{\rm loc}(x)
\]
as a quadratic-form bound, with a scalar multiplication potential. For any \(\epsilon_0<1/120\), let \(\mathcal B=\{x:\epsilon_{\rm loc}(x)>\epsilon_0\}\). On vectors vanishing on \(\mathcal B\), the form is at least \(1/4-30\epsilon_0\) at \(m=-1/2\). Min-max bounds the number of lower squared singular values by \(12|\mathcal B|\) (adjoint color 3, spin 4). This is a rank bound, not a claim that gapless vectors vanish outside \(\mathcal B\). It suggests splitting out a defect Schur block rather than replacing the full Pfaffian on high-good-fraction configurations by a Gaussian.

A uniform gap controls the inverse and derivatives on each connected gapped chart, but not the relative Pfaffian signs of disconnected charts. The full ensemble is not proved to concentrate in \(\epsilon<1/120\) at \(\beta=4\log N\); even a low-rank defect block can change the complete signed vacuum or carry the marked source. The required native environment-weighted estimate must control that block and the actual current-relative error at every cutoff. This result does not relax B08.3.3 or move the canonical score.
