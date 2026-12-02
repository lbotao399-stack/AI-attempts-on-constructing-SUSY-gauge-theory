# Coherent bounded source truncation in the native kinetic frame

This estimate concerns the *source* removed by a local spin cutoff,
not its kinetic-relative commutator. Use \(X\) and the original AP
normalization as in [averaged electric moments](NATIVE_AVERAGED_ELECTRIC_MOMENTS.md).
Let \(C_e\) be uniformly bounded local odd marks on \(O(V)\) links,
with fixed finite overlap in link and Fock support, and finite shift
\(|\Delta\ell_e|\le2\) on their own active-link Peter–Weyl degree.
Put \(P_e=1_{\ell_e\le J}\) and \(D=V^{-1/2}\sum_e(C_e-P_eC_eP_e)\).
Both input and output of a local difference lie in
\(Q_e=1_{\ell_e>J-2}\) by the exact width-two shift, including
unchanged spectator factors. Its squared operator form and its
adjoint's squared form are bounded by \(C Q_e\).
The whole omitted odd sum obeys
\[
 D^\dagger D+DD^\dagger\preceq
 C V^{-1}\sum_e Q_e .
\]
To see this, expand the graded anticommutator: disjoint link and
fermion supports give zero, and Cauchy–Schwarz bounds all finitely
overlapping pairs by the two local squared forms.

The genuine single-link kinetic spin tail gives expectation of the
positive averaged form at most \(C\beta/J^2\), for \(J\) between a
fixed large constant and \(\beta\). The averaged projection is bounded
and all fixed positive powers at least one have expectation of this
same order. For \(a+b=N\), \(p=N/\min(a,b)\ge2\), use the short
arc and trace Araki–Lieb–Thirring on \(X^{\min(a,b)}D\) (or its adjoint
if that arc is on the right), followed by Schatten Hölder for the
other arc. The resulting bound is
\[
 Z^{-1}\|X^a D X^b\|_1
       \le C_\delta(\beta/J^2)^{1/p}
\]
for both arc fractions at least \(\delta>0\); the exponent is \(1/2\)
at midpoint only. This tends to zero uniformly for \(J\) a fixed
fraction of \(\beta\). All projections are defined in the stated
canonical kinetic frame; no factor-centered cutoff is silently
substituted. These are bounded-source errors. They do not control
\(K^{-1/2}[K,D]K^{-1/2}\) at high spins or determine a Ward sign.
