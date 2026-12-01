# Four-dimensional selective Wilson Schur with weighted source bounds

At a negative cap mass \(m=-a\), \(0<a\le1/2592\), keep the original
adjoint spatial links and original time-AP shifts in
\[
 W=\sum_{\mu=0}^3(1-(T_\mu+T_\mu^\dagger)/2),\quad
 D=W-a+K,\quad K=\sum_\mu\gamma_\mu(T_\mu-T_\mu^\dagger)/2 .
\]
The \(T_\mu\)'s are unitary shifts including the spin seam, so
\(W\) is positive and \(\|Kv\|\le C\|W^{1/2}v\|\);
this follows from \(\|(T_\mu-T_\mu^\dagger)v\|\le
2\|(T_\mu-1)v\|\) and Cauchy–Schwarz over four directions.
Let \(P=\mathbf1_{[0,2a)}(W)\), \(E=1-P\), with spin identity
implicit. It is real and gauge covariant, and commutes with
the spin charge matrix. Taking the heat trace at time \(1/(2a)\)
shows \(\operatorname{rank}P\le C(1+N^4 a^2)\): the absolute trace
of each closed magnetic walk is bounded by its scalar color
multiplicity, and the scalar periodic heat trace is bounded
by a fourfold one-dimensional Gaussian product. The same
argument treats the temporal minus sign by taking absolute
values, not by changing the physical seam.

Fast \(D_{EE}\) has real part at least \(W_E/2\) and gap \(a\).
In particular
\[
 \|W_E^{1/2}D_{EE}^{-1}W_E^{1/2}\|\le2,\qquad
 \|W_E^{-1/2}D_{EP}\|\le C .
\]
For the second bound use \(D_{EP}=EKP\) and its skew-adjoint
dual against \(W_E^{-1/2}\). Thus the exact charge-Pfaffian
Schur eliminates the fast block with a regular contraction
between rows \(r,s\) bounded by
\(2\|W_E^{-1/2}Er\|\|W_E^{-1/2}Es\|\);
a dressed retained row is bounded by
\(\|Pr\|+C\|W_E^{-1/2}Er\|\). These statements retain all regular
source pairings and the complementary Pfaffian terms through zeros.
The fast oriented Pfaffian is positive by accretive mass
continuation with \(E\) held fixed.

For the retained Schur \(Q\), harmonic extension of a slow vector
into the fast complement gives \(\operatorname{Re}Q\ge-aI\).
Consequently \(Q+2aI\) has gap \(a\), and
\((Q+2aI)^\dagger(Q+2aI)\succeq Q^\dagger Q\).
Keep the positive oriented pointwise lifted Pfaffian \(p_4\)
of \(D+2aP\). Slow \(2j\)-row Pfaffian comasses are bounded
by \(a^{-j}p_4\) after including the positive eliminated part:
the retained products of paired singular values are bounded
by their lifted analogues and the omitted ones in the lift are
at least \(a\). Dressed rows and every fast contraction still
appear in the exact undivided coefficient.

One has \(EW_E^{-1}E\preceq2(W+2a)^{-1}\). With the magnetic
walk domination, diagonal local heat is bounded by
\(C[(1+u)^{-2}+N^{-4}]\). For a fixed-size local row this yields
\(\|W_E^{-1/2}Er\|^2\le C(1+N^{-4}/a)\|r\|^2\).
For a full coherent row on one time slice, sum both spatial
coordinates using Schur: the scalar heat mass left on the
same time slice is bounded by
\(C[(1+u)^{-1/2}+N^{-1}]\), giving instead
\(C(a^{-1/2}+N^{-1}/a)\|r\|^2\).
Thus, when \(N\sqrt a\) tends to infinity, each fixed local
ordered \(2j\)-row undivided coefficient is \(O(a^{-j})p_4\)
for bounded row norms; each corresponding coherent
single-slice coefficient is \(O(a^{-3j/2})p_4\).
The exact original electric/magnetic row can have its entire
finite collection of displaced clover leaves retained and
estimated termwise where needed.

The four-dimensional lift depends across original time slices.
None of these pointwise estimates identifies its integrated
partition with a canonical transfer comparison or improves the
original signed-vacuum loss. The existing native spatial rank
comparison is a separate result. In particular this is not a
replacement for the true signed Ward denominator, low-gap
weight, or the interacting critical mass condition.

## The weighted mark bound also improves the existing signed spatial lift

Use instead the already established slice-wise
[adaptive spatial lift](../continuum/ADAPTIVE_SPATIAL_SPECTRAL_SIGN_LIFT.md),
\(P=P_{\rm sp}=\mathbf1_{[0,2a)}(W_{\rm sp})\), independently
on each original slice. Put \(E=1-P\), \(W_E=EWE\).
The true \(W_{\rm time}\) stays in the fast block, so again
\(\operatorname{Re}D_{EE}\ge W_E/2\). The cross includes
\(EWP\) as well as \(EKP\), but
\(\|W_E^{-1/2}EWP\|\le\|W^{1/2}P\|=O(1)\) by the
positive form and \(0\le W_{\rm time}\le2I\). The skew part
has the same gradient-dual bound. Thus the preceding weighted
source estimates apply to this actual canonical comparison too.

For a site-local row use \(W_E\ge EW_{\rm sp}E\) and the
spatial spectral cutoff to estimate the weighted norm squared
by \(C(1+N^{-3}/a)\|r\|^2\) via the three-dimensional heat
diagonal. For a coherent one-slice row \(Er\) stays on that
slice. The inverse compression inequality
\((W_E+2a)^{-1}\preceq E(W+2a)^{-1}E\) on \(E\),
together with \(W_E^{-1}\preceq2(W_E+2a)^{-1}\), permits
the same temporal heat bound as above. No assertion that
\(E\) commutes with \(W\) is used here.

Consequently one can replace the earlier generic \(a^{-3j}\)
source prefactor of the spatial lift by \(C_j a^{-j}\) for
fixed local \(2j\) rows, or \(C_j a^{-3j/2}\) for coherent
one-slice rows, each with bounded original row norms and
\(a\gg N^{-2}\). Since the lift itself did not change, these
are genuine original signed-normalized **absolute**
coefficient envelopes with the existing integrated multiplier
\(\exp[C(Na+N^4a^{5/2})]\), not an extra temporal
comparison or a signed expectation lower bound.
