# Finite physical cap remainder in complete signed marked units

Use the original [full-Haar cap expansion](ward_full_haar_plaquette_response.md), not the auxiliary exponential tilt. Put \(b=1-a\), \(t=(b/a)^2\), \(Z_t(U)=H_r(U)/a^{4V}\), and \(Y_p=1/[2(1-q_p^2)]-1\). Work on the original marked Haar weights \(f\), with fixed linkwise quaternion degree of the complete undivided marks. Write \(A=1+\beta\). At small enough \(CAt<1\), the finite variation obeys
\[
\left|\int f\left(Z_t-1-t^4\sum_p Y_p\right)\right|
\le C_d\|f\|_1\left[V A^{3/2}\sqrt b\,t^4+
\frac{VA^3t^6}{1-C_dAt}+z^2 e^z\right],
\qquad z=\frac{C_dVA t^4}{1-C_dAt}.
\]

The finite four-cycle conjugacy law differs from its limiting circle law in total variation by \(O(\sqrt b)\), from the pinned arcsine argument. The other three links of that cycle are jointly Haar and, conditional on them, the remaining link law is a translate of the conjugacy law. With the complete marked conditional link density bounded by \(C_d A^{3/2}\) times its integrated absolute fiber, each cycle discrepancy is at most \(C_dA^{3/2}\sqrt b\,\|f\|_1\). This uses only a one-link marked density bound, not a supremum over all gauge histories.

There is no connected surviving five-edge component at these periods. A nonleaf connected graph with five edges has at most five vertices; at most four vertices a bipartite lattice permits at most four edges, and at five it would be a five-cycle. These short graphs are ordinary local lattice graphs since \(N\ge36\). Use the spanning-tree marked coefficient bound and the connected-set count from the reference for all \(k\ge6\); their absolute geometric sum is bounded by \(C_dVA^3t^6/(1-C_dAt)\). Multiple connected components give the separate \(z^2 e^z\) bound from the positive exponential majorant. This accounts for both discrepancies without deleting electric, fermionic, or contact terms.

For the original two-history determinant multiply the two \(Z_t\) factors and use the same proof on the disjoint union of histories (replace \(V\) by \(2V\)). The first derivative then inserts the sum of the two history-specific face insertions. For a normalized contrast apply the estimate to the single complete mark \(p-r_0d\), with \(r_0=P_0/D_0\) in the matching original units, instead of estimating numerator and denominator separately. Relative to \(VA t^4\) the finite remainder is controlled by the small factors \(\sqrt{A b}\), \((At)^2\) and \(VA t^4\) when the displayed geometric denominators remain bounded. A finite-scale physical sign needs the true determinant margin and the first signed mixed moment in those units. Neither follows from this absolute finite remainder alone.
