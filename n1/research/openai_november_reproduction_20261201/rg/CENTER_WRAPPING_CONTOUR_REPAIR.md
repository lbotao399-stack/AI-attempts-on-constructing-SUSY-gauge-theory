# Repairable wrapping center contours under the native tagged angular law

Continue the [bounded-chart repair](CENTER_CONTOUR_BOUNDED_CHART_REPAIR.md) at strict subcritical mass, conditioning on fine adjoint geometry and the independent native primitive seeds. Here assume uniform smoothness \(|q_p|\ge a>\sqrt3/2\) and **zero total center flux**. The sign surfaces are closed in this region; zero total flux says their union has trivial dual \(H_2(T^4;\mathbb F_2)\) class. Neither assumption is asserted to occur on typical critical histories.

For any fixed closed union \(\Gamma\) with zero mod-two homology, choose a dual three-chain with boundary \(\Gamma\). Its fine center-link flip is an involution fixing adjoints and angular flags and changing precisely the plaquette signs in \(\Gamma\). This includes unions with wrapping components not individually repairable. The event that every face in \(\Gamma\) is negative is bounded, by the Wilson gain plus exact two-way terminal lift/contact comparison, by
\[
 e^{B-2a\beta|\Gamma|},\qquad B=C(N/L)^4\log(2+L).
\]
Here the cost compares at most *all* outgoing terminal blocks; there is no frozen-global-lift approximation. Constants are uniform under the preceding deep angular hypotheses.

A component with nonzero \(H_2\) class has area at least \(N^2\): some coordinate projection onto a two-torus has nonzero mod-two degree, so every target cell has an odd preimage count among faces of that orientation. Its class is in the span of the other classes, since the total is zero. Choose at most six other components spanning a representation of that class, using \(\dim H_2(T^4;\mathbb F_2)=6\). At least one of the others has nonzero class. Thus any such event admits a repairable union of at most seven connected components of total area \(k\ge2N^2\). Rooted face animals cost at most \(400^{k-1}\) on the dual-face graph. Rooting the components, distributing the total size and taking a union bound gives
\[
 \Pr(\text{a nontrivial component}\mid \text{adjoints,seeds})
 \le C N^{28}e^B
       \sum_{k\ge2N^2}(k+1)^6(Ae^{-2a\beta})^k,
\]
with fixed \(A\). The same estimate with lower limit \(k_0\) bounds any connected component of area at least \(k_0\), since a trivial component repairs by itself and a nontrivial one can be joined as before. At \(\beta=4\log N\), the wrapping probability is at most \(\exp[B-(16a-o(1))N^2\log N]\); \(L/\sqrt N\to\infty\) makes the cost negligible.

There is a smaller repair cost for product tubes. If the chosen union is supported inside \(r\) torus directions and \(4-r\) interval directions of widths \(D_i\), the map on \(H_2\) from that product into \(T^4\) is injective (its coordinate classes are a subset of the torus basis). Its null union therefore has a filling entirely in that product. Comparing only terminal blocks whose dependency hulls intersect the filling costs
\[
 C(1+N/L)^r \prod_i(1+D_i/L)\log(2+L).
\]
In particular for \(r=3,D_1\le L\), a union of area at least \(2N^2\) is suppressed by the same argument if \(L/N^{1/3}\to\infty\). There is only a polynomial factor for placing the slab. The statement concerns the existence of a repairable union fitting the slab, not confinement of arbitrary wrapping components. Nonzero total flux, broad contours at intermediate depth, and the prevalence of smooth adjoints are still open.
