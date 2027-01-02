# Different admissible stationary predictor patch radii give different physical linear jets

## Actual source issue

November donor §7.1 (p.37) allows a centered patch D_y of side n comparable to JL containing the J-fold smoothing support and its CL neighborhood. It suggests rounding (2J+6)L upward to odd. For odd L this gives radius r_+=(J+3)L, side 2r_++1. The older native ordinary stationary rectangle in `n1/research/dot_actual_old_physical_gram_and_hardtwo_analytic_donors_20270101/GeometryNative/ActualOrdinaryA0NativeStationaryRectangle432.lean` explicitly uses radius r_-=(J+3)L−1, side 2r_-+1. Both are geometrically comparable choices. The original raw physical face-box source `ActualOldNativeRawPatchFaceBoxGeometry432` parameterizes its actual rectangle by a side p, with an equivalence of the actual raw record label type to that rectangle and equality of actual lifted offsets. The raw side is not fixed by its type alone.

It is not mathematically sound to identify these two *different* choices for the actual stationary reference of one physical gauge kernel. A geometric equivalence of the raw registered patch must be to the **same exact** fixed stationary patch, including all vertices and ordered pair routes. We do not assert that an actual caller currently mixes radii; this is an exact counterexample to that potential inference, and specifies the necessary source receipt.

## Exact first derivative counterexample

Take odd L=3, J=6 and a large periodic four-dimensional lattice. On a lifted hull containing both adjacent patches and every connector path, set the Lie-algebra link potential to
\[
 A_1(x)=x_1^2x_2^4 T,qquad A_2=A_3=A_4=0,
\]
where T is any fixed nonzero Cartan generator of SU(2). Extend this finite hull's values to the rest of the torus, without changing any of the required links. Set U_e(t)=exp(t A_e). For sufficiently small real t all the finitely many strict frame/connector regular tests hold, by continuity from identity. Work with the coefficient of t in the physical positive-direction bond predictor. The calculation is on this real finite actual analytic chart, not a finite-t equality or a nonabelian simplification of higher derivatives.

Write X for the first coordinate of the patch center (0 or L); other center coordinates are zero. Set F(x)=x(x-1)(2x-1)/6, so F(x+1)-F(x)=x² for every integer including negative x. For the pair path a→b its order-averaged linear transport coefficient along T is
\[
 p(a,b)=\tfrac12 [F(b_1)-F(a_1)](a_2^4+b_2^4).
\]
Exactly half the 24 orders move coordinate 1 before coordinate 2 and half after; coordinates 3,4 do not influence this potential. The same formula includes reverse signed links.

For the full uniform all-pair frame quadratic on D_X, Stationary Theorem9.1 / frame linear solve gives root-fixed v_X(a)=−avg_b p(a,b)+avg_b p((X,0),b). Indeed stationarity of the complete pair quadratic with root fixed gives v(a)−avg v=−avg p(a,b) from the antisymmetry of p, and subtracts the root value. Let \(\mu_k(r)=(2r+1)^{-1}\sum_{d=-r}^r d^k\) and \(E_X F=(2r+1)^{-1}\sum_{d=-r}^r F(X+d)\). The four-dimensional uniform average separates the two used coordinates and therefore
\[
 v_X(a)=-\tfrac12\{(E_X F-F(a_1))(a_2^4+\mu_4(r))
                -(E_X F-F(X))\mu_4(r)\}.
\]
The genuine predictor samples the offset s by the J independent centered length-L boxes, in both used coordinates independently, and connects (s_1,s_2) to (L+s_1,s_2). At identity the least mean is the normalized linear average of the actual h_left connector h_right^{-1} germs, so its t-coefficient is
\[
 Q'_1(0;r)/T=\mathbb E_s\big[(F(L+s_1)-F(s_1))s_2^4
               +v_0(s_1,s_2)-v_L(L+s_1,s_2)\big].
\]
The J-fold tuple multiplicities are essential: they give m_2=E s_1²=4 and m_4=E s_1⁴=44 for L=3,J=6, with odd moments zero. Expanding F(L+x)-F(x)-F(L)=Lx²+(L²-L)x gives the radius-dependent difference
\[
 Q'_1(0;r_+)/T-Q'_1(0;r_-)/T
 =-\tfrac L2\{m_2[\mu_4(r_+)-\mu_4(r_-)]
                      -m_4[\mu_2(r_+)-\mu_2(r_-)]\}.
\]
Exact rational evaluation at radii 26 and 27 gives respectively −575156 and −3342124/5 and difference −466344/5. The script computes both full normalized means directly using the exact ordered box multiplicities and independently tests this formula. The nonzero derivative contradicts a patch-size-independent canonical predictor jet. Reversing the convention for a positive connection reverses the overall sign but does not restore equality.

## Required same-law repair

At each actual original step select and retain the literal physical raw patch radius r; use that same r in the stationary frame, normalized pair route average, actual ordered sample member/connector routes, first and second physical normal rows, gauge-only primary source, old measured G/I and all subsequent raw/auxiliary read and force computations. The actual raw record lift must be bijective onto this same rectangle and its root/member mappings exact. It is possible to consistently choose either allowed radius; the first and later steps need not have the same numerical radius, but at a given step no such freedom remains after fixing the actual kernel. Choosing the older radius for an already fixed ordinary law is not an edit to another law. A new consistent choice of physical kernel from the beginning can equally use the rounded-up radius, with its own native geometric counts.

This does not affect the original microscopic normalized law, which is independent of later auxiliary choice before fixed kernels are inserted. It prohibits comparing auxiliary numerical values or reusing stationary rows across different kernel choices after the actual trajectory has been fixed. No score change or actual native caller identification is claimed. The strict same-patch geometry parameterization is separate from the missing exact raw/stationary typed caller receipt.

## Exact first raw chosen source (added after original publication)

The actual first raw donor was located by the parallel reference lane at pinned 4bdfc2e in the original repository:
n1/research/dot_actual_literal_held_C3_and_target_finite_law_20270101/Step05ActualQ0Canonical/Step05Strict/Step05ActualNativeCanonicalRectangle432.lean.
It defines rawTopNativeStationaryRadius432=(J+3)L−1, RawTopNativeStationaryRect432, its exact lift/root/member and the deterministic rawTopNativeStationaryTable432, and uses that table as the actual RawGeo in rawTopNativeCanonicalRectangleQ0Positive432. Hence both the actual first raw donor and the actual ordinary A0 stationary rectangle choose −1. The earlier strict rounded-up +1 canonical leaf certifies an admissible independent geometry but MUST NOT be used as the actual first protected raw geometry. This is a genuine source-registration correction, not a failure of the microscopic law. The exact old raw caller uses the same table's complete member type/ordered sample and no artificial width. The candidate ActualNativeOriginalSameMinusOnePatchJan02 binds these two literal −1 radius/lift/root/member shapes directly (root/member equality by their original shift formulas); its native dependency replay is pending. Keep the original −1 geometric counts, and rebind the first canonical measured Q1/Q2 evaluator using that true radius.
