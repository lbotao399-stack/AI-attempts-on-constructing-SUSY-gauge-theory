# Native C07 dipole: exact exterior stabilizer selection rule

Fix an actual connected exterior \(E\) with one mutable link, and perform a tree gauge using only exterior bonds and a spanning tree of their graph. This is a deterministic coordinate choice, not a replacement or a new physical measure. Such a tree exists on the periodic lattice after removing one bond. Let \(q\) be the remaining physical quaternion link in tree gauge and let \(u(E)\) denote the unit staple direction when nonzero. Write \(q=u(E)(s+r\xi)\) using \(r=\sqrt{1-s^2}\) and a unit imaginary quaternion \(\xi\). Conditional Haar is the genuine \(c r\,ds\,d\omega\). The Wilson link factor is exactly \(w_E(s)\); let \(f(E,s,\xi)\) be the original **signed** quotient \(n/W\), including the actual signed mark, top, collar, and its original conditional normalization. Zero-extend across the actual collar if needed. All statements apply to the gauge-invariant, fully contracted physical mark; a reader with open color indices would have instead the corresponding tensor covariance, and is not silently identified with it. AP signs are central in spin and unaffected by these constant color rotations.

For a constant tree-gauge color conjugation \(g\in SU(2)\), each actual exterior holonomy changes by conjugation, the staple changes to \(g u(E)g^{-1}\), the full contracted source and collar transform gauge invariantly, and the true conditional normalizer is unchanged (Haar substitution). Thus
\[
 f(gEg^{-1},s,R_g\xi)=f(E,s,\xi),\qquad
 d(gEg^{-1},s)=R_gd(E,s),\qquad
 d(E,s)=\int_{S^2}\xi f(E,s,\xi)d\omega .
\]
The second equality follows by integrating the first, not by choosing a source polarization. The spherical mean is invariant. Write \(H_E\) for the simultaneous fundamental centralizer of all exterior non-tree holonomies. At a genuine fixed exterior, the surviving lower-anchor vector lies in the invariant subspace of the adjoint image \(R(H_E)\). In fact the same selection rule applies to every angular harmonic of the actual signed density on that shell.

* If all those real exterior holonomies are central, \(H_E=SU(2)\). Transitivity makes the actual source-dressed \(f\) radial almost everywhere, not merely its dipole zero. The true Wilson-preserving antipodal conditional flip is identically unavailable: both signs coincide on each such pair (nodes remain nodes); the signed-even deficit equals the entire original shell absolute mass. This includes the native identity exterior with a nonzero staple and its exact finite-cutoff collar. It makes no assumption on Pf magnitude or whether the signed raw mass itself vanishes.
* If the exterior holonomies commute and at least one is noncentral, \(H_E\) is its common \(U(1)\). Thus the literal signed harmonic expansion is axisymmetric around the common holonomy axis, and the dipole is parallel to it. There is no general cancellation of its longitudinal component or its spherical mean. The adjoint inversion of a commuting flux axis by conjugation changes the exterior unless it is in the fundamental centralizer; it is not a fixed-exterior oddness proof.
* Generic exterior holonomies with two nonparallel nonzero imaginary parts have only the center as simultaneous centralizer. Gauge covariance alone is then no fixed-exterior sign constraint.

One can express the deviation from exact stabilizer symmetry without removing the actual gauge/exterior dependence. For any closed subgroup \(H\) of constant conjugations, let \(\Pi_H=\int_H R_g dg\) be its orthogonal invariant projector. At each true shell,
\[
 \|(1-\Pi_H)d(E,s)\|
 \le \int_H\int_{S^2}
     |f(E,s,\xi)-f(gEg^{-1},s,\xi)|\,d\omega\,dg.
\]
Indeed \(d(E,s)-R_g d(E,s)=\int \xi[f(E,s,\xi)-f(gEg^{-1},s,\xi)]d\omega\); average. Independently,
\[
 \| f_E-P_H f_E\|_{L^1_\omega}\le
 \int_H\| f_E-f_{gEg^{-1}}\|_{L^1_\omega}\,dg ,
\]
where \(P_H\) is the average of the actual angular action. No pointwise positive mark or auxiliary Pf is used. For \(H=SU(2)\), \(P_H f_E\) is radial (angular constant). Neither inequality estimates the exterior dependence on a typical interacting field. Rotating the representative of a fixed gauge orbit does not give independent gauge histories, and averaging global \(d(E,s)\) in a gauge-dependent frame cannot replace the absolute dipole in an anchor. The exact central sector is an obstruction to a pointwise generic lower bound, not a statement about its original ensemble measure or a cofinal convergence obstruction. For zero staple one must choose an appropriate covariant axis or separately use exact center/reflection data; no case at \(u=0\) is required for the counterexample.
