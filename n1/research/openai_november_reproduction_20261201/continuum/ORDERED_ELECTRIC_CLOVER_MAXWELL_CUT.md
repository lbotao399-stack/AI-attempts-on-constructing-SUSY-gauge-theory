# Cut the ordered electric generators, keep the canonical force

Use the exact [joined four-leaf source](../ward/TEMPORAL_LEAF_JOINED_SCALAR_TRANSPORT.md) and [complete spatial current](../ward/NEAR_POLE_SPATIAL_SUM_AND_MARKED_MASS_RESPONSE.md) with original AP normalization and unequal arcs. First order the opposing endpoint terms using the exact transfer commutator. The result consists of matching bare kinetic pieces and all the original canonical force contacts. Cut the **matching bare pieces only** with the central link projector \(Q_e=1_{\{j_e>J\}}\), leaving the entire ordered force contribution unchanged. This defines an approximation of the original current, not a cutoff applied to the original four literal plaquette kernels or to the physical action.

For one matching group the omitted term has \(D_e^a\) replaced by \(Q_eD_e^a\). The cutoff commutes with the based generators and is independent of their color. Products in the CAR-square identity for distinct links still commute. Same-link commutators reduce to \(Q_e[D_e^a,D_e^b]\); the generators and the CAR pins obey the same bounded-incidence estimates as without a cutoff. Cauchy–Schwarz on the \(Q_e\) subspace costs at most \(C Q_e(1+C_e)\), which is bounded by \(C'Q_e C_e\) for \(J\ge1/2\). Consequently each omitted coherent group, with its actual \(1/\beta\) coefficient, has both squared forms bounded by
\[
\frac{C}{\beta^2 N^3}\sum_e Q_e C_e .
\]
Finite sums over spin and placements preserve the order of this bound. Gauge covariance is preserved before taking the contracted traces because each projector is central. Do not evaluate individual color pins on a substituted charged partition.

The existing unequal-arc estimate by spectral weighted arithmetic–geometric mean converts the two thermal square bounds to a propagated square bound in the true signed AP units. The [actual full-cap electric law](../majorana_elimination/endpoint_maxwell_ward.md) gives weak convergence of \((2j+1)^2/\beta\) to \(Y\sim\mathrm{Gamma}(3/2,1)\) and genuine one-bond uniform integrability, on every sequence of masses in the stated cap. For \(J=R\sqrt\beta\) and fixed \(R>0\), the limit of the one-link omitted Casimir divided by \(\beta\) is
\[
\lim_{N\to\infty}\omega_{\rm kin}(\beta^{-1}C_eQ_e)
=\tfrac14\,\mathbb E[Y\,1_{Y>4R^2}]
=\frac{\Gamma(5/2,4R^2)}{4\Gamma(3/2)}.
\]
Therefore the limsup of the omitted bare propagated **norm** multiplied by \(\sqrt\beta\) is \(O(R^{3/2}e^{-2R^2})\) as \(R\to\infty\). The uncut force comparison also extends through the full cap: with the pinned triangular factor \(A=LL^\dagger\), \(Y=K^{1/2}L\), use exact polar transport of \(X=YY^\dagger\). Since a constant pin \(H\) commutes with \(K^{1/2}\), the ordered right force is
\[
[D_e,X]H
 =Y\,\big[L^{-1}(D_eA)L^{-\dagger}\big]\big[L^\dagger H L^{-\dagger}\big]\,Y^\dagger ,
\]
and the other placement uses the left relative pin. The uniform \(b\)-gap in the canonical factors and full-cap physical first plaquette moment are the only mass-sensitive inputs to those force square bounds. No inverse of \(K\) is used. Against another complete original current with native thermal square \(O(1/\beta)\) from these inputs, the limsup of the absolute correlation error multiplied by \(\beta\) has the same tail. This is a two-stage limit, not a finite-\(N\) Gaussian bound at every spin. The absolute result does not lower-bound the Ward signal.

If the literal opposite-end kinetic insertion were cut before ordering, the cutoff would produce an additional projector–transfer commutator. The approximation proved here avoids that unestimated change by ordering first and never cutting any force/contact term.
