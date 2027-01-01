# From the sector equations to the diagonal functional

## 1. What is fixed before the equations

For each base list $i$ there are $d_i+1$ slots. The first slot carries the negative sum of the other momenta. A [frame](TargetContactJets/Measurements.lean) gives the local box, its margin, a center and a diameter threshold. The separation axes and cuts are chosen for all boxes before accepting measurements. A measurement supplies the parity and name of each slot, ordered product readings, continuous joint readings and one smooth compact localization $\chi$ in the box.

For each label separately the preceding [sector hypotheses](../target_plane_jets_20270102/TargetPlaneJets/Sector.lean) must hold almost everywhere. They imply smoothness of the reduced transform $W_i$ on its real momentum chart. There is no demand for a bound uniform over the sectors. For a singleton the chart has dimension zero. The reduced reading then equals the joint functional on $\chi$ at displacement zero. This is the only reading on which [the centering hypothesis](TargetContactJets/Array.lean) requires integrability and a prescribed mean.

## 2. From compact tests to exact row identities

A [row](TargetContactJets/Incident.lean) specifies a finite list of terms, a budget $h$ and a numerical function made of smooth homogeneous terms through degree $h$. A term uses one child list, a map from incident slots to child slots, and a smooth homogeneous factor $P$ of degree $k$. With $A$ the momentum map obtained by adding each fiber of that slot map, its contribution is
\[
     P(p)W_i(Ap)
\]
or its complex conjugate. Conjugation includes the factor. The [hypothesis on the sector readings](TargetContactJets/Distribution.lean) is local at zero. On a neighborhood depending on the row the full signed residual integrates to zero against every real smooth compact test supported there, almost everywhere in the sectors **for that test**.

At one interior point use [a sequence of normalized smooth bumps](TargetContactJets/LocalTest.lean) centered there, with radii tending to zero. For almost every sector the residual is continuous and all these test readings vanish, so its value at the point is zero. Along any fixed ray a countable dense set and continuity suffice to obtain equality as germs in the scalar parameter. Each fixed row and ray can have its own exceptional set.

The [coordinate expansion](TargetContactJets/Coefficients.lean) stores the ordered derivatives at zero divided by $k!$. Contracting them with $k$ copies of the momentum recovers the Taylor block. Taylor extraction commutes with finite sums and conjugation and fixes the numerical function. The homogeneous factor takes $k$ orders. Hence the untruncated equation along the ray implies
\[
     \sum_j o_j\!\left(P_j(p)\,(J_{h-k_j}W_{i_j})(A_jp)\right)=b(p),
\]
where $o_j$ is the identity or conjugation. This [transfer](TargetContactJets/Transfer.lean) uses the same derivatives whenever a child reappears. For $h-k_j<0$ its entire contribution is zero.

## 3. A common choice for every row

Take one [real linear extension of integration](TargetContactJets/Extension.lean) from integrable functions to all real functions on the sector space. Apply the same extension to both components. This gives a complex linear map $E$ commuting with conjugation, equal to integration on integrable functions. There is no positivity or continuity claim about the arbitrary extension.

Apply $E$ once to each coordinate function. For any fixed row and momentum the finite operations commute with $E$. The whole sector sum equals the prescribed constant almost everywhere by Section 2. Its integral exists on the probability space even if separate derivatives fail to be measurable. Thus [the selected data](TargetContactJets/Equations.lean) satisfy the row. The singleton coordinates vanish by centering. This argument uses neither an intersection over all rows nor integration of a series of Taylor coefficients.

The [row operator](TargetContactJets/Linear.lean) is real linear. Assume a representation $\rho$ of a finite group on coefficients, real linear maps $\sigma(g)$ on outputs, intertwining of the row operator, invariance of the prescribed output and preservation of zero singleton coordinates. [Averaging over that group](TargetContactJets/Common.lean) yields a fixed solution $u$. Sector symmetry of the original readings is unnecessary. This is an existence proof. It does not compute membership in an infinite span or give uniform bounds on the chosen coordinates.

## 4. Exact compact readings and the sign of the lost band

For each cutoff $h$ evaluate the finite sum
\[
   T_{i,h}(f)=\int_{\mathbb R^4}
   \sum_{0\le k\le h}\sum_a
       \mathrm i^{-k}u_{i,k,a}\,
       D^k f(x,\ldots,x)[e_{\ell(a_1)},\ldots,e_{\ell(a_k)}]\,dx.
\]
Here $\ell$ selects the nonanchor axes. The signs refer to derivatives of the **test**. The integrand vanishes off the projection of the support of $f$ onto its anchor. The [estimate](TargetContactJets/Order.lean) is the product of the volume of that projected compact set, the sum of the absolute retained coefficients and a bound on the indicated test derivatives along the diagonal. This proves the expected order locally on each compact set. The integral is complex linear on compact smooth tests.

A pure exponential gives the exact polynomial pointwise since differentiation cancels the factor $\mathrm i^{-k}$. To make a compact measurement, multiply by an anchor bump with integral one and by a joint cutoff equal to one near the relevant diagonal segment. The [affine slice](TargetContactJets/Normal.lean) fixes the anchor while preserving the nonanchor directions. Thus no derivative hits the anchor weight. The joint cutoff changes no relevant germ. The [probe equality](TargetContactJets/Probe.lean) now gives $T_{i,h}(\mathrm{probe}(p))=(\mathrm{cut}\ u\ i\ h)(p)$. It also proves [the tested rows](TargetContactJets/Final.lean) without applying the functional to a noncompact exponential.

Subtracting two cutoffs on the very same test gives
\[
 -\big(T_{i,h+2j}-T_{i,h}\big)(f)
 =-\int\sum_{h<k\le h+2j,\ k\ge0}\sum_a
    \mathrm i^{-k}u_{i,k,a}\,D^kf(x,\ldots,x)[e_{\ell(a)}]\,dx .
\]
[Membership in the interval](TargetContactJets/Band.lean) is exact even across zero. No weight is recovered by giving a repeated base list fresh independent coefficients.

## 5. Physical scope

To instantiate the rows in the [rapid Ward argument](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md), the actual untruncated identity, the incidence maps, grading, dimensions, and symmetry action must come from the same measured system. Neither that identification nor the inverse change to original columns follows from a formal finite group average. The local order estimate depends on the finite coefficient cut. It cannot replace the physical bounds needed to construct the measured system.
