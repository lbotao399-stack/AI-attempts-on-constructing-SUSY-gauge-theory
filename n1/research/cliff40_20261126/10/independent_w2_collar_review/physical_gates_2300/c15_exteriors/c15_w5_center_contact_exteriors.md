# C15: actual two disjoint exterior sectors give distinct center-integrated angular contact

Pin October 3456e5e75cf8d4cd558955a5c7638fba2d68f464,
YM/RG/Block.lean b5b53828c5fb3fe94e1a69a4b0a24625371290ad 32–51,68–79,
History.lean 33365810cb4e12dac569e2e3b8d5436268614c0f 120–128.
Same native N6→2 fixed-V geometry and two distinct external angles as
c15_w5_two_center_sign_orbit.md SHA 3e687b8325e4df7b08f7574e4d6a950b93baf594d94de71cbea2629a614cccd8.
Use its sign-averaged kernel and an original strictly positive first
bare adjoint lift; claims about probabilities require this positivity.

Take U+ all I; U− flips every fundamental axial (axis 0) seam link
at fine x0=5 by the center −I. All fine plaquettes and every adjoint
link match literally; R, its adjoint PF body and the AP stencil do
not see this flat central holonomy. All original tag weights match
by the flat lifted central gauge coboundary, and the predictors on
U− equal those on U+ with sign reversed just on the eight coarse
axis-0 seam links. Fixed terminal V is unchanged: the two external
spatial marked links have V=i sigma1 and other outputs V=I.

At a=0 and b=(1,0,0,0), the two common axial labels are the two
positive periodic labels a→b, b→a; just b→a traverses the seam.
External A=B=5z and A'=B'=-z are therefore identical between U±.
J=2z on U+ and J=0 on U−. Without replacing the conditional law,
the angle contact L=∂λ∂τ log Z evaluates to c*z² at U+ and 0 at U−,
where at z=log2, c=835584/219956435405 exactly. A fine gauge-invariant
mark invariant under each center flip is the sign of the axial
fundamental winding trace along the origin line. Its values ±1
distinguish the two reference sectors. This mark is not asserted
to be the physical Schur source coefficient. The construction
shows local angle response can detect actual exteriors that
adjoint spectral terms alone cannot distinguish.

The sign-averaged native density ratio at these two flat points
is exactly exp(-14 z) Z(5z,5z,0)/Z(5z,5z,2z).
There are eight seam output labels; one is a common label already
accounted for in J and seven contribute the indicated outside
factor. Original bare action, positive lift, all priors, normalizers
and common unchanged factors cancel at these specific points.
This ratio is about density, not sector probability.

One can obtain an exact strict covariance statement on the
**true ambient law conditioned on matched open tubes**, without
choosing synthetic sector weights. Let c*=c*z². Choose orbit-invariant
disjoint finite-volume tubes H± near the paired center orbits of U±
such that winding mark F=±1 respectively, and, for each supported
original full tag, L ∈ (3c*/4,5c*/4) on H+ and
L ∈ (-c*/4,c*/4) on H−. Existence: compact finite tags,
strict minimum/Best at the flat controls, continuous branch outputs
on their support there, continuity of all angle score formulas and
strictly positive first-body gap; take a sufficiently small identity
tube and intersect with its preimage under the original seam twist,
then saturate by the four center sign actions. The L formula is
invariant under changing center-orbit representatives. No explicit
tube radius or probability estimate is supplied. Each tube has
positive fine Haar mass and positive original pushed weight.

Under the original angle-origin orbit-averaged law conditioned on
H=H+∪H−, let p=mu(H+|H) in (0,1), and keep the tubes fixed in
any angle calculation. Exact binary covariance gives
 Cov_{mu|H}(F,L)
   = 2 p(1-p)[E(L|H+)−E(L|H−)]
   > p(1-p)c* > 0.
This is a genuine conditioned sublaw of the original finite body;
neither p nor the other terms were elected by hand. It is NOT
the ambient covariance: if G=1_H, then the exact ambient
decomposition has the additional within-H^c covariance and
between-group means, and the physical normalized mixed derivative
also has the distinct score cumulant. Nothing here controls these
or proves sign of the original marked source.

Minimum next evidence: (i) for this winding observable, report
a same-law bound for H^c and the means needed to bound the exact
covariance decomposition; (ii) if the actual centered Schur
coefficient is the target, first produce two true gauge classes
that separate that mark, because this central holonomy pair
leaves its adjoint data identical. No simulations/Calendar/Git.

