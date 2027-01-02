# A sharp integrated obstruction at dimension seven

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · D03.2.2, D04.2 · U04, U05 · Original adjoint overlap.

## The finite law and the quantifiers

Take the four-antiperiodic spin structure A, zero mass, even side $n$, lattice spacing $a>0$ and $1\le\beta\le n^2$. The measure in [contact_small](ContactSmall.lean) uses normalized link Haar and the density

$$
\text{weight}(\text{false},\beta,U)
=\text{gaugeDensity}(\beta,U)\,\|\text{vacuum}(U,0)\|.
$$

[PhysicalEnergy](PhysicalEnergy.lean) proves equality to the original oriented integrand after embedding in $\mathbb C$, including the zero-density set. [VacuumTilt](VacuumTilt.lean) gives the integral $\text{mass}(\text{false},n,\beta)=\|\text{denominator}(\beta,0)\|>0$. Probabilities and expectations below divide by that mass. Lean keeps both sides undivided.

At a site $x$, [defect](ContactRead.lean) is the scalar projection of the ordered singlet with gluino strings $[0,1]$ and $[1,0]$, spin labels $1,0$, minus the ordinary evaluation of $P$, with a further complex subtraction $z$. For every fixed integer weight bound $d$ and every $\varepsilon>0$ there are $C>0$ and $N$ such that for $n\ge N$,

$$
\Pr_{\rm A}\!\left[
 C(\beta+1)\left|\text{defect}(a,x,P,z,U)\right|\le a^{-7}
\right]\le\varepsilon.
$$

This is simultaneous in the sense of uniform constants. Each test has its own exceptional set. Any $P\in\text{rawDim}(d)$ and $z\in\mathbb C$ are allowed, with arbitrary dependence on the cutoff and on the site, fixed before drawing $U$. Even gauge invariance of $P$ is unnecessary. Taking $\varepsilon=1/2$ gives [contact_lower](ContactLower.lean), with the constant increased by a factor of two.

## Matching upper bound

The [adjusted singlet](Physical.lean) is the crossed field plus $a^{-3}/4$ times the clover square in this spin entry. It belongs to $\text{polyDim}(14)$. For this $P$ and $z=-3a^{-7}/4$, [scatter_read](ScatterRead.lean) gives exactly

$$
\text{defect}(a,x,P,z,U)=\frac{a^{-7}}{16}\,\text{scatter}(U,x,0,1).
$$

[Scatter](Clover.lean) is the sum of squared deviations of the four transported leaf vectors from their clover mean. It is nonnegative. For some positive constants $c,C$ independent of $x,\beta,n$ on the stated tail,

$$
c\le(\beta+1)\,\mathbb E_{\rm A}\!\left[\text{scatter}(U,x,0,1)\right]\le C.
$$

The [lower bound](ScatterSize.lean) uses the preceding obstruction at $a=1$. The [upper bound](ScatterBound.lean) uses $4-t^2\le4(2-t)$ for the real trace $t$ and bounds the four adjacent plaquettes by eight times the sum of their site actions. Translation invariance and [the action estimate](SiteAction.lean) give the required mean. Thus at weight 14 the mean absolute scalar error has matching upper and lower bounds of order $a^{-7}/(\beta+1)$.

## Proof of the small-value estimate

1. [ContactClass](ContactClass.lean) proves locality in a box of radius $m=\lfloor\max(14,d)/2\rfloor+2$ in lattice units. Along the rational quaternion curves, multiplication by the quadratic denominator to power $\max(14,d)$ gives a polynomial of degree at most $2\max(14,d)$. The proof uses the literal covariant differences, clover leaves and projection of every raw letter.
2. Put $R=\sqrt{\beta+1}$. In each gauge frame, [StripeRange](StripeRange.lean) finds a trial with all links within $2/R$ of the identity before the frame change and absolute error at least $a^{-7}/(8R^2)$. The two alternating configurations have identical ordinary scalars. Their ordered difference is $a^{-7}(4-t^2)/4$ with $4-t^2\ge R^{-2}$. These trials enter interpolation only. No measure lower bound on a neighbourhood of either trial is assumed.
3. [TreeFrame](TreeFrame.lean) takes the lower corner of the box modulo $n$. When $2m+1<n$, placing a final step in its coordinate order requires at most $8m$ adjacent interchanges. [PathInterchange](PathInterchange.lean) bounds each by the plaquette chord. If the action on the enlarged cube times $\beta+1$ is below $H\ge1$, the trial is within $(2+16mH)/R$ of the actual links. [SitePenalty](SitePenalty.lean) bounds the mean cost of the excluded patches.
4. [TrialCost](TrialCost.lean) and [TrialBlock](TrialBlock.lean) use finite Lagrange interpolation, coordinate by coordinate, on normalized quaternion trials. A polynomial of degree at most $2d$ cannot be small at $2d+1$ distinct grid points beyond the stated interpolation cost. [PackingIntegral](PackingIntegral.lean) translates disjoint copies by independent small link rotations. The rotations preserve product Haar. They do not preserve the determinant. [RotatedGauge](RotatedGauge.lean) supplies a common dominating density and [EnvelopePrice](EnvelopePrice.lean) bounds its integral by a constant to the power $n^4$ times the original vacuum.
5. [ReadMean](ReadMean.lean) pays that volume cost using a positive density of disjoint translates and the exponential tangent inequality. [LocalScale](LocalScale.lean) includes the action penalty in the trial and then removes it by its mean. [VisibleTest](VisibleTest.lean) converts the damped expectation to the probability bound. This calculation uses no independence of the physical links.

The lower estimate concerns an absolute value before gauge integration. Signed insertions, smeared cancellations and the full renormalization-group source hierarchy require separate estimates. The result excludes an unrestricted local substitution in this norm and leaves [the restricted contact map](ChooseMap.lean) available.
