# R174: a conditional sign-sector capacity obstruction for the absolute Pfaffian law

D06 Issue #300 / PR #303, operator Renko6626, parent
916dea17d4d69fc5301e27347208a7e4b4c6fd45. Actual compact
original Wilson spin/gauge variables may be used. The obstruction
requires **both signs with positive absolute weight on the chosen
finite law**. No such sign statement on the tuned trajectory is
assumed or established here. This is an obstruction to one proof
mechanism, not a failure of Wilson–Majorana or H4.

Fix a finite product of link groups (or one link at any fixed
exterior), with Riemannian Haar measure, w=exp(-βE_W)>0,
and the real smooth oriented P. Suppose \(Z_{\rm abs}=\int w|P|>0\)
and put \(\mu_{\rm abs}=w|P|/Z_{\rm abs}\). Let
\(L_*=\int |\operatorname{div}(w\nabla P)|\), finite at
that cutoff. For any regular level s,
\[
 \int_{P=s} w|\nabla P|\,dS
 =\int_{\{P<s\}}\operatorname{div}(w\nabla P)\le L_* .
\]
The equality is the ordinary outward-normal flux on a compact
group without outside boundary. Let 0<ε<b be a real scalar
and use the continuous log ramp
\[
 T_\epsilon(P)=\operatorname{sign}P\,
         \min(1,\max(0,\log(|P|/\epsilon)/\log(b/\epsilon)))
\]
with value zero at P=0. Its gradient is supported on
ε<|P|<b, with magnitude |∇P|/(|P|log(b/ε)).
Thus the coarea formula and the flux bound give
\[
    \int|\nabla T_\epsilon|^2\,d\mu_{\rm abs}
       \le \frac{2 L_*}{Z_{\rm abs}\log(b/\epsilon)}.          \tag{1}
\]
The Lipschitz ramp on the compact manifold at each fixed ε can
be smoothly approximated, or smoothed in the scalar variable
near its corners with the same limiting bounds. Also
\(T_\epsilon\to\sigma=\operatorname{sign}P\) on P≠0.
If both sign sectors have positive μ_abs mass, the variance
tends to 4 μ_abs(P>0) μ_abs(P<0)>0. Consequently there is no
positive Poincaré gap for the full absolute-Pfaffian gradient
form on that chosen finite lattice or fiber. This uses loss
of weighted capacity near a signed zero, even if the set of
exact zeros has measure zero.

The same test implies degeneration as v↓0 of the smooth
positive laws ν_v∝wG_v of R171 at the **same fixed finite
original system**. With L a fixed upper bound on the
singulars and n pairs, uniform \(0\le G_v-|P|\le C_{n,L}v\)
by factorwise g_v(s)≤s+v. On the gradient support with
ε=√v and v small, \(G_v≤(1+C_{n,L}\sqrt v)|P|\).
The normalization tends to Z_abs and the variance to the
same nonzero split. Hence the spectral gap has an upper
bound \(C_{U,\beta,N}/\log(1/v)\) there (omit U for the
full integrated law). Constants are only fixed-system; no
uniform continuum rate is inferred. If no two positive
sign sectors are known, this provides no gap upper bound.

An associated exact Haar fact: for every smooth vector field Y,
\(\sigma\,\operatorname{div}(w|P|Y)=\operatorname{div}(w P Y)\)
a.e. The zero set creates no flux because |P|=0 there; the
formula also follows from the ordinary Lipschitz chain rule,
and ∇P=0 a.e. on its zero level if that level has positive
measure. Thus the sign has zero pairing with the weighted
divergence of any smooth Y, whose integral of the right side
vanishes. This does not claim that every observable admits a
small divergence representation; a sign-dependent sector
mean cannot be bounded by using that illegitimate premise.
It is consistent with R171's positive **sharp** high-cutoff
strong singleton estimate, which is a different law and
scale. These are Haar-gradient Dirichlet estimates, not a
statement about a jump heatbath that can cross zero without
a continuous trajectory. It is not an exception in an unaffected route, and
does not justify a new G entry. A true tuned sign/sector
or marked angular estimate is still required.

## Conditional consequence on a positive set of Wilson exteriors

If both signs occur for the full actual finite Wilson field and
P is nonzero real analytic (as for the finite original Pfaffian),
there are open sets of exteriors for at least one single link
on which its conditional law also has both signs. To see this,
take product open neighborhoods of a positive and a negative
field. Choose one configuration in each and splice them by
replacing links one at a time. For choices with independent
densities in those neighborhoods, every intermediate splice
has a full-dimensional density and avoids P=0 almost surely
(the zero locus of a nonzero real analytic function on the
connected compact product has Haar measure zero).
Some consecutive splices therefore have strictly opposite
signs and differ in just one link. Continuity opens the
shared exterior and each of the two link neighborhoods,
with positive and negative magnitudes bounded away from zero.
Restricting to a smaller compact exterior patch of positive
Haar measure gives uniform conditional sign probabilities
away from zero, positive conditional Z_abs lower bounds,
and upper bounds on the conditional L_* at that fixed
finite system. Accordingly (1) and its smooth version
show the conditional gaps on this patch tend uniformly
to zero. Its positive marginal probability does not vanish
as v↓0 on that same finite system. This still gives no
cutoff-uniform patch probability in N, and no finding of
a sign-changing configuration at the tuned mass.
