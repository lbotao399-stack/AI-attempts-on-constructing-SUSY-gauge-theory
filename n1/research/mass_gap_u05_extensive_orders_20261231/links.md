# From the identity to actual links

The [link box](LinkShift.lean) requires
$\|1-U_e\|\le\delta$ in the fundamental norm on every link.
For the estimates here assume the gauge density is nonzero. The
[volume argument](volume.md) verifies this throughout a small box.

## Perturbation cost

The adjoint chord estimate, the unchanged seam and the norm of a
block shift bound each shift difference by $3\delta$. Summing
four directions in the kinetic and Wilson terms gives
[`wilson_dist`](WilsonDist.lean), a bound of $24\delta$ on
$\|H-H_0\|$ independent of the volume.

For any two admitted kernels $H,H'$ use $\|H\|,\|H'\|\le8$ and
the [slack bounds](SlackDist.lean)
$\|Z\|,\|Z'\|\le r=1023/1024$,
$\|Z-Z'\|\le\|H-H'\|/16$. The
[power estimate](PowerDiff.lean) bounds
$\|Z^j-(Z')^j\|$ by $jr^{j-1}\|Z-Z'\|$ for $j>0$.
It requires no commutation between configurations. In the
[binomial series](Series.lean) each coefficient is at most one.
The resulting bound on $\|B\|$ is $1024$ and on
$\|B-B'\|$ it is $65536\|H-H'\|$.

The polarity is $HB/16$ and the overlap has a further factor of
one half on its varying part. [`sea_dist`](SeaDist.lean) yields

$$
 \|D-D_0\|\le16416\|H-H_0\|\le393984\delta .
$$

## The vacuum factor

Take $25214976\,n\delta\le1$, so $64n\|D-D_0\|\le1$.
[Gram stability](GramStability.lean) applies the squared
triangle inequality to $D_0R=DR-(D-D_0)R$ and absorbs the
second term in the [flat estimate](flat.md). Thus
$F(R)\le(64n)^2F(DR)$ for every matrix $R$.

Testing on a single eigenvector column gives the lower bound
$(64n)^{-2}$ on each eigenvalue of $D^\dagger D$. Multiply over
$12V$ slots and use the fourth power of the Pfaffian norm. The
result [`sea_vacuum`](SeaEigen.lean) is

$$
 |\operatorname{Pf}(CD)| \ge (64n)^{-6V}.
$$

Only the link box is used for this lower bound. In particular,
admission by itself allows a flat connection with nontrivial
holonomy and zero modes. The [matrix check](check_links.py)
contains such a field.
