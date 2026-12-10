# B08.5 audit: gauge-horizontal response at a nonstationary field

Dec 10 19:42 UTC. Original admissible adjoint-overlap links, AP spin
structure and physical mass/source normalization. Draft research only.
This identity removes an ambiguity in the pure-gauge calibration
(b085_pure_gauge_soft_hard_cancellation_1912.md), not the signed-pressure gate.

Let F be any C² gauge-invariant scalar at the base link field U. For
example, take the log of the absolute physical Pfaffian on a regular
chart (the raw Pfaffian is preferable at a zero), or an original marked
observable with all its covariant coordinates transformed as well.
Write L and H for gradient and Hessian in **left link exponential**
coordinates. A link two-jet with first velocity a and acceleration c has
ordinary derivatives L(a) and H(a,a)+L(c); here acceleration is the second
derivative of the exponential coordinate, not the raw matrix derivative.

In the following display, for a directed link e=(x,y), set
B_e = Ad_{U_e} alpha_y and (d_U alpha)_e = alpha_x - B_e.
For the gauge-transformed path of exp(t a_e) U_e with site transformation
exp(t alpha_x), the new left exponential coordinate is the logarithm of
the product exp(t alpha_x) exp(t a_e) exp(-t B_e). The BCH expansion gives
the new velocity a+d_U alpha and the new acceleration

    c_e(alpha,a) = [alpha_x,a_e] - [alpha_x+a_e,B_e].

Exact gauge invariance therefore gives

    L(d_U alpha) = 0,
    H(a+d_U alpha,a+d_U alpha)+L(c(alpha,a)) = H(a,a).
    H(d_U alpha,d_U alpha) = L([alpha_x,B_e]_e),
    2 H(a,d_U alpha) = -L([alpha_x+B_e,a_e]_e).

The two last lines follow by first putting a=0 and then subtracting.
These are finite lattice identities; no soft/hard model, action
approximation, change of distribution, or gauge slice is needed.

Choose alpha = -(d_U* d_U)^+ d_U* a, where + is the Moore-Penrose
inverse on the orthogonal complement of the actual covariant kernel.
Then h=a+d_U alpha is horizontal. A general original path with
coordinate acceleration b must use the physical quadratic response

    H(h,h)+L(b+c(alpha,a)).

This equals H(a,a)+L(b), even at a nonstationary U. Using H(h,h) alone
does not in general give the response of the original path. In
particular H(d_U alpha,d_U alpha) need not be zero even though the
physical pure gauge response is exactly zero: using the true orbit's
acceleration cancels it. If L=0 the Hessian does descend directly.
No uniform bound on the covariant Poisson inverse is asserted.

For a source-dependent pressure, either work with the scalar joint
invariant or use the joint jet. If a covariant insertion W(t) transforms
as exp(t K) W(t) exp(-t K), its first two derivatives are
W' + [K,W] and W'' + 2[K,W'] + [K,[K,W]]. With several insertion legs,
transform each leg in its representation and apply the product rule
before taking source coefficients. A fixed marked reader which has not
been transported does not inherit the scalar invariance identities.

Algebra check: evaluate F(U,V)=Re tr(UV)/2 on a two-edge SU(2) loop,
U=i and V=(3+4j)/5 in unit quaternions. Independently obtain L and H
by differentiating exp(ta) U exp(tb) V as a matrix product. For each
site generator in 25 times {i,j,k,2i-j+3k,-2i+4j+k,0} and each link
velocity in that list without the 25, test the first and second
identity. There are 1,296 cases; scaled by 25 all are integer
equalities, and 1,123 have a nonzero acceleration contribution.
This checks the BCH signs; it is not a numerical overlap experiment.

Next usable test: compare a genuine noncommuting physical edit by its
full transported two-jet, including the gradient term, against the
source-weighted signed complement. A positive soft block or a bare
horizontal-block Hessian does not complete that test. No change to the
graded or complete-only score.
