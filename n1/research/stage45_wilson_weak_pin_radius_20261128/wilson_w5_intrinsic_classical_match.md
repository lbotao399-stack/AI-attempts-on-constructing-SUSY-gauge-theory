# Intrinsic matching of the actual normalized first W5 gauge action

Keep the original corner-rooted \(3^4\)-path arithmetic
gauge kernel and its complete coarse-link Haar denominator.
Let \(S_1^+\) be the [positive compact reference][reference] with its
actual first Gaussian Schur Hessian. For a real coarse
field \(V\) in a fixed small intrinsic curvature domain,
let \(S_*^{(g)}(V)\) be the full scalar dimensionless
action at its actual stationary fine field. It uses
the original bare Wilson input and the full normalized
W5 kernel. Remove only its exact flat vacuum constant.
At simultaneous coarse Pauli coefficient radius \(\rho\)
and fundamental curvature chord \(\delta\), the opposite
classical compensation satisfies
\[
 \|S_*^{(g)}-S_*^{(g)}(\mathbf1)-S_1^+\|_{\mathrm{root},b,\rho}
       \le C\{(\delta+\rho)^3+g^2(\delta+\rho)^2\}.            \tag{1}
\]
The same positive support exponent and constant work over
all compatible periodic volumes and real holonomies.
This is the stationary contribution of the actual first-step
density. Its complete fluctuations and global generated
interaction still require independent output estimates.

## The full kernel denominator has a curvature-small scalar part

For one W5 link denote the average quaternion by \(q\),
its norm by \(a\), and the retained link by \(v\). The
exact logarithmic kernel is \((4\kappa/g^2)v\cdot q-\log Z(ta)\),
with \(t=4\kappa/g^2\). Taking the negative and multiplying
by \(g^2\), then subtracting its exact flat vacuum, gives
\[
   4\kappa(a-v\cdot q)
       +g^2\big\{\log Z(ta)-ta-\log Z(t)+t\big\}.             \tag{2}
\]
This equality uses no polar approximation in the exact
kernel.

At the staircase all literal paths are the retained link.
For fine independent relative angles \(u\) with complete
anchored coefficient norm \(H\), the normalized relative
path quaternions have displacement \(O(\rho+H)\), with
finite supports. At \(u=0\) they coincide even at curved
complex coarse fields, so their absolute displacement
from the relative identity in fact costs \(O(H)\).
Unitarity continued algebraically implies
\[
     1-a^2=\frac1{2\cdot 81^2}\sum_{r,s}|P_r-P_s|^2
\]
on the real group, with the bilinear quaternion square
on the complex extension. Hence \(1-a=O(H^2)\) with full
fine and coarse support. All branches use the analytic
square root near \(a=1\).
By the exact one-link asymptotic estimate in
[the normalized kernel proof][kernel], the function
\(\log Z(ta)-ta-\log Z(t)+t\) is uniformly analytic
with uniformly bounded coefficient derivative in \(a\)
on a fixed smaller disk about \(1\), for all small \(g\).
For instance it is \(-\tfrac32\log a\) plus the
difference of the two exact zero-free relative remainder
logarithms. Thus the second term of (2) costs \(O(g^2H^2)\)
in the rooted norm. Its first fine derivative costs
\(O(g^2H)\), with uniformly bounded second fine derivative
\(O(g^2)\) on that domain.

## Supported stationarity for the classical part

For the part \(G(U,V)=S_W(U)+4\kappa\sum_e(a-v_e\cdot q)\)
of (2), the exact fine Hessian \(L_0\) at identity has
a uniform positive lower bound on the original set of
nonforest angles. Indeed the [compact forest comparison][compact] linearizes to
\(\|u\|_2^2\le C(\|du\|_2^2+\|Q_{\rm lin}u\|_2^2)\)
at retained \(V=\mathbf1\); the two terms are the actual
Wilson and normalized-predictor Hessians up to their fixed
positive factors. The unit denominator correction of
(2) vanishes at \(g=0\). The finite-range inverse has a
uniform exponentially summable cover kernel from this
gap, by exponential conjugation.

Let \(M(V)\) be the real and analytic supported
covariantization of \(L_0^{-1}Q_{\rm lin}^{T}\kappa\)
relative to the original staircase. Use exactly its
curvature lift: subtract the linear staircase from the
complete Gaussian mean, which annihilates coarse
gradients, fill the root--link cycles in each row
by ordinary cover plaquettes, and replace the resulting
linear curls by their actual transported logarithms.
The row fills use a quadratic polynomial in their
distance, so the coefficient summability and actual
supports follow by the [curl primitive argument][depth].
Use the product of these exponentials with \(E(V)\)
as the trial field. Its differential at every flat
coarse field is the actual Gaussian mean. Its full
curvature-size displacement is \(O(\delta+\rho)\)
with literal connected paths.

At this trial, expand the exact fine face logarithms
and the normalized *smooth* pin defect of \(G\) through
first order in the transported coarse faces. This is
the fixed-box and supported path argument of the
[curved classical calculation][match], with its local
defect here \(\sqrt a(v-q/a)\) in unit quaternion
coordinates. This defect is analytic on the same
real and complex chart \(a\) near \(1\). It is zero
at the staircase for any coarse field. Its leading
linear coefficient is the actual flat W5 predictor
defect, because polar normalization has first derivative
the ordinary mean of the path Lie vectors. Its charge
squared is exactly \(2(a-v\cdot q)\) for a real field,
and this identity continues by its bilinear square.
For each finite W5 box the entire analytic remainder
costs \(O((\delta+\rho)^2)\) by tree flattening in that
fixed box and substitution of the complete trial
curvature lift. The same linearization applies to
the derivative in each original fine force slot.
Each transported path retains all its marked links.
The comparison of a concatenation with its direct
path costs a curvature factor with a squared path-length
moment. This fits the exponential support reserve.

The linear curvature kernel of the trial force annihilates
every exact coarse curl, by stationarity of the full flat
Schur mean. The one-sided bounded Laurent homotopy of
[the null-quadratic proof][koszul] expresses it as a
contraction against a cube coefficient. The covariant
Bianchi difference and the actual path-comparison errors
then give a trial force \(O((\delta+\rho)^2)\) in the
anchored norm. The localized trial Hessian differs
from the path-covariantized \(L_0\) by \(O(\delta+\rho)\).
The products of first derivatives reproduce their
transported flat terms, and each term with a second
derivative contains one curvature-size defect.

Covariantize the free inverse with the literal
transport on a shortest path. Multiplying by the
actual trial Hessian recovers the flat convolution
with path-comparison error \(O(\delta+\rho)\).
Neumann summation of this residual yields the full
actual supported inverse. This construction retains
the background dependence of its constant coefficients.

The supported stationary contraction moves the
classical trial by \(O((\delta+\rho)^2)\) and its
value by \(O((\delta+\rho)^4)\). The full action (2)
has a further stationary field change
\(O(g^2(\delta+\rho))\). Its value changes by
\(O(g^2(\delta+\rho)^2)\) by the entropy bound and the
zero classical derivative. Uniqueness in the common
small fine chart identifies this full point with
[the accepted normalized step][stationary].

## Constant-curvature test of the orientation class

Squaring the first-order defect vectors gives a scalar
curvature convolution with uniform exponential decay
up to supported cubic errors. Compare each pair of
curvature transports to the direct path at cubic cost.
Let \(K\) be the resulting symmetric bilinear curvature
kernel minus that of \(S_1^+\). By the complete W5
Schur identity their full Hessians agree on exact
linear curls, so \(K\) satisfies the double contraction
identity of [the null-quadratic proof][koszul].

Test \(K(1)\) without reflecting the ordered corner
paths. Choose any constant coarse two-form \(F\), with
affine potential \(A\) on the cover. The fine affine
field \(u(x)=A(x/3)/3\) has curl \(F/9\). The averaged
thin term of the actual predictor maps it to \(A\) plus
a constant. Indeed the root index response is precisely
\(A(X)\), and every offset contributes only a constant
for an affine field. The averaged root-to-offset line
integral is affine in \(X\), so its difference on the
two root endpoints is another constant. Subtract one
third of the resulting constant predictor error from
the fine edge field. This changes no curl and sets the
exact linear predictor to \(A\). Finally impose the
original rooted tree gauge with value zero at the
retained roots. This preserves both properties
by the full linear gauge covariance of the predictor.

The fine Wilson force of this affine \(u\) is its
divergence of constant curl and is zero. Its pin force
also vanishes, since the predictor error is zero.
The free rooted inverse is exponentially summable, so
its kernel identity applies to polynomial-growth affine
fields and yields exactly the normalized Gaussian mean.
The companion \`verify_w5_affine_gauge_mean.py\` checks
4,860 exact predictor and curvature identities across
all six input planes, using the original 81 paths.
Thus the trial curvature energy at constant \(F\) is
its bare quadratic in \(F/9\) summed over \(81\) fine
cells per coarse cell. This is precisely the bare
quadratic in \(F\). The first plane multiplier is \(r_\mu r_\nu/T\) in the
[exact Schur formula][symbol]. At \(k=0\), \(P_\mu=1\)
and \(A_3=0\), so \(r_\mu=1\). All \(d_{\pm,\mu}\)
vanish and the low-alias averaging factors are one,
giving \(T=1\). Thus \(K(1)=0\) on the complete
six-component symmetric curvature pairing.

Each multiplication by \(z_i-1\) raises the order at
\(1\), and each divided difference lowers it by at
most one. Hence \(K(1)=0\) implies \(B(1)=0\) in the
double homotopy. The covariant Bianchi reduction
bounds the difference of the two quadratics by
\(C(\delta+\rho)^3\). Combining the cubic trial errors,
the quartic stationarity correction and the exact
denominator estimate proves (1). At
\(\delta+\rho\le A g^\gamma\), \(2/3<\gamma\le1\),
the actual stationary contribution divided by \(g^2\)
is \(O_A(g^{3\gamma-2}+g^{2\gamma})\).

[kernel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_followup_20261124/kernel_normalization/exact_normalization.md
[compact]: wilson_full_compact_pinned_body.md
[stationary]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_connected_20261124/compact/all_depth_stationary_mean.md
[reference]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_20261124/reference/positive_compact_reference.md
[symbol]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_followup_20261124/gauge/averaged_free_locality.md
[koszul]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/201/changes
[match]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/201/changes
[depth]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/201/changes
