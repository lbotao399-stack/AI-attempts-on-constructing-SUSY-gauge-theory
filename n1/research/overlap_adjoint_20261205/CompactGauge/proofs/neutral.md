# The central directions at logarithmic coupling

## Conditional curvature law

Keep the [physical component sum](index.md) and condition only on
a component connection and an allowed class of central correction.
On the Lie algebra of the connected center the spin action depends
on the component connection alone. Consequently the toral gauge law
is exactly bosonic here. The Haar pushforward is derived below and in [the sheet calculation](toral.md). Compare
[the torus calculation, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a77ff35846616ae7c7b52d796c7dac6aab4981ad/n1/research/overlap_adjoint_20261205/compact_bv_sqcd_20261228/component_torus.md)
for the finite Jacobian. The estimates here use logarithmic coupling.

Write $g$ for the torus coupling, $g^{-2}=K\alpha$ with the common
positive bounds on $K$, and use equal even sides $N$. In a parallel
frame on the cover let $d_A$ denote the twisted cochain differential.
The corrected face logarithms have density on parallel sheets

$$
 X=h+y,\qquad y\in\operatorname{im}d_A|_{\text{one-forms}},\qquad
 h=w/N^2,\qquad
 d\mu_h(y)\ \propto\
 \exp\left(-\sum_{\substack{p\\\mathrm{faces}}}V_g(X_p)\right)\,dy .
$$

Here $w$ runs over a fixed affine lattice of harmonic periods in the
six copies of the invariant part of the toral Lie algebra. Its length
equals the counting norm of $h$. Indeed the coboundary of torus links
pushes Haar to Haar on the image subtorus. On a small logarithm chart
each piece has the same Lebesgue density, the reciprocal covolume of
the integral lattice in this image space. Closure forces the sheet
differences to be closed integral cochains modulo exact real ones.
Fourier decomposition of the commuting component transports leaves
only the simultaneous constant invariant modes in cohomology.
Subdivision integrates each constant two-form over $N^2$ squares.
Thus each sheet occurs once, with weight its integral $Z(h)$,
including the common covolume. The empty real lift gives no term.
There are only finitely many affine lattices by the component and
finite correction count. Each nonempty one admits a bounded $w$.

The potential is the unscaled chord divided by $g^2$ (the chord here
is the squared Hilbert–Schmidt distance) minus $\log(w_{\rm collar}(X)/
w_{\rm collar}(0))$, infinite off its support. The invariant norm is
the one in [finite.md](finite.md). Choose the fixed chart small enough
for the squared chord to have Hessian at least $cI$. The logarithm of
the bump is concave there by composition of the convex squared chord
with $-1/(1-t)$, decreasing and concave. Its support is convex.
The convolution is log concave by the Prékopa integral inequality
in this chart, since both arguments are affine in angular coordinates.
Consequently $V_g$ is even with Hessian $\ge c/g^2$ and
$V_g(X)=|X|^2/(2g^2)+O(|X|^4/g^2+|X|^2)$ near zero.

## Harmonic tails and the margin

On a sheet the translated connection with parallel frame transport
preserves the law. Its mean is $h$, since the only invariant
cochains under all such translations are parallel constants and
the exact part has zero harmonic projection. We use the
Brascamp–Lieb variance inequality for a density $e^{-V}$ on an
affine Euclidean space with $\nabla^2 V\ge c/g^2$,

$$
 \operatorname{Var}F\le (g^2/c)\mathbb E|\nabla F|^2 .
$$

It follows by solving the mean-zero weighted Laplace equation for
$F-\mathbb EF$, integrating by parts and bounding the squared
Laplacian integral below by the Hessian term on the solution
gradient. Smooth convex barriers or restriction to smooth convex
inner domains with Neumann conditions give the same inequality by
limits. Applying it after every linear tilt and integrating the
second log derivative gives sub-Gaussian linear tails at scale $g$.
For Lipschitz functions the same order of all fixed centered moments
follows by applying the variance inequality to powers and induction.

The following one-face argument avoids dividing by an infimum of
the collar. For $|w|\le c_0 N^2$ with small $c_0$ let $\rho(x)$
be the marginal density of $X_p$. A face projection is onto by
varying one link. Removing its face weight leaves a log-concave
marginal by integration over the remaining exact directions.
Hence the density is the product of $e^{-V_g(x)}$ and this
log-concave function. It has a point $y$ in a fixed small ball
around zero with density at least $c\sup\rho$. In detail, for a
mode $z$, concavity of the log along segments gives
$\int \rho^{1/2}\le 2^{d_T}(\sup\rho)^{-1/2}$ by comparison at
midpoints, where $d_T=\dim T$. The mass below
$\epsilon\sup\rho$ is at most $2^{d_T}\sqrt\epsilon$. The mean
bound and concentration put more than half the mass in the ball.
Make $c_0$ and the ball sufficiently small so all midpoints with
the cap are in a fixed smaller positive collar. Midpoint concavity
of the remaining factor and strong convexity of the Wilson term
then give

$$
 \rho(x)\le C w_{\rm collar}(x)\,
    e^{-c|x-y|^2/g^2}\rho((x+y)/2).
$$

Here one factor of the midpoint density is bounded by $\sup\rho$.
This proves every fixed moment bound on ordered log collar
derivatives by [the margin inequalities](gluing.md), uniformly
including very small margins. For a fixed threshold away from
the center the bounds have an additional $e^{-c/g^2}$ if the
ball and $c_0$ are chosen sufficiently small. In particular
$\mathbb E\|\nabla^2 V_g(X_p)\|^k\le C_k g^{-2k}$ on these sheets.

Prékopa applied after taking out the harmonic part of the uniform
quadratic lower Hessian bound gives
$Z(h)\le Z(0)e^{-c|w|^2/g^2}$. Even if zero is not an allowed sheet,
$Z(0)$ here denotes the integral on the parallel zero plane. On
the segment to any bounded $w$,

$$
 \frac{d^2}{dt^2}[-\log Z(th)]
 =\mathbb E\sum_{\substack{p\\\mathrm{faces}}}
   h_p^T(\nabla^2 V_g)(X_p)h_p
  -\operatorname{Var}\left(\sum_{\substack{p\\\mathrm{faces}}}
                   h_p\cdot\nabla V_g(X_p)\right)
 \le C|w|^2/g^2 .
$$

The smooth zero extension and the moment bound justify the derivatives.
Evenness gives $Z(h)\ge Z(0)e^{-C|w|^2/g^2}$ for these periods.
Thus, conditional on the allowed affine lattice, every fixed moment
of $w$ is bounded. One may discard $|w|>W_0$ at cost
$C e^{-c W_0^2/g^2}$ for any sufficiently large fixed $W_0$.

For $|w|>c_0N^2$ retain half the Wilson quadratic bound, and absorb
any fixed product of margin derivatives in the corresponding collar
factors. The Gaussian integral on the exact subspace costs
$(C g)^{\dim\operatorname{im}d_A}$ and the harmonic loss is
$e^{-cN^4/g^2}$. For a lower integral at a bounded allowed $w$
one may also use a standard Gaussian of variance $c g^2$ restricted
to the fixed smaller face chart. Its mass there is at least
$e^{-C N^4}$ by the Gaussian correlation inequality on symmetric
slabs applied to each coordinate. The density on this set dominates
that Gaussian up to the normalization and $e^{-C/g^2}$ by the local
quadratic upper bound. These estimates absorb the exponential-in-volume
constant. Equivalently for a finite number of marked faces replace
their potentials by a fixed weaker quadratic before applying Prékopa.
On the zero sheet of that modified law the marked faces are within
$C g$ with probability at least $1/2$ by the variance bound, so
restoring their weights costs only a fixed factor. This last argument
also proves the tail with marked derivatives without a volume factor.

For $k$ distinct faces forced above any fixed rough threshold,
on $|w|\le c_0N^2$ the sub-Gaussian linear bound and a fixed angular
net per face give probability at most $C^k e^{-ck/g^2}$. Indeed
the sum of the signed projected deviations must exceed $c k$ and
the combined normal has norm at most $\sqrt k$. For larger $w$
use the preceding harmonic tail, with $k\le6N^4$. Hölder gives
the same estimate with changed constants for finitely many fixed
ordered collar derivatives. Combining with [the simple bound](gluing.md)
by splitting witness faces among the two products proves the
rough-set estimate in the full physical law.


## Central curvature in the intermediate tests

Take $i=2j$ in [planes.md](planes.md), so $aN=1/(32a)$, and
write $P_A$ for the orthogonal projector onto the real exact
face subspace. Use $Y=X/g$ temporarily before clover averaging.
For coefficient lists $b$ with counting norm at most one and
support in a fixed physical box, every fixed joint moment of
$\langle b,Y\rangle$ differs by $o(1)$ from its Gaussian moment
of covariance $P_A$. Here $\langle\ ,\ \rangle$ denotes the
specified real counting inner product, extended complex linearly.
The conclusion also holds with the nonlinear projected clover
and the corresponding four-leaf average of the linear fields.
We give the error mechanism, since independent white curvatures
would give a different result.

On a bounded harmonic sheet let $R(x)=g\nabla V_g(x)-x/g$.
For each fixed finite $p$ the one-face estimates give

$$
 \|\nabla R(X_f)\|_{L^p}\le C_p g,\qquad
 \|\nabla(g^{-1}\Pi\operatorname{skew}L(e^{X_f})-X_f/g)\|_{L^p}
       \le C_p g .
$$

Here $\operatorname{skew}M=(M-M^*)/2$ and the real Lie coordinates
of the projection are understood. Indeed the chord Taylor remainder
in the force is cubic and the projected skew map is odd, while the
collar term has the preceding derivative bound. Use
$|h_f|\le C/N^2$, the linear tails, and the exponentially small
complement of the interior chart. By the variance inequality the
centered linear readings of either remainder cost $C_p g^2$ in
$L^p$. For detail, for $p=2^k$ apply the variance bound to the
$p/2$ power of the absolute centered reading and use Hölder to
bound its gradient term by
$C_p g^2\|F\|_p^{p-2}\|\nabla F\|_p^2$. Induction and the squared
coefficient sum give the claim. The same calculation bounds the
centered $Y$ readings by $C_p$.

For a remainder the mean is parallel constant in each plane.
Its total Euclidean norm is at most $C g |w|$. Differentiate
its unit linear readings along $th$. The explicit derivative costs
$C g|w|$ by the first bounds. The covariance with
$\langle h,\nabla V_g\rangle$ costs at most
$C g^2\cdot C |w|/g$ by the Hessian and variance bounds. The
mean starts at zero. For $Y$ the mean norm is $|w|/g$ exactly.
Thus restriction to the physical support costs at most
$C |w|/(g(aN)^2)$ in either reading. The estimates extend to
$|w|\le c_0N^2$ with polynomial factors in $1+|w|$, by the
same moment bounds with $|X_f|\le |X_f-h_f|+|w|/N^2$. The
tail beyond can absorb arbitrary powers of $a^{-1}$. These bounds
hold also on products by Hölder.

For a polynomial $F$ of finitely many such linear readings,
integration by parts in the exact direction $P_A b$ gives

$$
 \mathbb E_h[\langle b,Y\rangle F]=
 \frac{\langle b,h\rangle}g\,\mathbb E_h F+
 \mathbb E_h[\partial_{P_A b}^{Y}F]
 -\mathbb E_h[\langle P_A b,R(X)\rangle F].
$$

The last reading is centered by orthogonality to parallel constants
and is $O(g^2)$ in every fixed moment for bounded $w$. Recursion
gives the Gaussian rule, including nonidentical test positions,
with the same error bounds after summing harmonic sheets. In
particular the central part of the empirical $Y_p\cdot Y_q$ is
still $d_T\kappa\delta_{pq}$ by [planes.md](planes.md).

In the cover Fourier frame $P_A$ has symbol the range projection
of exterior multiplication by $(e^{it_\mu}-1)_\mu$, zero at the
zero mode. For smooth two-form tests $f$ with site coefficients
$a^2 f(ax)$, after the four-leaf averages the limit is the real
Gaussian curvature with covariance

$$
 \int_{\mathbb R^4}
 \widehat f(-p)^T
 \frac{(p\wedge)\,\iota_p}{|p|^2}\widehat k(p)
                   \frac{d^4p}{(2\pi)^4},
 \qquad \widehat f(p)=\int e^{-ipx}f(x)\,d^4x .
$$

Here $\iota_p$ contracts a form with the Euclidean vector $p$.
Use the color metric, the increasing plane basis and common
parallel transport back to the component frames of the anchors.
The mesh in physical momenta is $2\pi/(aN)$ with one of finitely
many shifts. Bounded projection norm, the trivial limit of the
clover averages at fixed physical momentum and summation by parts
in a largest coordinate give convergence first on annuli, then on
the whole space by the small ball volume and rapid tails.
Cutoffs at fixed cell faces are allowed by counting $L^2$
approximation with a boundary strip. Bounded piecewise smooth
joint tests use the Fourier expansion of [spectral.md](spectral.md)
separately on the finitely many cells. Compactly supported profiles
with nonzero projected Fourier transform have strictly positive
variance. This covariance is the same in every conditioning
except for the already retained component actions.

## Long intervals with local insertions

On the full [positive intermediate window](paths.md), strengthen
the single traversal estimate by choosing $\lceil\alpha^3\rceil$
bonds spaced by $\lceil\alpha^7\rceil$ on a private interval of
length at least $\lceil\alpha^{11}\rceil+2$. Use
$\lceil\alpha^3\rceil$ terms in both truncations there.
The largest loop length is below the separation. The trace
difference error is at most $C e^{-c\alpha^2}$ since
$m^2\ge\alpha^{-1/4}$. If half the bonds fail, choose an incident
witness at each failure, all distinct. The joint rough bound
absorbs the at most $12^{\lceil\alpha^3\rceil}$ choices.
The successful convolution contracts by
$C\alpha^{d/4}e^{-c\alpha^2}$. Therefore replacement by Haar
in the prescribed component costs $C e^{-c\alpha^2}$.
Exterior multipliers of polynomially bounded second moment are
allowed with decreased $c$ by Schwarz on the conditional error
bounded by two. This is negligible after any fixed power of
$a^{-1}$. The argument applies before summing local insertions,
by avoiding their finitely many balls. A local central field is
still an exterior reading when its face is not in the chosen run.

