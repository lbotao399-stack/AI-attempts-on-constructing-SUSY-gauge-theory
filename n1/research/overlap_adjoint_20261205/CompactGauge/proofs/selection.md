# Selection on the simple reference and the full compact sum

## Equal bare integrals at shifted arguments

Use the initial ratio $R_*=3^k$ of
[the analytic estimate](vacuum.md). First choose
an integer $K$ so that
$$
 b K\log R_*-C_*>2
$$
on every simple orbit. Here $b=3\mathcal C/(8\pi^2)$
and $C_*$ bounds the two fixed-index endpoints
of [the stationary telescope](history.md) and
the geometric sum of spin errors. This constant
does not grow with $K$ or with a finer history.
All $K$ steps used for this increment are added
initial steps. Take $x$ after $K$, large enough
for $K d_0<1$ with $d_0$ the step tolerance and
for [the periodic chart](periodic.md). Write
$k'=kK$, $\mathcal V_i=D_0^4=3^{4i}$ and
$V_0=n_0^4\mathcal V_i$. The increment
$\beta_K-\beta_0$ lies in $[1,C_1]$ with
$C_1<R_x/100$ uniformly over the small boxes
with these extra steps, by the fitted step bound.
Use the intervals
$$
            I=[0,R_x/8],\qquad I'=[C_1,R_x/8].
$$
Take the same initial $x$, schedule and real
displacement $\delta\in I$ for the finitely many
orbits. The slopes and the resulting fitted
coefficients are their own.

Choose a common depth sequence $N_j$ for which
all fixed-level coefficients and the compensated
A and P vacua converge analytically on compact
subdisks for every side $i$ at depth $N_j+p$,
with $p=0,K,2K,\ldots$ extra steps. Use also the
analytic choice for the full group below at $p=0$.
Use superscripts $[p]$ for these limits.
Let $D_i,D_i^P$ denote the two compensated simple
vacua, suppressing this superscript when unneeded.
The A function is nonzero as a function and
$$
 H_i^{[p]}=M-V_0^{-1}\log D_i^{[p]}\ge0,\qquad
 \sup_{i,p}\int_I \exp(\lambda H_i^{[p]})\,d\delta<\infty           \tag{1}
$$
by [the disk bound](vacuum.md) for some $\lambda>0$.
Take the largest upper constant $M$ and smallest
exponent for the finitely many types. The real
quotient $r_i=D_i^P/D_i$ extends analytically
at A zeros and lies in $[0,1]$ by
[the empty ordering](periodic.md).

For $i\ge k'$ and $\delta\in I'$ solve
$\beta_K^{\rm small}(\delta')=x+\delta$ on side
$i-k'$ at depth $N_j+p+K$. By the two increment
bounds and $398/399\le\partial_{\delta'}\beta_K
\le400/399$, there is one
$\delta'\in[\delta-C_1,\delta-1]\subset I$.
The lattices agree from this level on, with
$n'_{s+K}=n_s$, all filters and weights paired.
The argument for [one added step](vacuum.md)
applies directly to the $K$-step suffix. The
centers differ by a uniformly bounded initial
sum, made smaller than $r_0/8$ in the trial radii
of [the fit](fit.md). The paired radii have ratio
between $1/2$ and two by increasing $x$.
The shifted fit lies in the uniqueness disks,
since its displacement before the center change
is at most $r_0/8+(r'_{s+K}-r_0)/4$.
The actual probability transitions, columns
and local line readings coincide. Thus the two
bare coefficients coincide. Both the ordinary
A integral and the ordinary P integral are
identical in the two calculations. The change of
argument converges to a strictly increasing
$F_i^{[p]}$ by the derivative bounds and analytic
convergence. On the complement of the finite
real zeros of both A limits, then by continuity,
$$
 r_i^{[p]}(\delta)
      =r_{i-k'}^{[p+K]}(F_i^{[p]}(\delta)),\qquad \delta\in I'.   \tag{2}
$$
For $0\le i<k'$ we have
$r_i^{[p]}\ge\exp(-(M+M')V_0)$ by the periodic
chart. Thus none of these analytic ratios is
identically zero by induction using (2).

## Cost at a small denominator

Off the finite zero set, (8) of
[the trace calculation](trace.md) determines
$e_i$ by the ratio independently of field limits.
For every $\eta>0$ we claim
$$
                |e_i^{[p]}|\le C_\eta e^{\eta H_i^{[p]}}.         \tag{3}
$$
We give details since fixed-volume analyticity
alone would not imply integrability of this
logarithmic derivative.

Write $c$ for the mixed derivative coefficient
of the unit reference current $J^0$ in
[the current determination](line.md). At
$\ell=3^{-m}/2$ fix smooth profiles for one
current and a disjoint enclosing annulus within
a cell. Prescribe integral one for the inner
measurement. Put $h=(n_0\ell)^4 H_i^{[p]}$.
The absolute value of its unnormalized flux
coefficient is at most $C_\ell e^h$ by
[the terminal estimates](all_scales.md).
To estimate $c$ choose the first $q$ past the
fixed onset of the finite detecting tests for
which $C_\ell H_q^{-2} e^h$ is below a fixed
small tolerance, with $H_q=M_{0,q}$ here.
By (3) there this suffices for the scaled
divergence and mixed bracket tests, since
$P_q^C H_q^{-4/5}$ is bounded. The onset is
uniform in the extra stretch. It can include
the error of the free window and the positions
of all these tests within a cell. The tests
involve only mass and current-type fields
and their derivatives, with zero singleton
scalars. Divide by the scaled current size
before testing. The nonzero divergence of $T$
forces the $S$ fraction to be at least $1/2$,
and the two-annulus test on the mass sum gives
$c$ at least a fixed positive multiple of the
squared scaled size, by continuity at the free
test of value $8l$.

For this unit vector that size is at least
$C^{-1} H_q^{-.02}$. Indeed for $7/2$ no lower
odd weight occurs. Both the inverse and its
reciprocal, after removing $H_q^{-1/2}$ from the
inverse, cost at most $C H_q^{.01}$ by the
factored matrix in [the columns](columns.md).
For the forward bound use the same chosen
ratio against $\|H_w\|+1$ there. The conversion
by $h_q,t_q\sqrt{\beta_q}$ costs $P_q^C$
and fits another $.01$. The minimal choice of
$q$ and $L_q\le C H_{q-1}^{1/10}$ give
$H_q\le C_\ell e^{.55h}$, including the case
of the fixed onset. Hence
$c^{-1}\le C_\ell e^{.022h}$.
Division of the flux by $c$ proves (3) on
choosing $2(n_0\ell)^4<\eta$. In particular
all fixed finite integral powers are uniformly
bounded by (1). This estimate uses neither a
uniform positive lower bound on $D_i$ nor a
nonzero P flux.

A real zero of $r_i$ would make its logarithmic
derivative nonintegrable on an adjacent one-sided
interval. Equations (3) and (8) of
[the trace proof](trace.md) exclude this, also
at a common zero of the two compensated vacua.
Thus $r_i>0$ on $I$. Put
$u_i=-\mathcal V_i^{-1}\log r_i$. Then
$$
 u_i\ge0,\qquad u_i'=4\kappa_i e_i,\qquad
      0<c_*\le\kappa_i\le C_*
                                                                    \tag{4}
$$
off the finite exceptional set. The function
$u_i$ is absolutely continuous on $I$.

## Iteration in the side

For a real number $z$ put $z^-=\max(0,-z)$.
By [the uniform limiting sign](balance.md),
(1), (3) and Cauchy–Schwarz,
$$
 E_i=\sup_p\int_I(e_i^{[p]})^-\,d\delta\longrightarrow0 .
$$
Indeed the integral above a fixed deficit $H$
is at most $C e^{-\lambda H/2}$ and the remainder
goes to zero for fixed $H$. Put
$U_i=\sup_p\sup_{I'}u_i^{[p]}$, finite for $i<k'$
by the chart. Equations (2) and (4) give
$$
 U_i\le R_*^{-4K}(U_{i-k'}+4C_* E_{i-k'}).
$$
Here integrate (4) in the smaller box from
$F_i^{[p]}(\delta)$ to $\delta$, bounding the
negative part on all of $I$. The geometric
convolution on each residue class goes to zero.
Thus $U_i\to0$. Integrating (4) on $I'$ and
using the two bounds on $\kappa_i$ yields
$$
          \sup_p\int_{I'}|e_i^{[p]}|\,d\delta
                     \le C(U_i+E_i)\longrightarrow0.               \tag{5}
$$
This is the [volume recursion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/selection.md)
with a common variable schedule and periodic
links. So far only the simply connected reference
has been selected.

## Pressure of the internal bundle sum

It remains to choose the same displacement on the
**physical** law. Use $p=0$ and vary $\delta$
along the common diagonal. Denote the component
orbits of simple ideals by $\mathcal O$. For
an orbit put $m_{\mathcal O}=|\mathcal O|$,
and write $e_{A,\mathcal O,i}$ for the one-copy
energy just calculated. For the physical expectation
put $e_{G,\mathcal O,i}$ equal to the energy of
the summed current on the orbit as in
[the balance estimate](balance.md).
For $V$ microscopic sites and the fixed finite
groups of [the count](count.md) consider
$$
 B_{i,N}(\delta)=
 \frac{I_G(1)}
 {|F|^{-3V-1}|\Gamma|^{3V-3}
       I^T_{1,1}(1)\prod_{\substack{\mathcal O\\\mathrm{simple\ orbits}}}
               \mathcal Z_{A,\mathcal O}^{m_{\mathcal O}}}.
$$
These quantities use all classes. The central factor
is independent of $\delta$. For every fixed side,
multiply numerator and denominator after cancellation
of the counting and toral constants by the common
compensating exponential from
[the normalized pressure](normalized.md).
The compensated numerator is analytic and bounded
on compact subdisks uniformly in $N$. Indeed the
[winding bound](sectors.md) uses the absolute
complex step sums and a finite integrated terminal
bound at the fixed side. The remaining central
ratios are independent of this variable and
bounded by [the affine sheet estimate](toral.md).
This proves the asserted simultaneous analytic
selection. Wherever the A functions are nonzero
the ratios therefore converge locally analytically
to $B_i$. On the real interval,
$$
                 1\le B_i\le C_G
$$
by [the empty cuts and the trivial class](normalized.md).
The meromorphic quotient has removable singularities
at the common real zeros by this bound. In particular
its real logarithm is absolutely continuous on $I$
with oscillation at most $\log C_G$.

Apply (5)–(7) of [the trace proof](trace.md) on
each simple orbit to the derivative of this ratio
at a fixed displacement off the A zeros. Each
singleton number cancels in the difference from
the reference. The unprojected rows apply to every
kernel correction and the remainder has the same
scalar prescription on the full sum. In a chart
the mixed action summed over the orbit has mean
$-e_{G,\mathcal O,i}t^\mu$. Its numerical part
with the A-centered representatives is
$-m_{\mathcal O}e_{A,\mathcal O,i}t^\mu$.
Indeed the one-label identity,
including its number, transfers by
[the incidence calculation](reduction.md),
and the other-copy actions vanish by the
product reference. Both curls have zero mean
on constant tests. Summing over a partition of
unity on the torus gives
$$
 \omega_G(\theta_{\mathcal O}(1))
  =4\mathcal V_i(m_{\mathcal O}e_{A,\mathcal O,i}
                            -e_{G,\mathcal O,i})
$$
with the orbit sum of the A-centered traces.
Since the bare Wilson insertion has coefficient
$-\kappa_{\mathcal O,i}$, we obtain
$$
 \frac{\partial_\delta\log B_i}{4\mathcal V_i}
     =\sum_{\substack{\mathcal O\\\mathrm{simple\ orbits}}}
       \kappa_{\mathcal O,i}
         (e_{G,\mathcal O,i}-m_{\mathcal O}e_{A,\mathcal O,i}).     \tag{6}
$$
In particular the weighted sum of the physical
energies is an actual measurable function of the
diagonal parameter. There is no need for a
measurable choice of individual field subsequences.

For clarity set
$H=\sum_{\mathcal O}m_{\mathcal O}H_{i,\mathcal O}^{[0]}$
over simple orbits. This sum still has a uniform
positive exponential moment by (1) and Hölder.
On every allowed choice of the field limits,
$$
              |e_{G,\mathcal O,i}|\le C_\eta e^{\eta H}.          \tag{7}
$$
In fact the normalization of each A current obeys
the estimate for $c^{-1}$ in (3). Use the same
small-cell construction on its orbit **sum** for
the unit-coefficient annular measurement. The
finite-side limiting Gram is positive by
[the full half comparison](positive_limit.md)
and may be translated to the fine cell planes by
[the scalar translation rule](translations.md).
Every reflected copy is a separated even word,
invariant under the component action. The physical
empty word is one. Iterated Cauchy–Schwarz on
these planes therefore gives the cell root of
the bound for the filled array, by the
[occupancy argument](radius.md). To bound that
array use the unshifted
[fixed-profile estimate](tiled_jets.md) at stop
$s_0$ with margins and separations fixed in
$\ell$ units. For a terminal support crossing
a seam take the entire cluster in one lift.
Above the fixed onset the traversal still uses
the base distance. Include every winding error
there. Below the onset there are finitely many
steps depending on $\ell$. The unmarked A division
for this filled bound costs $\exp(V_0 H)$ times
a constant to the power $V_{s_0}$. The finite
number of returns and their central factors
cost only $C_G$ and the extra divisor $B_i$ is
at least one. Taking the cell root gives
$C_\ell\exp((n_0\ell)^4 H)$. Combining with the
A normalization proves (7) for arbitrarily small
$\eta$. No twisted positivity was assumed.

Let $Y_i$ be the weighted sum of physical energies
in (6). On $H\le H_*$ its negative part is bounded
by a number tending uniformly to zero by
[the limiting sign](balance.md). On the complement
its integral is bounded by $C e^{-\lambda' H_*}$
for some $\lambda'>0$ by (7). Hence
$\int_{I'}Y_i^-\,d\delta\to0$. Equations (5)–(6)
and the bound on $\log B_i$ give
$$
 \int_{I'}|Y_i|\,d\delta\le
       2\int_{I'}Y_i^-\,d\delta+
       \frac{\log C_G}{4\mathcal V_i}
       +C\sum_{\substack{\mathcal O\\\mathrm{simple\ orbits}}}
                    \int_{I'}|e_{A,\mathcal O,i}|\,d\delta
                 \longrightarrow0 .                              \tag{8}
$$
For an empty set of simple orbits take $Y_i=0$.

## Common sequence and all low means

Choose increasing $i_j$ so the integrals in
(5) for the original schedule and (8) sum over
$j$. On a full-measure subset of $I'$ they give
pointwise convergence to zero. By (1) and Fatou
the lower limit of $H$ is finite almost everywhere
along this same sequence. Exclude all A zeros
and intersect with the other full-measure choices
of the construction before fixing $\delta$.
Take a subsequence of the chosen periods with
bounded $H$. Every $\kappa_{\mathcal O,i}$ has
a common positive lower bound. Since the negative
parts of all the physical energies tend uniformly
to zero there, (6)–(8) force **each**
$e_{G,\mathcal O,i}$ to tend to zero, for every
subsequent choice. Use the common depth subsequence,
then the period subsequence of
[the joint limits](source_limit.md). The finite
A annular detections and bounded representatives
of [the sign proof](balance.md) identify the
limits with the normalized physical currents.
The sign of a unit vector may be reselected on
each line since the mixed coefficients are unchanged.
In particular the four-space action of each mixed
current on its mirror has zero mean in both the
reference and the physical law.

For an orbit the expectation of an individual
summand after common frame averaging is that
of the sum divided by its size. Thus in the
low actions the possible scalar parts of
$\bar Q\bar\Lambda$ and $Q\Lambda$ vanish by
projecting the corresponding mixed actions on
their alternating spin components as in
[the tensor identity](multiplet.md).
The two coefficients are nonzero by
[the measured trace](trace.md) on A. More
explicitly the alternating component of $J$
is $r\epsilon\bar\Lambda$, and the contraction
after the opposite variation gives $r$ times
the alternating part of $\bar Q\bar\Lambda$.
The mirror uses $\bar r$. A variation on
a current of its own chirality has incompatible
inversion with a constant. The opposite variation
on $\Lambda$ gives a vector, and the remaining
odd outputs have zero mean by parity. In the
tensor actions on the low fields even a numerical
translation term on the axial vector is excluded
by reflection, since the axial and ordinary
vectors have opposite axis parity. For the
angular action a scalar input has no invariant
two-form, a vector has incompatible inversion,
and a symmetric tensor has no intertwiner to
an alternating tensor under signed permutations.
Covariance of the variation on the tensor itself
also follows by varying the two mixed identities
and the two improvements. For a free central
summand the same zero means follow from the
ordinary differentiated free kernels after the
period limit. They have no mixed contraction
with a distinct summand. A finite group has
no such current.

These conclusions concern the low current
multiplet. An enclosing charge on a general
completed word still requires the estimates
at large distance.
