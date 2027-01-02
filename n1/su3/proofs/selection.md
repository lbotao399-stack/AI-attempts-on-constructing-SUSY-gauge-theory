# One choice of the physical parameter with zero energy density

OpenAI Codex, 2027-01-01. This specifies the selection
in [vacuum §4](vacuum.md) before any of its subsequences
are used for common. We adapt
[the volume recursion §§5–7](../../research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md)
and [the order of choices](../../research/overlap_adjoint_20261205/overlap_full_action_selection_dec26.md).
Use [magnetic](magnetic.md), [scale](scale.md) and
[sign](sign.md). No infinite-volume limit of the periodic
twisted ensemble is involved.

## 1. Shifts

Work first at the constant ratio $L=3^k$. Fix $K$ so large
that $b K\log L-(2C_g+Z_L)>2$, $b=27/(4\pi^2)$.
Set $k'=kK$. For $x$ sufficiently large all increments
$\beta_K-\beta_0$ lie in $[1,C_1]$ by trajectory (5),
with $C_1<R_x/100$. Put
\[
 I=[0,R_x/8],\quad I'=[C_1,R_x/8],\quad
             \mathcal V_i=3^{4i},\qquad V_0=n_0^4\mathcal V_i .
\]
Select a sequence $N_j$ so for every $i$ and depth shift
$lK$, $l=0,1,\ldots$, the two compensated vacua at depth
$N_j+lK$ and each fixed-level $\beta_s$ converge locally
uniformly in the analytic disk of vacuum. Use its larger
compact subdisks for the zero-count bounds. Label the
limits by $[l]$. This is countable analytic compactness
before choosing $\delta$. At each real point with $D_i>0$
one may subsequently select the physical field limits
there. With the shift implicit define
\[
 H_i=M-V_0^{-1}\log D_i,\qquad r_i=D_i^P/D_i,\qquad
 u_i=-\mathcal V_i^{-1}\log r_i .
\]
The quotient extends analytically across any real zero
of $D_i$ by the ordering in magnetic §3. The latter
function $D_i$ is not identically zero by vacuum (4).
On $I$ we have $0\le r_i\le1$.

For $i\ge k'$ and $\delta\in I'$ solve
$\beta_K^{\rm small}(\delta')=x+\delta$ on the box
$i-k'$ with $K$ more steps. This has one solution
$\delta'\in[\delta-C_1,\delta-1]\subset I$, by the
increment and derivative bounds. The two bare lattices
and their gauge coefficients agree. Indeed compare as
in vacuum §3 on the common levels shifted by $K$. The
two centers differ by the sum of the first $K$ stationary
increments, uniformly bounded by screening. Take $x$
large so this is below $r_0/8$ in the radius notation
of trajectory, with adjacent radii over $K$ steps
within a factor two. The shifted solution therefore
lies in the larger problem's uniqueness disks, since
its deviation is bounded by $r_0/8+(r_{s+K}-r_0)/4$
before adding the center difference. The exact line
and wave germs match as there. The magnetic twists
are identical on this same microscopic lattice too.
The ratio of the *uncompensated* partition functions
is thus identical. The inverse functions $\delta'$
converge uniformly to a strictly increasing function
$F_i^{[l]}$ by trajectory (4) and analytic convergence.
Excluding the finitely many zeros of the two A limits
and then using continuity gives
\[
           r_i^{[l]}(\delta)=
          r_{i-k'}^{[l+1]}(F_i^{[l]}(\delta))\quad(\delta\in I').
                                                                    \tag{1}
\]
In the first $k'$ boxes magnetic §2 bounds $r_i$
below by $e^{-(M'+M)V_0}$. Therefore none of the $r_i$
is identically zero, by induction using (1). Away from
the finitely many zeros of $D_i r_i$, (6) of scale
determines a measurable function $e_i$ and
$u_i'=4\kappa_i e_i$, with $0<c\le\kappa_i\le C$.

## 2. Controlling small denominators

For some $\theta_0>0$,
\[
 \sup_{i,l}\int_I e^{\theta_0 H_i^{[l]}}\,d\delta<\infty,\qquad
 |e_i^{[l]}|\le C_\eta e^{\eta H_i^{[l]}}\quad(\eta>0) .           \tag{2}
\]
The second bound is asserted off the above finite set.
For the first, use vacuum §4 with $q$ zeros,
$q/V_0\le(M+A)/\log(3/2)$. Take $\theta_0 q/V_0\le1/2$.
After the Harnack bound the remaining product of the
inverse factors to this power is bounded by the mean
of $(2/|t-\Re a|)^{1/2}$ for those zeros, with value
one for the empty product. Each has bounded integral
in $t=\delta/R_x$.

For the second use only the first columns of dimensions
three and $7/2$, and only charged pairs and currents.
Represent the conserved direction by a unit vector of
the first prescription. The mixed derivative coefficient
$a_i>0$ in these units is fixed by its action on a mass
field in periodic §1 and identification, and $e_i$
is the negative unnormalized mean divided by $a_i$.

Take $\ell=3^{-m}/2$ for a large fixed $m$ and $s$
large enough that $\ell$ is a multiple of $a_s$ with
$a_s b_s\ll\ell$. Use cells of side $\ell$ on link
planes at $s$, so there are an even number in each
direction. The cell reflection estimate of jetlimits §3
applies after the cutoff limit. Indeed all present
singletons have zero scalar by charge or parity and
all profiles are separated within the word. Reflection
positivity holds for the physical words at the coarsest
planes by fixed §2, and at any common translate by
translation of the bare stencils and convergence on
smooth tests. Thus it holds at these finer planes.
The reflected filled array may be paired at $s$.
By vacuum (5) the only deficit cost there is
\[
       \exp\{(H_i+M+\log2)L^{-4s} V_s\}
\]
on the whole torus, giving $\exp(H_i(n_0\ell)^4)$
per cell up to fixed constants. Every other factor
of the filled bound costs $C_\ell$ per cell for a
fixed number of labels on fixed separated profiles
in a cell. In particular the unnormalized mean measured
by a fixed enclosing annulus and a current in this
cell is at most $C_\ell\exp(H_i(n_0\ell)^4)$.

Use also the scaled measurements of short_rank §3
and low §2 in this cell, at $q>s$, in first unit
coordinates. Their errors relative to free evaluations
on the fixed finite test list are at most
\[
         o_q(1)+C_\ell L^{-2q}\exp(H_i(n_0\ell)^4).                 \tag{3}
\]
Indeed repeat short §3 at stop $s$, on its subtracted
words using the within-cell scalar increments only
from levels at or above $s$. They are covariant at these
planes since the finer ratios are odd. The constants
of the recurrence may depend on $s,\ell$ and the finite
test list, with the fixed face distances decreased to
a fixed fraction of $\ell$. The remaining arrays at
$s$ carry $P_q^C L^{-14(q-s)/5}$ on each occupied cell,
and the omitted lower within-cell scalar sums cost
$C_\ell P_q^C L^{-29(q-s)/10}$. The filled estimate just
proved restores the stated deficit. All free-window
errors of fixed §2 tend to zero uniformly, since the
finer contour, aperture and initial displacement ranges
are common. This proves (3).

Take the first $q$ beyond the fixed onset making the
second term smaller than a fixed small tolerance,
so $L^{2q}\le C_\ell\exp(H_i(n_0\ell)^4)$. The free
divergence test and mixed pair measurement are nonzero
in their respective detecting components. At this
tolerance they force the $S$ fraction at least $1/2$
and $a_i$ at least a fixed positive multiple of
the squared size of the scaled current coefficients.
Here divide the two shells by that size **before**
applying (3). The comparison of the derivative uses
a unit mass input so its own scale cancels. By columns
(2) and its inverse estimates the current coefficients
in units $a_q^{1/2}$ have norm at least $cL^{-.02q}$,
including the nonzero fixed physical scale and conversion
by $t_q,h$ which costs only $P_q^C$. This follows from
$2^q\le L^{.01q}$ and $P_q^C\le C L^{.01q}$ after delay.
Thus $a_i^{-1}\le C_\ell\exp(.02H_i(n_0\ell)^4)$.
Choose $2(n_0\ell)^4<\eta$. This proves (2). In particular
every fixed finite $L^p(I)$ norm of $e_i^{[l]}$ is
uniformly bounded. A real zero of $r_i$ would give a
nonintegrable logarithmic derivative, impossible by
(2) and scale (6). Hence $r_i>0$ throughout $I$ and
$u_i$ is absolutely continuous.

## 3. A uniform sign in the limit

For each $H<\infty$,
\[
 \sup_{l,\delta:\ H_i^{[l]}\le H}(e_i^{[l]})^-\to0
                              \quad(i\to\infty) .                  \tag{4}
\]
Here $e^-=\max(0,-e)$. To prove this take any sequence
of such boxes and parameters. Each box can use its
own additional field subsequence of periodic §1.
We describe the compactness needed for sign §1
using only the first fields across different boxes.
This avoids assuming a common congruence of the
shifted depths for different $l$.

First the unit conserved directions, their means
in the shell test and their derivative coefficients
have convergent subsequences, with $a_i$ bounded
away from zero. For the upper bound on $a_i$ use
the same test as in §2 with a fixed sufficiently large
$q$ for this $H$, and the complementary upper bound
on the fixed finite inverse product. All separated
products of the centered first fields through weight
four have the bounds of fixed §2 on the band with
this $H$. Take limits on countable tests, half Grams,
matrices and planes. Their compact-test estimates
extend the limits and their translation, reflection
and conservation laws. This selection uses only the
cutoff limits of the individual boxes.

For precision about the stress field, at each box
transfer the normalized $\Theta$ to the first quotient
by identification, choosing centered representatives.
The comparison in sign §1 is uniform on these boxes
at every sufficiently large $q$. Indeed fixed §2 and
short §3 have the same constants for bounded $H$.
A fixed free detecting Gram in the scaled coordinates
on a complement has a common positive lower bound
there. Its size is the whole quotient dimension by
identification at that box. The scaled null plane
converges uniformly to the free one as $q$ increases.
Otherwise take a sequence of such planes and unit
vectors with limiting non-null free component and
use the detecting tests of short_rank §1, contradicting
the uniform estimates. One may take the Gram tests
at separation in a lifted chart. The matrix on
the fixed complement is thus uniformly invertible.
The normalized currents in these coordinates have
bounded size by (3) at all sufficiently large $q$
and the mixed derivative identity. Inverting the
detecting matrix on their mixed shell and removing
the two independent curls gives a uniform upper bound
on the scaled centered stress class, exactly as in
sign §1. At one such fixed $q$ the first change back
to physical coordinates is bounded uniformly by the
finite product estimates. This supplies bounded actual
representatives and a further converging subsequence.
The equalities of centered evaluations, with subtraction
of singleton means, hold for every separated product
by identification (4). In particular a shell using
the centered tensor on a current equals its derivative
also in the presence of finitely many exterior centered
tensor shells, since the possible number vanishes by
parity.

Now the Fourier calculation of sign §1 applies to the
limit, using at each $q$ the just proved uniform scaled
bounds. Inversion, the flux number and positivity on
all positive-time translates pass directly on the
separated probes. Sign (2) makes the limiting energy
nonnegative. A sequence failing (4) would therefore
contradict convergence of the two fixed-annulus
measurements. This proof requires no rotational
covariance of a finite box beyond the signed symmetries.

## 4. Recursion and the common choice

By (2), Cauchy–Schwarz and (4),
\[
 E_i=\sup_l\int_I(e_i^{[l]})^-\,d\delta\to0.
\]
Indeed the part above a fixed deficit $H$ costs at most
$C e^{-\theta_0 H/2}$, and for the rest take the limit
at fixed $H$ first. Let $U_i=\sup_l\sup_{I'}u_i^{[l]}$.
For $i<k'$ this is bounded by $(M+M')n_0^4$.
By (1) and $F_i^{[l]}(\delta)\le\delta$,
\[
 U_i\le L^{-4K}(U_{i-k'}+C E_{i-k'}).
\]
Indeed integrate $u'=4\kappa_i e_i$ from the shifted
value to $\delta$ in the smaller box. The contraction
on each residue class gives $U_i\to0$. Integrating
the same derivative over $I'$ and using both positive
bounds on $\kappa_i$ gives
\[
             \sup_l\int_{I'}|e_i^{[l]}|\,d\delta
                               \le C(U_i+E_i)\longrightarrow0 .
\]

Choose increasing $i_j$ along which the integrals for
$l=0$ are below $2^{-j}$. Almost everywhere on $I'$
the energies on this sequence tend to zero and the
deficits have finite lower limit, the latter by Fatou
and (2). Intersect with vacuum §4 and conditioning
at $t=\delta/R_x$, excluding all vacuum zeros and
all exceptional Ward targets. Fix one interior
$\delta$ there and $x_*=x+\delta$ once and for all.
Choose a subsequence of these periods with bounded
deficits. Keep initially the **unshifted** analytic
depth sequence $N_j$ simultaneously for these periods.
Only now apply common §1, including the additional
delays for the desired products. At fixed period all
further subsequences have the same energy by scale
(6). Take all cutoff limits before the final period
subsequence. The transfer through identification on
a fixed small annulus and convergence on the same
finite probes give, in the chosen four-space limit,
\[
               e=0,\qquad
           \omega(\bar Q_a J_{\mu\alpha}(g))=
                    \omega(Q_\alpha\bar J_{\mu a}(g))=0 .           \tag{5}
\]
Indeed in the common family the first unit direction
limits are the unique conserved line of identification,
and (3) ensures convergence to its nonzero normalization
by testing the mixed derivative on the masses. The
ratio of the two measurements is independent of that
unit choice. The analytic displacement and this period
sequence are part of the construction. The claim is
not for all thermodynamic sequences or for a new
gauge fit along a positive sea sequence.

In particular all numbers in the low multiplet actions
vanish. For $\bar Q\bar\Lambda$ and $Q\Lambda$ project
the two mixed tensor identities on their spin-antisymmetric
parts as in tensor §3. The additional scalar means are
multiplied by $r,\bar r$ respectively and are zero by
(5) and scale §3. The other odd variations have zero
means by parity, inversion or charge. Derivatives
give zero on the constant means. The translation action
on $R$ has no number by the same equations. On the
remaining components there is no invariant number of
the appropriate parity, charge and inversion. The same
holds for the intrinsic angular action on this multiplet
by (2) of shells starting from the bilinears, whose
only neutral member is inversion odd. Thus the local
actions of low through shells on the separated current
multiplet hold as equalities of numbers. An enclosing
surface around an arbitrary completed product still
requires an estimate at infinity.
