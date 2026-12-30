# A spectral response estimate above the clipping height

Use WR = conditioned_weak_response_concentration
`b70d138cc8388abcc1c2ef87309e2c3b9f4bdf36` and its inputs
KC = conditioned_kernel_curvature_concentration
`48d02c84725342207a30d78d77b8f49d644c28cc` and
CF = conditioned_first_defect
`c58ea1dab5f8e20f96645ed08d7d4223796eb34f`.
Use WR/README's actual first node, protected event, fixed
removals, binary background, four AP shifts and physical side.

This test is for $K_0$ itself. Neither trial vectors of
WR/coarse nor eigenvectors of $K_0$ necessarily belong to the
original soft spectrum. We control simultaneous transitions from
the entire input band through $\delta=N^{-97/100}$ to the entire
output band through $\delta$. This includes transitions between
two **hard** singular directions of the physical clip, and does
not assume any separation of the two bands. We keep the much
smaller floor $t=N^{-r/2+o(1)}$ in the measure. Lifting the
harmonic mean gives an additional positive test whose total cost
in the joint trace is bounded. What is left still needs control.

## The two bands and the probability estimate

Let $F=D|_M$ take the opposite chirality into the full spin
space as in WR. Use complex multiplicities for determinants,
and quaternionic dimensions and half the complex trace for
the final positive tests. Put
$$
 N_t=\max(|F|,t),\quad w=\det N_t,\quad
 P_\delta=\mathbf1_{[0,\delta]}(|F|),\qquad
 Q_\delta=\mathbf1_{[0,\delta]}(|F^*|).
$$
Thus $w$ is the original divided Majorana density. The left
cut includes the full cokernel. For all links with tails in
the original ball $B_R(z)$ and three orthonormal right Lie
axes, stack the derivatives into a direct sum.
$$
 B_z=\big(a_{z,e} Q_\delta (\partial_{ei} F)\big)_{e,i}.
                                                                    \tag{D1}
$$
Use weights in $[0,1]$ as specified below. These weights are
for this test only. In particular no change is made to the
given $F_0$, $K$ or $K_0$ of WR.

Take $(p,l)=(3,2)$ for $h=0$ and $(8,5)$ for $h=1$, and
$k=(p-1)(l-1)$, respectively $2,28$. Write $L=1+\log N$.
For some fixed $C$ and $u=N^{-1/50}$,
$$
 \Pr_m\!\left\{\sup_z s^{\mathbb H}_{k+1}(B_z P_\delta)
                              > C L^C u\right\}
 \le
 \begin{cases}
 N^{-3/5+o(1)} & h=0,\\
 N^{-1/5+o(1)} & h=1 .
 \end{cases}                                                       \tag{D2}
$$
The estimate holds simultaneously for admissible choices.
There is no a priori restriction on the number of singular
heights between $t$ and $\delta$.

For masks $J$ of at most $p$ links in that ball, let $k_J$ be
the restricted-density certificate of WR/probes (W3), including
the event indicator, with derivative orders from zero through
$2l$ instead of eight. Use the same product charts, degree
$\lceil L^3\rceil$ and maximum over covering half cubes. Require
$$
                 \min_{e\in J} a_{z,e}\le k_J                         \tag{D3}
$$
on each nonempty mask. Taking the minimum of incident certificates
works and is positive almost surely at fixed cutoff by the same
polynomial norm argument. This has no claimed uniform lower
bound. Alternatively use unit weight at every link whose incident
corrected faces have angular slack $\ge\beta^{-A}$ inside the
positive convolution support for fixed $A>0$, zero elsewhere.
In that version multiply the probability bound by
$Q_{\mathcal A^*}(t)/Q_{\mathcal A}(t)$, with the notation and
estimate of KC/transfer (T7). In particular (D2) as stated holds
without removals, or for its specified PI removals when
$Q_{\mathcal A}(t)/Q_{\mathcal I}(t)\ge N^{-51/100}$.
No overall probability of slack is assumed.

## Keeping the true hard columns

Here is the local determinant calculation that supplies (D2).
Fix a mask and a field at a point of a chart half cube and
freeze the frames. Write $H=\mathbf1_{(t,1]}(|F|)$,
$m_h=\operatorname{rank}_{\mathbb C}H$, $H_b=HP_\delta$ and
$U=FN_t^{-1}|_H$, an isometry. The output band is the
orthogonal direct sum of $UH_b$ and $\mathcal R=(UH)^\perp$,
using projection symbols also for spaces. For real velocities
$v$ in the mask variables put
$$
 T(v)=Q_\delta(\partial_v F)N_t^{-1}P_\delta.
$$
For $a=1$, $2$ or $2l$ consider an $a$ by $a$ determinant
of $T(v)$ between unit input and output frames. We show that,
up to a fixed factor, its absolute value is bounded by the
largest absolute degree-$a$ ray coefficient of the following
family of scalar functions. Each function $Z$ of the varying
field $Y'$ satisfies
$$
    |Z(Y')|\le C_a(\delta/t)^a w(Y')                               \tag{D4}
$$
on the real chart, and the ray coefficient is taken after
division by $w(Y)$ for the **base** field $Y$. For $a=1$ this
is a first directional derivative. The family of tests for all
directions at the point is allowed.

**Reduction to nested hard frames.** Expand the determinant
multilinearly by decomposing inputs into $H_b$ and $1-H$,
outputs into $UH_b$ and $\mathcal R$. Reorder each group
with its hard vectors first. In a term with $q$ hard inputs
and $q'$ hard outputs identify the latter with vectors of
$H_b$ by $U$. For each of the first $\min(q,q')$ pairs use
complex polarization of the determinant as a sesquilinear
function of that row and column, holding everything else fixed.
Explicitly a form $B(y,x)$ conjugate-linear in the first
variable is the average of $\bar\omega B(y+\omega x,y+\omega x)$
over the four fourth roots $\omega$ of one. This does not
require Hermitian symmetry. We are left with terms in which
all hard vectors together span a space $E\subset H_b$ of
dimension $j\le\max(q,q')\le a$. Vector lengths are at
most two. No assumption on relative singular frames is used.
Without polarization the cost could involve twice as many
hard directions.

**Frozen minor.** Write $A,C$ for these ordered columns and
output vectors, and let $V$ be an orthonormal frame of
$H\ominus E$. With $F'=F(Y')$, take
$$
 Z(Y')=w(Y)\det\left(
       [UV,C]^* [F' N_t^{-1}V,\ (F'-F)N_t^{-1}A]\right).           \tag{D5}
$$
Here $N_t$ is frozen at $Y$. The top left block at the base
is identity, the off-diagonal blocks vanish and the last
$a$ columns vanish. Hence its degree-$a$ coefficient along
$Y\exp(sv)$, divided by $w(Y)$, is exactly
$\det(C^* T(v) A)$. This works also when a column belongs to
the nonzero spectrum strictly between $t$ and $\delta$.
Using a fixed scalar subtraction of size $t$ on those
columns would not in general give this identity.

To prove (D4), expand each final column as the varying part
and the negative constant. All constants have norm at most
two since $FN_t^{-1}$ is a contraction. Suppose $b$ hard and
$c$ soft added columns are kept as varying. The number of
varying columns is $d'=m_h-j+b+c$. If dependent the term
vanishes. Otherwise $b\le j$ and $d'\le d=6V$. The volume
of their input columns before $F'$ is bounded by
$$
 C_a (\det N_t|_H)^{-1}\,\delta^{j-b}\, t^{-c}.
$$
Indeed on $H$ they occupy $H\ominus E$ and $b$ additional
directions in $E$. Pass to orthonormal frames at cost at
most $2^a$ by column volumes. On any codimension $j-b$
space in $H$ with complement in $E$, the volume of $N_t^{-1}$
equals $(\det N_t|_H)^{-1}$ times the volume of $N_t$ on the
orthogonal complement. This follows by the complementary
principal minor formula for $N_t^{-2}$, or a block Schur
complement. Each complement direction costs at most $\delta$.
On $1-H$ the inverse is $t^{-1}$. These input spaces remain
orthogonal to each other.

Now use the product of the largest $d'$ singular values of
$F'$, at most $w(Y')t^{-(d-d')}$. Output frames and constant
columns cost $C_a$ by the volume inequality since $UV$ is
orthonormal. As $w(Y)=(\det N_t|_H)t^{d-m_h}$ the resulting
extra factor is just
$$
                \delta^{j-b} t^{d'-m_h-c}
                         =(\delta/t)^{j-b}\le(\delta/t)^a .
$$
This proves (D4), including empty blocks. In particular the
loss depends on the number of **tested** slots, not the
total rank of the wider band.

## The conditional probability gain

Write $g=t u/\delta^2=N^{194/100-r/2-1/50+o(1)}$, which tends
to infinity in both parities. On the mask consider the following
two alternatives, using $T$ above and **unweighted** velocities.

1. The mask has at most $p$ links. On some real $p$-plane
   $\|T(v)\|\ge (u/\delta)|v|$ throughout, and
   $k_J\sup_{|v|=1}\|T(v)\|\ge u/\delta$.
2. The mask is one link. For some unit direction its first
   $l$ quaternion singular values have product $D_l$ satisfying
   $k_J D_l^2\ge (u/\delta)^{2l}$.

The conditional probability of each event given the other
links in the native law $P_{\mathcal A}$ is at most
$$
                L^{O(1)}g^{-p'-a},                                \tag{D6}
$$
where $(p',a)=(p,2)$ or $(1,2l)$, respectively. To see
the determinant cost in the first event, take a quaternion
singular line at the largest response and its matching output
line, i.e. two complex columns on each side. In the second
event use the first $l$ such lines in its witnessing direction.
Apply the reduction above with this $a$. The factor $k_J$
times the absolute degree-$a$ coefficient for some (D5)
is at least $c w(Y)(u/\delta)^a$ since $k_J\le1$.
In both events some real $p'$-plane also has the first
expansion bound, using $D_l\ge(u/\delta)^l$ in the second
case. For this purpose use (D5) separately with $a=1$,
norming each velocity by unit complex vectors.

Here are details of the polynomial argument. Use the finite
cover of charts of WR/probes §2, the actual restricted gauge
density $f$ including the chart Jacobian, and normalized cube
Lebesgue measure. The hard column subtraction above is
holomorphic with frames and all base factors fixed. Throughout
the common complex polydisk of radius three,
$$
 |Z|\le e^{C L^2} w(Y).
$$
Indeed in the expansion proving (D4) the product bound for
$F'$ still holds with $w(Y')$ replaced by $e^{C L^2} w(Y)$.
The singular values of $F'-F$ are bounded by $C e^{-ci}$
in decreasing order by the sign approximation on a fixed
number of links as in WR (W7). The exterior norms of
$F' N_t^{-1}$ cost at most $\prod_i(1+C e^{-ci}/t)$.
The factor $(\delta/t)^a$ costs only $e^{O(L)}$. The real
cube has $w$-ratios at most $e^{C L^2}$ in either direction,
as in WR. Use the same degree $\lceil L^3\rceil$ Taylor
approximation to real components through derivative order
$2l\le10$ at error $e^{-cL^3}w(Y)$. Directional ray
coefficients in right Lie coordinates are controlled by
the chart derivative seminorm from (D3) by the chain rule
and finite-dimensional polarization. Thus at a responding
point in a chart attaining $k_J$, applying that certificate
to the degree-$a$ witness gives
$$
           w(Y) f(Y)\le C g^{-a}\int_{\rm cube} w f .
$$
Indeed the numerator in the certificate after multiplication
by $f(Y)$ costs at most $C(\delta/t)^a\int w f$ by (D4),
plus the exponentially accurate polynomial error times
$w(Y) f(Y)$. Absorb this error as in WR (W7).

For the volume, within a dyadic bin $W/2<w\le W$ of the
responding set in the chart, all the $a=1$ approximants
based on that set have supremum at most $C W\delta/t$ there.
At a responding point every unit velocity of a real $p'$-plane
has some such test with derivative at least $cW u/\delta$ in
absolute value. The passage between the right Lie and chart
velocities has bounded distortion. Apply CF/response §4
to the normalized approximants. On bins of positive volume
a maximal determinant basis of the polynomial space in its
supremum norm there has gradient matrix with $p'$th singular
value at least $g/L^{O(1)}$. Indeed the normalized tests
have bounded coordinates by the replacement rule for a maximal
basis. Cauchy–Binet bounds the sum of absolute $p'$-minors
from below by $(g/L^{O(1)})^{p'}$. Each such minor integrates
to at most $C\lceil L^3\rceil^{p'}$ by the area formula in
the selected coordinates and the isolated-root bound as in CF.
The numbers of minors and bins are polynomial in $L$.
Consequently volume costs $L^{O(1)}g^{-p'}$. This proves
(D6) by integrating the density bound and summing the fixed
chart cover. There is no division by a zero conditional mass.

## A common subspace on the actual law

Take the weighted columns $a_{z,e} Q_\delta\partial_{ei}F P_\delta$
as real generators with values in operators. If $p$ of them
have minimum real expansion greater than $u$ in operator norm,
their mask satisfies event 1. In fact removing the weights
only increases minimum expansion, while the unweighted norm
in the axis of the smallest participating weight exceeds
$u/\min a_{z,e}$. Right multiplication by $N_t^{-1}$ on
the band loses no more than a factor $\delta$ in reverse.
Now use (D3). If any single weighted column has $l$th
quaternion singular value above $u$ its link satisfies
event 2 by the same reasoning and min–max. These implications
allow the weights to depend on the field. Only the unweighted
events with the geometric certificate were used in (D6).

On the complement of both types of events there is a common
input space of quaternionic codimension at most $k$ where
every column has norm at most $C_p u$. Indeed choose $p-1$
columns and $p-1$ real norming tests with maximal absolute
determinant $d_0$, using the tests $\Re\langle v,A w\rangle$
on complex unit vectors. For $d_0>0$ interpolate any column
in these tests. Its coefficients have modulus at most one.
Any additional test on the residual times $d_0$ in absolute
value is the absolute extended determinant. A real unit vector
in the $p$ chosen coefficients has tested Euclidean output
norm at most $\sqrt p u$ by failure of the expansion condition.
The adjugate has norm at most $p d_0$. This bounds the
residual operator norm by $p^{3/2}u$. If $d_0=0$ use the
largest smaller nonzero order for exact interpolation, or
all columns vanish. Drop the first $l-1$ right quaternion
lines of each interpolating column. This proves the claim,
as in KC (P5), now on the wider input band. Stacking costs
a factor $O(R^2)$ in norm. Union over $VL^{O(1)}$ masks and
use KC (L16) on the native marginal. The total probability
cost is
$$
         V L^{O(1)} g^{-\min(p+2,1+2l)}.
$$
Here $g=N^{92/100+o(1)}$ in even parity and
$N^{42/100+o(1)}$ in odd parity. This proves (D2).

In the unit-slack version first use the full protected event
$\mathcal A^*$ with its own charts. For each slack mask the
certificate is at least $L^{-C_A}$ by the interior polynomial
estimate of WR/probes §3 with derivative order at most ten.
Thus the same proof applies with $u$ in (D6) reduced by
this inverse-polynomial factor, losing only logarithmic
powers. Restrict by positivity to $\mathcal A$ at the
displayed ratio and then use KC (L16) as before.

## A bounded part of the joint $K_0$ test

Keep exactly WR/coarse (S8), the good scales $\mathcal J$,
the original signed polynomial stencils $D_s$, core projection
$C_R$, spaces $\mathcal D_s$ and operators $A_s$, including
the original derivative penalty. Use WR/README's $F_0$ and
$K_0=F_0^{1/2} K F_0^{1/2}$. As there, set the cost to zero
on excluded centers and fields. All estimates below are
uniform in the choices allowed there. Use $s_0=\lceil
N^{49/50}\rceil$, $s_{\max}=\max\mathcal S$. Write $I_s$
for isometric extension by zero from $\mathcal D_s$.

We can use purely local matrices in the additional test.
Put $F_d=D_{s_0}|_M$ on the full lattice and let $I_+$ extend
by zero from **all** outputs on $B_{2s_{\max}}(z)$, including
both chiralities. Set
$$
 Y_+= I_+(I+s_0^2 I_+^* F_d F_d^* I_+)^{-1/2},\qquad
 E_z=\big(a_{z,e}Y_+^*\partial_{ei}F_d\big)_{e,i}.                \tag{D7}
$$
These use only the stencils in WR's largest local box on the
inputs below, apart from the supplied weights. For any $f$,
$\|Y_+^* f\|$ is the supremum of $|\langle y,f\rangle|$
over outputs in this box satisfying
$\|y\|^2+s_0^2\|F_d^*y\|^2\le1$. In particular this
tests every majority trial of WR (S2) up to a constant by
normality of the exact $D$ and exponential truncation error.
The test also sees other approximate left modes, with no
orthogonality or statistical independence presumed among them.

For a prescribed core $v$ the minimum over $C_R I_s f_s=v$
for every $s\in\mathcal J$ of the mean of
$\langle f_s,A_s f_s\rangle$ is $\langle v,K^{-1}v\rangle$,
by separate constrained minimization on each scale. Add to
this objective the positive penalty
$$
 N^{1/100}\left\| E_z\left(
        |\mathcal J|^{-1}\sum_{s\in\mathcal J} I_s f_s\right)
            \right\|^2 .                                         \tag{D8}
$$
The average is taken **before** squaring. Define
$\widehat K^{-1}$ by the new minimum, and
$\widehat K_0=F_0^{1/2}\widehat K F_0^{1/2}$. All are finite
matrices from ordinary least squares. In particular
$0\le\widehat K_0\le K_0\le I$ on the core.
Writing $P=\mathbf1_{(R^{-4},1]}(K_0)$, one has
$$
 \boxed{\quad E_m\sum_z\tau_Y(z)\int_0^1
      \operatorname{Tr}_{\mathbb H} P(K_0-\widehat K_0)\,dx
                \le k+N^{-1/100+o(1)} .\quad}                     \tag{D9}
$$
This is an actual positive part of the requested trace. No
approximation to the marked probability was made in forming
the matrices.

To prove this, let $X_s$ be the original minimizing extension
for $v=K^{1/2}u$ as a linear map of $u$.
$$
 X_s=A_s^{-1} I_s^* C_R^* K_s^{-1} K^{1/2},\qquad
 X=|\mathcal J|^{-1}\sum_{s\in\mathcal J} I_s X_s ,
$$
writing $C_R$ as restriction here. Then
$|\mathcal J|^{-1}\sum_s X_s^* A_s X_s=I$. Since
$A_s\ge I+s^2 I_s^* F_s^* F_s I_s$ with
$F_s=D_s|_M$, Cauchy gives
$$
 \|X\|\le1,\qquad \|F X\|\le C/s_0,\qquad
 \|(1-P_\delta)X\|\le C N^{-1/100}.
$$
Use WR's exponentially accurate polynomials. Similarly
$\|Y_+\|\le1$ and $\|(1-Q_\delta)Y_+\|\le C N^{-1/100}$.
Consequently $E_z X$ differs in operator norm by at most
$L^{O(1)}N^{-1/100}$ from the stacked map
$$
       \big(a_{z,e}Y_+^* Q_\delta(\partial_{ei} F)
                                      P_\delta X\big)_{e,i}.
$$
Use the uniform derivative bound, the exponentially small
derivative tail and the polynomial number of core links.
By (D2) this implies $s_{k+1}^{\mathbb H}(E_z X)\le
L^{O(1)}N^{-1/100}$ off the common exceptional event.

Testing the new minimum on the old extensions gives, in
positive order with $B=N^{1/100}(E_z X)^* E_z X$,
$$
  0\le K-\widehat K
       \le K^{1/2}[I-(I+B)^{-1}]K^{1/2}.
$$
The bracket has at most $k$ quaternion eigenvalues larger
than $L^{O(1)}N^{-1/100}$ and is a contraction. The core
has dimension $O(R^4)$, $K,F_0,P$ are contractions and
the entire cost on the exceptional event is at most the
core dimension. Use (D2) and $\sum_z\tau_Y(z)=1$ to
get (D9), without commuting any of the factors. The same
argument works with $P=I$. No $|\mathcal J|$ rank cost is
incurred. A sum of separate squared response tests would
not follow by this argument.

In particular the original sufficient joint test is equivalent
up to a bounded additive cost to bounded marked expectation
of $\operatorname{Tr}_{\mathbb H}\widehat K_0$. In either
direction dropping eigenvalues through $R^{-4}$ costs at most
the dimension times $R^{-4}$. The new penalty uses the
entire local family of output tests at the polynomial scale
on the common extension. It can still be small when many
input modes have little transition to any such output, or
when different extensions cancel. The remaining marked trace
has not been bounded. This is not an estimate on the long-distance
part of the original first reading or on the physical rows.

## Combining the two probability gains on the same mask

The following variant needs at most **eight** exceptional
quaternion input lines in odd parity, at a smaller power in
the penalty. Keep the same proof of (D4)–(D5), with
$$
 \delta=N^{-976/1000},\qquad u=N^{-5/1000},\qquad
 b=5\ (h=0),\quad b=9\ (h=1).
$$
Allow masks of at most $b-2$ links, and in (D3) take orders
through $b-1$. In this variant
$$
 \Pr_m\{\sup_z s_{k+1}^{\mathbb H}(B_zP_\delta)> C L^C u\}
 \le \begin{cases}
       N^{-735/1000+o(1)} & h=0,\ k=2,\\
       N^{-23/1000+o(1)} & h=1,\ k=8 .
     \end{cases}                                                   \tag{D10}
$$
For unit-slack weights use the same ratio provision as in
(D2). Consequently (D9) holds with $k=2,8$ respectively
and error $N^{-4/1000+o(1)}$ when (D8) uses $N^{4/1000}$.
Indeed the two band errors there are now
$N^{-49/50+976/1000}=N^{-4/1000}$, and the original response
bound is smaller. This variant leaves the physical height,
coherent matrices, selected origin, signs and masks unchanged.
The additional test weights may be decreased to meet the
indicated certificate condition.

To prove (D10), take $1\le j\le b-2$ and
$l=\lceil(b-j)/2\rceil$. Test $j$ weighted individual
columns $a_{z,e}Q_\delta\partial_{ei}F P_\delta$ with minimum
real expansion at least $u/(j\sqrt j)$ in operator norm.
Also require that at least one such column have its $l$th
quaternion singular value at least $u/(j\sqrt j)$. In the
unweighted $T$ variables of (D5) this implies three assertions.

1. On the real coordinate $j$-plane minimum expansion is
   at least $c u/\delta$.
2. On one coordinate axis the norm is at least
   $c u/(\delta k_J)$ where $J$ is the set of **participating**
   links. In fact the smallest used weight is at most $k_J$,
   and all used axes were large. Also $k_J\ge c u$ by the
   deterministic operator bound on the derivatives before
   multiplying by $N_t^{-1}$.
3. On some axis, potentially a different one, the top $l$
   quaternion singular values are at least $c u/\delta$.

These implications use only contraction weights, (D3) and
$\|N_t P_\delta\|\le\delta$. Use the unweighted assertions
as the measurable events. In the chart attaining $k_J$, bin
$k_J$ dyadically with $\kappa/2<k_J\le\kappa$. This costs
$O(L)$ bins. The third assertion and the degree-$2l$
witness give the density bound in the proof of (D6) with
an extra factor $\kappa^{-1}$. The error absorption there
still holds since $\kappa\ge c u$. On the other hand, in
each further dyadic $w$ bin the first two assertions give
a $j$th gradient singular value at least $g/L^{O(1)}$
and a **largest** singular value at least
$g/(\kappa L^{O(1)})$. These are for the same determinant
basis of the polynomial space, using the normalized first
derivative tests. The change to chart coordinates has
bounded distortion. In particular the product of the first
$j$ gradient singular values gains $\kappa^{-1}$.
Cauchy–Binet and the same area bound now give volume at
most $L^{O(1)}\kappa g^{-j}$. This cancels the extra density
price. No one velocity has been required to achieve the
largest derivative and the higher minor simultaneously.
In total the probability per mask is
$L^{O(1)} g^{-j-2l}$, with $g=t u/\delta^2$.
Here $g=N^{947/1000+o(1)}$ or $N^{447/1000+o(1)}$.
Use $j+2l\ge b$, union over the permitted axes and
$V L^{O(1)}$ masks, and apply KC (L16). For the
unit-slack alternative use the inverse-polynomial lower
bound on the full-event certificate, losing logarithmic
powers, and transfer exactly as for (D2).

For the rank calculation, let $d_j$ be the maximal absolute
$j$-minor of the array of weighted columns evaluated by
real norming tests as above, with $d_0=1$. Take the largest
$j\le b-2$ with $d_j\ge u d_{j-1}>0$. If none exists the
column norms are all below $u$. Otherwise the maximizing
$j$ columns have minimum expansion at least
$u/(j\sqrt j)$ since the adjugate has operator norm at
most $j d_{j-1}$ and the Euclidean norm of tested values
is at most $\sqrt j$ times the operator norm.
At $j=b-2$ the second requirement is automatic, since
$l=1$. Thus off the bad event $j\le b-3$. Every other
column is within $u$ of a combination of these $j$ columns
with coefficients bounded by one, since the tested residual
is bounded by $d_{j+1}/d_j<u$. Each chosen column has
$l$th singular value below $u/(j\sqrt j)$.
It suffices to remove $j(l-1)$ quaternion input lines,
or fewer if there is overlap. Maximizing
$j\lfloor(b-j-1)/2\rfloor$ gives two or eight. The common
restriction and stacking argument of (D2) proves (D10).
