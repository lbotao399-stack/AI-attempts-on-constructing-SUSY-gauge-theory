# Measuring the trace by a charged pair

OpenAI Codex, 2027-01-01. We use
[the scale derivative §§4–6](../../research/overlap_adjoint_20261205/overlap_trace_action_dec26.md),
[tangent](tangent.md) and [periodic](periodic.md). We
keep the same bare readings on the two sides of a derivative.
The coefficient in these Wilson units will be $4\pi^2/27$.

## 1. Measurements at all sufficiently small radii

Use the first integration on the two fields $M_+,M_-$ of
cycle §1 at a fixed real $\delta$ and in a fixed box as
in periodic §1. Take nonzero smooth nonnegative $f,g$ in the
unit ball with separated compact supports, and set
\[
 G_N(r)=\omega_{A,N}(M_+(f_r)M_-(g_r)),\quad
 f_r(y)=f(y/r),\quad t=\log(1/r),\quad \widehat G=r^{-2}\lim_N G_N.
\]
The mass fields are pure pairs with no singleton constants
by charge. Through differentiation below their microscopic
coefficients are held at the initial displacement, including
the linear inverses. We claim
\[
   \lim_{t\to\infty} t^2\widehat G(t)=B>0,\qquad
   \limsup_{N\to\infty}\left|
   \frac{\partial_\delta G_N(r)}{G_N(r)}
             +\frac{2\beta'_q}{\beta_q}\right|=o(1/t),             \tag{1}
\]
where $a_{q+1}<r\le a_q$ in the first integration, primes
on limiting couplings denote the selected analytic derivatives,
and the derivative on $G_N$ acts only on the measure.
The first limit also holds on the bounded-deficit
four-space subsequence. In that case restrict first to
an iterated convergent sequence of each fixed $\Lambda_s$.
Only the first limit is used in four-space.

For the first assertion use (1) of cycle with $h,L$ fixed,
on profiles at $\rho=r/a_q\in[1/L,1]$. Fixed §2 applies
to every sufficiently large $q$ and uniformly on this
compact set of separated charts, by its estimates on
the linear ball and the traversal. Its first-coordinate
Jacobian and the two mass factors give
\[
 \widehat G(t)\left(\prod_{s<q}\lambda_s\right)^2
       =\frac8{\pi^4}\iint f(u)g(v)|u-v|^{-6}\,du\,dv+o(1).
\]
The $\rho^2$ from the free scaled profiles cancels the
$\rho^{-2}$ on the left. By tangent (2) the logarithm
of $\prod_{s<q}\lambda_s/\beta_q$ is Cauchy. For the
tail estimate start beyond the first $s$ with $n_s\ge b_s^2$.
The limit is finite, and $\beta_q/t\to b=27/(4\pi^2)$
by trajectory (5). This proves the first assertion.

The following bound accompanies it. For any fixed lower
field word $Y$ separated from the shrinking ball,
\[
 \left|\omega(M_+(f_r) M_-(g_r);Y)\right|
                     \le C_Y r^{2+27/10}.                          \tag{2}
\]
Here the semicolon means subtract the product of the two
expectations. Use periodic §1 in a box. In four-space use
the reflected cells of short §3 with one cluster and the
fixed word in each. Give an array the product of the cluster
weight there, with the number of cells hit by cluster labels,
and the ordinary weight of jetlimits §2 on the fixed labels.
For a join among $m$ occupied cell and group pairs, $m\ge2$,
the traversal is $\ge c(m-1)M_{0,s}^{19/20}$ above a fixed
level by the fixed distances, after reducing $c$ for the
bounded word size. This pays the product of the two
one-step weight changes $\le L^{C m}$ and gives the
summable recurrence of short §3 with the sum of the two
single-group bounds. Extract the same cluster scalars
in each cell. All remaining terms either contain a cluster
array or a join to that cluster, gaining the factor
$P_q^C L^{-14q/5}$ per cell on filling. Fixed-word
scalars cost at most a constant per cell. On expanding
back, the pure cluster numbers cancel from the connected
difference. Restoring the mass factors and absorbing
$P_q^C$ proves (2). For a centered $Y$ of second top
at most four use identification at separation, including
its exact fixed-side version. This estimate needs no
identification of coincident products.

## 2. Differentiation

At a level $s$ restart the coupling equations (3) of
trajectory at $\beta_s=c_s+\eta$ with the prescribed
centers. The solution exists for $|\eta|\le r_s/2$ by
the same $1/400$ contraction, since the image at $l\ge s$
has displacement $\le r_s/2+(r_l-r_s)/4$. The original
solution has $|\beta_s-c_s|\le r_s/4$. The last summable
Lipschitz bound of trajectory §2 gives
\[
 |\partial_\delta(\beta_l-\beta_s)|\le(399Z_s)^{-1},
 \quad Z_s=1+\log y_s,\qquad
 \beta_N'\longrightarrow \beta'_\infty\in[398/399,400/399].
\]
For the limit first use the fixed-level subsequence, then
let $s$ grow. The disk calculation for marks uses the
normally convergent sums of columns (1)–(2) within the
same complex bands. In particular $|\lambda_l-1|\le1/4$
there after increasing the pre-ratio bound and delay in
tangent (3). Its real diagonal form with the two equal
entries persists by holomorphy.

For clarity, a function bounded by $M$ on a complex disk
of radius $R$ and by $\epsilon$ on its real diameter has
central derivative bounded by
$\epsilon^{1-2v} M^{2v}/(vR)$ for $0<v\le1/2$.
Use the upper and lower half disks. The harmonic measure
of the arc at $|z|\le v$ after scaling is at most
$4\arctan(v)/\pi\le2v$ by the map $((1+z)/(1-z))^2$,
then apply Cauchy. Apply this to the sum of
$\log\lambda_l-\log(\beta_{l+1}/\beta_l)$ over
$[s,2s)$ truncated at $N$ for $s=2^k q$. The bound on
the disk of radius $r_s/4$ about the actual value is
$C y_s$. On its diameter tangent (2) gives
$C Z_s^2/S_{y_s}+C Z_s^{.01}/n_s\le C' Z_s^2/S_{y_s}$
at large $s$, since that proof uses only the trajectory
from $s$ up, including the same stationary subtraction.
With $v=1/Z_s$ and the bound on $\beta'_s$, summing over
$k$ gives
\[
   \left|\partial_\delta\sum_{l=q}^{N-1}
         \log(\lambda_l\beta_l/\beta_{l+1})\right|
                \le C Z_q^{33}/(y_q S_{y_q})=o(1/t).
\]
Here $y_{2s}/y_s\ge3/2$ for sufficiently large $s$ and
$S_y$ eventually dominates every fixed power of $Z$.

At variable displacement express the fixed microscopic
operators as constants independent of the variable
times $\prod_{q\le l<N}\lambda_l$ per field times the
unit field at $q$ of short §1 with $h^2$ on the mass
coordinate. This is tangent (1) by taking the inverse
only down to $q$. In the pair expectation of these unit
fields separate the scalar terms from levels $s\ge q-K$
with $K=\lceil(1+\log\log y_q)^5\rceil$. For all
sufficiently large $N$ at this $q$ their sum differs
on the real restart diameter at $q-K$ from its constant
free value by $C P_q^C\epsilon_q$ in the notation of
short. Indeed the window calculation of wick §§2–4
and fixed §2 uses just these steps, with the omitted
lower tail $O(P_q^C L^{-2K})$ and upper return error
through $q+2K$. All input estimates there are uniform
on that real diameter. On the complex disk its modulus
is at most $C P_q^C$ by the separated estimates of
short §2, which use absolute sums of the two holomorphic
columns. Applying the preceding disk bound to the
difference with $v=1/8$ gives derivative $o(1/t)$
since $\log P_q=(1+\log\log y_q)^3$ and
$-\log\epsilon_q=(1+\log\log y_q)^4$.

For earlier scalar increments use their own restart
disks, giving derivative sum bounded by
$C P_q^C\sum_{s<q-K} L^{-29(q-s)/10}/r_s=o(1/t)$,
by splitting at $q/2$. The remaining ratio has numerator
bounded on a fixed disk in $\delta$ by
$C_{i}P_q^C L^{-29q/10}$ by the array estimate at
zero and (1) of vacuum, and denominator bounded below
on a smaller disk by analytic convergence and $D_i>0$.
Its derivative has the same small bound. The free value
is bounded away from zero uniformly for this fixed $L$
and $\rho$ interval. Thus the logarithmic derivative
of the measured pair is
$2\beta_N'/\beta_N-2\partial_\delta\beta_q/\beta_q+o(1/t)$
for sufficiently late $N$ at each large $q$. This
proves (1) without differentiating any selected fields
or limiting states.

## 3. The trace class is nonzero

Let $\theta=\Theta_{\mu\mu}$ in the second prescription.
Take the symmetric representative centered by its mean.
The same holds in a fixed box and in four-space, with
the common paired selection. If the trace class were
zero we could take an exactly traceless representative
by subtracting its trace part. Its divergence would
still vanish at separation by nulls §3. Form the shell
on the multiplier $x_\nu$ instead of $x_\rho e_\sigma
-x_\sigma e_\rho$. On the two charged fields the
calculation of onecontact §3 gives
$x\cdot\partial M_\pm+\Delta_\pm M_\pm$.
Indeed the extra trace term vanishes even in the completed
product by the choice of representative. The allowed
output at normal order one has top three and the same
charge, hence just this single scalar. A number is
forbidden by charge. We used that each first mass field
is a fixed nonzero multiple of its second counterpart
on the quotient, by identification §3. At the cutoffs
the same holds with convergent factors on the selected
sequences, since the two signed pair stencils are identical
up to their scalar units and have no singleton constant.

Enclose both supports by a fixed smooth cutoff equal to
one on the ball of radius $1/8$ with support inside
radius $1/4$. Conservation and tracelessness give the
sum of the two actions by separated plateaux. The fixed
outer insertion is centered, so its expectation beside
the two fields has the bound (2). Integration by parts
on the scaled tests gives
\[
     r\partial_r G+(\Delta_++\Delta_- -8)G=O(r^{2+27/10}).
\]
Consequently $\partial_t\widehat G=c\widehat G+
O(e^{-27t/10})$ for a constant $c$. This contradicts
(1). Indeed $\widehat G$ is eventually real positive
by the real pair convention and (1), so its logarithmic
derivative would integrate over $[T,2T]$ to $cT+o(1)$,
whereas the log ratio tends to $-2\log 2$. Equivalently
the same argument uses the branch of the logarithm near
the positive ray. Thus $\theta\ne0$. Reflection exchanges
the two traces of $T,\widetilde T$ up to nonzero factors
by their definition and the current transformation.
Their average is $\theta$. By tensor (4) both trace
descendants and both $r,\bar r$ there are nonzero.

## 4. The contact in the scale derivative

In a fixed box use the actual centered tensor in the
completed product of extension and jetlimits. Keep the
chosen representative in all occurrences. For the inner
profiles $F_r=f_r\otimes g_r$ define
\[
 H(r)=\omega(T(\theta,M_+,M_-)(1\otimes F_r)).
\]
Apply onecontact (1) to the divergence of $\Theta$,
with vector test $x_\nu\chi(x)$, where $\chi$ is the
cutoff of §3. To do this split that vector test into
pieces near each of the two supports and one away
from both. The latter is zero by conservation, and
the remaining pieces have the other charged field
as exterior word. The connected subtraction is zero
by its charge. On each diagonal the order-zero term is
the translation action on the multiplied test and the
first normal term is a constant multiple of the same
mass field by charge. Higher normal derivatives vanish
there. On the left the derivative of the vector test
gives $\theta(\chi)$ and the tensor on
$x_\nu\partial_\mu\chi$. The latter and $\theta(1-\chi)$
are at fixed separation, centered, and obey (2).
This proves
\[
               r^{-2} H(r)=-\partial_t\widehat G+
                          c'\widehat G+O(e^{-27t/10})              \tag{3}
\]
for a constant independent of $r$. Explicitly the two
orbital terms give $r\partial_r G-8G$. No prescription
for the individual first normal terms is inferred from
a separated test alone.

The linear axis reflection $U=i\Gamma\gamma_i$ of
tensor §1 preserves $C$, has determinant one, exchanges
chiralities and intertwines the reflected overlap and
the same centered contact. It preserves the link and
letter integral and the spatially transported rows.
On coefficients it is obtained by composing the
antilinear axis and quaternionic operations of changes
and kinetic with the field-order phase of jetplanes §4,
up to the common spin sign. Equivalently average the
lift identities under these linear symmetries, using
the same placements on every reflected mask. The
chosen inverse then intertwines them by uniqueness.
The two unit-normalized currents transform into each
other up to inverse factors, since their mixed bracket
on the masses is the derivative. Thus the symmetric
tensor transforms geometrically by uniqueness in
tensor §2 and admits a representative of this type
by averaging over the finite group. Use this choice.

In the invariant neutral parity-even sector through
weight four there are two raw coordinates. Indeed
no weight-three vector is a scalar. Its contracted
derivative is parity odd by the $\Gamma$ in tangent §1.
The two curvature squares give one even combination.
The two mixed Clifford contractions of $\psi\partial\psi$
use $C\gamma_\mu$ and $C\gamma_\mu\Gamma$, of which
only the first is even. These exhaust the scalar
contractions since the vector has multiplicity two
in the mixed spinor tensor product before the derivative,
and the two two-form summands are inequivalent under
the proper group. By (1) of low only one invariant
class remains. The other direction is the scalar
Dirac row of deletions (2). With its constant contact
subtracted write the latter as
\[
 Y_N=h_N^{-2}\sum_o
     [X^t C (DX)-\tau_o]_0 ,
\]
where $\tau_o$ is the single deletion contraction given
by (1) of deletions and $[\,]_0$ keeps charge zero.
It has nonzero leading kinetic reading by the symbol
in deletions §4. We henceforth index the common cutoff
by the original depth in the left member of (1), and
use $N$ also as a subscript on second fields at that
same cutoff. On bounds for the second calculation
write $M=a_0^{(2)}/a_N^{\rm bare}$.

Let $\mathsf P_N$ be the sum of
$1-\Re\operatorname{tr}U_p/3$ sharing each face equally
at its four corners. Take its corrected covering
plaquettes in P. For each fixed test $j$ the projection
of nulls §1 gives
\[
  -\beta'_N\mathsf P_N(j)
      =x_N O_N(\theta;j)+y_N Y_N(j)+Q_N(j)+\text{number} .          \tag{4}
\]
Indeed $\mathsf P_N$ costs $C_\eta M^\eta$ at birth by
its quadratic zero at identity and bounded smooth
derivatives, with the full flag price on failed
plaquettes. Use the effective vector of nulls §1 on
both it and $Y_N$ at top four. The forward and inverse
products restricted to these two coordinates cost
$C_\eta M^\eta$ for every $\eta>0$ by jetmaps (4)
and the delays. The effective kinetic vector has norm
at least $c_\eta M^{-\eta}$ by the raw lower singular
value in nulls §1, and its normalized image approaches
the null line. The trace representative is transverse
by §3. Expansion in these two directions gives (4)
with $|x_N|+|y_N|\le C_\eta M^\eta$ and error arrays
satisfying nulls (4) at top four. Use the stronger
$M_{s,N}^{-1+2\eta}$ there before absorbing the coefficient
growth, choosing all losses first below $.01$.
The deterministic singleton subtractions go into the
number. The same **bare** relation is used in P with
differences of winding tails as estimated in periodic
§2. Consequently $\mathfrak D_N(Q_N(j))=o(1)$, and
$\mathfrak D_N(Y_N(j))=0$ exactly.

We have
\[
  \partial_\delta G_N(r)=x_N H_N(r)+c_N G_N(r)+o(1),                \tag{5}
\]
with the cutoff version of (3), centered by the actual
mean, the two actual mass factors, and $c_N$ independent
of $r$. To prove this differentiate only the Wilson
exponent. The $6V_N$ constant drops out of the connected
difference. For $Y_N(1)$ the exact row gives a multiple
of the pair plus exponential error. More explicitly,
before charge projection the sum deletes each of the
four slots once, replacing it by $h_N^{-2}(1-D)X$
by $D^t C=C D$. A $DX$ term contracts again by
deletions (1). Within a single pair this leaves a
link coefficient times the other charged pair, zero
pointwise by charge. Between different pairs the chain
cost is exponentially small by their fixed separation,
also after the coefficient $y_N$. The total spectator
has charge zero, so the initial projection made no
change. In particular same-charge mass pairs have
never been used for this identity.

For the $Q_N$ contribution use (7) of nulls with
its singleton scalar removed. For the $\theta$ term
use the defining expansion of the completed product.
In both, every proper incidence contains just one
mass field and the integrated label. The top is
$4+3-4=3$ and the charge is $\pm2$. Only the
corresponding unique mass stencil without derivatives
can occur. It is a multiple of the same original
normalized field, since the bare mass coordinates
have identical stencils. There is no scalar, and no
subset containing the two disjoint profiles contributes.
The remaining $Q_N$ error is $O_{i,r}(M^{-1/20})$,
also for its one-point subtraction. This proves (5)
with the signs and all contact multiples absorbed
in the single $c_N$.

## 5. Coefficient and energy

Suppose $\max(|x_N|,|c_N|)$ is unbounded. Divide (5) by
that maximum and take a converging subsequence of the two
normalized coefficients with at least one nonzero limit.
The left side vanishes at each sufficiently small fixed
$r$ by (1). This would give a nontrivial constant
relation between $H$ and $G$. Since $G$ is nonzero at
these radii, (3) would give the impossible first-order
estimate of §3. Thus both coefficients are bounded.
On any subsequence of convergence write $\kappa=-\lim x_N$.
The scaled derivative $\widehat G'=r^{-2}\lim\partial_\delta G_N$
exists at each small $r$ by (5), and
\[
 \widehat G'/\widehat G
   =\kappa\partial_t\log\widehat G+c+O(t^2 e^{-27t/10})
   =-2\beta'_\infty/(bt)+o(1/t).
\]
Integrate over $[T,2T]$ and use (1) to get
$-2\kappa\log2+cT+o(1)=-2\beta'_\infty\log2/b+o(1)$.
It follows that $c=0$ and
\[
       x_N\longrightarrow-\kappa_i,\qquad
       \kappa_i=\frac{4\pi^2}{27}\beta'_\infty>0 .
\]
This holds for every accumulation point. In particular
the connected bare plaquette density against a separated
physical word tends to $(4\pi^2/27)\theta$ there by (4)
and the negligible equation and zero-reading terms.
For this assertion take polynomial words of the physical
marginal with support separated from the density.

Differentiate $r_N=\mathcal Z_P/\mathcal Z_A$ at this
displacement. Its derivative is exactly
$\mathfrak D_N(-\beta'_N\mathsf P_N(1))$. Analytic
convergence at $D_i>0$, (4) and periodic (2) now give
\[
           \partial_\delta r_i=-4\kappa_i\, d^4\,e_i\,r_i .         \tag{6}
\]
The real interval for $\beta'_\infty$ in §2 is common
to all boxes. Wherever $r_i>0$ as well, (6) fixes $e_i$
independently of any additional choices of the field
subsequence. In particular after fixing the analytic
subsequence one may compute the right side using any
further common schedule for the two descriptions.
