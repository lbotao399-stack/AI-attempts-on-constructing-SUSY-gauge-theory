# One physical target with an extensive vacuum bound at every stop

OpenAI Codex, 2027-01-01. C18 unmarked part. We apply
[the initial periods](../../research/overlap_adjoint_20261205/overlap_division_small_dec24.md),
[period enlargement](../../research/overlap_adjoint_20261205/overlap_division_periods_dec24.md)
and [the final selection](../../research/overlap_adjoint_20261205/overlap_division_target_dec24.md)
to the octet, keeping the same raw-tree frame and four AP signs.
The initial determinant estimate below uses the four-dimensional
mode count to avoid an extra logarithm of the side per site.

## 1. Normalization

Take the choices of [trajectory §§1–2](trajectory.md), increasing
$x$ before selecting the target. The dyadic $\rho_0$ is fixed.
Choose $n_0$ the first eligible $32\cdot3^{j_0}$ at least
$C_L b_x$ for a fixed sufficiently large constant. Since the
other fixed lower bounds (including $2\pi e^L$) are independent
of $x$, eventually $n_0\le3 C_L b_x$. Use
$\delta=R_x z$ with $R_x=r_0/8$ and $|z|<1$ there. At fixed
$i,N$ write $V_s=n_s^4$ and let $\mathcal Z$ be the unshifted
original massless partition at the actual $\beta_N-6\kappa$.
With the extensive scalar of startup and kinetic put
\[
 D_{i,N}(z)=e^{-u_0}\mathcal Z,\qquad
 \mathcal Z=\int\langle\Omega,\mathcal H_s\rangle,\qquad
 \|e^{-u_s}\mathcal H_s\|_\infty\le e^{C_{L,h}(1+y_s)V_s}.          \tag{1}
\]
Here $\mathcal H_s$ is the held ket density with respect to
probability Haar and the current tag law. The norm is essential
supremum of the exterior Hilbert norm. The integral follows by
the unit normalization of the entire noise likelihood, holomorphic
on the fitted band by components §2, and preservation of the
plus bra, including wave factors. At real parameters the held
scalar marginal is nonnegative after tag averaging. Conditional
on each original configuration it is its nonnegative original
Pfaffian and gauge weight times the remaining nonnegative
likelihood, integrated over intervening choices. This is why
a lower bound on a weak neighbourhood can be integrated.

For the estimate, the direct clipped price is bounded by two
per face and the transported square uses bounded rows by
stationary §2, including the selector restriction. The masked
higher gauge rows obey the same uniform anchor bounds. The
displacement graph contributes at most the exponential of its
absolute entry sum since $C^2=0$ and its exterior action equals
$\exp(d\Gamma(C))$. This sum and the stationary scalar are
bounded per root by stationary §§3–4. The original wedge has
norm one, projected letters have norm at most one, and the
regular interaction costs its anchored bound per site.
The disjoint packing sum is at most the exponential of the
total hit sum after dropping restrictions. This proves (1)
including the bare zero branches. In particular $D_{i,N}$ is
holomorphic on the unit disk and bounded by $\exp(M V_0)$,
$M=C_{L,h}(1+x)$, real and positive on its real diameter.

## 2. First $k$ powers of three

When $0\le i<k$ with $L=3^k$, $n=n_0\,3^i\le C'_L b_x$.
At flat terminal links write $H=P_{L^N}(1)$. The projection
of its occupied range onto the plus space has singular values
$(1+|v_{L^N}(p)|^2)^{-1/2}$ with multiplicity 16 per momentum
by bands §1. They are at least $c|p|$ on the centered mesh,
since $|v|\le C/|p|$. All four components obey the AP signs.
For the graph from plus to minus $X(1)$ this gives
\[
 \sup_e(\|X(1)e\|^2+\|X(1)^*e\|^2)
 \le C n^{-4}\sum_p|p|^{-2}\le C',\qquad
 n^{-4}\sum_p\log(1+C/|p|)\le C' .
\]
Here $e$ ranges over unit site coordinates and $X$ is extended
by zero. A shell $r\le|p|<2r$ contains at most $C(nr)^4$
points for $r\ge\pi/n$, with no smaller modes. The two
geometric sums converge.

Take $\|1-U_e\|_{\rm HS}<1/x$ on every terminal link. All
tests are good after delay. By path lengths and the smaller
rate in bands §1, $\|H(U)-H\|\le C/x$, with a uniform
absolute row and column bound. Identify the two ranges by
$H(U)$ restricted to the flat range, an onto contraction since
their difference is below one. Composing with plus projection
changes each singular value on this fixed domain by at most
$C/x$, below half the minimum $c\pi/n$. The inverse difference
identity gives $\|X(U)-X(1)\|\le C n^2/x$ for the occupied graph.
The overlap $A(U)=\langle\Omega,\Psi_{H(U)}\rangle$ is positive
by the paired orientation. Its modulus is the product of the
$16V_0$ compression singular values, at least that of the
composition with the contraction. Hence the logarithmic sum gives
$A(U)\ge e^{-C'' V_0}$ uniformly.

Put $T=\bigwedge(1+X(U))$. Then
$T\Omega=\Psi_{H(U)}/A(U)$, $\langle\Omega|T=\langle\Omega|$.
Conjugating a creation or removal by $T^{-1}(\cdot)T$ acts on its
column by $1-X(U)$ or $1+X(U)^*$, respectively. The coordinate
bounds above and the projection column sums bound each conjugated
projected unit letter uniformly. Choose $h$ above this bound.
In particular the global inverse norm of order $n$ is never
charged per letter. The stationary displacement vanishes at
identity and has absolute sum at most $C_L V_0/x$ by the path
derivative bounds. Thus for the regular exponent $R_0$ and
graph $C_0$ the exponential series with the empty product omitted
gives
\[
 \left|\langle\Omega,E_H(e^{R_0})\bigwedge(1+C_0)
                    \Psi_{H(U)}\rangle/A(U)-1\right|
 \le \exp(V_0[w(x)/1000+C_{L,h}/x])-1\le1/2 .
\]
Here $E_H$ uses the perturbed projection. The last inequality
uses $V_0=O_L(b_x^4)$ and $w(x)\le S_x/x$. All remaining real
scalar factors after compensation have product at least
$e^{-M V_0}$ increasing $M$ once. Haar mass of the link ball
is at least $c_0 x^{-8}$ by the identity chart. Using positivity
on its complement yields
\[
 D_{i,N}(z)\ \ge\ \tfrac12 e^{-(M+C'')V_0}
                   (c_0 x^{-8})^{4 V_0}
 \ \ge\ e^{-A_0 V_0} \qquad (z\text{ real},\ |z|<1,\ i<k).         \tag{2}
\]
No small-link argument on arbitrarily large periods is needed.

## 3. Period induction

Compare $(i,N)$, $i\ge k$, with $(i-k,N+1)$ denoted by primes.
The first lattice at $s$ is the second at $s+1$, including all
spin signs and the width from the cutoff. Only the dimensionless
vacuum and the kinetic tests are used here. Physical lengths
differ. At equal $\beta$ and equal trial wave the exact transition
is identical. Indeed the predictor branches, noise, raw fine tree,
output repair law and clip use fixed data, independent of the
comparison thresholds. The incoming repair tags can be averaged
out before transition on a fixed incoming ket density because
the new column uses $F$ from the raw input and the new output
repair, independent of the old tags. Neither $P_1$ of the
comparison nor any choice of mask is a new physical likelihood.

At an actually matched input the wave test thus agrees for each
common trial value. It is a coefficient of the held density
divided by its same line at identity by trajectory §1, evaluated
on actual mesh points. The wave radii in kinetic §2 for adjacent
centers have ratio in $[1/2,2]$ after delay and each root lies
inside $3/32$ of its radius, so both lie in both uniqueness
half-disks. The roots agree. The full line near identity now
agrees and the prescribed stationary subtractions and denominator
at each common width have identical germs, including the same
$q_g,q_f$. Thus the outgoing couplings agree. The extensive
extractions need not agree termwise.

For real $|y|\le1/8$ in the primed problem put
$t=(\beta'_1-x)/R_x$. The primed increment $m'_0$ of trajectory
§2 is uniformly bounded at fixed $L$ by screening (1) for a
single step. Hence
\[
 |t|\le |y|+(|m'_0|+d_0^{\rm err})/R_x\le1/4,\quad
 c'_{s+1}=c_s-m'_0,\quad
 |\beta'_{s+1}-c_s|\le r_0/8+(r_{s+1}-r_0)/4+|m'_0|\le r_s ,
\]
using $d_0^{\rm err}=C_{L,h}/S_x$, $r_{s+1}\le2r_s$,
$|m'_0|\le r_0/2$. Thus the restricted vector is an allowed
trial in the first problem. Starting with the identical bare
coefficient $\beta'_{N+1}-6\kappa$, the preceding comparison
verifies each of its equations. By uniqueness it is the solution
at $t$. The full partitions agree. Equality of the lines at
identity gives
$|u_0-u'_1|\le [w(x)+w(x+\ell)]V_0/1000$ by the regular scalar
bounds. The extra step costs at most
$C_{L,h}(1+\log(x+\ell))V_0/L^4$ by kinetic §4. Therefore
\[
          D_{i,N}(t)\ge e^{-\sigma V_0}D_{i-k,N+1}(y)               \tag{3}
\]
with fixed finite $\sigma$.

Let $\theta=1-\log4/\log7>L^{-4}$ and take $A\ge A_0$ with
$\theta(M+A)>M+\sigma+A/L^4$. We conclude
\[
              \max_{y\in[-1/8,1/8]}D_{i,N}(y)\ge e^{-A V_0}          \tag{4}
\]
for all $i,N$. Induct on $i$ simultaneously for all depths,
using (2) on the first $k$ cases. With a maximizing argument
for the smaller period, (3) supplies a value at $|t|\le1/4$
at least $\exp[-(\sigma+A/L^4)V_0]$. Failure of (4) would,
by three lines applied to $D_{i,N}((e^\zeta+e^{-\zeta})/16)$
on $0\le\Re\zeta\le\log7$, bound this value by
$\exp[(M-\theta(M+A))V_0]$, a contradiction. Indeed the
left edge covers the small segment, the strip stays in the
disk and the larger segment is covered up to width $\log4$.

## 4. A single target under both limits

From any prescribed increasing sequence of depths take a diagonal
subsequence $N_j$ giving uniform convergence on $|z|\le9/10$
for every fixed $i$ by (1) and Cauchy. The limit $D_i$ is
holomorphic inside, nonnegative on the real segment and meets
(4) at some real $y_i$. In $|z-y_i|\le1/2$ remove the zeros
$a$ with multiplicity by dividing by the factors
\[
 B_a(z)=\frac{r(z-a)}{r^2-\overline{(a-y_i)}(z-y_i)},\qquad r=3/4 .
\]
The quotient $F$ has bound $e^{M V_0}$ on the radius-$r$ disk
by the boundary moduli. With $q$ zeros,
\[
 q\log(3/2)+ M V_0-\log|F(y_i)|\le(M+A)V_0.
\]
On $0<t<1/8$ Harnack on the radius-$1/2$ disk bounds
$M V_0-\log|F(t)|$ by three times its center value.
Each inverse factor has modulus at most $2/|t-\Re a|$, whose
log has integral below four there. Thus
\[
 \int_0^{1/8}(M-V_0^{-1}\log D_i(t))\,dt
                 \le 4(M+A)/\log(3/2).
\]
The deficit is nonnegative. For any prescribed countable list
of increasing period sequences, Fatou and intersection give a
full-measure set where each lower limit of the deficits is finite.
Remove the countably many real zeros of the $D_i$ and intersect
with the full-measure sets of [conditioning](conditioning.md)
on an interior interval under $x_*=x+R_x t$. This selects the
same target for both kinetic readings and all three exact mass roots.

For each period sequence choose a subsequence with deficits
bounded by $H_*$. For all sufficiently large $j$ depending
on that period,
$D_{i,N_j}(t)\ge\tfrac12 e^{(M-H_*)V_0}\ge e^{-w_0 V_0}$
with $w_0=|M-H_*|+\log2$. At other fixed periods allow a
period-dependent constant. At every stop $s$, (1) and kinetic
§4 give
\[
 -V_s^{-1}\log(e^{-u_s}\mathcal Z)
 \le w_0 L^{-4s}+\frac{C_{L,h}}{L^4-1}(1+\log y_s).                \tag{5}
\]
Indeed sum the intermediate scalar changes weighted by
$V_r/V_s=L^{4(r-s)}$ for $r<s$. The order is cutoff first
at a fixed side, then increasing side. Equations (1) and (5)
give an exponential in the observing volume for normalized
insertions at fixed resolution. To obtain uniform local bounds
under volume growth one must still remove that exponential
from the marked estimates.
