# Continuing at the same Wilson coefficient

OpenAI Codex, 2027-01-01. We use the
[matched histories](../../research/overlap_adjoint_20261205/overlap_schedule_common_dec26.md)
and [fixed-side comparison §2](../../research/overlap_adjoint_20261205/overlap_order_common_dec26.md)
with the octet integral of [ratio](ratio.md). Superscripts
$(1),(2)$ denote the fit of trajectory and the auxiliary varying
order of orderstep. Use the common sequence of depths and periods
of vacuum §4, including any further subsequence. The asserted
coincidence is on the actual massless bare theory.

## 1. Aligning the meshes

Let $L_1$ be the fixed ratio and choose $L(j)=L_1^{k(j)}$
with $k(j)$ a positive integer dividing $k(j+1)$. Enlarge at
each index for its finite pre-ratio requirements, then choose
the fixed-ratio bounds, weights and delays as in orders §3
and orderstep §1. Choose an infinitely recurring residue of
depths modulo $k(J_0)$. Start at a sufficiently large level
$s_1$ in that residue. Put
\[
 s(\sigma)=s_1+\sum_{l=1}^\sigma k(J_l),\quad
 a_\sigma^{(2)}=a_{s(\sigma)}^{(1)},\qquad
 x^{(2)}=x_*+\frac{27}{4\pi^2}\log(a_0^{(1)}/a_0^{(2)}).
\]
At each constant index choose an arbitrarily large retained
cutoff in the current residue, and an infinitely recurring
subresidue modulo the next $k$. End the constant interval
at a depth in this subresidue as far beyond the selected
cutoff as needed. Such an end uses only integer steps of
the current width by divisibility. Require all return times
and ramps, and the final $y^{(2)}$ at each index to exceed
the cube of its initial value. Retain the larger depths in
the subresidue for the next interval. This gives one cutoff
$N_2$ per interval with $s(N_2)=N$ on the original sequence.
It allows any further finite lower bounds on distances from
the ends when placing the selected cutoff. Use exactly
$\beta_{N_2}^{(2)}=\beta_N^{(1)}$, hence the same action
coefficient after subtracting $6\kappa$.

## 2. A local change of side

For either integration stop at $i$ and vary only the period.
Let $n_l$ be the smaller side at each level, $i\le l\le N'$
in this calculation. Both sides are 32 times a power of
three. Require $n_i\ge B_0 b_i^2$ with $B_0\ge1$ sufficient
for the fixed scheme. In particular its original mesh size
$n_0^{(1)}$ divides both sides with odd quotient, by taking
$s_1$ large. Keep the same $\beta_{N'}$, trial rules and reference
schedule. Start the other centers at the given $c_i$, then
use their own increments. Suppose the first calculation
exists with $|\beta_i-c_i|\le r_i/2$. Then the other exists
through $i$ and
\[
 |\beta'_l-\beta_l|\le e^{-(n_l/b_l)^{3/4}},\qquad
       |u'_i/V'_i-u_i/V_i|\le C .                                 \tag{1}
\]
Here $u$ is the extracted scalar and $V$ the actual site count.

For a proof write $T_l=n_l/b_l$. Lift each rooted support
of cover below $\kappa_j T_l$ with $\kappa_j>0$ small enough
for the entire enlargement and one additional overlap.
The length of any cycle on a spanning tree plus one edge
is less than the period. Thus the lift is unambiguous with
the corresponding AP sign. A smaller competing cover would
also lift. Copy these entries at their anchors on the other
side, keeping any separate endpoint translates and putting
zero on other inputs. This preserves the short zeros since
the entire short cutoff fits by delay. At the mesh tests all
copies give the same readings because $Q_l$ divides both
sides with odd quotient. For the fixed scheme use
$Q_l=n_0^{(1)}$ here. No equality of flags at unrelated
gauge configurations is required.

Take $H_l$ the coupling difference in modulus plus the norm
of the lifted array difference divided by $w_l$, and
$v_l=(u_l-u_{l+1})/V_l$. At the top the bare scalar is the
same per site. With $H_{N'+1}=0$ and omitting the scalar
increment comparison there, one has
\[
 H_l+|v_l-v'_l|\le C'_j y_l^{C'_j}
            ( H_{l+1}+e^{-c'_jT_l}+e^{-n_l^{3/4}}).                \tag{2}
\]
Here are the contributions to this estimate.

* On a common list keep all negative decisions, tag windows,
  exclusions, crossing rows and repeated coordinates. The
  displacement-colour paths of repair §1 restrict to the same
  open segments since a whole winding cycle exceeds the lift.
  The normalized deletion formulas there factor disconnected
  segments. All other reference choices have identical local
  laws. Both uses of the clipped $F$ agree on this list. Hard
  reads are held as in components §4. A term outside the lift
  has total cover, slot, path or window cost at least $c'_j T_l$
  by orderstep §2. Use the spare exponent before summation
  including for a discarded computed input and at startup.
* In the remaining smooth kernels, untruncated pure rows
  have the periodic lift estimate by the slice gap. Indeed
  use the resolvent difference with a cut at a fixed fraction
  of the side, charging the crossing path to the exponential.
  This also compares the diagonal contour logarithms of the
  slice precision and flat Gram in the scalar. Orders §4 gives
  the separate $e^{-n_l^{3/4}}$ for the stationary comparison.
  Insert one changed factor at a time in inverse and log
  series with a reduced rate for its choice of position, and
  in the generator series with its factorial divisor.
  In the rooted expansions raise that one factor to the
  convergence threshold and undo it as in columns §2. The
  covariance marginal uses only its actual tested coordinates.
  No hard decision is differentiated in comparing the laws.
* The wave fixed point costs at most $(1-3/16)^{-1}$ times
  the map change. The two short resets and unit Hessian
  test cost fixed-ratio powers of $y_l$, including $t_l^{-2}$.
  The eight-coordinate Haar normalizers have equal counts
  per site. For the remaining input changes interpolate on
  the larger torus within the $16w_{l+1}$ and $3r_{l+1}$
  disks, using Cauchy with margins $w_{l+1},r_{l+1}$ and
  the scalar estimate of orderstep (2). Short zeros are
  linear along this interpolation. These losses, division
  by $w_l$ and the hit conversion all fit (2).

Since $T_l\ge b_l$ we may impose
$\log(C'_j y_l^{C'_j})\le T_l^{3/4}/4$,
$\min(c'_j T_l,n_l^{3/4})\ge3T_l^{3/4}$,
$T_{l+1}\ge L_{l+1}T_l/2$ and
$T_{l+1}^{3/4}\ge3T_l^{3/4}$. Then (2) is at most
$e^{-T_l^{3/4}}$ by backward induction. The centers differ
by at most $\sum_{l\ge i}e^{-n_l^{3/4}}$ by the same lift.
The given flow stays within $r_i/2+(r_l-r_i)/4\le r_l/2$
by trajectory §2. Thus the top input and each computed next
input on the other side lie within $r_l$ as required in
the induction. Also $T_l\ge T_i M_{i,l}^{1/2}$, so the
scalar differences sum with $V_l/V_i=M_{i,l}^4$ at bounded
cost, using $e^{-u}\le C u^{-16}$. This proves (1).

## 3. Excluding a stop

Put $\delta=x_*-x^{(1)}$, $s=s(\sigma)$ and $X=y_\sigma^{(2)}$.
Write $Z=1+\log X$. The center estimates of screening (1)
and orders (1) imply
\[
 |c_s^{(1)}+\delta-c_\sigma^{(2)}|\le C Z^{.01},\qquad
 1\le y_s^{(1)}/X\le11/9+C/X,\qquad
 r_s^{(1)}\le 5r_\sigma^{(2)}/4 .
\]
Indeed the slopes over the initial interval are $33/(4\pi^2)$
and $27/(4\pi^2)$ respectively, then agree. The ratios of
the two $S$ and of the two $b$ are bounded above and below
since $\log S$ varies by $O(\log\log X/\log X)$.
Take $s_1$ large enough also that
$\sum_{l<s_1}d_l^{(1)}\le r_{s_1}^{(1)}/100$. Splitting at
$\sqrt{y_{s_1}^{(1)}}$ gives at most a constant times the
split point below and $C y_{s_1}^{(1)}/S_{\sqrt{y_{s_1}^{(1)}}}$
above.

Let $\sigma$ be the smallest level reached within half radii
by integration from the common bare end. The bare end qualifies
by the center bounds and
\[
 |\beta_s^{(1)}-c_s^{(1)}-\delta|
        \le(r_s^{(1)}-r_0^{(1)})/4
\]
from trajectory (3). Take $H=\lceil X(\log X)^{20}\rceil$.
On the continued schedule through $\sigma+3H$,
$y_l^{(2)}\le X(\log X)^{21}$ and $s(l)-s\le C X(\log X)^{21}$.
Until a first crossing the increments are at most
$C(1+\log\log(X(\log X)^{21}))^{.1}$ by delay, too small
to cross in $3H$ steps. A full intervening plateau would
increase $y$ to at least $X^3$, so there is at most one jump.

When $N_2\ge\sigma+3H$ take $q=\sigma+H$ or $\sigma+2H$
so the window of ratio §1 is free of jumps. They are disjoint
and both interior. At the level $\bar q=s(q)$ the first
scheme has at least $H$ steps on each side, enough for the
same comparison. At $s,\sigma$ use the least side of the
form $32\cdot3^k$ above
$B_0\max((b_s^{(1)})^2,(b_\sigma^{(2)})^2)$. This has a fixed
upper side factor in both schemes and fits even the smallest
physical period for large $s_1$. Use (1) separately to reach
this common box. Both bare sides, shifted coefficients, probes
and radii $M_{q,N_2}^{(2)}=M_{\bar q,N}^{(1)}$ agree exactly.
The two estimates ratio (1) on this single number, followed by
the positive square root and return via (1), imply
\[
 |\beta_q^{(2)}-\beta_{\bar q}^{(1)}|
       \le C(1+y_q^{(2)} S_{y_q^{(2)}}^{-1/2}).
\]
When $N_2<\sigma+3H$ use $q=N_2$, $\bar q=N$ directly
with left side zero.

In either case return to $s,\sigma$ using the two $\Delta$
bounds of trajectory §2 and orderstep §4 over just these
intervals. This gives
\[
 |(\beta_\sigma^{(2)}-c_\sigma^{(2)})
     -(\beta_s^{(1)}-c_s^{(1)}-\delta)|
     \le C(Z^{.01}+X Z^{21} S_X^{-1/2})\le r_\sigma^{(2)}/100 .
\]
The second inequality follows by increasing $s_1$ since
$Z^{51}S_X^{-1/2}\to0$. Thus the relative deviation is
$\le5/16+1/100<1/3$. If $\sigma>0$ the next integration is
allowed. Taking adjacent radii ratio at most $11/10$,
its deviation is at most $11/30+1/40<1/2$ from the same
increment bound, contradicting the stop. Hence $\sigma=0$.
The initial sum estimate at $s_1$ sharpens this to
\[
             |\beta_0^{(2)}-x^{(2)}|<r_0^{(2)}/40 .
\]
The actual auxiliary terminal value can vary with period and
depth. The original gauge, wave and three mass conditions
remain exactly those of trajectory §§1–3.

## 4. Returning the vacuum

On the common intermediate box for $s_1,0$, independent of
the cutoff, both descriptions have the identical partition.
By ratio §1 their extracted scalars differ by at most $C$
per site. By (1) this persists after returning to the physical
side, with equal site counts there. By vacuum (5) on the selected
periods and past their individual onsets we obtain
\[
                  e^{-u_0^{(2)}}\mathcal Z\ge e^{-C V_0^{(2)}} .
\]
At each subsequent fixed level the finite scalar increments
give the same form with a level-dependent constant. Along
this subsequence all limits already taken of bare functionals
persist. Equality of the entire bare polynomial includes its
saturated coefficients. Renormalized columns and coincident
products still require their own common prescription.
