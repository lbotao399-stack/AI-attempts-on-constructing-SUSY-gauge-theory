# One microscopic current direction for the two seam laws

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the fixed history of
[Magnetic denominators](magnetic-denominators.md), including
any signed permutation of its two magnetic transitions.
Take a fixed box with nonzero limiting A denominator.
For a word $W$ of the original bilinears, curvature–spinor
fields or dimension-four fields, put
\[
   [W]_B=\mathcal Z_A^{-1}\int_B W,\qquad B=A,P .
\]
In P the same A expressions are used in each lift, with
the appropriate spin transition. We use separated supports
for the labels of $W$ here. We prove that at each cutoff
there is one unit vector $u_N$ in the two reference
current coordinates of a chirality such that
\[
 \left|\left[\sum_\mu J^{u_N}_\mu(\partial_\mu f) W\right]_B\right|
         \le C_{d,f,W}(C/L)^N                                      \tag{1}
\]
for either seam law. The supports of $W$ stay a fixed
positive distance from $\operatorname{supp} f$. One can
take any smooth compatible $f$, in particular the complement
of a local bump in P. The same vector works for both
components, and the reflected vector has the conjugate
statement. The point here is the common choice before
either cutoff limit. Rechoosing a current in P could
change a mixed flux.

## 1. The two equations in the original measure

Use the ordered letters and the two rows of
[Current (9)–(9b)](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md).
For clarity the force is defined by differentiation of
the **full** weight. For the link derivative at both
ends in [Ward (2)](../overlap_adjoint_20261205/ward20_current_and_defect.md)
write $\mathcal X_\nu^a$. If $b=\beta_{\rm bare}$,
$g^2=4/b$ and $W_{\rm tot}$ is the gauge weight,
then
\[
       W_{\rm tot} E_\nu^a=(g^2/2)\mathcal X_\nu^a W_{\rm tot}.
\]
Thus in a weak neighborhood the linear part of $E_\nu$
on the curvature derivative stencil is
\[
                 \frac{b+2\kappa_{\rm collar}}{b}
                    \sum_\mu \nabla_\mu F_{\mu\nu}
\]
in the reading on linear curls. To check the coefficient,
the clover on a linear curl is its value at the center
because the four shifts cancel. The two incident faces
in each transverse direction give the difference of
the curls at their centers. The two endpoint derivatives
give its average along the link direction with the sign
of Ward (6). For the action coefficient use
[Bare rows (3)](bare-rows.md). The log of the **residual**
$W e^{\kappa_{\rm collar} r^2}$ starts at order four.
The unadjusted smooth collar has a quadratic term.
With the full quadratic price used to define $g^2$
instead, the displayed ratio becomes one and the whole
second row is scaled by the same factor $b/(b+2\kappa_{\rm collar})$.
Both conventions give the same space of equations.
We keep the former convention.

Use the plus output, charge $-1$ modulo four and
write $\mathcal E_1=2\gamma(F)\cdot P_+ DP_-X/(h t_N)$.
For the second row use the charge projection of
\[
  \frac{1}{h t_N}\sum_{\nu,a}\gamma_\nu
   \left\{ E_\nu^a X^a+
        \frac{g^2}{4}X^a X^T C D_{\nu a} X+
        \frac{g^2}{2}
        \left(\tfrac12\operatorname{Tr}(D_{\nu a}) X^a
                       -(D_{\nu a}X)^a\right)\right\},
       \qquad D_{\nu a}=\mathcal X_\nu^a D .                         \tag{2}
\]
In the trace term the trace is on the whole differentiated
one-particle matrix, not just its onsite block. All open
terms are based at the marked site. Use physical field order
even at coincidence. The near annihilator moves in Current
§4 give the two linear contacts in (2). In detail,
$DX\Psi=(D-1)C^{-1}X^\dagger\Psi$ holds on the actual
filled range. Moving the removal to the bra kills it
except for its onsite brackets. In the Haar equation the
derivative of the transport contracted with its own
generator vanishes by antisymmetry of the structure
constants. The ket variation is the quadratic in
$\lambda=X-C^{-1}X^\dagger$ with matrix $-C D_{\nu a}/2$
before field-order conversion. The cubic ordered term
changes sign relative to the linear one. A bracket
inside the quadratic gives the half trace and the two
brackets against the leading $X^a$ combine into the
last term. Hence no gauge derivative of a measured
propagator is used. Both equations are valid also when
the empty component of the ket vanishes. The projection
to one charge is allowed in A and P by the index rule of
Magnetic denominators §2, decomposing the spectator first.

A bracket meeting $W$ in either equation needs a kernel
with range at least $c_{f,W}/a_N$. Use the Wilson
polynomial extension of [Reflection rate §1](reflection-rate.md)
on $D$ and its differentiated series on $D_{\nu a}$,
with the differentiated path passing through the marked
edge. Each retained term then has the same two endpoint
bounds with a polynomial in path length and an extra
exponential $e^{-c/a_N}$. Reduce repeated signed
coordinates on the combined raw list as in Physical step
§6. This includes a bracket at a remote site even if the
remote letter sits on a spectator. Raw $X^\dagger$
has the same slot cost as $X$ by exchange of its
two creation and removal components before the first
transfer. For a fixed list the undifferenced bound
per linear step is at most $CL^4$. A joined coefficient
has at most the number of labels minus one nonlinear
vertices after collecting the unmarked background.
Thus the cost of the remaining transfers, position sums
and stencils is at most a fixed power of $a_N^{-1}$,
absorbed by decreasing the rate. In P apply the absolute
bounds of Magnetic denominators §2 with the same inverse
A denominator. Consequently for $j=1,2$,
\[
        \left|[\mathcal E_j(f) W]_B\right|
                   \le C_{d,f,W}e^{-c_{f,W}/a_N} .                 \tag{3}
\]
As usual the left side sums $f(a_N o)$ over the bare
sites. This bound does not divide by the pointwise
Pfaffian or a P denominator.

## 2. The five coordinates

We give the estimates needed to return (3) to the same
bare current in P. The positions are in the original
fixed lattice units at each step. The spinor readings
are $v\in\mathbb C^2$ on a profile of slope one and
$x\in\mathbb C^3$ on the constant profile. The two
slope tests are the current directions
$S_\mu=\gamma(F)\gamma_\mu X$ and $T_\mu=F_{\mu\nu}\gamma_\nu X$
with the minus letter and adjoint indices summed.
The constant-profile stencils are their central divergences
and $(\nabla_\mu F_{\mu\nu})\gamma_\nu X$, all in
$(h t_s)^{-1}$ units, as in Current (7).

Here is a count without assuming continuum rotation
invariance. On a determinant-one signed permutation $R$
let $V=\operatorname{Tr}R$, $F=\operatorname{Tr}\wedge^2 R$,
$A=1+\operatorname{Tr}\wedge^2_+R$ and
$B=1+\operatorname{Tr}\wedge^2_-R$. If $p,m$ are the
two lifted spin characters, then $p^2=A$, $m^2=B$
and $pm=V$. The five multiplicities for the undifferentiated
current contracted to the output spinor, its derivatives,
the curvature derivative after Bianchi, and the two allowed
cubic types are the averages of
\[
       V F,\quad V^2 F,\quad V^2(F-1),\quad
                         A^2-2A,\quad A(B-1).
\]
Indeed $\wedge^3$ is a vector and the three identical
adjoint letters contracted with the color epsilon are
spin-symmetric. The charge $-1$ allows either three plus
or one plus and two minus letters. Average over the
$192$ rotations to get $0,2,1,0,0$ respectively.
The $F\nabla X$ channel has the same two contractions
as a derivative times a current. The first two stencils
are independent on it by taking a derivative in the
curvature plane and then one transverse to it. The
third reads the remaining divergence of curvature.
The weight-$7/2$ constant test is forbidden. A lower
weight single gluino is excluded by color. The
derivative and constant spaces in the profile are
independent before summation by parts.

At each original step take the moment and the direction
exponent three for this one odd label. Use the norm
$\max_{0\le j\le3} a_s^j\|\partial^j f\|_\infty$,
since the descendants of its anchor are confined to
the ancestral block. Other roots joined to it keep their
ordinary norm. We record the details of Current (2)
that are needed beyond the two-moment application of
[Physical step](physical-step.md).

* For subsidiary terms the extra direction power on
  an unmarked support costs at most $C(1+b)(1+n)$
  per hit on cover $n$ and there are at most six hits.
  A slot at distance $d$ on the read also satisfies
  $d\le C(1+n)b$. The spare cover and the positive
  power of the small link unit or the seed gain in
  Physical step §§3–4 pay these costs. A third moment
  on the difference from a curved end can decrease the
  fixed decay bound by $C L^3$ at rate $c L^{-3}$.
  In the original four-filter bound of
  [Linear §2](../overlap_adjoint_20261205/overlap_division_linear_dec24.md)
  this still leaves $C L^{-11}$. Terms with contractions
  cost $O(L^{-8})$ by the original choice of $h$,
  and long terms cost $O(L^{-6})$ by the short cutoff.
  At bare startup the true weighted force uses Bare
  rows (1), paying the factors $(h t_N)^{-1}$ on
  failures with the same flag gain. In a good chart
  its value before this normalization is $O(t_N)$
  and its normalized derivatives have the same bound.
  The other terms containing $g^2/t_N$ are bounded
  by the two endpoint sums and tend to zero at fixed
  $h$. The spinor channel therefore has bounded input
  norm at the actual cutoff.
* On a principal one-slot term use the gradient removal
  of [Root gauge §5](root-gauge.md) with potential
  through degree two. The successive difference bounds
  on the stationary potential through order three are
  $C L^{-1-j}(1+|z-o|/L)^3$. The alias sum here has
  at worst three extra powers in one index with at
  least six box factors on the gauge leg. The sum in
  that index is dominated by $C\sum_{n\ge1} n^{-3}$.
  The potential Taylor remainder costs $C L^{-4}$.
  After gradient removal the two retained pieces
  are a constant curl and a linear curl, at costs
  $C L^{-2}$ and $C L^{-3}$. Two surviving derivatives
  already cost $C L^{-4}$. On the one open spin end
  we need only two differences, at costs
  $C L^{-3/2-j}$ for $j=0,1,2$ by
  [Step, Lemma 2](../overlap_adjoint_20261205/overlap_composite_step_dec25.md).
  The powers on this end are multiplied by the input
  position moments only once. For the output third
  moment use the lifted kernel at its fixed positive
  coarse decay rate before summing. In the tail
  $d>L$ use $(1+d/L)^3\le8(1+d)^3/L^3$ and the
  separately subtracted constant and slope. Thus
  the constant curl times a constant slot is the
  $7/2$ reading. The constant curl times the linear
  slot and the linear curl times the constant slot
  give the $9/2$ readings. All further terms cost
  $C L^{-11/2}$. Derivatives on a band projection
  of a linear slot test leave only lower readings.
* Three open ends have leading cost $L^{-9/2}$ and
  one end difference suffices after their constant
  test. Five or more ends cost at most $C L^{-15/2}$.
  For the output readings on the stencils, nonprincipal
  spin aliases vanish through first order by the fourth
  power of the centered box, and the gauge aliases
  vanish through second order. Thus the slot test
  scales by $L^{-3/2}$ with another $L^{-1}$ on a
  slope. Curl tests scale by $L^{-2}t_s/t_{s+1}$
  with another $L^{-1}$ on a linear curl. Origin
  shifts on the input produce only lower readings.
  A derivative on a transport at flat links costs
  $C_L(1+b)^C t_s$ in the small directions.

Consequently a label with $v=x=0$ has norm at most
$C L^{-11/2}$ times input norm per child. The profile
Taylor terms use respectively the constant bound,
$L^{-1}L^{-9/2}$ and $L^{-2}L^{-7/2}$. In a slope
reading at the parent the displacement term multiplies
the induced weight-$7/2$ reading on the child constant
profile. It costs $C L^{-11/2}$ since that child's
input reading is zero and the constant coarse test
has no Taylor remainder. Denote by $D_s$ the section
of the five readings obtained by returning the
stencils, and by $A_s$ the matrix of their summed
transfer from $s+1$. With $L^4$ children we obtain
\[
   \|L^{1/2} A_s-(t_s/t_{s+1})1\|\le C/L,\qquad
   \|A_s^{-1}\|\le 2L^{1/2},\qquad
   \|\mathcal R_s\|_{\ker(v,x)}\le C L^{-3/2} .                     \tag{4}
\]
Here $\mathcal R_s$ is the summed transfer followed
by removal of the new readings. For the section itself
take the summed transfer of $D_{s+1}$ times $A_s^{-1}$.
Split $D_{s+1}$ into the compact reading stencil and
its complement. Their contributions to the returned
norm are at most $C_0$ and $(C/L)\|D_{s+1}\|$ after
increasing $C_0$ once. Taking a bound $2C_0$ and
choosing $L$ thereafter proves (4) inductively.
The estimates are on the actual A trajectory. We
make no charge-channel reading on a rotation-breaking
magnetic background.

## 3. An explicit choice at the cutoff

Use the ordered products $A_{s:t}=A_s\cdots A_{t-1}$.
For an equation row start with $c_N=(0,x)$ and
$Q_N=\mathcal E-D_N c_N$. At step $s$ let $z_s$
be the five readings of the summed image of $Q_{s+1}$.
Define $Q_s$ by removing $D_s z_s$ there and
$c_s=A_s c_{s+1}+z_s$. Thus (4) implies
\[
 \begin{split}
 |Q_s|+|z_s|&\le K(C L^{-3/2})^{N-s}\quad (s<N),\\
 w(\mathcal E)&=A_{0:N}^{-1}c_0
          =c_N+\sum_{s<N}A_{s:N}^{-1}z_s=c_N+O(1/L).               \tag{5}
 \end{split}
\]
The initial constant readings, in the indicated order, are
\[
          x(\mathcal E_1)=(1,0,1)+o(1),\qquad
          x(\mathcal E_2)=(0,0,1+2\kappa_{\rm collar}/b)+o(1).
\]
Indeed $2D(p)=\mathrm i\gamma_\mu p_\mu+O(|p|^2)$.
The Clifford identity in Ward (6) on affine curvature
and linear slot tests writes the first expression as
the first divergence plus the third stencil. The
Bianchi and product differences vanish in these readings.
For the second expression use the full force computation
of §1. The remaining terms in (2) cost $C_h g^2/t_N$
on these tests. No term is being removed from the
actual finite rows.

Let $w^j=w(\mathcal E_j)$ and $b_j=x_3(w^j)$. Put
\[
 k=(b_2,-b_1)/\sqrt{|b_1|^2+|b_2|^2},\qquad
 w=k_1w^1+k_2w^2=(v,x_1,x_2,0),\qquad
               \hat u=(x_1,x_2)-v .                               \tag{6}
\]
There is no conjugation in the numerator of $k$.
Indeed the nuisance coefficient is a linear functional.
For large $L$ and then large $N$, $|k_1|\ge1/2$
and $|\hat u|\ge1/4$ by (5). These bounds are independent
of the period. The full bare operator $D_N[w]\,(f)$ is
therefore
\[
 -\frac{a_N}{h t_N}\sum_{o,\mu}
       (\hat u_1 S_\mu+\hat u_2 T_\mu)(o)\,\partial_\mu f(a_No)
              +\text{central-difference error} .
\]
The central differences are skew under summation by
parts also through a seam with the compatible spin
sign. The error is a current with the additional
factor $a_N^2$ and profiles bounded at every fixed
order by the integral Taylor remainder. Its two
components can point in directions other than
$\hat u$.

For the normalization write $B_s=L^4 M_s^{(7/2)}$
on the two current coordinates in the original scheme,
using the same slot and link units in the bare basis.
Let $u_N$ be the unit vector along $B_{0:N}\hat u$
with overall sign chosen consistently with (6).
With $c_d$ absorbing the fixed reference unit conversion
the coefficient $\lambda_N$ of the unit flux satisfies
\[
 |\lambda_N|\ge c_d a_N (L^{1/2}/2)^N,\qquad
       \operatorname{cond} B_{0:N}\le 4^N .                         \tag{7}
\]
Here $B_{0:N}=B_0\cdots B_{N-1}$. Indeed the leading
multipliers are $L^{1/2}(t_s/t_{s+1})$ with relative
error $C/L$ by Physical step §6. The factors for
a single bare current include precisely the
$(h t_N)^{-1}$ already displayed. The transported
central-difference error after division by $\lambda_N$
is bounded by $C a_N^2 4^N$ in the reference units.
In particular this estimate allows a direction change
of that error.

Subtract the exact bare $D_N[w]$ from
$k_1\mathcal E_1+k_2\mathcal E_2$. At level $s$ the
remaining coefficient of $D_s$ in A is precisely
$-\sum_{t<s}A_{t:s}^{-1}z_t$ for the same combination.
The negative sign follows by starting at $s=0$ where
this coefficient vanishes. By (4)–(7) the resulting
**whole** residual divided by the flux coefficient
has level bounds
\[
               k_s=C_d(C/L)^N L^{3s/2} .                           \tag{8}
\]
This is an odd insertion, with no numerical scalar.
Its contact with a separated word is estimated next.


## 4. Keeping the cancellation on changing seams

Keep the A stencils, $k,u_N,\lambda_N$ in P. A short
support of the bare residual has exactly the same
lifted coefficient in both integrals. The part of the
kernel reaching a full period costs $e^{-c n_N}$
times a fixed power of $a_N^{-1}$. Apply the one-label
telescope used for [Trace contrast (11)](trace-contrast.md)
to (8) before adjoining a spectator. For a test
supported on a single short chart use the corresponding
open lift in both laws. The mark at a fixed root is in
the block of its descendants. This lets us compare
smooth sections in that lift without assuming a
global constant spinor on the A torus. The error
at level $s$ is bounded by
\[
 C_d(C/L)^N \sum_{t\ge s}(C L^4)^{t-s}
                (x_t L^t)^C e^{-c T_t} L^{3t/2},
       \qquad T_t=(n_t/b_t)^{3/4}.
\]
The sum is bounded even at $s=0$. A finite partition
of any compatible P test into such charts preserves
the estimate because each term uses the same universal
coefficients in (6). In particular the comparison
does not transport a constant spin test across the
thermal seam.

For a fixed spectator the individual low columns and
their products at level $s$ cost at most a fixed power
of $L^s$ in either seam law. This follows for the
singletons from the one-mark estimate with their
ordinary bounds and for each separated union by the
joined cover below. If a singleton carries an A
subtraction, include its change of emitted number
as in Trace contrast (11). At the first meeting of a
subset containing the residual with a spectator, the
complete cover gives $e^{-c_{f,W} L^{19s/20}}$
at level $s$ for sufficiently large $s$. Every
polynomial in $x_s,L^s$ from (8), the other marks
and the $CL^4$ transfer down from that meeting is
summable against this gain. In detail one may sum
over the tree of joins on the finite list, transporting
each unjoined line by its separate bound and paying
the first meeting with each other component. There
are at most $|W|$ joins. The scalar emitted by any
join is counted at its actual root before summing sites.
Terms with no meeting use the absolute product at
level zero and (8) directly. Thus after the A division
the cost remains $C_{d,f,W}(C/L)^N$. For the central
difference error the same calculation uses ordinary
current bounds times its factor in (7). Finally (3)
has this bound even after division by $\lambda_N$.
This proves (1).

In particular a magnetic singlet current is periodic.
If $f$ is one on an open neighborhood of a current
probe $J_\mu(\chi)$, apply (1) in P to $1-f$ with
that probe. The magnetic expectation of
$\bar J(\partial f)J_\mu(\chi)$ tends to zero in A
units. The constant needed in this argument is not
an allowed global test in A. In A the same local
flux can have a scalar expectation. No conclusion
about the vanishing of that expectation follows
from (1) alone.
