# A uniform choice of supercurrent beside arbitrary physical fields

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Work in A on the bare sequence of
[Zero selection](zero-selection.md). All fields below use the
prescription of [Fixed period](fixed-period.md). In particular
the spectators may be of arbitrarily high fixed weight. Allow
coincident tests **among** them with that prescription. No
source at a measured elementary link is needed here.

Write $a_N$ for the microscopic spacing and $M_{s,t}=a_s/a_t$
for the increasing history. Use $J_N$ of
[Separated currents (6)–(7)](separated-currents.md), in its
original units, at exactly this cutoff. For any smooth compact
test $f$ with the spin transition and any fixed spectator
list $W$ a positive distance from its support, we show
\[
     \left|\omega_{d,N}\left(J_{\mu,N}(\partial_\mu f)
                                         \,T_N(W)\right)\right|
                  \le C_{d,f,W} a_N^{1/2}.                          \tag{1}
\]
Here $T_N$ includes the local and numerical subtractions on
every sublist. Use the same vector for both spin components.
The reflected current satisfies the reflected estimate. We
can enlarge the fixed ratio of the original prescription in
advance to absorb its fixed per-step losses. There is no
uniformity claimed in the period before the cutoff limit.
In particular the identity after taking the two limits
holds with the very currents of the mixed vacuum measurement.

## 1. Four rows in a space of five

We give a direct argument inside the higher prescription.
It avoids first normalizing the variation of a possibly
small raw current. Compare
[Breaking §§2–4](../overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md) and
[the corrected equation rows §§1–3](../actual_corrected_high_products_joint_sources_20261231/higher-Breaking-FieldEq-reference-and-contacts.md).
Use the five coordinates of Separated currents §2. No
additional chiral spinor appears at a change of step ratio.
The signed permutation group and the charge projections
act on the actual regular coefficients and the conditional
rules, since the lists of transports, both endpoint placements,
the full mark support and the wave windows transform together.
The rank rule projects charges modulo four. No continuous
rotation of an interacting field is used in the count.

At the microscopic level take the two equation rows of
Separated currents §§1,3, now in units $1/(h_N t_N)$.
Add two exact summation-by-parts rows, one for each of
the two stencils $C_\mu=S_\mu,T_\mu$:
\[
   \sum_{o,\mu}\big\{ f(a_N o)\nabla_\mu C_\mu(o)
        + (\nabla_\mu f)(a_N o) C_\mu(o)\big\}/(h_Nt_N)=0 .          \tag{2}
\]
Both differences here are centered **unit** differences.
The product is periodic. Use the five readings $(v_1,v_2,
x_1,x_2,x_3)$ of Separated currents, measuring the profile
slope in the spacing $a_s$ at level $s$. These are the
two slope currents and the three undifferentiated-profile
weight-$9/2$ coordinates. In particular the $x_1,x_2$
readings use the differences of the whole currents.
The four columns of initial readings tend to
\[
                  C_*=\begin{pmatrix}
                      0&0&1&0\\
                      0&0&0&1\\
                      1&0&1&0\\
                      0&0&0&1\\
                      1&1&0&0
                     \end{pmatrix}.                                \tag{3}
\]
A simultaneous nonsingular fixed change of the five
readings is harmless. For (2) the coefficient of the
slope on the last term is exactly one. In the two
equations the curl and its difference follow from the
actual first symbol $2D(p)$ and the full weighted link
derivative as in Separated currents (2). In particular
the last reading in column two contains the factor
$1+2\kappa_{\rm collar}/\beta_{\rm bare}$. At increasing
$h_N$ the terms with two extra slots cost at most
$C g^2 h_N^2/t_N\le C t_N$ since $h_N^2\le S_N$ and
$g^2\le C t_N^2/S_N^2$. Terms decreasing degree are
bounded with the original physical signs. With just
one spinor in the gauge row there is no double deletion
on that spinor. In the spin equation the clover has
no odd letters to delete. We retain all force and
coefficient derivatives. The weighted collar, its
clipping at failure and the startup bound are those of
[Bare rows §1](bare-rows.md) and
[Physical step §6](physical-step.md).

## 2. Elimination on the bare readings

Use the one-variable projection of
[Field equations §3](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md)
on this spinor multiplicity space. We include the argument
since an error of order one in the first-moment units
would affect normalization. The profile is read at the
physical anchor of the stencil. At level $s$ this anchor
lies within $C a_s$ of its ancestor, irrespective of how
far the kernels in the row travel. Thus the profile norm
for this variable can use $a_s^l|\partial^l f|$ through
the fixed Taylor order, in place of $(b_s^2 a_s)^l$.
At a step with $L=a_s/a_{s+1}$, a translated profile
monomial in these units has argument $(z+\delta)/L$,
$|\delta|\le C L$. The derivative coefficient is
$1/L$. The shift of a linear monomial tests a constant
profile of weight $7/2$, absent by the character count
of Separated currents §2. Use the five-dimensional
section $D_s$ rebuilt for these units, with $D_N$ the
bare stencils using the actual first derivative for
the two slope coordinates.

Write $\mathscr T_s$ for the transfer summed over the
children and $A_s$ for its matrix on these sections,
so $\mathscr T_s D_{s+1}=D_s A_s$. For all sufficiently
late $s\ge s_0$ the following bounds hold with
$\epsilon=1/100$, including a change of stage:
\[
          \|A_s^{-1}\|\le L^{1/2+\epsilon},
       \qquad
          \|(1-D_s P_s)\mathscr T_s Q\|
          +|P_s\mathscr T_s Q|
                    \le L^{-3/2+\epsilon}\|Q\|,\quad P_{s+1}Q=0 .   \tag{4}
\]
Here $P_s$ is the five-coordinate reading, $P_sD_s=1$.
Indeed on the complement the constant-profile cost per
child is $C_jL^{-11/2}$ by Physical step §6. The
linear term uses $L^{-1}$ and the weight-$9/2$
estimate after its $7/2$ zero, and the remainder uses
$L^{-2}$ and the minimal weight. The transfer on the
compact columns is $L^{-1/2}(t_s/t_{s+1})(h_s/h_{s+1})$
times the identity up to an error $C_j L^{-3/2}$.
These statements follow as for Separated currents (4)
with the higher-order filters. In particular both
the constant derivative stencils and the slopes
have one curvature and one slot. The diagonal factor
from the slot is at least $1/2$. The bounded return
of the sections follows by splitting off the compact
column and applying the complement bound, as in
Fixed period §2. The constants including the norm
of $P_s$ and the sections are absorbed by $L^\epsilon$
on delaying each stage, using the prescribed pre-ratio
bounds. The same calculation for the minimum current
multiplier $B_s$ on undifferentiated currents gives
$\|B_s^{-1}\|\le L^{-1/2+\epsilon}$.
Levels below $s_0$ are fixed. One can take $s_0$ as
reference throughout.

For any one of the four full rows $R$ decompose
$R=D_N c_N+Q_N$. Compute the vectors $z_s=P_s
\mathscr T_s Q_{s+1}$ and remove $D_s z_s$ from that
transfer to get $Q_s$. Set
\[
        w(R)=c_N+\sum_{s_0\le t<N} A_{t:N}^{-1}z_t,\qquad
          A_{t:N}=A_t\cdots A_{N-1}.
\]
All four initial remainders are bounded in the fixed
low norms. The inverse products multiply in reverse
order. Thus
\[
  |w(R)-c_N|\le C\sum_{s_0\le t<N}
         M_{t,N}^{-1+2\epsilon}=o(1) .                             \tag{5}
\]
Here every summand contains the last ratio which tends
to infinity. The complete return of $R-D_N w(R)$
at $s\ge s_0$ is
\[
    Q_s-D_s\sum_{s_0\le t<s} A_{t:s}^{-1}z_t,
         \qquad \text{of norm at most }
       C M_{0,s}^{\epsilon} M_{s,N}^{-3/2+\epsilon}.                \tag{6}
\]
This follows by subtraction in the original recursion.
In the sum use $M_{t,N}=M_{t,s}M_{s,N}$, with the spare
power $1-2\epsilon$ summable over the earlier levels.
The extra $M_{0,s}^{\epsilon}$ allows for the section
norm. Equations (4)–(6) do not require any inverse of
a raw field equation.

By (3),(5) the updated four columns are uniformly
independent. Their last three coordinates have rank
three. Choose a unit coefficient vector in the kernel
of those three rows. Its image in the first two
coordinates has length at least $c>0$. Thus the
combination represents a **pure slope** at the bare
end up to the residual in (6). In the current reference
coordinates the length of this pure slope is bounded
below by
\[
           c a_N M_{s_0,N}^{1/2-\epsilon}
                     \ge c' M_{0,N}^{-1/2-\epsilon}.               \tag{7}
\]
Indeed each slope in $D_N$ carries the factor $a_N$
and the bare minimum-current normalization, and the
current transfer is $B_{s_0:N}$. Changing any fixed
initial reference costs a bounded inverse. No replacement
of an approximate slope by a finite difference is needed
in (7), since (2) was used as a full row, including its
remainder. Normalize by this length to obtain a unit
current direction $v_N$ in the increasing prescription.

## 3. Arbitrary spectator lists

After (7) the remainder on each level is bounded by
\[
       C M_{0,N}^{-1+2\epsilon} M_{0,s}^{3/2} .                    \tag{8}
\]
For the finitely many earlier levels the one-label estimates
with fixed constants suffice. This remainder is odd and
emits no independent number. We detail how the separation
from $W$ is used. In the density before pairing, follow
the unique variable of the residual. Before a first
joint coefficient with a spectator its complete linear
sum is (8). This includes the projected pieces accumulated
from the coarser levels in (6). Keep that sum together.

For fixed $W$, (2) of Fixed period bounds the individual
spectator subsets at level $s$ by $C_W M_{0,s}^{C_W}$,
with their contact terms included. Previously emitted
scalar factors are outside the subsequent steps. Their
renormalized sums are bounded at fixed period by Fixed
period §3, and their tails down to an intermediate level
cost at most a further power of $M_{0,s}$. A nonempty
first join of the distinguished variable with any such
subset at level $s$ reads both separated regions. The
complete output cover therefore gives an extra factor
\[
                      C_{d,f,W}\exp(-c_{f,W} M_{0,s}^{9/10}).
\]
This follows by the support estimate of
[Volume currents §2](volume-currents.md), with a finite
initial segment absorbed into the constant. The profile
descendants of a coincident counterterm remain inside
the common support of its arguments. In particular
erasure of the support of an emitted scalar has to be
performed **after** the estimate at its join. For the
profile of the distinguished variable only the original
anchor is used. When applying the separated bound to
a joint test one may keep that variable at its actual
test $f$ and all other variables at their actual tests
as well. In particular no loss from changing the
profile length is iterated.

Below the first join, count at most $|W|$ nonlinear
vertices along this line. The undifferentiated linear
bound with the child sum costs at most a fixed power
of $M_{0,s}$ over the remaining levels. Indeed the
pre-ratio constants can be absorbed by $L$ after
delay, and subsidiary marked terms have the small
factor of Physical step §6. The number of choices of
the remaining join levels is at most $(1+s)^{|W|}$.
The factors from the spectator subsets and nonlinear
bounds are polynomial in $M_{0,s}$ too. Summing the
first join by the exponential above therefore preserves
$C_{d,f,W} M_{0,N}^{-1+2\epsilon}$. The term reaching
the terminal level without a join uses (8) there and
the absolute terminal exponential with the one physical
division. Numerical translation corrections on sublists
of $W$ are bounded at this period. There is no local
subtraction joining the residual and $W$.

For the two equation rows, the identity before the
hierarchy acts on the **complete** source polynomial.
For example the gauge variation hits the coefficient,
every transport and either one or two spectator letters
in the last two terms of
[Field equations (3)](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md).
Every strictly local derivative on the exterior vanishes
for sufficiently fine spacing. A remaining bracket has
a path of length at least $c_{f,W}/a_N$. To check the
exponential estimate of Separated currents (3) here,
expand the physical starting counterterms on each
subset of $W$. They are compact stencil columns on
a diagonal or numbers, with coefficients of at most
power growth in $1/a_N$ by the finite lift and scalar
sums of Fixed period §§2–3. The coefficients do not
vary with the integration variable. The path expansion
of the overlap and its differentiated series in
[Reflection rate §1](reflection-rate.md) leaves an
exponential after the fixed derivative losses, also
when two open ends enter a single spectator. Transfer
the resulting fixed list with the same absolute
single-line and finite-join bounds as above, now
allowing a power of $M_{0,N}$, and the same terminal
division. This gives $C_{d,f,W}\exp(-c'_{f,W}/a_N)$
even after (7). Equations (2) are identically zero
in the original sources. Consequently the direction
$v_N$ satisfies (1) with exponent $1-2\epsilon$
in the increasing reference.

## 4. Alignment by one nonzero divergence test

Use the same fixed period. In the original two current
coordinates there is a single linear measurement $l_N$,
given by a divergence with a separated low spectator,
with
\[
                   c_d\le\|l_N\|\le C_d                            \tag{9}
\]
along the chosen depths past onset. For the lower bound
use the derivative test of Mixed normalization §3 at
a sufficiently fine **fixed** resolution. The second
current direction in that test has nonzero divergence
paired with its reflected divergence. One may choose a
component giving a nonzero entry. Conversion of the two
directions back to the reference has bounded inverses
at that resolution, so one of the fixed basis tests
has nonzero limit. For the upper bound use Fixed period
§4 with profile derivatives. These are measured correlation
bounds, with no lower bound on a Ward defect assumed.

Use the exact cutoff comparison $U_{d,N}$ of Fixed period
(5). The isomorphism on the 24 fields restricts to
an isomorphism on the two-dimensional space of current
intertwiners. Indeed both lists intertwine the proper
signed permutations and the charge projection, and
the multiplicity two is Separated currents §2.
Use fixed basis norms on this space. Let
$v_N'=U_{d,N}^{-1}v_N$ in original coordinates,
and let $u_N$ be the original unit direction. Then
\[
 \begin{split}
    c_d\le |v_N'|\le C_d,\qquad
    |l_N(v_N')|&\le C_d a_N^{1-2\epsilon},\\
    |l_N(u_N)|&\le C_d a_N^{3/4}.                                  \tag{10}
 \end{split}
\]
The first measurement uses §3 with a converted
bounded low spectator. No joint contact term occurs
between the two disjoint tests. For the second use
Separated currents (1), choosing the fixed ratio with
$C/L\le L^{-3/4}$ in that estimate. The depth in
the latter bound belongs to the original history.
The mesh is identical in (10).

Choose a unit complementary vector $b_N$ with
$l_N(b_N)=\|l_N\|$. In the decomposition along this
vector and the one-dimensional kernel the coefficients
of both measured vectors on $b_N$ are $O_d(a_N^{3/4})$.
Their kernel projections have norms bounded above and
away from zero by (10). Hence there is a scalar
$\lambda_N$ bounded with bounded reciprocal at this
period such that
\[
                  u_N=\lambda_N v_N'+O_d(a_N^{3/4}) .             \tag{11}
\]
This comparison leaves the phase of the original
current unchanged. In particular the scalar on the
reflected current is the conjugate. Convert (11)
back to the increasing references and apply the
bounded fixed-period tests to the error with the
same $T_N(W)$. This proves (1), with spare powers.

For any fixed compactly supported shell deformation
in a lift, take the cutoff limit first and then
the period limit on Zero selection §3. The two
fluxes differing by this deformation give the same
answer beside every fixed separated list by (1).
Splitting a shell plateau into separate plateaus
therefore gives the graded derivation rule on words
with separated factors. In particular the microscopic
integrated operations of [Ward density §2](ward-density.md)
have this property in their shell order, since in a
nested list the inner variations miss the outer
currents. None of these statements replaces the
individual lattice variation or its density correction
by zero at a coincident insertion.
