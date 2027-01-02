# A merged insertion with arbitrarily many profile positions

OpenAI Codex, 2027-01-01. Use
[the full source calculation §§2–4](../../research/overlap_adjoint_20261205/overlap_full_action_rows_dec26.md),
[its projection §§2–4](../../research/overlap_adjoint_20261205/overlap_full_action_projection_dec26.md)
and [numerical averaging §§2–4](../../research/overlap_adjoint_20261205/overlap_full_action_averaging_dec26.md)
with [onecontact](onecontact.md) and the octet equations.
Keep the original cutoff $N$ at each side $d$, $M=m_N$
with $m_s=M_{0,s}$ and $\omega_s=M_{s,N}^{-1/20}$.
Use the full enlarged profile coordinates of short §1.

## 1. Variation of the untouched labels

Distinguish a source marked 0, possibly enlarged to a
list $A$ already reduced to one occurrence. For each
nonempty list use $w_A=4+\sum_{i\in A}(\Delta_i-4)$,
with the total tops including the test derivatives.
Use $S$ for the exponent on the unused positions with
the actual scalar subtraction of jetlimits (5). Its
field part on $I$ has cost $C_\eta M^{w_I-4+\eta}$
per root by extension (2) at level $N$. This includes
the derivative costs in $\rho_N$ units. Its numbers
have zero link and slot derivatives. Use the ordered
source times field convention, so $S$ is even.

In an occurrence on $A$ take any of deletions (2)
with the shifts and diagonal derivatives on its
joint profile, of raw coefficient cost at most
$C_\eta M^{w_A-4+\eta}$ for every $\eta>0$, including
test derivative prices. Multiply by the ordered
sources of $A$. At a charge projection split the
remaining exponent into its monomial coefficients
and keep the opposite residue on the **whole**
spectator as in deletions §2. Equivalently one can
average all terms under a simultaneous discrete
rotation of the identity. Work first with the full
unprojected row. In the slot order of deletions,
\[
  \delta e^S=(\delta S+\mathsf B_{lm}
                    (\partial_l S)(\partial_m S))e^S,\qquad
   \mathsf B_{lm}=-u\sigma P B_{lm}/2                            \tag{1}
\]
for the gauge row, with zero $\mathsf B$ for the
letter row. Here $u,\sigma,P,B$ are as in deletions
(2),(3), with the row coefficients outside. The
summation-by-parts row gives zero. The order in (1)
follows because applying $\partial_l$ to
$(\partial_m S)e^S$ gives $-(\partial_m S)(\partial_l S)$
in addition to the second derivative. Both ordered
splits of the hit set contribute. In $\delta S$ one
must retain also the mixed derivative of $P$ and
$S$. Stripping the sign from moving a row of parity
$p$ past the sources on $I$, the two first derivatives
on $I_1,I_2$ give the source shuffle times
$(-1)^{b_1 b_2+b_1}$, where $b_j$ is the parity on
$I_j$. Indeed moving the derivatives through their
sources gives $b_1+b_2$ in the exponent and the
second sources cross $1+b_1$. For an ordinary product
with the remaining exponential the corresponding
extra exponent is $b_1 b_2$. Finally shuffle in the
sources of $A$ and convert to physical order once.

Each hit coefficient on $I\ne\varnothing$ is a single
raw insertion on $A\cup I$ with cost
\[
                    C_\eta M^{w_{A\cup I}-4+\eta}.                 \tag{2}
\]
It carries one root, the full connected cover and all
test addresses before any restrictions. For a direct
link hit the site is in the finite stencil. Up to
$J_N+2$ derivatives on it cost $C^{J_N+3}(J_N+3)!$
times fixed powers of $t_N^{-1}$ and letter units
by analytic differentiation of finite products.
The delays of orderstep absorb these into the loss.
For a deleted slot use the chain in deletions §3.
For $\dot D X$ its surviving end may be open. For
two deletions both ends are in the **same** chain
through the varied link, including the case of one
end at $P$. On $n$ blocks the count from the mark,
root displacements, all derivative instructions and
endpoint sums cost $C_{J_N}(1+n)^{C_{J_N}}$ times
the fixed profile weights. The cover of $C(1+n/b_N)$
balls and the block decay pay this cost after increasing
the pre-ratio constants. Use actual lifted addresses
and AP signs, including centered differences. On
failures keep the link predicates and the collar
derivative payment of deletions §3. Compact stencils
use their value bounds there. The powers in (2)
add since $w_A-4+\sum_j(w_{I_j}-4)=w_{A\cup I}-4$.
A field-independent term can be extracted on the
recorded support with its original test addresses.

Beside any exterior word $W$ as in nulls §2, with
positive distance $\delta_0$ from all the active
positions and the stipulated read margins, the error
from hits of $W$ is
$C_d a_N^{-C}e^{-c\delta_0/a_N}$. Use (5) there
with its proof, since one endpoint reaching $W$
already suffices in a double deletion. Measured
arguments here are only those exterior arguments
covered by that estimate. Each further use of (1)
acts on the **unused** exponent and exterior only.

## 2. Projection

For any such raw insertion $U_A$ on $A$ with bound
(2) at $w_A$, write $x=x_0$, $u_i=x_i-x$ and
$g_\beta(x)=\partial_u^\beta\Phi(x,(x+u_i)_{i\ne0})|_{u=0}$,
retaining all remaining arguments. With numerical
pieces on the original support counted as part of the
error insertion, decompose
\[
 U_A=\sum_{\beta} O_N^{\rm ns}(c_{\beta,N};g_\beta)+R_N+G_N .
                                                                    \tag{3}
\]
Here $O_N^{\rm ns}$ is the single field part without
its signed numerical subtraction. The vector $c_{\beta,N}$
belongs to a fixed complement of the limiting null
plane at top $t=w_A-|\beta|\ge w_0$, $w_0=3$ or $7/2$
according to parity. Put $K_N=1+\sum |c_{\beta,N}|$.
Then $K_N$ costs at most a fixed power of $M$,
$R_N$ is a combination of the rows of §1 at their
raw price times $K_N$, and the arrays of $G_N$ alone
at $s$, including extracted scalars at their extraction
step, cost
\[
                    C_\eta K_N m_s^{w_A-4+\eta}\omega_s .          \tag{4}
\]

Indeed use the joint projection of onecontact §2
with every argument separate. The reading includes
all profile monomials of total order through the
assigned top less the field weight. The parent rescaling
and the inverse in jetmaps use the same $L^{w_A-4}$
because the **sum** of profile orders enters the
diagonal. If $w_A<w_0$ use the empty reading with
gap at least one. The projection gives a bare effective
vector of price (2) plus an error bounded by (4) with
$K_N=1$ by the telescoping proof of nulls (2).
On just the diagonal lift replace the derivatives by
$\partial_{x_0}=\partial_x-\sum_{i\ne0}\partial_{u_i}$,
$\partial_{x_i}=\partial_{u_i}$. Moving to $a_N$ units
costs a fixed power of $b_N$ and supplies $a_N^{|\beta|}$
for the normal derivative. Thus apply (3) of onecontact
at each $t$, with the stated complement and raw
coefficient bound $C_\eta K_N M^{t-4+\eta}$.
The corresponding replacement error uses nulls (4)
with that factor $K_N$. Restriction to each $g_\beta$
costs $C\rho_s^{-|\beta|}$ in the remaining test norm,
so the estimates give (4) at top $w_A$. For the
scalar extraction receive the same bound from
the preceding step with a step constant and ratio
power absorbed by the delays. A number at the
original end is simply an initial extraction. This
argument never changes the test addresses of a chain
to those of its leading lift.

## 3. Completing a small insertion

For $G_N$ of (4) there are exponent terms $H_{A\cup I}$
including $I=\varnothing$, obeying
\[
   \omega\left(\left(G_N+\sum_I H_{A\cup I}\right)e^S W\right)
                         =O_{d,\Phi,W}(K_N M^{-1/20})              \tag{5}
\]
coefficient by coefficient. The field part of $H_A$
is zero. For larger sets $B$ it is a diagonal microscopic
lift with test order $l$ and field weight $w$ satisfying
$w+l\le w_B$, with (2) times $K_N$. The even scalar
part uses the uniform mesh
\[
          a_N^4\sum_z(\partial^\gamma\Phi)(a_Nz,\ldots,a_Nz),
               \qquad |\gamma|\le w_B ,                            \tag{6}
\]
with coefficient $O_\eta(K_N M^{w_B-|\gamma|+\eta})$.

To check (5), divide by $K_N$ and run the recursion
of nulls (7) with $A$ as one occurrence and all
its arguments kept. For a larger set use references
above all its subset onsets and positive excesses,
chosen on this set alone, retaining the ordinary
references off the mark. Each forcing has one marked
part. In units $m_s^{w_B-4+\eta/2}\omega_s$ the
zero-reading multiplier costs at most
$C_j L^{-1+\eta/2+1/20}\le1/4$ for small losses.
Use smaller losses on the children as in extension §2.
The upward sum uses $\omega_i\le\omega_s$ at $i\le s$.
This proves (4) for all marked arrays at their respective
tops and the claim about the initial lifts.

For the marked scalars use the Taylor rule of extension
§3 also for $A$ alone, keeping all its arguments, even
when it comprises a single occurrence. A failed lift
or negative top has zero Taylor part. The total
remainder costs $C\sum_s m_s^{-9/10}\omega_s
\le C'M^{-1/20}$. At Taylor order $k\le w_B$ the
total variation on a fixed box costs
$C_\eta\sum_s m_s^{w_B-k+\eta}\omega_s$. At a fixed
observing level the density after the unaveraged
subtractions therefore gains $M^{-1/20}$ on each
marked partition by nulls §2. Ordinary fields of
$W$ may be included in this estimate, since every
new diagonal involving one vanishes by separation.
This accounts also for the unreduced tails in $G_N$.

Use jetlimits (5) on the enlarged source list.
The new field terms are translation covariant by
the same root change in extension §1. The unaveraged
numerical terms repeat at spacing $a_0$. Every
coefficient of the logarithm involving the new
mark contains a marked coefficient of the unaveraged
integral and bounded ordinary ones. This holds
uniformly for microscopic translations within
one cell, so the translation correction still gives
(5), without translating the observation or taking
a logarithm with it. Averaging the Taylor terms
places each derivative on the uniform mesh (6)
by periodicity, with the asserted bound after
division by the fixed cell volume. The negative
averaged subtractions supply the scalars of $H$.

Finally on smooth joint tests (6) differs from the
continuum diagonal integral by $O_{d,k}(a_N^k)$
in a fixed higher seminorm for each $k>4$, by the
Fourier sum over nonzero multiples of the mesh
frequency. Scalar parity gives periodicity on
the common diagonal. Use $k$ larger than all fixed
coefficient powers plus the desired accuracy. Take
the same bounds in derivatives of the remaining
arguments for multiplication by completed products.
The tensor expansion of whole §3, increasing the
test order by the sum of required orders plus
$4p+2$ for $p$ arguments, gives (5) on joint tests.
