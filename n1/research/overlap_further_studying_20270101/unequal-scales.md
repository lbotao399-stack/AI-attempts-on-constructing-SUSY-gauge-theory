# A polynomial loss for arbitrary positive internal separations

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Input tree 747e247c45d690b88a3ad44f001cd91c44c95351. Independent review pending.

The [filtered product](filtered.md) uses a cluster estimate for three
points at unequal distances. Here we derive it with a polynomial
loss in the inverse relative distance, including on level sequences
which cross arbitrarily many plateaus. We use the common-schedule
marked estimates underlying [Expansion](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md)
on the massless four-axis AP construction. This result is conditional
on those estimates and their geometric hypotheses. It does not
require convergence of a completed coincident product. We use
[Short](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md)
and [Generation](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md)
with exactly their variable step sizes and delayed constants.

## 1. Estimate

Fix field dimensions $w_i$, their sum $d$, output order $v$ of
the appropriate parity, a bounded shape ball and $0<\epsilon'<1/2$.
Use the exteriors, centers and point-field convention of Expansion §1.
Take points $z+r c_i$ in the scaled ball, $0<r\le r_0$, and put
\[
 \delta=\min(1,\min_{i<j}|c_i-c_j|)>0,\qquad
 A_r(z)=\prod_i\overline O(V_i;\delta_{z+rc_i}).
\]
For one point set $\delta=1$. There is a **finite** $B$ independent
of $r,\delta$ and a multilinear centered coefficient $D$ through
order $v$ such that
\[
 \begin{split}
 |D_u|&\le C\delta^{-B} r^{u-d-\epsilon'},\\
 \left|\operatorname{cov}_W A_r(z)-
           \omega(\overline O(D;\delta_z) W)\right|
       &\le C_W\delta^{-B} r^{v+1-d-\epsilon'}.                    \tag{1}
 \end{split}
\]
Here $u$ counts total weight including profile derivatives. One can
use the fixed detecting minor of Expansion (26) modulo the null space.
The finite tests and the loss exponent do not vary with the shape.
The same conclusion holds for the reflected error of Expansion (4)
with right side $C\delta^{-B}r^{-d-\epsilon'}(r/h)^{v+1}$
if $r^{1-\epsilon'}\le h\le h_0$.

The separation is fixed and positive when the two regulator limits
are taken. There is no assertion about shapes whose separation in
lattice sites stays bounded at cutoff. A smooth version holds with
the additional polynomial dependence on the finitely many profile
norms used in (8) of Expansion.

## 2. Reserve the small distance in the incoming coefficients

Use the level $q=q(r)$ of Expansion (7) with **unchanged** $\Xi_q$.
In this proof $q$ is a scale index. Write $H_s=M_{q,s}$ for $s\ge q$.
For a cluster of at most $k$ labels in a fixed ball at scale $a_q$,
let $\sigma\le1$ be a lower bound for the pairwise support distances
in units of $a_q$, up to a fixed positive factor. Drop the lower
restriction on $\sigma$ in the definition preceding Expansion (8).
Retain the support, scalar subtraction and the bound
\[
               |A_s(\{i\})|\le\Xi_q^C H_s^C .                       \tag{2}
\]
Factors depending polynomially on $1/\sigma$ in the input norms
can be taken out by multilinearity. We claim that multiplying
**each label** by $\sigma^b$ for one sufficiently large fixed $b$
gives the bounds used at the merge and in the volume estimate, with
the original $\Xi_q$, uniformly for $0<\sigma\le1$. The crossover
level of the proof of Expansion Lemma 1 itself need no longer be
in the original window.

Indeed for $|I|\ge2$ before rescaling, the recursion is Short (10)
with the same subsets. Its linear multiplier is at most
$C_{J_{s+1}} L_{s+1}\le L_{s+1}^2$. For a partition into $m$ blocks
the multiplier is bounded by $p_s^{m-1}$, $p_s\le P_q H_s$ by
Short (1)–(2). There are no multi-label initial stencils or local
subtractions on disjoint supports. All entries that read two
supports have cover at least
\[
                        c\,\sigma H_s^{19/20}/b_q .
\]
With spare cover units the same estimate holds for a scalar at a
root before its erasure. The constants here use fixed sizes of
the label list and ball. In particular the coefficient of $\sigma$
comes from the cover length, not an integration constant with a
margin parameter tending to zero. The one-step input is
[Products (7)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md)
on arrays, before any estimate for translated separated words.

Put $T=(C_*\Xi_q b_q/\sigma)^{40}$ with a large fixed $C_*$.
For $H_s\ge T$ the cover gain dominates $H_s^{9/10}$ and any
fixed multiple of $\log\Xi_q+\log H_s$. In fact
$\sigma H_s^{1/20}/b_q\ge C_*^2\Xi_q^2 b_q/\sigma$.
Also $H_{s+1}\le C\Xi_q H_s^2$ by the bound on a single ratio
in Short §1 and $x_s=x_q+C\log H_s$. Thus the induction of
Short (10) with the two spare cover units gives
$|A_s(I)|\le\exp(-H_s^{9/10})$ there. In this induction take
singletons from (2), mixed proper subsets bounded by one, and
the linear continuation at the next level bounded by one. The
additional polynomial for summing emitted scalars over roots is
absorbed by the same exponential after reducing its constant.

Stop the remaining downward recursion at the first $H_s\ge T$
or the last available regulator level, whichever comes first.
On that interval $H_s\le C\Xi_q T^2$. All quantities from (2)
and all nonlinear multipliers cost powers of $C\Xi_q T$.
For any subinterval the product of the **linear** multipliers
costs at most $(C\Xi_q T^2)^2$. The number of steps is at most
$1+\log_3(C\Xi_q T^2)$. Successive substitution of the linear
term and induction in $|I|$ now bound every mixed norm by
$(C\Xi_q T)^{C_k}$. Explicitly a fixed partition at a fixed step
costs a product of the already bounded proper-subset norms times
the nonlinear multiplier, followed by one linear subinterval.
Sum over the bounded list of partitions and the stated number
of steps. This proof never multiplies $p_s$ at all the levels.
The total-root bounds for the scalar sums cost at most an
additional fixed power by the one-unit cover argument of Short
Lemma 1(a), since the supports are in a fixed ball of scale $a_q$.
The scalars of singletons below $q$ satisfy Expansion Lemma 1(c)
without a loss by (2).

Because $b_q\le C\Xi_q$, the extra factor at any nonempty subset
of this list is at most $\Xi_q^C\sigma^{-C}$. Choose $b$ larger
than all the finitely many exponents of $\sigma^{-1}$. Multiplication
by $\sigma^{b|I|}$ on that subset proves the claim. This treatment
also covers the case in which $T$ is beyond the available levels.
For point fields one can always restrict the finite approximants to
sufficiently fine spacing for the chosen disjoint profiles.

## 3. Why the small factors survive the thermodynamic estimate

Use the rescaled labels from §2 at every reflected copy of a cell.
For inner subsets at $s\ge q$ the estimate just proved and (2)
give the one-group bound of Expansion §4 with the weights
$(\rho H_s^{-C_1})^{|I|}$. Only the uniform mixed bound and
the emitted scalar sum are needed. One spare unit of cover sums
over cells near a root. No separation of two members of the
same cell is used for the **several-group** recurrence of
Generation (20). Its cover is controlled by the fixed distance
of the original groups. Its initial mixed terms are zero and
the one-group bound makes $p_s(g_{s+1}+h_{s+1})\le1/2$ as there.
Thus Expansion (17) holds with the same $\rho=\Xi_q^{-C'}$.

At $q$ apply the exact partition and flag merge of Expansion
(9)–(12), retaining the scalar contributions. It is multilinear
on each original label set, including partial clusters. The cost
of summing exceptional hits is controlled by the **whole** core
cover as in (12), independent of distances inside it. In (14)
the inverse for the comparison field with fixed unit profile
$\psi$ has not changed. It acts on the merged scaled array.
The proof of the inverse on the fixed comparison space uses no
small separation estimate. The free-coefficient asymptotic for
a thin cluster with fixed shape is unnecessary here. Thus both
(13) for each subset and (14) for the full difference hold with
their original constants.

Below $q$ the outer subsets retain their original labels and
(19) of Expansion pays for missing pieces of any cell. The
one-group estimates use just (13),(14). The several-group
estimates start at (17) and have the same fixed external margins.
The scalar cancellation for a full cell uses its **rescaled**
scalar. All partial scalar sums are bounded as in §2 or by
linear decay below the merge. Each coefficient with all labels
in a cell has acquired the factor $\sigma^{bk}$. Consequently
undoing the rescaling after taking the reflected root of the
filled-torus estimate costs $\sigma^{-bk}$, independently of
the number of cells. This gives (16) and (20) of Expansion with
a fixed polynomial loss. In the proof of (27) the pairs of
reflected clusters are still separated by a multiple of $h$.
Only the sum of the norms of one group at the separating level
changes in that argument, and it has just been bounded on the
rescaled labels. The paired recurrences and their scalar bounds
are unchanged. This proves the same extension for (28).
## 4. Point fields and the last power of the radius

For point profiles choose $\sigma=c\,r\delta/a_q$ for a sufficiently
small fixed $c$. Use balls of this relative size around the individual
points. Let $\bar q$ be the first interior level at or above $q$ for
which the supports of the fixed unit mollifiers fit inside them, with
half the margin left. Uniformly,
\[
                    H_{\bar q}\le C \Xi_q^2 \sigma^{-2}.            \tag{3}
\]
In fact, if $\bar q>q$, at the preceding interior level $t$ we have
$H_t\le C/\sigma$. The step to the next interior level costs at
most $\Xi_t^{1/\sqrt{\lambda_t}}$ by Expansion (7), and
$\Xi_t\le\Xi_q H_t^{1/2}$ by (6). This proves (3), with slack.
Only fixed ball sizes and a bounded shift by a mesh to choose a
comparison root at each level are used.

Use the exact telescoping (24) of Expansion at each point from
$\bar q$ to the individual mollifier levels. For a field of weight
$w$ put $v_1=w+2$, $\theta_1=v_1+1-1/100$. The maps of (21),(22)
are for a **single** point. They are unchanged. For the coarse
term the profile derivative norms and the cost of transporting
from $\bar q$ to $q$ are polynomial in $H_{\bar q}$ times powers
of $\Xi_q$. For clarity, in (24) the coordinates of weight $u$
are bounded by $C\min(1,a_{\bar q}^{u-w-\epsilon''})$ with an
arbitrarily small fixed $\epsilon''>0$. Writing each as a field
at $q$ on the profile of scale $a_{\bar q}$ uses a shape supported
in the chosen ball and costs at most
\[
       C a_q^{-w-2\epsilon''}\Xi_q^C(1+H_{\bar q})^C
\]
in the singleton estimate (2). Indeed in the coordinates of
Expansion (20) the factor for a label of weight $u$ is at most
$a_q^{-u-\epsilon''}$ and the change of profile costs at most
$H_{\bar q}^{4+m}$ for any required derivative order $m$.
This is a fixed polynomial loss by (3).

For a difference $\mathsf Y_n$ of (24), divide it by
$a_n^{-w-2\epsilon''} H_n^{-\theta_1+1/2}$. The result satisfies
(2) with no dependence on $n$. For $q\le s\le n$ use
$M_{s,n}^{-\theta_1}=H_s^{\theta_1}H_n^{-\theta_1}$ on the tuned
difference and $\Xi_n^C\le\Xi_q^C H_n^{1/2}$. For $s\ge n$ use
$H_n\le H_s$ and the fine singleton bound at $n$. The extracted
coefficients sum absolutely, since
\[
  a_n^{-w-2\epsilon''}H_n^{-\theta_1+1/2}
                 \le a_q^{-w-2\epsilon''}H_n^{-1}
\]
for $\epsilon''$ sufficiently small. The supports lie in the chosen
balls. Null fields discarded in (24) vanish for each fixed separated
configuration. To justify the bound one may first stop all these
identities at finite mollifier levels, realize their finitely many
array limits on a common refinement, and use multilinearity in the
individual factors. The sums of the majorants are uniform in where
one stops. Thus there is no new loss in taking the limits of point
fields. The same argument applies to the norm estimate by the
triangle inequality.

We have proved the analogue of Expansion (20) and (28) with at
most a fixed power of $1/\sigma$ times powers of $\Xi_q$.
Use $a_q/r\le\Xi_q$ and $\Xi_q^C\le M_{0,q}^{\epsilon''}$ for
each fixed exponent, taking $q$ large enough. Use order $v+1$,
then (23) or (29) of Expansion on the output and drop weight
$v+1$. These last steps are linear with **one** output position,
so the extracted factor $\delta^{-B}$ is carried unchanged.
The errors before dropping are bounded by
$C\delta^{-B}r^{v+2-d-3/100-C\epsilon''}$ on the fixed words.
The dropped part costs
$C\delta^{-B}r^{v+1-d-C\epsilon''}$. For the reflected error
use (30) for that part and $(r/h)^{v+2-2/100}\le(r/h)^{v+1}$
for the remainder. As in Expansion Theorem 3 choose the internal
distance loss smaller than the prescribed one. The finitely many
losses in $\epsilon''$ can be made smaller than $\epsilon'$. The
detector replacement costs the error of (1) times a fixed norm in
the physical quotient. This proves (1) and its reflected analogue.

## 5. Consequence for the physical products

For each fixed finite list choose the exponents in (1) with half
the desired loss. If the relative distances are at least
$c r^\eta$, take $B\eta$ strictly smaller than the other half
simultaneously for all the listed expansions. This gives
[Condensate, Lemma 11](../overlap_quantum_supercharge_rigidity_20261229/condensate.md)
in the form needed by [the associator proof §4](filtered.md).
The triple and its one-descendant tests, including the variations,
are a finite list before $\eta$ is chosen. The later high orders
used across the separating plane are on a two-point cluster of
fixed shape and do not call for a second choice of $\eta$.

In particular that proof no longer needs a separate hypothesis
on unequal distances given the indicated array estimates. No
stencil comparison to the loop product is used here. A polynomial
loss off a diagonal is not itself a prescription for the contact
on that diagonal.
