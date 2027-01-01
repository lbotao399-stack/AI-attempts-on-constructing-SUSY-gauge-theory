# Physical expansion inside a second shrinking measurement

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the four-AP limits of
[Common domain](common-domain.md). We prove the estimates
needed for the comparison of nested and balanced configurations
in [Filtered multiplication](filtered.md). We use two steps.
A smooth residual is small before joining a second group.
Point tests then follow by taking arbitrarily many vanishing
moments at a small **power** compression. This also allows us
to put the extra nearby field anywhere on the outer sphere
without moving a reflection plane.

## 1. Estimates and conventions

Denote the point field with label $V$ by $V(z)$ and keep
the unit. Use the increasing weight spaces of
[Thin frame §1](thin-frame.md). At fixed weights $w_i$ put
$d=\sum_i w_i$ and take
\[
  Y_s(z)=\prod_i V_i(z+s c_i),\qquad
  \delta=\min(1,\min_{i\ne k}|c_i-c_k|)>0
\]
with the $c_i$ in a bounded ball. For a single input put
$\delta=1$. The centers are in a fixed compact region.
Let $v$ be an output order of the product parity and
$0<\epsilon<1/2$. There are coefficients $D_s$ (including
a scalar) of weight through $v$ with
\[
 \begin{split}
    |(D_s)_u|&\le C\delta^{-B}s^{u-d-\epsilon},\\
    |\omega((Y_s(z)-D_s(z))W)|
        &\le C_W\delta^{-B}s^{v+1-d-\epsilon}.                     \tag{1}
 \end{split}
\]
Here and below the notation for components uses any fixed
basis adapted to weight. The exterior $W$ can be a fixed word
of smooth tests away from the center and one another. The exponent $B$ can
be taken independent of fixed smooth exteriors. It is enough
for our application to have (1) for any prescribed **finite**
collection of such exteriors including the empty one. We
give the estimate in that form. Use the same $D_s$ against
all of them.

In addition take $\delta$ bounded below, $s=r^{1+\eta}$
with fixed $\eta>0$, and $A(x)$ another field with
$c r\le|x-z|\le C r$ for fixed $c>0$. Then for all
sufficiently small $r$,
\[
   |\omega(A(x)(Y_s(z)-D_s(z))W)|
         \le C_W r^{-A_0}s^{-d-\epsilon}(s/r)^{v+1}.               \tag{2}
\]
The finite exponent $A_0$ is **independent of $v$**.
It may depend on the outer field and exterior list. This
is the particular unequal-distance estimate used here.
The constants in (1)–(2) may depend on $v$ and $\eta$.
The same claims hold if the order of the two groups is
exchanged, with the corresponding graded sign. Variations
and derivatives are allowed with their own assigned weights.

A useful preliminary bound is the following sharpening of
[Plane tests §1](plane-tests.md). For total derivative order
$k$ on a list of fixed weights of sum $D$, with least
distance $h\le1$,
\[
                    |\partial^k\omega|\le C_{\epsilon,k}
                                          h^{-D-k-\epsilon}.        \tag{3}
\]
Indeed in its §3 use the **first** sufficiently late interior
mesh $a_j\le h$ and start the high frequency estimate at
$\log w=\lambda_j^8$. By the last-interior gap estimate
in (4) there,
$h/a_j\le C\exp(C\lambda_j^{13/2})$. In particular
$a_j=h^{1+o(1)}$ as $h\downarrow0$, even near a change
of ratio. The localized low frequency integral through
this threshold with any fixed derivative costs at most
$\exp(C_k\lambda_j^8)=h^{-o(1)}$ on the rescaled lists.
The higher tail is uniformly bounded. For each weight
$w_i$, returning to the physical field and undoing its
test volume costs $a_j^{-w_i-o(1)}$ by
[Filtered charge (3)](filtered-charge.md).
The derivative cost is $a_j^{-k}$. Units may be deleted.
This proves (3) also for all fixed translated point
configurations with the stated lower separation.
## 2. The extra group in the smooth estimate

We detail the needed extension of [Local flux §§2–3](flux-collapse.md)
and Plane tests §2. Let $j<l$ be interior levels, $D=M_{j,l}$
and $\theta=b+1-1/100$, where $b$ is a fixed matching order
at least the first positive weight of the product parity.
Use $a_l$ for an inner cluster with a bounded number of
normalized $B_l$ inputs on smooth mesh shapes in a fixed
ball. Denote the cluster by $Y$. Let $Z$ be the tuned
difference of Local flux (3) through $b$, including
subtraction of the number there. Use one output profile
of integral one fixed in $a_l$ units. The other labels
have $B_j$ coordinates of bounded norm and profiles in
$a_j$ units. They can be arbitrarily far in those units,
with gaps at least a fixed positive constant from each
other and the whole inner cluster. We can use one fixed
large physical cell with margins, as all positions needed
here lie in a fixed physical compact set. A sufficiently
large $D$ is enough.

For now take bounded sets of shapes and a fixed positive
inner separation in $a_l$ units. We claim, for the centered
difference,
\[
       |\omega((Z-\omega(Z))W_j)|
           \le X_l^C D^{-\theta},\qquad X_l=\exp(\lambda_l^7).       \tag{4}
\]
Use the same tuning as for fixed exteriors. With inner
separations at least $\sigma$ in mesh units, $0<\sigma\le1$,
a further factor $\sigma^{-C}$ suffices. With unbounded
smooth shape norms multiply also by the product of
finitely many seminorm bounds, one per input, at least
one. The exponent of the seminorm on each external label
can be taken independently of $b$. These bounds apply to
the coefficient of the replacement itself as well, with
the inner losses only and no factor $D^{-\theta}$.

Here are details of (4). Use the ordered marks, clumps,
and the two alternatives at $l$ of Local flux. Give the
difference the factor $D^\theta$. At all levels $p\ge j$
we need only polynomial bounds in $M_{j,p}$ on a single
group and rapid decay in this variable on a first join of
two different groups. A group here is the cluster or one
of the other labels. The first join is located on the
scale where the two sets of original arguments are read
together, before dropping any emitted scalar.

* Above $l$ the separate arrays of each inner alternative,
  including the extra factor, grow at most as a fixed power
  of $M_{j,p}$. Indeed $D\le M_{j,p}$ there, and
  [Thin frame §2](thin-frame.md) applies at $l$. In that
  argument replacing a fixed gap by $\sigma$ uses
  $\exp(-c\sigma M_{l,p}^{19/20}/b_l)$ on a joint forcing
  term. Extracting any fixed powers costs only
  $(b_l/\sigma)^C$ by maximizing a polynomial times an
  exponential. After the child sum the joint gains
  $M_{l,p}^{-7}$ are therefore unchanged. This is the
  rescaling in [Unequal distances §§2–3](unequal-scales.md).
  All label factors can be inserted before taking absolute
  sums.
* Below $l$ an isolated whole difference, with the factor
  $D^\theta$, has summed nonnumeric bound
  $X_l^C M_{j,p}^{\theta}$ for $j\le p\le l$ by
  Local flux (4). Its total isolated number cancels by
  the subtraction. A proper internal subset has the
  ordinary bound $X_l^C M_{p,l}^{-29/10}$ on its
  nonnumeric part and $X_l^C$ on numbers. It is not
  charged $D^\theta$. By the common square-zero mark
  on proper internal terms a completed coefficient using
  one of them must also use an original outer entry
  from $l$ or above. Give each original inner label in
  such an entry the factor $D^\theta$ **at $l$**.
  Even $D^{k\theta}$ for $k$ inner labels is absorbed
  by the spare cover of the join at $p\ge l$. There
  is then no weight change on these labels. This is why
  the large weight cannot inadvertently be charged to
  a proper isolated term at a level close to $j$.
* Every term involving distinct groups at its first
  join has spare cost
  $\exp(-c M_{j,p}^{19/20}/b_j)$ by the same support
  count as Plane tests §2. At $l$ use the clump
  expansion with an extra cover unit on every input,
  as in Local flux §3. The union keeps all the group
  points used for this estimate. In particular a
  mark meeting a spectator above $l$ cannot reappear
  below $l$ as a new isolated single-group input.
  For a fixed finite list, reserve enough powers on
  a join to leave $M_{j,p}^{-8}$ after the polynomial
  costs. With the linear child sum $L^{101/100}$ per
  step this gives the bound $X_l^C M_{j,p}^{-7}$ on
  the rooted multi-group arrays and new numbers by
  induction. Count possible roots using any one of the
  participating arguments, at most
  $C(M_{j,p}+(1+n)b_p)^4$ for cover $n$. Group numbers
  extracted earlier are kept as scalar blocks. Purely
  isolated whole numbers are summed with their subtraction
  before using the weight. In a product of scalar blocks
  each completed cluster thus receives at least one
  $D^\theta$ through its whole term or an outer entry.
* Below $j$ use total norms. The isolated tuned difference
  continues with $M_{p,j}^{-\theta}$, and all other
  nonnumeric sums are bounded by $X_l^C M_{p,j}^{-29/10}$
  by the one-child bound and the proper-subset induction.
  Joint numbers are summable. These estimates have
  exactly the one-cell bounds of Plane tests §2 after
  increasing $X_l^C$. For the filled estimate at $p\ge j$
  take a radius $cX_l^{-C'}M_{j,p}^{-K}$ per original
  slot, and $cX_l^{-C'}$ below $j$, with $K$ larger
  than all the fixed one-group growth exponents by two.
  The output alternative counts as all inner slots.
  Across the merge the only additional jump on terms
  already involving another cell costs at most $D^{k\theta}$
  per touched cluster. It is paid there by the same
  fixed physical margin as in Local flux (5). The
  remaining cross-cell prices are those of
  [Volume currents (3)–(5)](volume-currents.md).
  Taking the cutoff and then the period limits gives
  the stated estimate. Apply it to the empty exterior as
  well to center the residual. Centering the other
  factors uses the same estimates for sublists.

All polynomial losses in $1/\sigma$ and the shape
costs can equivalently be inserted as inverse factors
in the respective marking radii. The input derivative
orders for the exterior marks are just those for their
own lifts, as no disjoint join uses a coincident
counterterm. The tuned output and the inner orders can
depend on $b$. The proof first uses a center on the
mesh, and then translation of the limiting identity for
all positions. Extraction of the coefficients along
subsequences can be done before the choice of the tests
in (4), exactly as for Local flux (3).
## 3. Taking point values

First choose the last interior $a_l\ge s$, so
$a_l/s=s^{-o(1)}$. Take $b=v+1$ or the first
positive weight if larger. For (2) choose the first
interior $a_j$ smaller than a sufficiently small
fixed multiple of $r$. Then $a_j=r^{1+o(1)}$ and
$a_l/a_j=(s/r)s^{-o(1)}$. In particular the entire
inner cluster including the output fits with the
required margin. For (1) alone we may use a sufficiently
small **fixed** $a_j$. The proof at (4) uses $j$
only to bound spectators. It does not enter the
choice of the coefficients at $l$.

Choose unit-integral smooth bumps with all moments
of orders $1,\ldots,K$ zero, obtained as in
[Two scales §2](two-scales.md). Use physical radius
$c_0\delta^2 s^{1+\kappa}$ on inner points. For (1)
leave the fixed smooth tests unchanged. For (2) also
smooth all external points at radius $c_0 s^{1+\kappa}$,
including those subsequently integrated against $W$. Here $c_0>0$
is a sufficiently small constant and $\kappa>0$
will be small. The inner gaps in mesh units cost at
most $C\delta^{-1} a_l/s$ inversely. In the normalized
smooth estimate these bump shapes, **after extraction
of the inverse mesh volumes**, cost
$\delta^{-C} s^{-C\kappa-o(1)}$. The exponents here
depend on fixed orders of derivatives of shapes, on $b$
and on the field lists, and are independent of $K$.
In (2) add the factor $(a_j/s)^{C_W}$ for the
external shape derivatives and normalized shape volumes.
As checked in §2, this power $C_W$ is independent of
$b$. It is bounded in cost by $r^{-C_W\eta}$ up to
a fixed factor. Only the prefactors depend on the actual bumps.
The moment conditions are used in a Taylor estimate
on the limiting kernels. They are never differentiated
to order $K$ in the marked estimate.

A physical point bump of weight $w$ costs
$a_l^{-w-o(1)}$ on an inner input and
$a_j^{-w-o(1)}$ on an exterior one in addition
to the shape costs, by Filtered charge (3).
A replacement output on the unnormalized mesh
shape with a bounded moving coefficient costs
$a_l^{u-o(1)}$ on physical weight $u$ after extracting
its volume and writing a normalized bump. The same
estimates hold on the full lists by Local flux (6)
with arbitrary slack as in Filtered charge §3. We
may project along the separated kernel before using
the output. Use its centered representatives in
fixed coordinates. Consequently (4), including its
coefficient bound, gives
\[
 \begin{split}
   |(D_s^{\rm sm})_u|&\le C\delta^{-B}
                         s^{u-d-C\kappa-o(1)},\\
   |\text{centered error}|&\le C\delta^{-B}
          s^{-d-C\kappa-o(1)} a_j^{-D_W} F_W
                      (a_l/a_j)^{b+1-1/100}.                       \tag{5}
 \end{split}
\]
$F_W=1$ in (1) and $F_W=(a_j/s)^{C_W}$ in (2).
$D_W$ is the total weight of the exterior including
$A$ when present. All physical points here are still
smeared, with the output centered at $z$ on a fixed
mesh shape $\psi$ chosen with the same moment
conditions. The scalar is the mean of the inner
product itself, bounded directly by (3) without
$D_W$. Take $\kappa$ sufficiently small that all
the finitely many $C\kappa$ cost less than
$\epsilon/8$. For (1), inner costs involving $\delta$
are independent of any fixed smooth exterior. For (1)
use a finite partition of each fixed smooth test into
bounded shapes at the fixed $j$, separated as required.
This costs a fixed constant. Equivalently use Local
flux (3) directly with its loss $3/200$ in the exponent
rather than $1/100$, which gives the same result.

Now use (3) in Taylor's formula separately in each
point, telescoping between the product of bumps and
the point kernel. The absolute integrals of these
bumps are bounded uniformly for fixed $K$. For an
inner point the Taylor error on the original word
is at most
\[
   C_K(\delta s)^{-d-D_W-\epsilon/8}
                                  (\delta s^\kappa)^{K+1} .
\]
The extra $\delta$ per Taylor order comes from the
square in the chosen radius. Thus even the power
$\delta^{-D_W}$ can be absorbed by increasing $K$.
For (2) the outer points have the same Taylor gain
$s^{\kappa(K+1)}$ since $\delta$ is bounded below.
We use (3) at the **inner** separation even for
derivatives at these points. Choose $K$ so large
that the indicated errors, including the scalar
and its product with the exterior, are negligible
in (1) and (2). This is possible since $D_W$ is
fixed and $\kappa>0$. Integrate the resulting errors
against the original smooth exterior tests.

On the replacement the distances are bounded below
by a constant for (1) and by $c' r$ for (2).
For (2) an output term of weight $u$ after testing
at the center costs at most
\[
           C s^{-d-\epsilon/4} r^{-D_W-\epsilon/8}
                                                   (s/r)^u .
\]
This is (5) and (3). The Taylor error when removing
any one of its bumps has in addition the factor
$C_K(a_l/r)^{K+1}$ or smaller, so the same choice
of a still larger $K$ suffices. For (1) replace
$r$ by one and include the allowed $\delta^{-B}$.
Thus the output may be evaluated at the center
and its weights $u\ge v+1$ discarded. The second
line of (5) fits the desired errors because
$b+1-1/100>v+1$. We obtain (1)–(2), for example
with $A_0=D_W+C_W\eta+2$. Arbitrarily high but
**fixed** moments after choosing the radii have
not changed this last exponent.

For a fixed field cut, take finitely many separated
smooth exterior readings dual to all the point
fields at the center through that cut. They exist
by the definition of the separated quotient. In
detail, a field invisible at the origin is invisible
at every point by simultaneous translation of the
exteriors. Integrating on a disjoint profile then
makes its separated class zero. Smoothness and
finite dimension give the finite choice. Define
$D_s$ by the fixed left inverse applied to $Y_s$
on these tests. Include the mean row and take
centered positive-weight representatives. Compared
with the expansion just proved at a smaller positive
slack, the change in fixed coordinates costs
$C\delta^{-B}s^{v+1-d-\epsilon/2}$. Its effect on
(2) is controlled by (3) through $v$, hence costs
at most
\[
          C s^{v+1-d-\epsilon/2} r^{-v-D_W-\epsilon/4}
              \le C r^{-A_0}s^{-d-\epsilon}(s/r)^{v+1}.
\]
This makes the choice smooth off the diagonals,
independent of the exterior and common to both
estimates. Apply (1) to a finite union with the
detecting family to see this also for each new
fixed smooth word. The coarser and finer extractions
agree to the accuracy of the coarser estimate after
embedding, since every extra component satisfies
the first line of (1). Unit inputs can be deleted
and a single remaining input uses ordinary Taylor
expansion with (3) for (2).

## 4. Covariance to the stated accuracy

For an average on spheres we need the projection
onto the appropriate compact types. We establish
the required estimates locally. Let $D_s$ use the
common extraction in §3 at $z=0$. Transform the
input components and their arguments together by
a local rotation of [Local rotations (3)](local-rotations.md).
For each infinitesimal rotation put a fixed moment
shell outside the whole cluster, inside the separation
to the detecting words. On each term of $Y_s$ this
acts by precisely the spin term and the orbital
derivative. This follows from the local identity on
smooth profiles and the point regularity with the
shell disjoint. On the local replacement it acts
by the spin alone at the origin. Therefore the
difference between the derivative of the extracted
coefficient along this simultaneous action and
the output spin action is
$O(\delta^{-B}s^{v+1-d-\epsilon})$ on (1). In
this argument the derivative of the extracted
coefficient is the fixed linear combination of
actual differentiated measurements. No derivative
of a remainder estimate is used. The exponent
applies to the *undifferentiated* product tested
with an additional fixed smooth shell.

Integrate the differential equation along group
paths of uniformly bounded length, using the finite
spin matrices. The configurations have unchanged
distances and the fixed shell can be kept. This
proves covariance to the same accuracy. The analogous
finite character equation follows from the discrete
action itself. Thus one may project the coefficient
family equivariantly. The change has the same bound
as the change of extraction in §3, so it also
preserves (2). This proves all assertions without
a rotation Ward identity at infinity.
