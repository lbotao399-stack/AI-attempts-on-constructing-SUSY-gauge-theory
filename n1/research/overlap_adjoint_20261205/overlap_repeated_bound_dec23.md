# Multiple full supersymmetry breakings on the overlap sequence

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap E08 at E07, E15 and E16.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the mass interval and physical path](overlap_repeated_target_dec23.md),
[the prescription (1)–(5)](overlap_repeated_prescription_dec23.md)
and [the diagonal estimate (2)](overlap_repeated_diagonal_dec23.md).

## 1. Distributional estimate

For $r\ge1$ denote the prescribed integral with $r$ full
breakings and all the listed spectators by $H_{B^r}$. Take
$M=32d'+8Q+32r+40$. For fixed orders on fixed supports, some
$C,D$ and a sequence $\epsilon_N\to0$ independent of the
test functions and of $\beta^{-1/4}\le m\le1$ satisfy
$$
 \boxed{\displaystyle
  |H_{B^r}|\le
    \left(\epsilon_N g^{3r}\mathbf1_{\{k=Q+3r\}}+C a\beta^D\right)
                     \|h\|_\infty\|\Phi\|_{C^M}.}                  \tag{1}
$$
Here $h$ tests the given finite set of straight grid products.
All ordered terms arise in the same normalized law. In the
fully assigned sector one can first obtain $C g^r$ in place
of $\epsilon_N g^{3r}$ without the diagonal estimate, as
shown in §4. The [unsubtracted lower bound (2)](overlap_repeated_pole_dec23.md)
shows the necessity of treating products meeting two
breakings in this law.

## 2. Reduction to connected positions

First resolve the equation contacts with the exact residual
correction. In the resulting integrals use
[segments §1](overlap_edge_segments_dec23.md) on the untouched
$D_m$ terms, marked kernels and every residual pairing.
All replacements in the proof use the same polynomials as
the indicated corrections. The error in each kernel or
marked derivative is at most $C e^{-c\beta^2}$, with powers
of $\beta$ allowed for inverse replacements. Other exact
inverse factors cost at most $1/m$. At fixed positions all
products of the actual gauge forces have at most polynomial
moment cost by Hölder and
[the inverse margin estimates (7)](overlap_exponential_collar_dec23.md).
The number of placements including the untruncated kernel
positions before replacement costs only a fixed power of
$N$, as do the original site weights. Thus the total error is
smaller than every power of $1/N$ since $\log N\le C\beta$.
In particular a one-hit site outside the allowed distance
to its anchor has no surviving polynomial contribution and
its original value is included in this error. The estimates
are uniform at $\|h\|_\infty\le1$.

Use (5) of the prescription for a fixed full assignment
$\Pi$ and the final residual graph $G$. Any loop at a
spectator vertex gives zero. The following alternatives
cover every remaining slot.

* At a spectator with $l$ intervertex edges after the
  assignment and curvature count $s=0,1$, the weight
  with all assigned equations is $a^{4-3l/2-2s}g^{-s}$.
  An ordinary site has one slot and $s=0$. If $l=0$,
  coincident transports cancel by adjoint invariance, with
  the remaining curvature rotated into the common frame
  when $s=1$. These give a free $a^4$ sum or a moving clover
  with weight $a^2/g$, respectively.
* At a breaking let $q$ count equations and $l$ intervertex
  edges. Then $q+l=1$ or $3$. In the former case this
  includes the cubic with a surviving internal pair. The
  power is
  $$
              -\tfrac12+\tfrac32 q
                =4-\tfrac32l-\tfrac32(3-q-l).
  $$
  Thus at most three powers are lost relative to the
  undecorated vertex. In particular a two-hit breaking
  always has an edge to another vertex.

Choose the positions of all nontrivial components of $G$
first. In the notation of prescription (1), let $z'$ be
the number of actual spectator clovers in the component,
$z'\le z$. Allow one independent position at cost
$Ca^{-4}$. Every other site has a polynomial number of
choices by the ranges of the matched slots and the local
coefficient ranges. Since the sum of $l$ in the component
is $2e$, its net exponent is at least
$$
                 4(t-1)-3e-2z'-3h'=-j+2(z-z') .                  \tag{2}
$$
At $j\ge-1$ the centered Taylor remainder supplies $j+2$
powers of $a$ by its integral form, apart from powers of
$\beta$. For $j<-1$ the exponent in (2) is already at
least two. Hence **each** nontrivial component gains two
powers. This also handles an ordinary pair and a component
of several breakings with internal propagators. All paths
at these chosen positions and their assigned sites are
now fixed paths. A marked equation of a one-hit breaking
in such a component still uses a test argument distinct
from its anchor.

Every other breaking has $q=3$ or $q=1$. Choose the anchors
of the former first, with a weight $a^4$ each, and include
their three paths as fixed paths. Every choice of offsets
at them still costs only powers of $\beta$. A breaking with
one hit contributes a single moving adjoint at the equation
site of weight $a$ since $-1/2+3/2=1$. That site fixes its
anchor up to a polynomial number of choices. A possible
internal pair remains in the estimate. The other moving
adjoints are the explicit and fully assigned spectator
clovers with weight $a^2$ apart from the coupling. There are
no extra independent equation positions.

## 3. Simultaneous collisions of the one-hit factors

Apply [the integrated endpoint estimates (1)–(2)](overlap_repeated_endpoints_dec23.md)
with all fixed paths just selected. An unattached singleton
is negligible in the original integral. In a component of
moving marks let $s'$ count one-hit factors and $n$ clovers.
The position exponent with $w=s'+2n$ is at least $w$ when
attached, and $w-4$ otherwise. Marked equations on already
chosen components count as fixed endpoints. A moving group
joined to any of these fixed marks in the graph of $M_\Pi$
is therefore attached. On all such groups bound their joint
test operations just by a fixed derivative norm. Each
attached group gains at least one power. Fixed marks alone
need no gain. The local contractions and paths in this
count are retained inside the **same** gauge integral.

An unattached group is a whole component of $M_\Pi$ since
it cannot join a fixed mark. It has at least two members.
If $s'=0$ then $w\ge4$ with equality just for a clover
pair. That pair costs zero powers and uses no Taylor
subtraction. It can be retained beside any of the other
groups, with at most a polynomial cost. A larger pure
clover group gains at least two powers. For $s'>0$ and
$w\ge5$, one power already remains. In the last case
$s'>0$ and $w\le4$, (3) of the prescription gives a Taylor remainder
of order $5-w$ on positions of diameter at most $C a P$.
Consequently
$$
                  (w-4)+(5-w)=1 .                                 \tag{3}
$$
For example two one-hit vertices without any clover have
cost $a^{-2}$ before the degree-two jet. A simultaneous
collision of three such vertices requires its own degree-one
jet. Equations (2) and (3) use disjoint variables, even for
a one-hit breaking in a component of field pairs. Disjoint
remainders multiply by iterating their integral formulas.

This proves the $Ca\beta^D$ bound whenever there is a
nontrivial residual component or any one-hit breaking.
The same bound includes all attached clover groups and
unattached groups larger than pairs. Up to these errors
therefore each spectator slot is assigned, every breaking
has three equations and $k=Q+3r$. For $k>Q+3r$ no full
assignment exists. At $k=Q+3r$ the surviving expression
after (5) has no field edges or breaking marks. All
permutations at the three slots of each breaking occur
with the original exterior signs. Any change from the
exact unlocalized expression at this step obeys §2.

The sum of the used $j+2$ on disjoint components is bounded
by $3(Q+3r)/2+4d'+3r$. The sum of additional Taylor orders
in (3) is at most $3d'$. All restrictions to common
arguments use the chain rule. The chosen $M$ also pays
for the last quadratures and the component estimates used
below. Constants can depend on fixed orders, supports,
tensors and terminal test class.

## 4. Exactly three equations per breaking

There is a free $a^4$ sum for each breaking anchor, ordinary
contact and fully assigned undecorated singlet. At each
breaking the site of its outer gluino is the anchor, the
two other sites are within $C\beta^2$ of it, and its
coefficient after the site weights is $-g/4$ times the
incident marked kernel of [breaking (1)](overlap_edge_defect_dec23.md).
The spin and color tests include the three minus contacts,
all $3!$ assignments of each chosen set of three equations
to these slots with their permutation signs, and the
permutation between the different vertices. The three
assigned paths are fixed when considering the other
positions. All remaining clovers are explicit or carried
by fully hit singlets. Each retained pair of them has one
freely summed site and a relative position of size at most
$100P$. The position count before the remaining reductions
is at most a power of $\beta$, by §§2–3.

Discard placements for which one coordinate of a free
breaking anchor or first clover of a pair lies within
$C_0P$ of a cell face. This loses at least one power of
$a$ up to powers of $\beta$ since the other three coordinates
have at most $C a^{-3}$ choices jointly. Also discard
placements for which the pair of coordinates $y,z$ of
any two such free positions are within $C_0P$ of one
another, a two-power loss. Here $C_0$ is a fixed constant
larger than $1000(d'+1)$. Use the preceding polynomial
count with these extra restrictions on the free positions.
Additional unrestricted $a^4$ contact quadratures introduce
no paths and need no exclusions.

Thus each remaining group is either a pair of clovers or
the triple of assigned sites at a breaking. All members
of a group are well inside the same cell. Its final $x,t$
runs are of length $P$, off the grid, and no $x,t$ bonds
there occur in another group because those runs use the
group's own $y,z$ coordinates. A single exclusive run has
a straight subsegment of length at least $cP$ avoiding
the bounded number of local neighborhoods. It kills that
placement to arbitrary power accuracy by
[segments §3](overlap_edge_segments_dec23.md).

Two distinct sites of a clover pair must have one such
run. If $y,z$ differ the last time runs are on different
lines. If they agree and $x$ differs, the time run at the
larger $x$ is beyond every $x$ attained by the other path.
If just the times differ, the last $x$ runs have distinct
positive time coordinates. This proves exact coincidence
of each retained clover pair. Replacing a common segment
of the coincident paths by Haar gives the color metric
times the untransported clover dot divided by three.

At a fixed breaking the sums of absolute marked coefficients
over its two other sites are bounded, by [segments (1)](overlap_edge_segments_dec23.md)
and the finite number of incident bonds. The localized
version satisfies the same bound by the uniform error
before summing its polynomial range. Every path is unitary.
The absolute projected clover sums with $a^4$ per pair are
bounded in every fixed moment by [clovers (3)](overlap_edge_clovers_dec23.md).
Hölder and the free $a^4$ quadratures now give the first
bound $C g^r$ with no polynomial multiplier, without
assuming separate gauge averages of the breakings.

## 5. Which triple positions survive

The diameter in each triple is at most $C\beta^2<P/2$
eventually. Two different groups of $y,z$ coordinates
among its three members force a singleton group or three
singletons. The last time run of a singleton is exclusive.
With $y,z$ common but different $x$ coordinates, there is
again a singleton $x$. Its final time run cannot occur in
another final time column. Nor can it occur in any initial
time run, since those use $x_i-P$ and
$|x_i-x_j|<P/2$ for the three $x$ labels. Finally, at
common $x,y,z$ but distinct times there is a singleton
time. Its final $x$ run is at a distinct positive time
from all other $x$ runs. Each alternative is negligible.
Thus all three sites equal the breaking anchor.

Replace one common long straight segment in each such
triple by fresh Haar away from the local kernels. The
projector on the three adjoints is the one in
[diagonal §1](overlap_repeated_diagonal_dec23.md).
There is just one common rotation in each triple and
every permutation of its three slots occurs at the same
arguments. The result at that anchor is exactly $Y(x)$
of that note with its prescribed external spin maps and
$-g/4$ factor. In particular there is no suppression of
one of the four incident directions by a different
path to a neighbor. The remaining terminal arguments
can be replaced by independent Haar products on free
segments of the straight grid, one at a time by segments
§3. The only remaining link dependencies are the clover
dots and localized diagonal kernels. All the preceding
discards used estimates at fixed positions before taking
absolute values of their integrated readings.

Restore the excluded anchor placements **after** this
projection. Each excluded free coordinate still costs a
full power of $a$ up to powers of $\beta$ by the same
elementary count with the bounded kernel and original
$1/g$ factors. Count retained clover placements by
unordered perfect matchings, which are unique there by
the stated separation. The restoration concerns the
projected expression in each such matching. The resulting
independent quadratures have factors $a^4$ per clover
pair, ordinary contact, undecorated assigned singlet
or triple, with the corresponding test arguments identified.

In this expression each triple contributes
$-gY/4=-g^3(\beta Y)/16$. Use the two bounds of diagonal (2)
and the absolute clover moments. For a product test, at
least one $\beta Y$ sum tends to zero in every fixed
moment and all other sums have bounded moments. Apply
Hölder within the single law. For a general joint test
approximate the restricted test by constants on a fixed
finite partition into product boxes. Its uniform error
is bounded by $C$ times the partition mesh times the
first derivative norm, and the absolute moment bounds
control the error after division by $g^{3r}$. Take the
cutoff limit first and then the mesh to zero. This proves
(1). All $a\beta^D$ errors remain negligible even after
division by any fixed power of $g$.

The argument concerns the original positive bare interval,
including its endpoint $m=1$ where the marked kernel itself
vanishes. It does not bound the massless thermal inverse or
identify a critical interacting current.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
