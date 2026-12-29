# One varied path with equation pairs and arbitrary retained output

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap E12.2.
Operator Li Botao, author OpenAI Codex GPT-6, 29 December 2026 research packet.
Input [1f570e6060a155ef025de5c1c61821738b899b94](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/1f570e6060a155ef025de5c1c61821738b899b94).


Use the fitted massless SU(2) adjoint Majorana half-overlap, positive
exponent, periodic gauge and four antiperiodic spin transitions, zero
angle, trivial imposed center, original smooth collar and orientation.
Keep all index components and divide once by the original signed
vacuum. Use the hypotheses of the adjoint estimates imported here,
including the
[November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
at PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955. Use their order of
substitution and sampling. All estimates below precede the final
period limit. The [main note](overlap_equation_compensation_dec29.md)
specifies the contact finite part.

## 1. Domain and statement

Use the fixed selected period $d$, sufficiently late retained level
$t$, fine spacing $a=a_N$, $y=x_N$, fixed finite list and common
graph and history of [Transport §1](overlap_marked_transport_dec29.md).
At a fine site $u$ in its own cell, consider three types of label
$$
 \begin{array}{ll}
 H_i & a^2 R^i_u F_{\rho\sigma}(u)/g,\\
 Y_j & a^{5/2} R^j_u\lambda(u),\\
 E_l & a^{3/2} R^l_u(D\lambda)(u).
 \end{array}                                                       \tag{1}
$$
Use all increasing planes and all spin and adjoint indices, with
the inverse metric understood in an open pairing. Each label uses
the six runs $2,3,1,4,1,4$ with the last two lengths capped at
$P=\lceil(4/g^2)^{14}\rceil$, **its own** admissible positive fixed
grid width and corner, and a bounded deterministic product profile
on the cell. Sum over the sites. The $Y$'s are noiseless. Use the
combined square of [Shift (1)](overlap_marked_shift_dec29.md) on
all $E$'s, even coincident ones. Take the full retained output with
the columns $B_t$ and subtraction convention of
[Contacts (1)](overlap_joint_schedule_contacts_dec26.md).
The spectator exponential containing these output sources belongs
in $O$ of Shift. It can be differentiated in $\lambda$ when doing
the *integration by parts* in Shift (6). Its link dependence and its
slots are not marked.

Test jointly by norm-one Borel functions of the graph, the history
at and below $t$ and the full exterior output, using the invariant
projection of [Networks §1](overlap_measured_networks_dec27.md).
The graph is held fixed in this projection and the tests are never
differentiated. Write $\|\cdot\|_{\rm inv}$ for that projected
variation. Keep all repeated links identified. Constants can depend
on $d,t$, the fixed list, cells and profile bounds.

After the contact removals of Shift (3), (6), in the normalization
$Z_NgQ_\epsilon/(h_Nt_N)$, the following rules hold.

1. Match every $E_l$ to a distinct ordinary $Y_j$, with the field
   sign and the ordered mixed form of Contacts. For a specified
   variation on a **single** transporter of (1), including either
   member of any such pair, the whole retained answer has norm
   at most $C_{t,d}y^{-2/5}$. This includes the terms where some
   $E_l$ goes to the output instead. The estimate holds separately
   on each choice of endpoints in the velocity.
2. A variation on a clover stencil or a gluino shift on a remaining
   ordinary position reduces to
   [Clover (1)–(2)](overlap_marked_clover_dec29.md) on the unmatched
   list. Multiply by the matched entries of
   [Table (1)](overlap_joint_schedule_table_dec26.md), with the
   **same** graph integral. The error in projected variation is
   at most $C_{t,d}y^{-1/60}$. For a gluino shift the varied
   ordinary position is unavailable for matching. There is no
   retained direct gluino shift of an equation.
3. The same reduction for an unvaried product leaves just the
   matched entries, the clover pairs of
   [CPairs (1)](overlap_local_ward_curvature_pairs_dec28.md)
   and the unmarked output. If any ordinary position remains
   unmatched, the leading term is zero. The same $y^{-1/60}$
   bound suffices.

The estimates include impossible matches with leading term zero.
Rule 1 refers to the **sum over actual bonds** of the one selected
path. It does not rest on differentiating an already averaged
paired value. Bounded multipliers $-q_N,-1$ for the current and the
reflected spin charge are allowed.

## 2. Reduction before a single path is varied

Use $T_s$ of Shift (2), leaving the ordinary and output sources
independent. For each equation occurrence the translation has
just two destinations. It can fill an ordinary source by the
mixed form or supply a factor $F_l C^{-1}B_t^T$ on the left of
the remaining output with its original exterior sign. Here $F_l$
is the row before $D$, including the half power. There is no
equation to equation entry. This follows either by translation
of both source lists, or by using the first and third lines of
Contacts (1). The output-only two-form there, when present, is
carried along with both sides. Its difference from one has norm
$O_{t,d}(a^{1-\delta})$ by Contacts (3) for fixed $\delta>0$.
In a signed comparison expand it first. Keep each of its sites
as an extra fixed window, with the two actual columns there.
There are $O_d(a^{-4})$ choices per pair at cost
$C_{\delta,t,d} a^{5-2\delta}$ each by Variation (7). At fixed $t$
its exterior degree is bounded. The estimates below are uniform
in these additional sites. Thus a nonempty such contribution
costs an extra $O_{t,d}(a^{1-2\delta})$ after their sums.
This argument does not insert a small but arbitrary fine-link
multiplier into a signed cancellation.

For a matching $l,j$ keep its site $u$ fixed at first. Its color
matrix is $R^l_u(R^j_u)^T$, with $a^4$ and the two profiles, on
the intersection of the cells. This is the **actual** relative
product before obtaining any straight connector. Its total
absolute site weight is bounded. For an active $Y_j$ in such
a pair the gauge derivative on the transport in Shift (3) gives
$R^l_u(XR^j_u)^T$. For an active $E_l$ the minus chain derivative
in Shift (6) gives $(XR^l_u)(R^j_u)^T$ with the same matching
sign. An active $E_l$ going to the output similarly differentiates
only its own transporter. These statements follow by translating
the ordinary or spectator source with $-s$ and replacing the
marked part by $-\dot r$. The endpoint velocity $v(\lambda)$
is outside this operation. A remaining $Y_j$ can be shifted
or carry its ordinary transported field with a varied transporter.
Every $H_i$ keeps its clover or its differentiated stencil.

For the estimates, expand the remaining original letters in the
centered coordinates, possible fine pairs and output multiplications
of Contacts (1). Never contract through a fermion inverse. At fixed
sites after removing the displayed weights, a centered word and
all the bounded gauge reads cost at most $C(1+y)^C$ in integrated
norm by [Variation (1)](overlap_joint_schedule_variation_dec26.md).
A fine pair requires equal sites and a bounded charge matrix.
By Variation (7) a single output column costs
$C_{\delta,t,d}a^{5/2-\delta}$ with any fixed $\delta>0$.
In particular an equation to the output has **site** weight at
most $C_{\delta,t,d}a^{4-\delta}$, with its original unpaired
transport. It is essential to keep it in the terminal count.
Simply summing this bound before imposing a witness would lose
the gain at a varied bond.

## 3. Counts with a paired path held fixed

Throughout, matched sites are fixed, with **both** walks of each
match on the list. Their ends are fixed items when testing another
path. If one of them has the tangent, include its two segments and
the velocity link separately for the witness test. This is
permitted by Networks §1, which allows straight intervals at
arbitrary positions, including coincident products.
The remaining terminal walks consist of $H$, unmatched $Y$ and
equations going to the output. An $H$ varied on its stencil
transforms at the same terminal by the two-endpoint rule of
Clover §2, keeping the bounded stencil windows there. A shifted
$Y$ is an even clover with the coefficient of Clover §2.

For completeness, the two uses of averaging in Transport §2
extend to this list as follows. Remove nonaxial representatives
as in Networks §4, keeping the complete history projection.
Exclude the clover leaves, the original centered slots and
the first-step windows of the output columns. Use
[Passage (1)](overlap_microscopic_marks_passage_dec26.md)
and [Source §2](overlap_coincident_marks_source_dec26.md)
on the split intervals. With $D_*=\lceil y^6\rceil$, separators
$\lceil y^4\rceil$ and at most polynomially many intervals in
$1+y$, the error can be taken $O_{L,t,d}(a^L)$ for arbitrary
fixed $L$ before the polynomial site and bond counts. In
particular these replacements apply with the output at an
equation end. Its column uses only its first window and the
later inputs, exactly as for an ordinary output incidence.

* For a single path tangent, split the original axial reads
  together at their ends **without** the extra cut for the
  tangent. At fixed sites, only $C(1+y)^C$ choices of bond need
  remain. Indeed a bond away from all ends and exclusions by
  $10D_*$ has independent Haar stretches on the two sides after
  replacement. With product $L U_e R$, where $U_e$ is that
  bond, keep $L$ and the total product as the two Haar
  variables. All untwisted uses, even the returning member
  of the matched pair, read just the latter or its inverse.
  The linear tangent has the additional factor $L T_i L^{-1}$
  with zero conditional mean, for color generator $T_i$.
  The transported endpoint conjugates the generator by the
  fixed link. The differentiated inverse has its original minus.
  The argument is unchanged for the induced adjoint matrices.
* Each remaining terminal needs a witness within $12D_*$ of it
  at a fixed item or an end of **another** walk. Use
  [Endpoint §§1–2](overlap_measured_endpoints_dec27.md) and
  [CPaths §2](overlap_local_ward_curvature_paths_dec28.md).
  A free short root gives zero by gauge rotation before opening
  any terminal color contraction. The output rotates with the
  history. On a long unwitnessed path split the other uses
  together, average their continuations first and take a free
  stretch on the last $D_*$ bonds of the tested path. An
  adjoint used once there averages to zero. A single tangent
  on that path permits a stretch of at least $(D_*-1)/2$
  before window losses. Its own velocity cannot witness it.
  For **another** path include the actual velocity cut as
  an additional end. A velocity cut on a matched path is a
  fixed item once the bond is chosen.

These are signed replacements at specified positions, before
absolute values. All their admissibility decisions use positions
alone. In particular the tangent-location test is made without
reading the two partial products as separate arbitrary tests.
Extra sites and ends from the matches have bounded multiplicity
in the list and do not increase the powers of $a$ in the counts.

Let $b$ be the number of remaining terminals, $m$ the number of
ordinary positions available after matching **before** a possible
shift, and $r$ the number of equations to the output. For a shift
the shifted ordinary still counts once in $b,m$. Omit any assignment
in which the shifted position has already been matched. Relative
to the baseline $a^{2b+m/2}$ the output equations gain
$a^{(2-\delta)r}$. Use $0<\delta<1/8$. A tangent costs
$C a^{-1/2} y^{-1/2}$ by Transport (3), before the choice of
bond. Either stencil variation or shift costs $C a^{-1/2}$
relative to the baseline, with no variable bond. For the unvaried
product omit this loss.

Choose witnesses for the $b$ terminals. End an arrow at a fixed
item, or send it to the supplying terminal walk. In the latter
case self-arrows are excluded. With $k$ cycles, reverse the
arrows after releasing one site on each cycle. Each release
costs $C_d a^{-4}$ choices. Every reverse step costs only
$C(1+y)^C$ choices, since the supplied end determines the site
up to that many offsets. If a witness uses a cut on a tangent,
allow $C_d a^{-1}$ choices for the bond once the supplying walk
is known, once for **all** uses. For a matched walk that choice
can be made at the outset. Thus an upper bound, apart from
polynomial factors in $1+y$, is
$$
              a^{2b-4k+m/2+(2-\delta)r-3/2}.                     \tag{2}
$$
This gains at least $1/2-\delta$ powers if $r>0$, since
$2k\le b$. With $r=0$, any fixed target, noncycle vertex or
cycle longer than two gives $2b-4k\ge2$, also sufficient.
This argument includes several different output hits, even at
identical sites. Each can be charged once to its own column.

If all cycles are pairs, use (5) of Transport. The locations in
each reciprocal pair differ by at most $12D_*$ per coordinate,
since every possible supplying end is coordinatewise no later
than its own terminal on the common lift. Choose the offsets
**before** counting the velocity bonds. The first averaging test
then bounds the number of bonds by $C(1+y)^C$. Thus the cost now
is
$$
       C(1+y)^C a^{(m-1)/2}                                       \tag{3}
$$
for a variation and $C(1+y)^C a^{m/2}$ for the unvaried product.
This covers $b=0$ too. The extra output-only two-form discussed
in §2 is negligible also against (3). For a variation with $m=0$
the single odd velocity costs $C_{t,d} y^{10^{-9}} M_{t,N}^{-p}$
if centered, with $p=3/2-10^{-9}$ and $M_{t,N}=a_t/a$.
If it goes to the output use the column bound instead.
Either gain pays (3). A shift needs $m\ge1$. We are left only
with $m=1$ for a variation and $m=0$ without one.

## 4. The terms with no remaining spacing gain

At this point every passive match uses just its relative product
at its own site with weight $a^4$. At fixed such sites use the
equal-site reduction of Transport §4 and CPairs §1 on the reciprocal
pairs in (3). Here are details needed for its uniformity. With
offsets bounded by $12D_*$, discard strips within $3P+50D_*$
bonds of the cell faces. Also discard coincidences of the
selected final and penultimate lines with parallel lines from
the other pairs, **either walk of each passive match**, or the
fixed graph. Include all clover and letter windows as in
Transport. Each selected line has a transverse coordinate equal
to a free site coordinate up to a fixed offset. The discarded
volume is $O(a(1+y)^C)$ using $a^4$ per free site, uniformly in
the fixed walks. A cut on an additional walk does not add a
parallel line. If a velocity window is on that walk, use a
free stretch avoiding the one extra window. Count the bonds
only after this strip estimate, by the first test of §3.
Reciprocal choices that overcount a connected group of three
or more cost a further positive power by CPairs (2). Use
a deterministic ordering on choices or remove these overcounts.

On the rest, unequal spatial coordinates give a private stretch
on the last time run. At equal spatial coordinates and unequal
times use the penultimate first-axis run. Both lengths are
$P>100D_*$ eventually. One tangent or one protected velocity
window leaves room. A single adjoint average gives zero.
Thus each remaining pair has exactly one site with weight $a^4$.

For a transporter tangent with $m=1$ write $w$ for the sole
ordinary site and $z$ for the velocity endpoint. The $\sqrt a$
of this ordinary letter pays the spacing power of the velocity.
An output incidence on either letter even pays the unrestricted
$O_d(a^{-1})$ choices of bond. A fine pair requires $z=w$,
which has bounded multiplicity on the six runs. For two centered
letters sum Variation (1) along the actual varied path, which
can belong to a fixed match. In fine periodic maximum distance
one run costs at most
$$
 \sum_{z\ {\rm on\ run}}\min\{M_{t,N},1+d(z,w)\}^{-2p}
 \le 2\sum_{h\ge0}(1+h)^{-2p}+(1+d/a)M_{t,N}^{-2p}\le C_{t,d}.
$$
This axial bound is uniform in both ends of the run. On the
unflagged clovers take $\|F/g\|\le C S_N$ with
$S_N=\exp((\log\log y)^2)$ as in Transport §4. On the rest
impose just one supplying flag after the signed replacements,
use $\|F/g\|\le C\sqrt y$ and pay the polynomial bond count by
$e^{-S_N^{3/2}}$ in Variation (1). For fixed list size the total
is bounded by
$$
 C_{t,d}\left(y^{-1/2+2\cdot10^{-9}}S_N^{b}
      +(1+y)^C(e^{-S_N^{3/2}}+a^{1/2-\delta})\right)
                  \le C'_{t,d} y^{-2/5}.
$$
This proves rule 1 separately for both members of a coinciding
pair, without differentiating a paired average.

For a clover hit with $m=1$, a velocity at one site and an
ordinary at another independent pair site cost a positive
power by Clover §2. The removed neighborhood has volume
$O_d(a^2)$ at separation at most $a^{-1/2}$ bonds and the
rest gains $y^{2\cdot10^{-9}}a^{3/2-10^{-9}}$ on the two
centered letters. Hence only the common site in their own
pair remains. Apply Clover (4)–(5) there, including its fine
half form, radial change *after* differentiation and all four
leaves. That error is in integrated norm before the external
bounded transports, so the extra matched walks cost only their
bounded site weights. For a gluino shift use the clover
replacement in Clover §2. For the unvaried case only the
original clovers remain.

For each clover pair the common Haar stretch used for CPairs (3)
gives the scalar dot product and the relative transport. Extra
walks have already been included in the parallel-line exclusions.
The pair of Clover (4) already has the identity color pairing.
All pairs, **including the original passive matches**, now have
actual relative products at sites with summable absolute weights.
First cancel the common suffix, outside the same boundary strips
for each pair. If corners differ last along axis $2$ in order
$2,3,1,4$, the remainder is the prescribed straight connector.
Equal corners give identity. For any other last differing axis
the uncancelled segment has length at least the smaller fixed
grid width in bonds and second coordinate equal to the free
site coordinate. With all other sites fixed, the parallel
exclusions again cost $O(a(1+y)^C)$. Average the private
segment by Source §2 to obtain zero. This is exactly the last
step of CPairs §1, now also for each passive match. Its estimate
is simultaneous because each time *all* other actual products
and windows stay on the fixed list. Restore the site ranges
and the nonaxial graph as in that argument.

Finally apply CPairs §2 to the remaining scalar clover averages.
All surviving connectors are fixed grid reads with bounded
deterministic factors, so they belong inside that same comparison.
This gives rules 2 and 3 with the claimed error from Clover and
CPairs. No $L^2$ comparison of a passive pair was multiplied by
an uncontrolled derivative. In particular this argument has not
deduced a bound for a marked derivative from the smallness of
the unmarked error.

The conclusion is at fixed $t,d$. Use the exhaustion order of
[WardLimits §5](overlap_local_ward_limits_dec28.md) for the
successive limits. No constant here is asserted uniform as
$t$ approaches $N$. We have not varied the graph, a conditional
draw, an output column or a birth law.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
