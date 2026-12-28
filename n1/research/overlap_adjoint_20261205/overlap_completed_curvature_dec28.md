# The additional diagonal with an independent transported clover

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E07.2, E08.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **da3f6c28c4a90dfe5f7c58f419816bc693f955b7**.

Use the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturation strata and one original signed vacuum division. Keep
the increasing schedule, almost-every-coupling and zero-energy
selections and the cutoff limit at fixed selected period before the
period limit. Assume the cited adjoint estimates with their hypotheses,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Designated (1)–(7), §§1–5](overlap_completed_designated_dec28.md)
  **d6ff61d0e6aea0ba98b254749cbf60b75dc095aa**.
* [Calibration (2)–(5), (9)–(12)](overlap_completed_calibration_dec28.md)
  **c6cecfe8646bb7ec0c93585b7b1e3e3b778b9154**.
* [Near (1)–(8)](overlap_local_ward_incidence_dec28.md)
  **39dcf4cad175eddb0bda9a7dcb317680d38b5183**.
* [CPaths (1)–(5)](overlap_local_ward_curvature_paths_dec28.md)
  **151334623f3acf48507d995828297f12dbb144bb**.
* [CPairs (1)–(8)](overlap_local_ward_curvature_pairs_dec28.md)
  **d822a111342b8fb3abadd5dc4c1e28337bb57624**.
* [Current (1)–(4)](overlap_joint_currents_curvature_dec28.md)
  **4c3c8af31f9a9cb92cc69ed726e386abb620a015**.
* [Moments §2](overlap_spectrum_moments_dec25.md)
  **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.
* [Table §1](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Pairs §§1–5](overlap_local_pairs_dec28.md)
  **5ef2d39173643b9b93c1ed3a5336e2309d5cf2f3**.
* [Graph §§1–6](overlap_local_pair_graph_dec28.md)
  **d4a822ddc90f02618319e2c82b346e1d887d2099**.
* [Equation §§1–3](overlap_local_equation_rows_dec28.md)
  **2ec96b8f9eaacf4e85450352b81b3383e5bb5265**.
* [Inverse §§1–4](overlap_local_contact_inverse_dec28.md)
  **28e779ee52c51cc72137d4a8a29db88c6a46b362**.
* [Transported §§2–3](overlap_local_transported_dec28.md)
  **ef06d7ab614f1104b8ceb37e93e42dcb9bf0f373**.
* [Joint §§1–3](overlap_local_joint_dec28.md)
  **1d0902d1b2df13be0324f647422cad232dafd3db**.
* [Forest (1)–(3)](overlap_completed_forest_dec28.md)
  **662224b72c0a9c638e19117d4f50bffc18bae78c**.
* [Rays §§1–3](overlap_breaking_rays_contacts_dec28.md)
  **f49dbe7b9e69e638c3c9f44890d7ba02c853df76**.
* [Count §§1–4](overlap_local_ward_count_dec28.md)
  **6fe99629fe49e47eff333bb7e856a4a6966047c8**.
* [Paths §2](overlap_unmasked_paths_dec28.md)
  **98f06b5d4b49ec73924d374882fc102e2e5a05f1**.
* [Source §2](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Transport (1)](overlap_breaking_rays_graph_dec28.md)
  **ff60536f019acea0e09020f47f0f534009ff0869**.
* [Deletion (1)](overlap_retained_deletion_dec28.md)
  **7ca6b569683ff28e9a5744b371f5eec95c9c5f27**.
* [Parts (1)](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.
* [Schedule §§1–2,5](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [WardLimits (1)–(5), (11)–(12)](overlap_local_ward_limits_dec28.md)
  **09e40adbad22748f243e378db158a8379f133ea9**.
* [Measure (1)](overlap_ward_contact_measure_dec28.md)
  **cd905825f69e26e4fb99b9ab1ba9c2c936f52f3b**.
* [Modulus (1)–(3)](overlap_absolute_modulus_dec27.md)
  **64b90e0074fa9b9a9a95203aedb9696c237441f2**.

## 1. Statement on a nonempty incidence

Take one continuing row $U$ of Designated §1 on its smooth
physical test ball. Use the same $a=a_N$, $M=a_0/a$, $y=x_N$,
fixed event level $q$, sufficiently late output level $t$ and
fixed selected period $d$. Retain the same two square budgets,
full graph $W_0$, original shared births and common spin lifts.
Let $K$ be the list of odd elementary positions and let
$\varnothing\ne L\subseteq K$. Use the combined square
correction first, then the restricted coefficient $Y_L$
of Designated. Multiply it throughout by any fixed list of
the independent **even** clovers of CPaths (1). Each has the
actual six runs from a fixed positive cell and the summand
$$
                a^2 f_i(av)R_v F_p(v)/g .                         \tag{1}
$$
Here $v$ is the fine site, $R_v$ transports to the cell corner,
$p$ is an increasing plane and $g$ is the bare coupling.
Use unit bounded site profiles in (1) and the original row unit
balls on $K$. The clovers have no mask. Keep all gauge
observations, histories and allowed retained polynomial reads.
Take invariant variation as in Designated, including the joint
test with the measured graph held fixed.

Keep $P,\mathcal C,B_L$ as there with the actual bounded-profile
response, and $T$ of Joint for the local equation triples. Let
$D_L$ be the sum of direct transported equation assignments of
Designated (1), with (1) here still multiplying the integrand.
Consider the following two readings of this sum.

* Keep it exact.
* Use Designated (6) of degree $k-1$ in the smooth physical
  coordinate $x$ for each assignment with $k$ direct transported
  equation hits. Form a prescribed physical difference before
  this operation. Use a common short lift with the original spin
  transition. Keep every slot, shift and kernel at its actual site.

The additional terms in the following table occur **only** if
$L$ consists of just one fixed six-run fermionic position.
Call that position $j$. Sum over each choice $i$ in (1).
Keep the connector of CPairs §1 from the corner of $j$ to that
of $i$, with the inverse adjoint metric on its input. It is zero
unless corner coordinates $3,1,4$ agree. When they agree use the
straight product in direction 2, possibly the identity, inside
the same graph. In the number $P$ on $(U,j)$ use the **local**
column $F_p/g$ of Moments §2 in the spin entry at $j$. Use its
original elementary normalization, including $a^2$, and multiply
its site profile by $f_i$ on the intersection of the cells, zero
elsewhere. Keep the original spin factor of $j$ in each lift.

In the table $\Phi$ is the whole test with the two measured sites
identified at $v$ and with all other arguments held fixed. Write
$\partial_\mu$ for differentiation in $x$, with $(x-av)^\mu$
the lifted displacement in the same chart. The local number acts
on the indicated test of its two arguments. The fixed close bump
of Designated §4 may be kept on the short lift.

$$
\begin{array}{c|c|c}
 &\text{exact }D_L&\text{Taylor reading of }D_L\\ \hline
 j\ \text{ordinary}&
 \dfrac{a^2}{3}P[\,\Phi|_{x=av}\,]&
 \dfrac{a^2}{3}P[\,\Phi|_{x=av}\,]\\[4pt]
 j\ \text{equation}&0&
 \dfrac{a^2}{3}P[\,(x-av)^\mu(\partial_\mu\Phi)|_{x=av}\,]
\end{array}                                                       \tag{2}
$$

For the first row of (2) use **both** the centered and direct
pieces of the number. For the second use the direct piece alone,
summing over its slots. The factor $a^2/3$ is additional to the
local normalization in $P$. Multiply by the indicated connector
and use the exact coefficient without $U,i,j$ on the original
complement. This coefficient includes every remaining (1).
Use the sign of returning $(U,j)$ followed by its complement to
the specified odd order. All positions are polarized, even when
their profiles coincide. Interpret the table as zero for every
other $L$.

With either reading used **in both places**, there is a $c>0$
depending on the fixed list sizes such that
$$
 \boxed{\displaystyle
 \left\|\big[e^{-P-T}\mathcal C Y_L-D_L\big]_K
       -\text{sum of the entries in (2) on their complements}
 \right\|_{\rm inv}
 \le C_{q,t,d,K} M^{-c}.}                                         \tag{3}
$$
The constant includes the extra clover list. The notation
$[\,\cdot\,]_K$ includes the prescribed $U$ and all even positions.
A term of $T$ or $P$ and each passive match remove $U$ once.
Their remaining lists inherit the designation intersected with
that list. There is no application of a second matching to
a removed row. Thus (3) also gives the original coefficient by
adding back these removals on the exact complements. The triple
is displayed here to retain a positive spacing power. No triple
occurs for a linear $U$.

## 2. The local calculation

Suppose a common adjoint stretch of (1) and a six-run end at
the same $v$ has been averaged once. The hypotheses for this
step are verified below. With the supplied invariant color
metric, the product of the two terminal vectors projects onto
the metric times their scalar product divided by three.
Indeed invariance makes the average scalar in the adjoint,
and the trace is the original scalar product. Common later
rotations cancel. The two prefix indices give the connector
specified above. The two site weights before the fermion
half power now give
$$
         \frac{a^4}{3} f_i(av) f_j(av)\frac{F_p(v)}g
            =\frac{a^2}{3}\left(a^2 f_i(av) f_j(av)
                                             \frac{F_p(v)}g\right). \tag{4}
$$
The spin position and spin transition stay on the local column.
All contractions here are bilinear. In a conjugate entry take
the original conjugate source. No sign results from passing
the even row through another source.

Hold the remaining scalar positions and gauge products fixed.
Apply Graph §§1–6 and Inverse (2) to the **two-label** coefficient
with the local column in parentheses. Its observations include
the other prescribed products, any fixed extra clover stencils
and the connector. This is exactly the fixed-position use of
Transported §2. No other elementary scalar pair touches this
column. For an ordinary end its centered and direct terms
together give its number times the unmarked coefficient with
error at most $C_\epsilon M^{-1+\epsilon}$ before the outside
factor in (4). In this use one may include the remaining output
multiplication and then discard it. Indeed its fixed-site
estimate from Inverse (2) with one fine output column and the
remaining physical row costs at most $C_\epsilon M^{1/2-5/2+\epsilon}$.
With the local site sum its price is at most
$C_\epsilon M^{4-5/2+1/2-5/2+\epsilon}$, and it has zero number.
This suffices after (4).

For a single direct equation the hit is its number and the
zero-vacuum response $R$ of Equation §1. Designated §2 bounds
the latter by $C_\epsilon M^\epsilon$ with the same observations.
This applies also on the difference of the physical test and
its value at $av$, by applying it to the two terms separately.
In the first term use the physical test, in the second absorb
the diagonal value into the bounded site test and use a smooth
physical cutoff equal to one on that patch. The lift can be
localized by a smooth bump. The chain tails are smaller than
every spacing power. After (4) the response costs at most
$C_\epsilon M^{-2+\epsilon}$.

Here and below these fixed-position bounds allow the polynomial
envelope of every bounded additional stencil after factoring out
its bound. A scalar path is held as the specified product, never
as an unrestricted Borel observation of all its links.

We give details on localization of the numbers because an
elementary site profile need have no modulus of continuity.

1. For an ordinary end take the extracted two-label terms of
   Pairs §§4–5. Compare the physical argument with its value at
   the elementary site, leaving the elementary test untouched.
   At level $s$ write $m_s=a_0/a_s$,
   $\rho_s=\lceil(\log x_s)^2\rceil^2 a_s$ as there. On a
   support of cover $m$ subtract and add the value at its
   central root. The physical difference has weighted norm
   at most $C(1+m)\rho_s$, by the first derivative for the
   value and the original derivative weights through order
   three for the other terms. The second difference has this
   supremum at the elementary sites of the support. It
   multiplies their bounded profile. The same estimates apply
   with a cutoff on the recorded arguments, equal to one there,
   of derivative price $C_l\rho_s^{-l}$ at order $l$. On failure
   of a short lift use the direct bound since $(1+m)\rho_s$
   is bounded below. This is the degree-zero use of Pairs (7),
   now with no Taylor operation on the elementary profile.
   The full price after (4), including the root count, is at most
   $$
     C_\epsilon M^{-3+\epsilon}
     \sum_{\substack{t\le s\le N\\\mathrm{extraction\ levels}}}
                    m_s^3\rho_s
          \le C'_\epsilon M^{-1+2\epsilon}.                       \tag{5}
   $$
   The final vacuum comparison of Pairs (4) costs
   $C_\epsilon M^{-3+\epsilon}$ after (4). Thus one may use the
   actual number on the diagonal as in (2). The bound on that
   entry itself is $C_\epsilon M^\epsilon$, by Pairs (5).
2. For an equation end in the Taylor difference at $k=1$
   the value has already been removed. Taylor expand in $x$
   once more. A kernel chain of length $m$ costs at most
   $C a(1+m)$ for the first moment and $C a^2(1+m)^2$ for
   the remainder, with summable chain losses by Pairs §5.
   The corresponding numbers including (4) cost at most
   $C_\epsilon M^{3-1-2+\epsilon}$ and
   $C_\epsilon M^{3-2-2+\epsilon}$. This gives exactly the
   second row of (2). There is no price estimate here on
   the zeroth equation number after summing other assignments.

In (5) one uses a finite partition on the physical support and
the common local spin lifts. The diagonal test is extended with
the corresponding fixed physical cutoff. Changes away from that
diagonal have the same difference estimate. In particular we do
not have to evaluate a discontinuous site profile at a shifted
physical root.

## 3. Reducing to one path

First multiply the expression on the left of (3), including its
subtractions, by $e^{-B_L}$ on complementary positions. This
only uses the bounded numbers of Joint. With $D_L$ exact the
result before subtracting (2) is Designated (4) with the even
multipliers (1). With the Taylor reading add the Taylor errors
of the direct assignments, with $e^{-B_L}$ on their complements.
There is only one $U$. Each assigned transported path, even
one ending in a physical slot, is **unpaired** in Near.

Use the complementary expansion of Designated §§2–3. Record
each scalar involving a path. For a direct path hit at $U$
also record every other direct hit there and keep the residual
coordinates centered. Leave all other local labels in the
restricted inverse with their actual signs. In particular no
prohibition on a scalar touching $L$ is dropped. The two-label
numbers are those of Designated §2 because (1) is an additional
observation and does not occur in their vacuum computation.

Let $m$ count the unpaired fermionic paths and $j'$ their
output multiplications. Give each first the ordinary $\sqrt a$.
In a Taylor error with $k\ge1$ direct transported equation hits
the extra $a^{-k}$ is paid by the Taylor difference, since the
retained displacements have norm at most $Ca(1+y)^2$. This
argument holds at each fixed placement **before** summing
the root. One assigned hit fixes the root up to summable
kernel choices. A further assigned local equation supplies
$a^{3/2}$ and an ordinary one supplies $a^{5/2}$. With no direct
hit keep the signed physical sum of Inverse (2). In both cases
the total physical cost remaining at fixed sites is at most
$C_\epsilon M^{1/2+\epsilon}$. Each output multiplication gains
at least $M^{-3/2}$ additionally, by Designated §3.

Use the exposed-root and end tests of Count §1 and CPaths §2
on all $m$ paths and every (1). Each clover consumes its own
terminal color. The rotations see only its **fixed** corner as
an extra exposed end. At a direct physical hit the prescribed
slot is covariant and the other colors are contracted. Neither
the physical stencil nor the clover witnesses its own path.
For errors expand the local sums, numbers, matches, physical
terms and retained slots. In Source §2 exclude all first-read,
chain and additional clover windows as in Paths §2, including
the windows on continuations of a run. The chain and face
truncations there permit any fixed inverse power error. All
additional position sums and stencil bounds cost only fixed
powers of $M$ on this error calculation. On the surviving lists
the restrictions use the path and fixed positions alone.
The unrecorded physical and local sums are therefore intact.
Sum equal-root classes by the two counting square budgets as
in Designated §3. A singleton has only polynomially many
possible roots in $1+y$ at the fixed scalar positions. All
following estimates are uniform over those roots.

We spell out the powers with these joint tests. Give (1)
weight $Ca^2$ before polynomial losses. A deleted clover
vertex gains at least $7/4$ in powers of $a$ and a cycle of
length at least three involving one gains at least $2$, by
CPaths (3)–(4). A two-cycle with a ray gains $5/2$ by CPaths
(5) unless a deleted ray already suffices. In using (5)
fix all other ray sites. Polynomially many grid lines cannot
cover the distinct middle lines off the exceptional set.
This argument is unchanged by the excluded windows for a
hit. The remaining cycles containing clovers are reciprocal
pairs. Two clovers cost at most a polynomial in $1+y$. A
clover with a grid of side $h$ in bonds gives, at that root,
$$
                C(1+y)^C\,a^2 h^2\sqrt a .                        \tag{6}
$$
Indeed the free grid site has at most $h^4$ choices, the
clover has polynomially many choices by its arrow and the
grid carries $h^{-2}$. Both paths are monotone in their
own common lift for the close pair. For the tree widths
used in that count one can equally sum the arrow to the
prescribed grid ends first, without a global lift. In
particular (6) gives at least $1/2$ in spacing power.
All fermionic vertices left after fixing the reciprocal pairs
can use their ends as fixed witnesses.

With no such mixed pair the remaining bound for $m$ paths is
Designated (5). With $l$ mixed pairs one has in addition $l/2$
on top of the bound for $m-l$ remaining paths. In particular
the powers for $m=1,2,3$ are at least $3/8,3/4,1$, and for
$m\ge4$ at least $5/4$ when the costly components above are
absent. A costly component alone pays the physical half power.
These statements are upper bounds by a sum over witnesses.
We specify disjointness for the terms retained below.

For $m\ge2$, for $j'>0$, or for a path with an additional
assigned local hit, this gives a positive power after paying
the physical cost. If $T$ has already removed $U$ there is
no physical cost. With $m=0$, Inverse (3) applies at $b=0$,
with all clover and scalar positions fixed. Its error gains
$2/15$. Its triple cancels $-T$ on precisely the restriction
used, since every one of the three equation ends is unpaired.
The untouched assignment is impossible for nonempty $L$,
since all its labels would be in scalar records avoiding $L$.
There is no Taylor error with $m=0$.

For $m=1$ with a direct hit and remaining active local labels,
Inverse (3) on the complement without $U$ has no main term.
This gives
$$
                         3/8-1/2+2/15=1/120.                       \tag{7}
$$
With a centered end use Inverse (2) for any active ordinary
label and the last paragraph of Designated §2 for active
equations alone. We are left with one centered or directly
assigned path and no active local label. The sole path is
then the only possible member of $L$.

## 4. Which curvature pairs survive

Here the possible single equation hit occurs only in its
Taylor difference divided by $a$, so all three remaining cases
have ordinary price. For a fixed list of the even positions
the following two alternatives suffice up to a positive
spacing power.

1. An even number of clovers is paired among itself, with
   the single path still present.
2. An odd number is paired after pairing one clover with
   the sole fermion grid.

Indeed every choice of witnesses outside these possibilities
has a costly component by §3. For the first alternative count
all pairings of the clovers once each, without imposing an
extra witness restriction on the remaining path at this stage.
If two pairings are possible, there is a connected group of
$b\ge3$ close clovers. CPairs (2) bounds its count by
$C a^{-4}(1+y)^C$ and its weight by $C a^{2b}(1+y)^C$.
At the fixed clovers the remaining path still has the
$3/8$ bound from its own witness, so this overcount is harmless.
In the second alternative two different mixed partners require
at least two additional clover sites in the component of the
fermion relative to a single reciprocal pair. Each additional
site has only polynomially many choices at the previous sites
and costs $a^2$ before losses. A change just in the remaining
pairs has the preceding $2b-4$ gain. These estimates can
be applied to every intersection in inclusion and exclusion.
A pair here is unordered. No choice of witness inside a pair
is being counted in its coefficient.

First remove an ordinary fine half form or a scalar pair
with a local partner as in Forest §2. In the latter case
adjoin its path to the test, omitting its temporary ordinary
half power afterwards. The extra site price $a^2$ and the
two-path power $3/4$ pay both half powers. Remove mismatched
scalar rays by the exceptional set of Count (3)–(4),
independent of the grid sites. A single unpaired ray itself
has the deleted-ray power, the gain of CPaths (5), or uses
a fixed witness at its actual position. In the last case
the deleted-ray estimate is taken with the other positions
fixed. These arguments also bound the omitted scalar
entries on the local side of (4) once the extra power there
has been used as in §2. Equal-anchor scalar rays cancel with
their actual spin transitions. Remove nonaxial representatives
by the distinct middle lines of Forest §2, keeping the entire
signed marginal. Reapply the end tests. There are now only
polynomially many runs in $1+y$.

In the first alternative, at fixed clovers and scalar positions,
the one grid path has only polynomially many possible terminal
sites per root. With its ordinary half power paying the physical
cost, the remaining factor is $h^{-2}$. Thus a tree of side
$h\ge M^{1/100}$ and all extra fixed grids already suffice.
For a smaller tree the exposed-root list is independent of the
**sites** of the clover pairs, since their only exposed indices
are at fixed corners. Sum even all $h^4$ sites at each allowed
root for a cost at most $h^2\le M^{1/50}$. Now reduce each
clover pair by CPairs §1 **at this fixed tree placement**.
The strips and coincidences with the fixed lines cost at most
$C a(1+y)^C$ per reduction, sufficient even with $M^{1/50}$.
The same bound restores their full ranges in the reduced term.
At every subsequent pair fix the earlier connectors and singlet
stencils. Restore the nonaxial products on this marginal.

This leaves Forest (1) with finitely many further straight
connectors on fixed grids and fixed clover **singlets**. To
check that use, adjoin the required fixed widths before the
common graph projection. Keep the paired sites fixed, with
summable $a^4$ weights and polynomial stencil envelopes.
The fixed corners enlarge the root list by a finite set.
In Forest §§3–4 the upper ternary subdivision still divides
these fixed grids eventually. All extra singlet stencils
remove only a bounded number of bonds from the free stretches.
The short intervals and lower forest are unchanged. With that
forest and the transformed upper arguments fixed, the last
terminal adjoint still has conditional Haar mean zero by
Forest §5. This also holds on a direct hit with the divided
Taylor difference since this multiplier is independent of
color. We obtain the positive power of Forest (1). In
particular the paired clovers were not replaced by vacuum
means in order to use a signed cancellation.

In the second alternative a mixed tree of side $h<M^{3/4}$
already gains $1/2$ by (6) after the half powers cancel.
For the larger trees use Current §3 with all other positions
held fixed. A reciprocal pair has terminal offset at most
$10\lceil y^6\rceil$ by the two monotone paths on the cell
lifts. For the ternary length
$B=3^{\lfloor\log_3(M)/4\rfloor}$ the excluded count in the
tree cell is at most
$C(1+y)^C(h^3B+h^4/B+h^3)$. The remaining earlier time
stretch of (1) can avoid all tree steps, including the
terminal digits. Thus the total cost after the two half
powers cancel is bounded, apart from losses, by
$$
             a^2h^2(B/h+B^{-1}+h^{-1})\le C_d M^{-1/4}.           \tag{8}
$$
On the four-run grid the penultimate first-axis run of (1)
has a free stretch outside the strips of Current §3. On the
six-run grid the unequal-site cases vanish by the final time
line or the penultimate first-axis line. At equal sites the
common adjoint average gives (4). Cancellation of the suffix
leaves zero off the stated corner condition, by the last
different axis in order $2,3,1,4$ and Source §2. With both
cells fixed positive, the excluded site volume is at most
$Ca(1+y)^C$. This is after the two half powers cancel,
including for the divided equation difference. All other
clover pairs still have polynomial absolute weight at their
reciprocal sites. Restore the whole intersection in (4)
at the same price before using §2.

The stretch tests just used apply equally to a centered
fermion. In the error argument fix its coordinate and expand
the physical term. The additional finite stencils and the
retained kernel windows can be excluded from the long line.
On a surviving set no condition has been put on an unrecorded
physical root. On a direct path fix its offset and keep each
remaining slot in its original order. The relative coefficient
in (4) is the same in the two cases. Hence for the ordinary
end the two pieces recombine in the actual local number of
§2, with the full summation over slots. On a single direct
equation the difference from the Taylor value gives precisely
the second calculation of §2. The zeroth direct term has
never been passed through a spacing-power error.

## 5. Restoring the complements

The coefficient left by §4 after (4) and §2 still has
$e^{-B_L}$, the recorded scalar paths and the remaining
paired clovers with their reciprocal restrictions. The
connector in (2) is already present. Its fixed positive grid
can be included throughout the unmarked argument. We verify
the use of the **exact** complement in §1.

In $e^{-B_L}$ times that unmarked complement, record every
scalar with a path in precisely the same way. With no physical
row there is no half-power loss. Every unpaired fermion path
therefore gains at least $3/8$ by §3, including the possibility
of a reciprocal mixed pair. At fixed path positions with no
unpaired path, Inverse (3) gains $2/15$ on a nonempty local
list after the mixed exponential has been factored. This
applies uniformly before summing the remaining even positions
on their witness sets. With neither kind of remaining label,
the even positions require disjoint reciprocal pairs, up to
the positive powers of §3. Multiple pairings cost the
$2b-4$ power of §4. The scalar factors removed in §4, if
present, have precisely the same small bounds with no
physical loss. In particular an exceptional scalar ray uses
its own exceptional set before summing the clover positions.
All nonaxial products can be restored on each reduced marginal
by Forest §2 and CPairs §1 with the inserted fixed connector.
This proves that the complement just obtained in §4 and the
exact one differ by a positive spacing power. It applies also
when the complement has local labels whose scalar uses were
recorded. The proof does not require an estimate for a
conditional vacuum at fixed measured graph.

The entries of (2) alone cost $C_\epsilon M^\epsilon$ by §2.
Thus the preceding replacement is permitted, taking the
loss smaller than the gain. The same reasoning applies on
every restriction from $e^{-B_L}$. This exponential commutes
with the extraction of (2) on the complement since both its
positions are local and it avoids $L$. Restore $e^{B_L}$.
There are finitely many subsets. Taking all losses together
smaller than half the least positive power proves (3).
In particular no growing transported equation value or old
physical pair number has been put against a limiting error.

For joint tests first keep all deterministic profiles, spin
factors and histories of Designated §5. Use the common smooth
multipliers of Near (4)–(5) at the actual ends. In (2) use
the simultaneous diagonal of the indicated positions,
including the derivative on the whole test when present.
The degree-zero operation in §2 requires only first derivatives
in addition to the orders in Pairs. Expand on product boxes as
in Designated §5, adding each new continuous position to the
dimension of the smooth multiplier. An order $(r_0+4)b+2$ for
$b$ four-dimensional arguments suffices with $r_0$ the largest
separate order used, increased for prescribed differences.
The derivative-weighted Fourier sum is then finite. All
discrete indicator factors for cells and all original bounded
profile choices stay on their own sites. For a Borel graph
coefficient use the summable expansion of Schedule §5.
Use each estimate on the difference with one row omitted
in a truncation, then telescope. The bound on the restored
complement itself can alternatively be taken from Measure
(1). These arguments apply on the completed square budgets
without a site supremum for the trees.

## 6. An explicit nonzero entry and an unbounded bare test

Take the gluino row $U=Z_N\mathcal E_1$ of Deletion, a single
ordinary six-run label $j$ and one independent (1) in plane
$p'$. Choose equal corners and the same path prescription.
Take empty output, no other physical label and a constant
graph test. The designation is $\{j\}$. In this case
$P,T,D_L$ of Designated are all absent. In Deletion (1)
only $u^TC^{-1}r$ contributes, where $C$ is the charge
matrix and $r$ the ordinary column. In particular this is
the **sum** of the centered and direct coefficients. Their
two kernels add to $(1-D)+D=1$ at the half-overlap $D$,
also on compulsory kernel lines. The physical site equals
the ordinary site before a link is integrated.

For $p=\rho\sigma$, $\rho<\sigma$, use the gamma matrices
and positive chirality projector $P_+$ of Parts and Deletion.
The two orientations in $\gamma(F)$ give
$F_p\gamma_\rho\gamma_\sigma$. On the ordered physical and
ordinary sources, the scalar in front of the spin matrix
$\gamma_\rho\gamma_\sigma P_+ C^{-1}$ is determined by
$$
    \frac{2 Z_N}{h_N t_N}\sqrt a\,a^2 F_p
         =2d_N a^2 F_p/g,\qquad
      d_N=\frac{g\sqrt a Z_N}{h_Nt_N},                              \tag{9}
$$
where $h_N,t_N$ are the original weights of Deletion and
$d_N$ is Current (1). The sign is plus in this source order.
In field order the two odd positions give the common minus.
Use the opposite chirality with the reflected phase on
reflection.

For the spin components take the physical row on the left
and the ordinary spinor on the right. Denote their scalar
profiles by $f_U,f_j$. Up to the $C M^{-c}$ error of (3)
the coefficient of the inverse color metric is
$$
  2d_N
  \sum_{\substack{p=\rho\sigma,\ \rho<\sigma\\
                         \mathrm{increasing\ planes}}}
  \gamma_\rho\gamma_\sigma P_+ C^{-1}
  a^4\sum_{\substack{v\\\mathrm{common\ cell\ sites}}}
     f_i(av)f_U(av)f_j(av)
     \frac{\mathbb E_0(F_{p'}(v)\cdot F_p(v))}{3g^2}.               \tag{10}
$$
The scalar product is the invariant adjoint metric.
$\mathbb E_0$ uses the original unmarked vacuum. Independently,
(9) turns the deleted row into a second actual (1). Thus
CPairs §1 with empty fermion list gives exactly the same
comparison. For the **current** with one equation hit the
analog of (9) instead has $d_N$ and Current (2), with its
two current coefficients. That slot is at the physical root.
Its additional first moment in (2) is zero, so Current (3)
is in the value term already retained in $D_L$.

Choose smooth profiles supported in one common cell with
strictly positive product integral. By CPairs (6)–(7) the
limit of (10) divided by $2d_N$ on $p'=\rho'\sigma'$ is
$$
        \kappa\,\gamma_{\rho'}\gamma_{\sigma'} P_+ C^{-1}
                     \int_{\mathrm{cell}} f_i f_U f_j\,d^4x,       \tag{11}
$$
where $\kappa>0$ is the plane variance of CPairs (6).
This matrix has rank two. Take a nonzero component and keep
it fixed, with a nonzero metric component. Since $d_N$ is
bounded below by a positive constant on the selected tail
by Modulus (3), the same component for $Z_N\mathcal E_1$
is bounded away from zero. This includes the error in (3).
For the detector $U_*$ and coefficient $\beta_N(U_*)$
of Calibration (1), it follows by Calibration (2) that
for each $0<\epsilon<1/6$ the original **unmasked** coefficient
on this fixed test satisfies
$$
       \left|[Y_{\{j\}}(\beta_N(U_*)\mathcal E_1)]_{\{j\}}\right|
                         \ge c_{\epsilon,d} y^{1/6-\epsilon}.      \tag{12}
$$
Here the one even entry and spin and color tests are understood.
This is an obstruction to a uniform estimate on the bare
coefficients in these units. In Near (3) the ordinary end
has the factor $1-\eta_E(0)=0$ after deletion. Hence in
the same example the masked coefficient is **exactly zero**
at every cutoff.

## 7. The two calibrated products

For the continued linear gluino in Calibration §2 there is no
$T$. Apply (3) with its table **before** multiplying the error
by $|\beta_N(U_*)|/Z_N$. The first inequality of Calibration
(2) leaves a positive spacing power. The same holds for its
current term with the bounded coefficient there. Keep (2)
with its actual complementary coefficient in each incidence
of Near (4)–(5). In particular (12) is never estimated by
multiplying the error in a measured comparison by its
growing prefactor.

At a physical separation the deletion in Calibration (5)
is unchanged since each (1) is an even multiplier at the
original links. The remaining exponential estimate survives
the polynomial absolute cost of the finitely many new site
sums. At a retained physical read this proves Calibration
(4) with the extra clovers. For the linear current, gauge
equation and consumed records use CPairs (4)–(5) and its
retained comparison, with the finite pair polynomial of
CPairs (1) inside the common graph on both sides. Apply the
same incident derivative (7) of Calibration before comparison.
The pair polynomial is bounded at fixed data by CPairs (6).
At the switch of Calibration §4 first finish the physical
comparison (9) there. Then apply the old measured difference
on the enlarged fixed graph with these finite connectors,
followed by CPairs (6)–(8) on the bounded terms. This adds
at most the same $C_{q,t,d,I,K}y^{-1/60}$ for the finite
means. Quadrature for continuous profiles and the volume
passage use CPairs §3 on the stated test class.

Thus Calibration (10)–(12) hold on this enlarged family with
the CPairs measured factor. The two pure rows in its
prescription have limits zero and the current contact,
respectively. In the original prescription of WardLimits
they have limits minus the current contact and zero.
At the cutoff their changes are still $\Delta,\Delta/q_N$
of Calibration, with $q_N$ the relative gauge coefficient.
The six changes sum to $(1-q_N^{-1})\Delta$ before either
limit. Use the same increasing onset choice, adding the
finite grids and orders at each stage as in CPairs §3.
This calculation identifies the extra incidence on the
single continuing row. It gives no assertion of separate
convergence of all the bare numbers or of the action on
every composite generator.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
