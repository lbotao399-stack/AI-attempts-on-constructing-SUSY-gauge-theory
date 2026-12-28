# A local output multiplication through overlapping microscopic Ward supports

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **6bb3f482103e21da69770957acb6b76dc9acde1c**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturations and one original signed vacuum division. Use the
almost-every-coupling and zero-energy selections of the increasing
schedule. Take the cutoff limit at fixed selected period before the
period limit. Assume the hypotheses of the cited adjoint results,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Raw (1)–(2)](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Local contacts (1)–(2)](overlap_local_cubic_rows_dec28.md)
  **79cf508da1577186b163aab2caf39d550ecbc2d9**.
* [Paths §§1–4](overlap_unmasked_paths_dec28.md)
  **98f06b5d4b49ec73924d374882fc102e2e5a05f1**.
* [Count (1)–(5)](overlap_cubic_count_dec28.md)
  **754ab821fb82ba63845a55dbcbf29566f809fd5d**.
* [Parity (1)–(4)](overlap_unmasked_parity_dec28.md)
  **48f4f2d75e485cc761621879b077489eaf8fb23c**.
* [Transport (1)–(2), §§2–4](overlap_breaking_rays_graph_dec28.md)
  **ff60536f019acea0e09020f47f0f534009ff0869**.
* [Frames (1)–(2)](overlap_breaking_multiple_sites_dec28.md)
  **75387e15416917a6020e86a828ced895a453cea2**.
* [Rows (1)–(4)](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Averages §§2–3](overlap_breaking_multiple_averages_dec28.md)
  **36f952f57394c70196c4a27ee3ffef969b4c123a**.
* [Columns (1), §§2–3](overlap_breaking_multiple_columns_dec28.md)
  **e017064878290b71e8c93077b0da4cca19958126**.
* [Readings (1)–(4)](overlap_local_ward_readings_dec28.md)
  **e90368c5a4c856c79242d5b5336c6ac79f386690**.
* [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Action (1)–(5)](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Flags (1)–(6)](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Mixed (1)–(4)](overlap_reconstruction_windows_dec27.md)
  **fa426851e80e9e05ddf72b0c772392007ab00435**.
* [Networks §§2–4](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Local §§1–2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Retained (7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Schedule (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.

## 1. No distance condition on the multiplication

Use the full measured graph and the signed coefficient of Transport §1,
at sufficiently large fixed output level $t$ and selected period $d$.
Keep the entire exterior vector and history from $t$ down, the specified
extra intervals, links and the fixed number of monotone transport
entries. Use the separated list $U$ of Raw §1 on its original smooth
profiles, including the clover currents. Use $a=a_N$, $M=a_0/a$,
$m_s=a_0/a_s$ and $y=x_N$ of Cuts. In Count (1) take $b=0$.

* Use a fixed number of prescribed centered microscopic coordinates
  separated by a fixed positive physical distance from the supports of
  $U$. As in Parity select $p$ groups of odd cardinality, each separated
  from all the other groups and unselected coordinates at fixed positive
  physical distance. No internal separation is needed.
* Use $j$ prescribed exterior column multiplications in the order of
  Rows §1. In addition take at least one summed local multiplication
  of Columns §1, at **arbitrary** distance from every support, coordinate,
  assigned column and other multiplication.

For the local equation multiplication the output row is $F C^{-1}B_t^T$,
where $C$ is the charge matrix, $B_t$ the actual composed column with
waves and $F$ has site entries $a^{3/2}h_v^T$. Here $h_v$ includes the
equivariant fixed Borel stencil, spin and bounded deterministic site
profile of Readings §1, with its allowed polynomial envelope in $1+y$.
The local ordinary multiplication has an extra factor $a$. Let $o$ count
the latter among the additional multiplications. Use no other summed
local directions in this estimate. For each $\epsilon>0$ the coefficient
$\nu$ satisfies

$$
 \boxed{\displaystyle
   \|\nu\|_{\rm TV}
       \le C_\epsilon\, a^o M^{-5j/2-3p/2-2/15+\epsilon}.}          \tag{1}
$$

Only the site sum **inside** this signed coefficient has this bound.
Arbitrary observations of the graph and retained history are allowed
as in Transport. The deterministic local weights cannot be chosen
independently after observing each fine stencil.

## 2. Two estimates with the same choices at the cuts

Take out $a^o$. Retain one local equation-size multiplication. Expand
each of the others at fixed sites. Its coefficient costs at most
$C y^C M^{-3/2}$ there and it is now a prescribed column. The factor
$C_\epsilon M^{-5/2+\epsilon}$ from Retained (7) pays for the
remaining power in the $C_d M^4$ site count. It suffices to prove (1)
for one additional local column, increasing $j$ temporarily by the
number fixed this way. Constants below can contain $C_\epsilon M^\epsilon$
for an arbitrarily small loss chosen first on the fixed list.

Partition the sites $v$ of this last column into fixed physical
neighborhoods of the individual supports of $U$, the individual
selected groups, and their complement. Choose the neighborhoods
disjoint with a positive margin to all the other listed sets. This
uses the points in a group, without filling its convex hull. First
consider a class near one support or in the complement. Every selected
group is separated from this class. In the complement all supports
are separated from it too.

Use Rows §§2–3 with $r_0$ the first level with
$m_{r_0}\ge\exp(y^{1/100})$, and include the stencil at $v$ among
the windows for eligibility. Use all window sites before any
decisions on failure. For the possible near row, write $r$ for
the first eligible level and $u$ for the site at that level.
Write $s\ge r$ for its successful level or $N$ for a last failure.
For a never eligible leaf take $r=s=N$ with a separate designation.
Use $s_i$ for the corresponding levels of the other rows.

The following order of the comparison is essential.

1. In Transport §§2–4 and Frames first reduce to the straight
   readings and then the short components **independently of $v$**.
   For errors one can expand all positions and exclude the bounded
   stencil when selecting the working bonds. Those estimates allow
   any fixed power of $M$. On the main term the stencil with its
   adjoint is already invariant under the component rotations.
   Leave it separate as in Columns §2, also when its links occur
   in a graph component. There is no extra observed variable for
   this summation index.
2. At each $v$ use Rows (3) and make the signed replacements
   before variation. The new window has fixed size. Rows §3 applies
   to it with the adjoint order of Columns. The $C e^{-y^2}$ errors
   per tuple may be summed over every site. A success at $s$ uses
   **all** descendants of the successful site. Eligibility persists
   to each child. Thus its pure regular action is independent of $v$
   once the sites and levels are given. The actual failure and success
   tests are then also the same functions of the history. The first
   eligible sites of all other rows are independent of $v$ by the
   fixed physical margin.
3. Fix the tuple, including sites, designations and the inspected
   ancestry. Let $E_u$ be the deterministic subset of the class
   on which this first choice for the near row is made. At fixed
   $r,u$, first eligibility is tested on $u$ and its ancestors.
   There is no new restriction on $v$ from the choice of descendants
   or monomials. When there is no near row use the whole class.
   Reassemble the other windows at their actual arguments. Every
   multiplier and selected action apart from the single local
   multiplication is now independent of its summation index.
   Thus one can either fix $v\in E_u$ or insert the single row
   $F$ restricted to $E_u$ into the same sum. Both calculations
   concern the same ordered expression on the same draws.

Let $\mathcal S$ be the sum of the inspection costs $S_i^{3/2}$ with
one demand per failed level, omitting the levels of new actions as
in Rows §4. Below, after summing the monomials at fixed sites and
levels, take out the common upper bound

$$
 C_\epsilon M^{-5j/2-3p/2+\epsilon} e^{-2\mathcal S}
                  \prod_{\substack{i\\\mathrm{other\ rows}}}m_{s_i}^{-9/10}.
                                                                    \tag{2}
$$

For the near row the remaining cost obeys **both** bounds

$$
       M^{-4}|E_u|\,m_s^{-9/10},\qquad M^{-4/5}m_s^{1/2}.          \tag{3}
$$

Without a near row drop the $m_s$ powers. All these estimates allow
a separate error smaller than every fixed power of $M^{-1}$ after
the position sums.

For the first bound the additional site and column powers give
$M^{-3/2-5/2}$ per site on the short displacements. In Cuts (4)
the assigned column leaves before selection of the odd blocks.
In particular it does not count towards $b$. Every physical block
is selected. Its gain $(m_{r_0}/m_s)^{7/5}$ multiplies the action
price $m_s^{1/2}$ of Rows (4). Use Count §1 on the $p$ original
groups before taking square roots, keeping the original charge
bound for the other blocks. The factors at $r_0$, all scale
polynomials, level choices and fixed-site losses fit the arbitrary
loss in (2). This proves the first bound including failed leaves.

## 3. The restricted adjoint pair

For the second bound in (3) use the restricted $F$ of §2.
At a successful level $s_i$ the stencil ancestors are outside
distance $D$ from the site by eligibility, even for the possible
near row. Here $D$ is the last polynomial distance chosen in
Rows §3. As in Cuts §3 the displacement of a surviving generator
and of every interlevel substitution fits strictly inside this
margin. Hence, on short displacements, the multiplication has
no anticommutator with those intermediate slots. This argument
requires separation only at the particular cuts. At $N$ the
assigned adjoint is already to the left of all centered coordinates,
including coordinates of a failed or never eligible leaf.
For long displacements expand the one additional site and use
the reserved displacement tail of Cuts §3. Extra site counts
and the omitted gains cost a fixed power of $M$ there.

In Readings (2) the complementary positive readings now contain
one extra ordered pair in just one factor. With $f=F C^{-1}$ and
$f'=\bar f J_{\rm spin}$ its order is
$\sigma(f'X^\dagger)(fX^\dagger)$, for chirality $\sigma$, the
original spin matrix $J_{\rm spin}$ and the canonical adjoints.
Both rows are restricted to $E_u$. Split into definite chiralities
before applying that inequality. The preceding displacement check
allows this pair at the fine end before the intermediate insertions.
Enlarge colors in the centered lists as in Readings §3. Bound the
other assigned columns by Retained (7).

Here is the positive estimate with a possibly unselected near block.

* Give each of the two adjoint directions radius $a^{-4/5}$.
  The site power left is $3/2-4/5=7/10$. For $k'=1,2$ directions
  alone, (3) of Readings thus gives the per-anchor cost
  $Q^{2k'-1}(M/m_l)^{3k'/5}a^{7k'/10}$ at level $l$, where
  $\log Q/\log M\to0$. The restriction of the deterministic
  weights preserves the same first-step held-link estimate.
  Their hits are at most $a^{1/11}$. Neither the odd singleton
  nor the charge-two pair gives a pure scalar.
* With a prescribed pair, block or inspection, root the total
  sum at such an entry and charge the pure local factors only
  by their hits, exactly as in Columns §3. This covers all
  meetings of the unselected near block with the two directions,
  including extracted numbers. The new inspection costs remain
  small since $C y^C a^{1/11}\exp(4S_l^{3/2})\to0$ uniformly on
  the inspected range by Schedule. A last failed leaf has a bounded
  centered list after truncation and uses the fine radii of Cuts.
* Keep the deletions of Cuts §2 and Parity §2 for **every other**
  physical block and the $p$ groups. Every forbidden meeting with
  a local direction has the fixed physical margin to all of $E_u$.
  Its site is retained through the estimate of its cover and the
  extraction of a number. The total difference bound of Columns §3
  still applies. No mixed term of the near block with a local
  direction is discarded on account of their mutual distance.
  In the surviving terms containing a selected group, only its
  own coordinates and neutral inspections can occur until $r_0$.
  Count §1 gives its $M^{-3/2+\epsilon}$ after the two readings
  are combined. Each other physical block retains Cuts (1).
  The near block needs only the bound of Cuts §2 before any
  charge improvement.

The inverse radii after the square root give $a^{4/5}$. The
unselected row costs $m_s^{1/2}$ by Rows §4, including $s=N$.
The monomial weights are those of Cuts (4), absorbed by Action (2)
as in Rows. This proves the second estimate in (3).

## 4. Summing the possible first sites

Fix the first level $r$ and designation. On the four-torus there
are at most $C_d m_r^4$ possible $u$. At any given $v$, Rows (2)
counts at most $C y^C$ such sites after $r_0$, including the never
eligible case. At $r_0$ use $C_d m_{r_0}^4$. In particular
for each $\epsilon>0$,

$$
  \sum_{\substack{u\\\mathrm{first\ sites}}} M^{-4}|E_u|
       \le C_\epsilon M^\epsilon .                                \tag{4}
$$

The possible first sites for every other row cost a subpower
by Rows (2) since they are independent of $v$. For fixed levels
the descendant counts for each first tuple are bounded by
$C y^C e^{\mathcal S}$ as in Rows §4. This bound is uniform in the
first sites. Indeed a simultaneous descent costs at most
$L_{i+1}^{4|U|}$, paid by one failure on level $i$ except at the
finitely many omitted levels. Thus one can first sum (2)–(3) over
descendant choices with this bound.

Take powers $5/6,1/6$ of the two bounds (3) respectively. By
Hölder in $u$, using (4), the cost remaining after (2) is at most

$$
 \begin{aligned}
 &M^{-2/15}m_s^{-2/3}
   \left(\sum_{\substack{u\\\mathrm{first\ sites}}}
                         M^{-4}|E_u|\right)^{5/6}
                (C_d m_r^4)^{1/6}\\
 &\qquad\le C_\epsilon M^{-2/15+\epsilon}
                        (m_r/m_s)^{2/3}
       \le C_\epsilon M^{-2/15+\epsilon}.
 \end{aligned}                                                     \tag{5}
$$

The exact cancellation uses $-(9/10)(5/6)+(1/2)(1/6)=-2/3$.
Taking an unrestricted site sum before enforcing first eligibility
would lose the bound (4). For the class with no near support and
no near group the second estimate alone suffices.

## 5. Near one selected group

In a class near a selected group, all physical supports and all
other selected groups have a fixed margin. For sites within physical
distance $M^{-1/20}$ of a point in the group, fix the site.
Their fraction in the fine torus is at most $C M^{-1/5}$ by the
fixed coordinate count. Count (1) applies with the additional
assigned column and the full odd gains. Summing these sites costs
$C_\epsilon M^{-1/5+\epsilon}$ beyond $M^{-5j/2-3p/2}$.

For the rest use the summed multiplication of §3 with all physical
blocks selected. All first decisions for the physical rows are
independent of $v$. Stop the gain of this **one** group at the first
level $l$ with $m_l\ge M^{1/10}$. At every level $i\ge l$ a forbidden
meeting between this group and the restricted direction has distance
at least $c m_i M^{-1/20}$ in site units after the bounded ancestor
errors. The spare cover thus gives $e^{-c M^{1/20}/b_N}$ with
$b_N=\lceil(\log y)^2\rceil$. This pays the omitted powers in the
difference estimate of Cuts (3), retaining the inspection weights.
Use Count §1 down to $l$ for this group. Apply its parity weight
at $l$ and keep it fixed thereafter by submultiplicativity, allowing
meetings with the local pair below $l$. All other groups and selected
physical blocks retain their deletions and gains through $r_0$.
Their weighted estimates persist because until $r_0$ no connected
term with any such group or block can contain the stopped group.
Products of disjoint terms keep their weights by Parity (4).

The loss is at most $C_\epsilon m_l^{3/2}M^\epsilon$ after the
square root, with $m_l\le C y^C M^{1/10}$ by Schedule. The resulting
extra power is $M^{-4/5+3/20}=M^{-13/20}$. This proves (1) after
summing the classes, restoring all the multiplications and choosing
the intermediate losses small enough.

## 6. Original coefficients

In the expansion of Local contacts §1 now also allow local labels in
output multiplications from Raw (2). Keep the rest of that selection,
so a local direct hit must still be at a multiply hit occurrence.
For the new terms with **at least one** local multiplication,
fix the hits and let $j'$ be the number of ordinary shifts among
the multiply hit occurrences. The additional contribution obeys

$$
        \|\nu_{\rm new}\|_{\rm TV}
               \le C_\epsilon a^{j'+o}M^{-2/15+\epsilon}.         \tag{6}
$$

Indeed, for any further unpaired transported path, expand the local
multiplications at fixed sites. Their assigned column prices pay
all their site sums as in §2. A local multiplication with its
coefficient is a singlet and supplies no path witness. Its stencil
can be excluded in choosing the working bonds, also at a terminal.
The endpoint rotations of Paths §2 therefore still apply. The
ordinary extra factors can be removed first. The direct hit counting
of Local contacts §2 and Count §§2–3 gives the stronger $C a^{1/5}$
after removal of these factors.

In the remaining terms fix scalar sites, all gauge sites, the
multiply hit roots and their relative offsets after the chain
truncation. The $p$ doubles give $p$ separated singleton groups,
at positive distance from every untouched physical row. Triples
give no centered coordinates. All remaining gauge stencils can be
kept as bounded tests on polynomially many individual links,
charging the summable kernel envelopes and fixed powers of $y$
as in Local contacts §2. At the prescribed path widths the scalar
budgets are bounded there. There is no dependence on the remaining
local multiplication index. Apply (1) with these groups. The root
prices $M^{3p/2}$ from Count (2) cancel the full $M^{-3p/2}$,
even with repeated simultaneous triples. The chain errors cost
less than every spacing power by Rows §2. This proves (6) in
the given order of the labels. It includes $p=0$ and the case
without a hit.

The enlarged partial sum retains (2) of Local contacts with
the additional error (6) when there is no multiple hit, and
its $C y^{-1/30}$ comparison with actual pair means in general.
Isolated local direct hits and summed ordinary centered local
insertions still require their own analysis. No grade change.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
