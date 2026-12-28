# The single raw auxiliary incidence on a microscopic Ward row

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **8add3129103f13817f871c8bd74081337c31ce9e**.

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

* [Joint (1)–(5)](overlap_bilinear_joint_dec28.md)
  **7c04dd58c40a81de20f0d494fdc2285eda1a163e**.
* [Hits (1)–(5)](overlap_bilinear_hits_dec28.md)
  **ddcc7c65c616d259855051aeb62691a4af065641**.
* [Passive (1)–(2)](overlap_bilinear_passive_dec28.md)
  **f691370b7b9ed6e540bd48b4253ef42057ee31d1**.
* [Raw (1)–(2)](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Auxiliary (1)–(5)](overlap_microscopic_marks_transport_dec26.md)
  **286cb32a18c186b232083936c10b49cb99eee797**.
* [Copies §4](overlap_microscopic_marks_auxiliary_dec26.md)
  **b2eb6e8d4745de6cc28f2c7686f3659e166df2ad**.
* [Inverse (1)–(5)](overlap_local_contact_inverse_dec28.md)
  **28e779ee52c51cc72137d4a8a29db88c6a46b362**.
* [Groups (1)–(4)](overlap_local_groups_dec28.md)
  **1e74e69ee5cb73bd6d1e0c0e6728190636b4dada**.
* [Graph (1)–(5)](overlap_local_pair_graph_dec28.md)
  **d4a822ddc90f02618319e2c82b346e1d887d2099**.
* [Pairs (1)–(7)](overlap_local_pairs_dec28.md)
  **5ef2d39173643b9b93c1ed3a5336e2309d5cf2f3**.
* [Startup (1)–(5)](overlap_breaking_multiple_start_dec28.md)
  **331309faac151c79ba11f209c61ef911813e6c78**.
* [Frames §§1–3](overlap_breaking_multiple_sites_dec28.md)
  **75387e15416917a6020e86a828ced895a453cea2**.
* [Transport §§2–4](overlap_breaking_rays_graph_dec28.md)
  **ff60536f019acea0e09020f47f0f534009ff0869**.
* [Rows (1)–(4)](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Retained (7)–(8)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Flags (1)–(6)](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Local §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Count §1](overlap_cubic_count_dec28.md)
  **754ab821fb82ba63845a55dbcbf29566f809fd5d**.
* [Schedule (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Products (6)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.

## 1. One contact at each of several physical occurrences

Use the separated list of Joint §1 at fixed selected period $d$ and
output level $t$, with $a=a_N$, $M=a_0/a$, $m_s=a_0/a_s$,
$H_s=M/m_s$ and $y=x_N$. Retain all the windows and observations
of Graph §1 and Transport §1. In the original centered physical
coefficient choose a subset of the physical occurrences. At each chosen
occurrence replace **exactly one** of its slots by the corresponding
entry of

$$
                  C^{-1}B_t^T\zeta'_{\rm r}.                     \tag{1}
$$

Here $C$ is the charge matrix, $B_t$ the actual composed column,
including the waves, and $\zeta'_{\rm r}$ an independent copy of
the raw auxiliary sources. Sum the possible slots in the original
order and with their own signs, including both linear terms of a
gauge equation. Leave the other letters of that occurrence centered.
These are passive insertions with no other shift on them. Use separate
copies for bookkeeping, alternate all sources together and identify the
copies at output as in Copies §4. The physical source keeps its original
parity. In particular a cubic leaves two ordinary letters and one
external letter. A clover current leaves only the external letter.

Other occurrences can be unhit or take the contacts of Inverse and
Passive. Allow the unshifted passive two-letter insertions of
Inverse (1) as there. Here use local elementary labels and keep any
already fixed path entries as observations. Use the numbers $P,B$
and the operation $\mathcal C$ of Inverse on the remaining active list
alone. They cannot remove a chosen occurrence. Use $J$ additional
prescribed output columns and $p$ odd groups of additional centered
coordinates as in Groups. Keep their positive margins also to the
chosen supports. Count $b$ as in Groups on the unchosen physical rows.
Let $j$ be the number of ordinary local labels. Put $l$ equal to the
number of chosen clover currents and chosen bilinears together.
The chosen bilinears can be those of Joint or the passive two-letter
insertions with the site and coefficient bounds of Inverse §3.

On any fixed extraction the variation, with the full exterior norm,
of this coefficient after $e^{-P-B}\mathcal C$ is bounded by

$$
 \boxed{\displaystyle
         C_\epsilon M^{b/2-5J/2-3p/2-\lceil j/2\rceil-l+\epsilon}.} \tag{2}
$$

The estimate is for each $\epsilon>0$. In particular a chosen
weight-$9/2$ Ward row costs an arbitrarily small power. Its contribution
is retained. This result is about the raw output incidence, with the
physical singleton still in its prescribed units and original centering.

## 2. Through a common cut

Keep (1) in the separate exterior copy **during** integration.
There is no ordinary contraction on this extra slot. In the tensor
product of Pairs §2 first move the extra odd factors past their
actual preceding slots, with the exterior permutation. Apply the
phase conversion of that proof only on the ordinary list with its
own source degrees. Equivalently first expand the direct exponential
of Auxiliary (1) in each physical polarization and move its
coefficient, including the primed variable, to the source side.
The extra pairs have total degree two. Each displayed component
of (1) is evaluated on the same draws as the occupied ket.
Thus the two ordered raw sublists of Graph §5, including the left
adjoints, are unchanged. Only at the end use the fixed exterior
multiplication. This is a bounded operation at the fixed output
level. The integral in the proof need not have independent history
in either copy.

Use a component of Graph §§2–3 at level $s$, restricted to the
assigned ancestors there. It contains at most one physical or
passive support. On an increment containing a chosen occurrence
let $n$ be the number of local labels in this increment and $j'$
the number among them ordinary. Sum the anchors with the prescribed
reserve and the external components **at $s$**. Up to
$C_\epsilon M^\epsilon$ the bounds are

$$
\begin{array}{c|c|c}
 \text{chosen row}&\text{input per root before column transport}
                                      &\text{at }s\\ \hline
 \text{Ward}&M^{1/2-3n/2-j'}&m_s^{1/2}M^{-n-j'}m_s^{-n/2}\\
 \text{clover}&M^{-1/2-3n/2-j'}&M^{-1}m_s^{1/2}M^{-n-j'}m_s^{-n/2}\\
 \text{bilinear}&M^{-1-3n/2-j'}&M^{-1}M^{-n-j'}m_s^{-n/2}.
\end{array}                                                        \tag{3}
$$

In the input column the costs of separate local roots are their own
site prices, before the child sums of a joining. No extra power from
$B_t$ has yet been used. At the fine end use Raw §1, Pairs §3,
Hits (1) and Inverse (4). A selected slot carries its actual old
position, including on a differentiated chain. Its charge pairing
costs a fixed matrix norm and removing one ordinary slot weight is
harmless. At the first push the external column has the sum and
second moment of Auxiliary (4). Keep its entire read set on each
branch, within the cover at that end, and the actual displaced path
with its spin sign. The differentiated path and clipping bounds of
Auxiliary §3 are one-step costs. Use Startup (2)–(5) for the old
chains and force at the same links, holding the union of the Borel
arguments once as in Pairs §3. On a failed face take the grouped
weighted value there. No inverse face weight is introduced by (1).
Each extra differentiated factor on a regular set is covered by
the product rule through the six derivatives in Auxiliary. The single
ratio and its delayed constants fit the loss of (3). There is one
root for the physical occurrence and no free position for the
external entry.

After startup use Auxiliary (2)–(5). The coefficient, its
ordinary slots and its external slot together are a singlet. The
external slot has no active projection. When $n=0$ the ordinary
parity is even for a Ward row or clover. With the child count the
linear factor is at most $C_{J_r}L_r^{-1/2}$ at ratio
$L_r=m_r/m_{r-1}$ and schedule index $J_r$. In particular the
zero-ordinary-slot component uses the vanishing of the transported
adjoint tensor and of its constant one-form differential at identity
in Auxiliary §3. It cannot use the cost of an arbitrary bounded
tensor with one free color. A bilinear leaves odd ordinary parity
and has factor $C_{J_r}$.

For $n>0$ the external piece always has factor at most $C_{J_r}$.
Consequently the powers allowed on an interval are $(n-1)/2$
for a Ward row or clover and $n/2$ for a bilinear. For $n=0$ use
the just proved negative or zero power. A piece without the
external slot containing $n'>0$ local labels has budget $n'/2$
by Pairs (2). At every joining these budgets add to the stated one.
The only joining with a negative incoming budget can spend the
missing half power of that *one* ratio. The joining estimate is
Auxiliary (3) with Products (7). There are only boundedly many
joinings and changes of reserve. Count §1 and Schedule bound the
pre-ratio products on all intervening intervals by an arbitrarily
small power in total. This proves (3), since in the first row

$$
        M^{1/2-3n/2-j'} H_s^{(n-1)/2}
                        =m_s^{1/2}M^{-n-j'}m_s^{-n/2}.
$$

The restriction to specified ancestors costs only the support sum
of Graph §2. A connected entry has all these ancestors in its cover.
At $s=N$ the last column already has the input powers. No number
can be taken from an entry of positive external degree. In particular
there is no vacuum subtraction or crossing number on the chosen
occurrence. Ordinary numbers on disjoint labels remain intact.

## 3. The part of the column after the cut

Use the short component reduction of Transport and Frames before
placing cuts. For this step one may first expand the chosen roots
and positions, retaining the actual assigned output column for
each one. The additional fine transforms contract at their
actual sites, by equivariance of the adjoint and the invariant
charge matrix. The upper end is a retained argument fixed by
the restricted rotations of Frames. Thus the short component
calculation is unchanged, also when the lower end meets an
elementary stencil. For the unused stretches exclude the same
first-column neighborhoods as for assigned columns. Products
and inverse products at a repeated link are evaluated only once
per common argument. The long errors there allow expanding
all roots. Make the signed comparison on the original histories
after grouping the surviving terms. In particular no fine path
internal to $B_t$ is added as a new measured argument.

Run the common search of Graph §3 with the chosen occurrences
among its physical roots. Use Graph §5 with one primed slot
on each of these inputs. For an unrestricted singlet the extra
degree is additive and has the moment and cover of Auxiliary
§§2–3. For several primed slots its linear cost before children
is bounded by $C_{J_r}L_r^{-5}$, and for one by
$C_{J_r}L_r^{-4}$. Thus in this sector the total-root
contractions of Flags have at least the old powers. At
joinings of nonempty primed lists use Auxiliary (3).

Separate out **every** term with a window at a fixed embedded
frame as in Frames §3. On this part of the comparison one
primed slot with no ordinary slot can have a nonzero constant
color tensor. Use no curvature or singlet cancellation on
any term carrying such a mark. For each primed slot use just
Auxiliary (4), with $L_r^{-5/2}$ in value, and its regular
derivative and exceptional read bounds before cancellation.
There are only boundedly many primed slots. Their displacements
have the same moments and the extra reads the same enlarged
cover as in §2. The product rule through order six and these
fixed slot sums therefore enlarge the polynomial in Frames
(2) by at most another fixed power of $1+y$. On a connected
meeting distinguish the marked total input and take hits on
the others, as in item 3 there. A difference in the unrestricted
part can enter this estimate multiplied by the same polynomial.
Keep the constant masked terms in the marked sum. They do not
enter the fit. The total at the small radii is bounded throughout
by $\exp(-y^P/2+C(1+y)\log(2+y))$ after choosing the radius power
$P$ of Graph §3 sufficiently large. Propagating a deletion costs
at most the factor $\exp(C(1+y)\log(2+y))$ on its difference.
This is absorbed by the spare cover chosen before restoring
the radii, as in Frames §3. The pure restricted descendants of
§2 contain no fixed-frame window. This qualification leaves
(3) unchanged.

For inspection hits the idempotent factors of Graph §5 act on
the same assigned packing entries, independently of the
primed indices. One can expand the union failures for this
comparison as there. Extra reads are in the original end
balls with the delayed radii. Hence a mixed or long deletion
still has the cover distances of Graph §5 after enlarging
the fixed margins in that order. In particular a meeting
of a chosen group with a different physical support is
deleted at these cuts. Products of disjoint entries are
retained. The error after continuing the fixed sum of
replacements to $t$ is bounded by $C e^{-y^2}$ per tuple
as there. This permits the terminal truncations and all
fixed powers from restoring the sites.

At a success retain the **whole** pure regular coefficient in
the ordered exponential of Graph §5. The primed slot has
now arrived at level $s$. In its component expand the finite
sum over the position, spin and color of that slot there.
In the remaining integration use the actual column from $s$
to $t$. It has no contraction with any ordinary action at any
level. By Retained (7), with the upper end now at $s$, its
absolute column sum costs

$$
                          C_{\epsilon,t}m_s^{-5/2+\epsilon}.       \tag{4}
$$

This bound is pointwise **after** all signed replacements.
For a terminal slot take $s=N$. For the comparison to a later
replacement first keep the primed coefficient with its original
support at the earlier cut, and continue it by Auxiliary. Thus
no modulus has been inserted into the conditional push.
Multiplying (3) by (4) gives at most

$$
 \begin{cases}
   m_s^{-2} M^{-n-j'}m_s^{-n/2},&\text{Ward},\\
   M^{-1}m_s^{-2} M^{-n-j'}m_s^{-n/2},&\text{clover},\\
   M^{-1}m_s^{-5/2} M^{-n-j'}m_s^{-n/2},&\text{bilinear},
 \end{cases}                                                       \tag{5}
$$

up to the agreed loss. If a regular term also contains entries
on other disjoint subsets of local labels use the elementary
bounds of Graph §2 separately on those entries. At a failure
the same estimate uses the last column of (3) at $N$.
The external slot is **unselected** in both complete-line
readings of Cuts. No charged-pair estimate has been spent on
any chosen occurrence. Indeed after (4) it is only its ordinary
monomial which enters the absolute integral. A constant monomial
there costs one.

The remaining assigned columns and all centered groups now use
Graph §6 and Groups §§2–4. Any selected group or physical singleton
has positive distance from every chosen support and hence from
its attached short blocks. A pure elementary block near a selected
group can still pay its stopping loss by Groups (4). A numerical
term never enters the stop choice. The unselected blocks just
estimated require none of those payments. The left adjoints
of the ordinary elementary list and the prescribed output factors
therefore retain the old gains with the same order, including on
overlapping stencils. The rare inspection and descendant counts
are unchanged. The remaining ordinary pair numbers use at most
$\lfloor j/2\rfloor$ of the inverse powers as in Graph §6.
Unchosen passive insertions and complementary matchings use
Inverse §3 and Passive §3 with these same support margins.
Restoring the bounded maps on the primed and ordinary exterior
copies gives (2).

This bound does not control a freely chosen function of all paths
of the auxiliary column. Nor does it make the single incidence
on a weight-$9/2$ row small. Both restrictions matter in the
application to raw words. No grade change.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
