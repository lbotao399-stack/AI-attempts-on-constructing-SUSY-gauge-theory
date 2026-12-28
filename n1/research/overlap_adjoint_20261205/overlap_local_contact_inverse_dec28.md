# An invertible subtraction of the centered single contacts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **1d34281424f1b4866ab0fe9585c509943d2281a4**.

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

* [Groups (1)–(4)](overlap_local_groups_dec28.md)
  **1e74e69ee5cb73bd6d1e0c0e6728190636b4dada**.
* [Graph (1)–(5) and §6](overlap_local_pair_graph_dec28.md)
  **d4a822ddc90f02618319e2c82b346e1d887d2099**.
* [Pairs (1)–(7)](overlap_local_pairs_dec28.md)
  **5ef2d39173643b9b93c1ed3a5336e2309d5cf2f3**.
* [Equation (1)–(6)](overlap_local_equation_rows_dec28.md)
  **2ec96b8f9eaacf4e85450352b81b3383e5bb5265**.
* [Six (1)–(4)](overlap_local_equation_six_dec28.md)
  **6935fe8d0bd0b785795ed6de11901e2427cea8b2**.
* [Output §§2–5](overlap_local_output_dec28.md)
  **ea9c8694dc398bed5c51e71ee6aa00da617b714b**.
* [Count §1](overlap_cubic_count_dec28.md)
  **754ab821fb82ba63845a55dbcbf29566f809fd5d**.
* [Parity (1)–(4)](overlap_unmasked_parity_dec28.md)
  **48f4f2d75e485cc761621879b077489eaf8fb23c**.
* [Bilinear (1)–(6)](overlap_bilinear_measured_contact_dec27.md)
  **de558f8f22bb2a9fc66af3b17f275a7d124ea5a7**.
* [Physical tests (1)](overlap_ward_physical_tests_dec28.md)
  **0eda90cd6b46283f7976103df5f25e05dc4898c9**.
* [Raw (1)–(2)](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Local §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Products (6)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Startup §§2–4](overlap_breaking_multiple_start_dec28.md)
  **331309faac151c79ba11f209c61ef911813e6c78**.
* [Cuts §§1–3](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Rows §§2–4](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Flags §§1–3](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.

## 1. The insertion on a removed pair

Keep the selected period $d$, output level $t$, original
physical list $U$, local labels and observations of Groups §1.
Use $a=a_N$, $M=a_0/a$, $m_s=a_0/a_s$, $H_s=M/m_s$, $y=x_N$.
Keep $P$ for the physical to local numbers and $B$ for the local
equation to local ordinary numbers, both from the original
polynomial $Y$ in Pairs. Write $\xi,\eta$ for the local equation
and ordinary sources. Use smooth equation profiles and bounded
deterministic ordinary profiles.

In an ordered coefficient use a partial matching between
physical occurrences and local equation labels. At each matched
pair remove the two external labels. Put into the complementary
coefficient at the physical occurrence the **centered two-letter
insertion** of Six (1),

$$
                              a\mathcal D_N[\mathsf w],             \tag{1}
$$

with the prescribed profiles, signs and original powers of
the slot weight. Attach the source word of the matched pair,
physical first, and restore the requested source order. Use
the optional zero of Six for a pure clover current. The
insertion has no new polarizations in Raw (2). It is the
two-letter coefficient of a previously made contact.
There are no direct shifts **on it** by any other label.
The remaining physical occurrences have all the shifts of
Raw (2). The exterior output and all other auxiliary
observations are retained. In particular this operation
differs from making another physical bilinear source, which
has its own contacts by Bilinear (2), (6).

Let $\mathcal C Y$ denote the sum over these matchings with
$(-1)^l$ on a matching of size $l$, including $Y$ itself
at $l=0$. Use the original vacuum denominator on every term.
This is a prescribed subtraction of coefficients in the given
units. It does not set (1) to zero as a physical field.

There is an exact inverse. Extend the rule to coefficients
already containing insertions (1), leaving all of those
insertions unchanged. Sum over new matchings with **positive**
sign to undo $\mathcal C$. In the composition a fixed nonempty
matching of size $l$ has coefficient
$\sum_{\substack{0\le i\le l\\\mathrm{chosen\ negative\ pairs}}}
 \binom li(-1)^i=0$.
Every split has the same ordered positions and the same
permutation to the full list. This follows since two disjoint
removed pairs have even source degree and even operator parity.
The inverse applies also with $e^{-P-B}$, because multiplication
by a pair number uses its own two labels exactly once.
For the smooth diagonal choices of $P$ the same algebra holds.
This identity is at finite cutoff. It includes products of
any number of the six-coordinate responses.

## 2. Two estimates

Take $J$ prescribed extra output multiplications and $p$ odd
groups of the extra centered fine coordinates, with the fixed
positive distances of Groups §1. Keep $b$ for the number of
physical supports near the extra coordinates. On a coefficient
with label set $I$ write $j$ for its number of local ordinary
labels. Then, for every $\epsilon>0$,

$$
 \boxed{\displaystyle
 \big\|[e^{-P-B}\mathcal C Y]_I\big\|_{\rm TV}
     \le C_\epsilon M^{b/2-5J/2-3p/2-\lceil j/2\rceil+\epsilon}.}    \tag{2}
$$

For $b=0$ use $\mathcal A$ of Equation §1 retaining only
the assignments with **no single hit**. Denote this by
$\mathcal A_0$. Every local equation is now used in a triple
direct hit. Use its actual vacuum number $T$ including the
site sums of the three local columns, and leave every other
physical row unchanged. An assignment with no equations
uses all the original physical rows. There are no ordinary
labels in $\mathcal A_0$. At $b=0$ the stronger estimate is

$$
 \boxed{\displaystyle
 \big\|[e^{-P-B}\mathcal C Y-\mathcal A_0]_I\big\|_{\rm TV}
    \le C_\epsilon M^{-5J/2-3p/2-2/15+\epsilon}.}                   \tag{3}
$$

The prescription of Pairs §5 on smooth profiles can be used
also in (2) and (3). These bounds are on the entire observed
space at the prescribed period. The odd gains in (3) will
be needed before summing displaced hits from other columns.

## 3. Extra centered bilinears in the graph estimate

Fix the matching in §1. Regard (1) as a separate even
spectator. It has a smooth bounded profile on its original
physical support. Its coefficient before the fine root sum
costs $C_\epsilon M^{-1+\epsilon}$ in the actual marked
norm by Six (4). Its vacuum number on every individual root
is zero by Bilinear §1. The supports of all spectators and
remaining physical occurrences have the original fixed
mutual margins.

We check Graph with these spectators. Use the whole search of
Graph §3, with one root also for each spectator. The number of
labels used for the radii can be increased by their fixed count.
There is at most one physical occurrence or spectator in a
released or terminal component. For a nonscalar entry with
one spectator and $n$ local labels of which $j'$ are ordinary,
the cost in Graph (2) at $s$ is at most

$$
                  C_\epsilon M^{-n-j'+\epsilon}m_s^{-1-n/2}.       \tag{4}
$$

To see this, work first per anchor as in Pairs §3. At startup
the spectator is a raw pair with no shifts, hence costs
$M^{-1}$ on top of the elementary prices
$M^{-3n/2-j'}$, up to the allowed loss. All centered letters
are in the second sublist of Pairs §2. Each elementary
adjoint belongs to the first. The startup with held arguments
of Graph §5 applies also with a coincident two-slot stencil.
The only new site count on this step is the one child count
for the spectator. At each step below startup the linear
cost including children is at most $C_{J_r} L_r$ or
$C_{J_r} L_r^{1/2}$ in even or odd parity, with
$L_r=m_r/m_{r-1}$ and $J_r$ the schedule index.
On disjoint pieces the sums of these exponents are at most
$1+n/2$. In fact the spectator piece has budget one plus
half its elementary count, and a piece without the spectator
has half its elementary count by Pairs. Thus the growth
through $s$ is at most $H_s^{1+n/2}$ before the arbitrarily
small losses. At the bounded number of joinings use Products
(7) with the spare cover. Count §1 and Pairs §3 pay the
interval products and the last output reserves. This gives
(4) also on entering numerical extraction. Passing from
per-anchor to a restricted set of sites uses the same
assigned support bound as Graph §2. At $s=N$ the right side
has the raw powers.

For $n=0$ the number already extracted on this spectator
equals the negative of the vacuum continuation of its
nonscalar increment, since the full restricted number is zero.
It has the same $m_s^{-1}$ price by Graph §2. For $n$ odd
there is no number by parity. For even $n\ge2$ the total
number through $s$ costs at most
$$
 C_\epsilon M^{-n-j'+\epsilon}
   \sum_{\substack{s\le r\le N\\\mathrm{extraction\ levels}}}
                  m_r^{3-n/2}
 \le C'_\epsilon M^{-j'+2\epsilon},                                \tag{5}
$$
since $-n+\max(0,3-n/2)\le0$ and the number of levels
costs a subpower. This bound allows an extraction whose
level has only the terminal step estimate, by spending
the one step ratio. There are no numerical counterterms
crossing to a spectator.

All other estimates on restricted pairs in Graph §§2,4
concern their original two labels. Crossing pairs do not
depend on any of the spectator positions. At the small
radii in Graph §5 the new raw stencil uses the ordinary
two-letter bound of Startup. Its support is still attached
to the physical root, including at extraction. The clean
comparison and all failure payments are unchanged.
In the positive estimates leave each spectator block
unselected. Its cost in (4) or (5) requires no charge gain.
It cannot obstruct a selected physical singleton or an
active odd group in Groups §2 by the support margins.
The elementary-only blocks keep precisely their old
prices for Groups (4). This proves (2) separately on the
signed coefficient for each matching, before adding the
finitely many matchings.

## 4. After the ordinary labels have left

For $j>0$, (2) already gives (3). Set $\eta=0$.
Then $B=0$. In the direct expansion of Equation §2 the
single insertion $R$ is the hit minus its own actual number.
The expansion of $\mathcal C$ on the same two labels adds
minus (1) to this group. Thus on **every** single hit the
new entry is exactly

$$
                         R-a\mathcal D_N[\mathsf w].               \tag{6}
$$

The signs agree before any estimates, since the paired
source word is the one of Equation and Six. A matching
using the physical label of a double or triple is impossible.
The double and the triple therefore retain their original
positions, permutations and coefficients. Likewise an
equation assigned to an exterior multiplication has no
other incidence. This is one regrouping of the ordered
polynomial on the entire observed history.

At $b=0$ use Equation §§3–5 on (6). For every assignment
without a summed output multiplication, each double costs
$M^{-2}$ and each triple with its number subtracted costs
$M^{-3}$ up to arbitrary losses by Equation (3)–(4).
In place of the $m_s^{-1}$ of an ordinary $R$ in those
bounds one can take $M^{-1}$ at a successful or terminal
site for (6) by Six §4. This includes the remaining number
after vacuum continuation. It uses **the whole descendant
set of the physical root** with the second argument kept
on its own slot, even for a replacement next to another
group. The first-site choices do not restrict the second
argument. All unaffected $T$ factors cost at most a subpower.

Each prescribed odd group stays a fixed physical distance
from every group in this expansion. In the proof of
Equation (4) one can therefore apply Count §1 to them
at the cut in both readings down to $r_0$, as in Groups
§3 without early stops. This supplies $M^{-3p/2}$ on
top of the other prices, with arbitrarily small loss.
The argument also gives this factor on terms with the
additional local output multiplications expanded at fixed
sites. A fixed local equation multiplication costs
$M^{-3/2}$ times its column, whose $M^{-5/2}$ pays the
site count up to the stated loss. Thus the fixed-site
bound suffices whenever there is a single (6), a double
or a centered triple. The coefficients of the residual
(6) must first be estimated on their signed descendant
sets as above.

For the remaining terms with a summed multiplication the
only other groups are unhit physical rows and the actual
numbers $T$. Remove the latter now, without any new
observation. Apply Output (1) directly with all prescribed
odd groups. It gives the additional $M^{-2/15}$ up to
arbitrary loss, including for an otherwise empty list.
All terms left over are exactly $\mathcal A_0$, proving
(3). A diagonal substitution for a number of $P$ costs
$C_\epsilon M^{-1+\epsilon}$ per change by Pairs §5.
It removes at most one ordinary label and does not
enlarge $b$ or change any of the prescribed groups.
Use the full-coefficient bound (2) on the complement
after the site sums to obtain both replacement statements.

The inverse in §1 restores the physical mass response
of Physical tests, where present. Its coefficient cannot
be omitted in that inverse. Neither control of the
unsubtracted limits nor convergence of all six physical
readings follows from (2)–(3). No grade change.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
