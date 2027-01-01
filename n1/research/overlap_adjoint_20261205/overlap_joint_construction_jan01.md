# Corrected construction of the marked expansion and its energy bound

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Li Botao, operator. OpenAI Codex GPT-6, 1 January 2027. Adjoint overlap D08,
D12, F05, F06, F09 and the input to E15.2 and E16.2. Based on
[c0acad9c](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c0acad9ce14bbab6b79b84128e6fcccfd19fa138),
with the same eight sources at integration base
[0affe6af](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/0affe6affb90afa7480cb327de6013e495d35329).

These passages **replace** the indicated arguments in the original numbered proofs.
Read them with [the exact support and flag identity](overlap_anchor_flags_jan01.md).
Use [the vacuum compression proof](overlap_vacuum_chiral_square_jan01.md)
for the separated square after Descent (5). Equation numbers are local to each
source. The historical proof files and reviews stay at their recorded hashes.
[The reader](check_joint_construction_jan01.py) also reconstructs the eight
corrected texts in memory and checks both versions. For example, from this directory
run `python3 -I -B check_joint_construction_jan01.py --show 3` for the complete
energy argument. The earlier review statements and pins refer only to their original
texts. This correction has no score or acceptance implication.

| Original step | Problem | Replacement |
| --- | --- | --- |
| Generation §3 and Expansion after Lemma 2 | A new good-site test can delete a nonzero coefficient. Changing only the cover does not put the site in the support. | [Split the old mask and use the existing witnesses](overlap_anchor_flags_jan01.md#2-exact-replacement-on-a-fixed-configuration) before tuning. |
| Generation (14) | A scalar remaining after placement cannot simply be set to zero. Odd coefficients have two order conventions. | [§1](#1-generation) keeps the net subtraction and converts each source sign. [§§4–6](#4-symmetry) propagate the shifts. |
| Expansion (18)–(19) | Two products with identical substituted sources have different weights. | [§2](#2-expansion) keeps the marks independent until integration is over. |
| Energy norm (8), (13), (17) | Separate limiting choices need not occur together in one reflected column. | [§3](#3-energy-norm) uses one choice per finite column, including all fine placements. |
| Periodic comparison and curl | Changed masks must match on the common lift. The expanding null transfer was described as contracting. | [§7](#7-periodic-functional) and [§8](#8-curl-locality) retain the original A subtraction and unboosted division. |

Use the original corrected common-frame law and limits specified in
[the square proof §1](overlap_vacuum_chiral_square_jan01.md#1-hypotheses-and-notation).
Keep the local estimates and high-column hypotheses of the
[corrected high-source derivation](../actual_corrected_common_gap_original_antecedents_20261231/original-high-Expansion-and-spatial-EnergyNorm.md).
In particular the step with an arbitrarily prescribed fixed output cover, the
weighted hits, free comparison, tuning maps, normalized reflection estimates
and common magnetic lift must hold on that same law. These are conditional
analytic implications. The counterexample concerns the proposed operation on
the marked density and does not establish a failure of the physical theory.
No estimate on a positive spectral threshold is assumed.


## 1. Generation

Use the following passages in [Generation](overlap_schedule_generation_dec26.md).

### Root assignment and (4)

<!-- replace overlap_schedule_generation_dec26.md 128 143 -->

**Corrected prescription.**
Take finitely many thin labels at one point $o$. Let $A_s(I)$ be their arrays. At the level $q$ assign the root $o$ to
each incident entry and use the [exact support change](overlap_anchor_flags_jan01.md) including every
missing regular term, the old assigned flags and the regrouping of intersecting enlarged supports.
A change of the good indicator alone would lose the contribution in §1 of that note.
Apply the operation also to the subtraction columns, with the same rule in a larger word.
A nonconstant entry that is not zero has a descendant in the
support of a thin profile, which is within $Ca_q$ of $o$. So its support grows by a bounded number of balls. By Short,
proof of Lemma 1, an entry of cover $n$ has its root within $Cnb_qa_q$ of $o$. So spare cover pays for the sum over
the former roots, at the cost $P_q^C$. Below $q$ the root of an output is the parent of the root of its inputs. So at
the levels $s<q$ all isolated entries have the root $o_s$, the ancestor of $o$. The root is a name for the block to which a
term is assigned and the point at which it is read. In the step a product is placed at the parent of a root of one of
its factors, with shares that add up to one, by Columns §1. Another assignment changes only the placement and the
frame of a term. The bounds of the step allow for each of them, and the integral of the sum does not change. Call
these arrays $G_s(I)$, and $|G_s(I)|$ their norm with cover exponent two. For $s<q$
$$
     G_s(I)=T_sG_{s+1}(I)+B_s(I),\qquad |B_s(I)|\le P_q^C\sum_{\{I_i\},\,m\ge2}\ \prod_{i=1}^m|G_{s+1}(I_i)| ,                    \tag{4}
$$
by Products (7), with the partitions of $I$ into $m\ge2$ sets. There is one root, so no factor for the children
occurs. The numerical estimate (2) of Columns applies: if the readings of $G$ below a dimension $w'$ vanish, then
$|T_sG|\le C_jL^{-w'}|G|$.

<!-- end -->

### Source order, (14)–(16) and the net numbers

<!-- replace overlap_schedule_generation_dec26.md 296 335 -->

For $k=2$ this is the condition $w_1+w_2\ge w+1$. For $k=4$ we need one case only: $w=6$, $w_i=\frac92$, and
$\varpi_I=5,\frac{11}2$ for $|I|=2,3$. The numbers $\varpi_I+1$ are $\frac92,6,\frac{13}2,7$ for $|I|=1,2,3,4$, so
(13) holds. Lemma 4 and Proposition 1 also hold in a third case that is not used in this note: $k=2$ with (13),
$w_i\le w+1$, $\varpi_{\{i\}}\le w_i-1$ and $\varpi_{\mathbf k}=w$. The proofs use only these inequalities. There the
terms of $X_o$ need not be of dimension less than $w$.

Use the physical fields in the Berezin source polynomial. Let $b_I$ count the odd labels in $I$,
and $\eta_I=\prod_{i\in I}\eta_i$ in increasing order, each source square zero with the parity of its field.
Write $d_I=d_I(o)\in V_{\le\varpi_I}$ and $N_I$ in **field order**, including any net singleton emissions
after the change of root. By Products §2 the ordered coefficient is
$$
 X_o=(-1)^{b_{\mathbf k}(b_{\mathbf k}-1)/2}[\eta_{\mathbf k}]
 \exp\Big(\sum_i\eta_iO(c_i,\varphi_i)_o
     -\sum_I(-1)^{b_I(b_I-1)/2}\eta_I\big(O(d_I,\psi_I)_o+N_I\big)\Big).                  \tag{14}
$$
The sign inside puts a prescribed field-order subtraction into the left source coefficient.
For disjoint blocks $I_j$,
$\binom{b_{\mathbf k}}2=\sum_j\binom{b_{I_j}}2+\sum_{j<l}b_{I_j}b_{I_l}$
when they partition $\mathbf k$. Moving each later source past the earlier fields gives the
last sum in the sign exponent. Thus after the one final conversion just the sign of sorting the
concatenated source lists remains. Use this sign also in the partitions of Lemma 4.
For two odd inputs the unsubtracted product has a minus in the left coefficient and the pair
subtraction has a plus. Reflection (14) includes the additional phases for raw operators.
For $k=2$ in either parity this gives
$$
       X_o=\big((O(c_1,\varphi_1)-O(d_1,\psi_1))_o-N_1\big)\big((O(c_2,\varphi_2)-O(d_2,\psi_2))_o-N_2\big)-O(d_{12},\psi_{12})_o-N_{12} .
$$
Put $\theta_I=\varpi_I+1-\epsilon(2|I|-1)$ and $\theta=\theta_{\mathbf k}\ge w+1-7\epsilon$. By (13) for these
partitions
$$
     \sum_j\theta_{I_j}\ge\theta_I+\epsilon,\qquad \sum_j\big(\theta_{I_j}-\tfrac\epsilon2\big)\ge\theta_I-\tfrac\epsilon2 .                   \tag{15}
$$

**Lemma 4.** *For large $q$ there are unique $d_I(o)$ such that $\ell_{\varpi_I}$ vanishes on the arrays $D_s(I)$ that
belong to $\eta_I$ in the exponent, reported in field order, for all $I$. With them*
$$
         |D_s(I)|\le P_q^CM_{s,q}^{-\theta_I}\quad(s\le q),\qquad |d_I(o)|\le P_q^C,\qquad |d_I(o)-d_I^0|\le P_q^CR^{-1/2} .          \tag{16}
$$
*Here $d_I^0=\mu_{\psi_I}^{-1}(\tau_I^{0})_{\le\varpi_I}$, where $\tau^0_I$ is the sum of the free coefficients of §4
over the partitions of $I$: a set $\{i\}$ carries $\Phi(c_i;\varphi_i)-\Phi(d_i^0;\psi_i)$ and a set $J$ with
$|J|\ge2$ carries $-\Phi(d_J^0;\psi_J)$, without the terms with $d^0_I$. In particular $d^0_{\{i\}}=0$ for $k\ge2$.*

*Proof.* Induction in $|I|$. At $q$ all norms are at most $P_q^C$ by Lemma 1 of Short. The field with $d_I$ enters
$D_s(I)$ linearly, and it enters no other array of a subset of $I$. Without it the arrays obey (4), and by induction
and (15) $|B_s(I)|\le P_q^CM_{s,q}^{-\theta_I-\epsilon}$. The conditions on $\theta$ in Lemma 1 hold for $\theta_I$.
So Lemma 3 gives $d_I$ and its bound, and Lemma 1 the first estimate. (12) gives the last one, with
$\varpi_I-\theta_I\le-1+7\epsilon$ and with the free coefficients of the vectors $d_J(o)$ in place of $d_J^0$ for
$J\ne I$. These coefficients are multilinear, so the replacement costs $P_q^CR^{-1/2}$ by induction. For $k\ge2$ the
components of $\mu_{\varphi_i}(c_i)$ of dimension at most $w_i-1$ are zero. $\square$

Let $N_I$ be $(-1)^{b_I(b_I-1)/2}$ times the net scalar coefficient of $\eta_I$ in the exponent
before the auxiliary numbers are inserted, summed over all levels. Keep the old one-label
subtractions also for each $O(d_I,\psi_I)_o$, which is one field even when $|I|>1$.
The singleton difference is bounded in [the support correction §4](overlap_anchor_flags_jan01.md).
These numbers commute with the steps and have no effect on the nonconstant arrays. By (4) for the scalars and
(16) they are at most $P_q^C$. For fixed $q$ let the vectors $d_I(o)$ and the numbers $N_I$ converge on a further
subsequence of cutoffs and periods, for all $o$ in a bounded set. There are finitely many such $o$. So $X_o$ is
defined in $\omega_\infty$. The functional $\omega_\infty$ does not change.

<!-- end -->

### One profile in §8

<!-- replace overlap_schedule_generation_dec26.md 617 622 -->

*Step 4: all profiles.* Let $\varphi$ be any profile of norm at most a fixed constant and $u\in V_w$, $|u|\le1$. The
case $k=1$ of §5 with $c_1=u$ gives $X_o=O(u,\varphi)_o-O(d(o),\psi)_o-N_1$, where the number has zero seminorm, with $d(o)\in V_{\le w}$ and
$|d(o)|\le P_q^C$. By Proposition 1 and step 3
$$
     [O^{[q]}(e_q(u);\varphi_o)]_*\le\kappa_q+P_q^C\,\mathsf m_q\le P_q^C\kappa_q .                                                                          \tag{27}
$$

<!-- end -->

## 2. Expansion

Use the following passages in [Expansion](overlap_schedule_expansion_dec27.md).

### Merging and the subtraction in (10)–(13)

<!-- replace overlap_schedule_expansion_dec27.md 179 251 -->

Let some of the labels form clusters $c$ of admissible labels, at the points $o_c\in\Lambda_q$, one or many. A set $I$
is *inner* if it is contained in one cluster, and otherwise *outer*. First consider the cluster
without its final correcting field or number. For $J\subset c$ the number $n^J$ at the level
$q$ is for $|J|\ge2$ the sum of the scalars from the levels $s\ge q$. For $J=\{i\}$ it is the part of the subtraction
that cancels the scalars of the levels $s<q$. By Lemma 1 these numbers are at most $\Xi_q^C$. For
$\varnothing\ne S\subset c$ put
$$
     \rho_{c,S}=\sum_{\pi}\pm\prod_{J\in\pi}(E^J+n^J),                                                                       \tag{10}
$$
with the sum over the partitions of $S$ in left source order. Include both the sign from moving
sources past field coefficients and that from sorting the sources, as specified below, so that
$\exp\big(\sum_{J\subset c}\eta_J(E^J+n^J)\big)=1+\sum_S\eta_S\rho_{c,S}$. A product of regular entries is the regular
entry of the pairs of terms, with the concatenated lists of arguments and the union of the supports. If one of its
factors vanishes at the identity, so does the product.

If exceptional entries are present, products cannot be formed entry by entry, because the support of a product
excludes other members of the packing. So we collect. A *clump* of $c$ with the label set $S\subset c$ consists of
$p\ge1$ exceptional entries of $K^{J_1},\dots,K^{J_p}$ with disjoint supports and disjoint sets $J_a\subset S$, and of
one term of $\pm\prod_{J\in\pi}(E^J+n^J)$ for a partition $\pi$ of the rest of $S$, if there is a rest. Its *core* is
$o_c$ with the supports of the regular entries. Its support is the union of the core and of the supports of the $p$
exceptional entries.

Let $\tau_c$ be even variables with $\tau_c^2=0$, and let $\Lambda$ be the linear map that puts all $\tau_c$ equal to
one, so $\Lambda(1)=\Lambda(\tau_c)=1$. In the physical coefficient formula write $\zeta_c=\eta_c$ for the ordered product of all
variables of $c$, and $\sigma_{c,S}=\tau_c\eta_S$ for $\varnothing\ne S\subsetneq c$.
These equalities specify the images under substitution. Until that substitution the marks are independent
as specified just below. For $S=c$ write $\sigma_{c,c}$ for the very same mark $\zeta_c$. Put
$$
     E'=E^0+\sum_{I\text{ outer}}\eta_I(E^I+n^I)+\sum_c\sum_{S}\sigma_{c,S}\,\rho_{c,S} .                                   \tag{11}
$$
The entries of $K'$ are the following. Take finitely many entries of $K^0$ and of the $K^I$ with outer $I$, and at
most one clump for each cluster, such that all exceptional entries in this collection, also those in the clumps, have
pairwise disjoint supports. Join two members of the collection if their supports meet. If this graph is connected, the
product of the members is an entry of $K'$. Its support and its set of flags are the unions. A clump with the label
set $S$ carries the variable $\sigma_{c,S}$. So a collection without a clump is a single entry of $K^0$ or $K^I$.

**The algebra before substitution.** The distinction is essential for (19). For three even labels,
$\sigma_{c,\{1\}}\eta_{c,2}$ and $\sigma_{c,\{1,2\}}$ have the same substituted value
$\tau_c\eta_{c,1}\eta_{c,2}$. Their proposed weights are $\rho^2 M_{0,q}^{\theta}$ and
$\rho^2$. They can occur with the same external label, for example by multiplying the first partial
mark by an outer entry carrying that external label together with label 2. A connected coefficient
with the second partial mark and just the external label has the same image. The discrepancy is
unbounded as $q$ increases. Even with two labels, $\zeta_c$ and the two individual marks
have unequal weights. No multiplicative weight on the substituted monomials obeys (19).
The [earlier review of Proposition 1](pr1053-expansion-chiral-ring-independent-crossfamily-audit-dec27.md)
already distinguished these three kinds of marks. Here is the precise algebra and when to use it.

For each cluster being treated take independent generators for $\zeta_c$, every nonempty proper
$\sigma_{c,S}$ and each individual $\eta_{c,i}$ carried by outer terms. Each carries the ordered
underlying list, respectively $c,S,\{i\}$, with parity the sum of its original parities modulo two.
Keep the other labels. Take the graded commutative algebra modulo the monomial ideal generated
by products that repeat a source occurrence $(c,i)$ or use two merged generators of one cluster
(full or partial). Every generator squares to zero, including an even one. A basis is given by
the surviving sorted monomials. Multiplying two basis elements gives zero or one basis element
with the Koszul sign. Distinct labels may be at the same site. In particular $\sigma_{c,\{1\}}\eta_{c,2}$ survives as a different
basis element from $\sigma_{c,\{1,2\}}$.

Substitution above is an algebra map. A repeated label gives zero, two partials of a cluster give
$\tau_c^2=0$, and a full mark already uses every position of its cluster. For ordered disjoint
lists $I,J$ the sign for moving the second mark left past the first field coefficient and
putting the underlying sources in order is
$$
 (-1)^{|I|_{\rm odd}|J|_{\rm odd}+
       \sum_{i\in I,\,j\in J,\,i>j}|\eta_i||\eta_j|},
$$
where the first two counts are the numbers of odd positions. Equivalently sort the generators
first and expand their lists in that order, including the sign of the final sort of the lists.
The two permutations compose. Apply the conversion $(-1)^{b(b-1)/2}$ of
[Fixed marks §2](overlap_order_marks_dec26.md) once for the whole coefficient of $b$ odd slots.
The linear operation $\Lambda$ includes the substitution and then removal of the surviving
$\tau$'s. It cannot be applied factor by factor since $\Lambda(\tau_c^2)=0$ and
$\Lambda(\tau_c)^2=1$.

**Lemma 2 (merging).** $\mathrm e^{E}\mathcal P(K)=\Lambda\big(\mathrm e^{E'}\mathcal P(K')\big)$.

*Proof.* Fix the arguments and the set $D$ of flags. Entries are even, so their order plays no role. In a product of
variables the terms with two factors $\sigma_{c,S}$ of the same $c$ vanish by the monomial ideal. So on
the right, before $\Lambda$, each cluster $c$ occurs in one of three ways: with no $\sigma_{c,S}$, with one term
$\sigma_{c,S}\rho_{c,S}$ from the exponent, or with one clump in the packing. A packing for $K'$ is a collection as
above without the condition that the graph is connected: its connected components are the members of the packing,
their supports are disjoint, and conversely. Inside each component keep every old regular
good test. In particular discard a component if one of its regular supports meets an assigned
flag of the union. Every assigned flag lying in its support belongs to this component by
the intersection rule. On the left
$\mathrm e^{E}=\exp\big(E^0+\sum_{\rm outer}\eta_I(E^I+n^I)\big)\prod_c\big(1+\sum_S\eta_S\rho_{c,S}\big)$. Sort the
packings for $K$ by the inner entries that they contain. If a packing has no inner entry of $c$, the factor
$1+\sum_S\eta_S\rho_{c,S}$ gives the first two ways. If it has some, they form a clump together with one term of this
factor. This is the third way, and each clump arises once. After $\Lambda$ both sides are the same sum. $\square$

Without exceptional entries this is
$\exp(\sum_J\eta_Ja_J)=\Lambda\exp(\eta_c\widehat a_c+\sum_{S\ne c}\tau_c\eta_S\widehat a_S)$ with $\widehat a_S$ as
in (10).

**Bounds.** First use Lemma 2 with its original masks. Then place the merged entries and the
single subtraction at $o_c$ by [the exact support change §§2–4](overlap_anchor_flags_jan01.md).
Include the root in the support, retain the missing regular terms in the packing and regroup
the enlarged supports before the linear step. An addition to the cover alone would fail the
label-site condition of Local §1. The pure numbers remain outside. The estimates below use a fixed number of
spare units of cover at the level $q$. They are available: (8) at the level $s+1$ with the cover exponent two gives
(8) at $s$ with any fixed exponent, by one step of Columns (2) and Products (7), with another $C$. If $c$ is the only
cluster and there are no other labels, let $\widehat G_q(S)$ be the array of $\sigma_{c,S}$ in $(E',K')$, without its
number, reported in field order by multiplying this isolated left coefficient by
$(-1)^{b_S(b_S-1)/2}$ for $b_S$ odd positions. The density itself retains left coefficients
until the entire word is read. The norm of a product is at most the product of the norms by the product test estimate of Fixed marks §3, used
for Products (7), and the cover of a connected union is at most the sum of the covers, up to a constant per member.
In the original collection the members outside the clump are entries of $K^0$ that meet the core. A core of cover $n$
has at most $C(2b_q+1)^4n$ sites, and the hits of $K^0$ are at most $C\mathrm e^{-cS_q^2}$. So their sum costs at most
$\mathrm e^{n/8}$, and
$$
       |\widehat G_q(S)|\le\Xi_q^C .                                                                                           \tag{12}
$$
Only the value norm occurs for exceptional entries, as in Local §2. For each additional
missing regular term the one-mark bound of [the support correction §3](overlap_anchor_flags_jan01.md)
uses at least one unmarked hit. This gives (12) for the corrected array, including a spare
cover at the entrance if requested. In the thin comparison it costs $C P_q^C e^{-cS_q^2}$.
Use the corrected arrays in (13)–(15), including $G_s^\psi(d)$.

**The full subtraction.** For the word of §4 insert the correcting field at the input
as in Generation (14). Its source uses all of $c$, so in the isolated left coefficient it
contributes $-(-1)^{b_c(b_c-1)/2}$ times its one-field array and number, with no other
factor from $c$. Keep its mixed terms with other groups above and at $q$.
For every $k$ this field has its own original one-label subtraction. Let $w_s(d)$
be the scalar emitted by its original single-field flow, summed over roots. At $q$
the number of this field alone before the minus and the source sign is $-\sum_{s<q}w_s(d)$.
With $\mathcal U_s$ the linear scalar map of Products §2, the number to subtract in field order is
$$
 N=(-1)^{b_c(b_c-1)/2}\sum_{\pi\text{ of }c}\pm\prod_{J\in\pi}n^J
   +\sum_{s<q}\mathcal U_s\big(\widehat G_{s+1}(c)-G^\psi_{s+1}(d)\big)
   +\sum_{s<q}w_s(d).
$$
The first term is the pure number in (10) for the original product alone,
with its signs. It excludes the correcting field and $N$ itself. For $k=1$ it already includes
the pending subtraction of the input label. The last two terms include the difference
of the old and new lower emissions of the correcting field, with the displayed signs.
Lemma 1(c), (13) and the one-input scalar estimate bound the sums by $\Xi_q^C$ for $d$
of (14), or $P_q^C$ in the thin case. This cancels the isolated scalar before taking absolute values.

**The linear flow.** For $s<q$ let $\widehat G_s(S)=T_s\widehat G_{s+1}(S)$, where $T_s$ is the linear step. If no
other label is present, the integral of the field-order coefficient on $S$ is the integral of the insertion $\widehat G_s(S)$
plus a number, for each $s\le q$. This is exact, by Lemma 2 and because the step integrates one insertion. In
particular (4) of Generation holds with $B_s=0$. By Columns (2) at the lowest dimension
$$
        |\widehat G_s(S)|\le\Xi_q^C\,M_{s,q}^{-29/10}\qquad(s\le q) .                                                             \tag{13}
$$

<!-- end -->

### Joint limits after (15)

<!-- replace overlap_schedule_expansion_dec27.md 304 306 -->

The vector $d$ and the number that belongs to $\zeta_c$ are independent of the other factors of a word.
For a simultaneous estimate take their limits jointly for the required family, first at fixed period
and then along the selected periods. See [Energy norm §3](overlap_schedule_expansion_operators_dec27.md)
for the common choice, including chains of maps. The physical functional $\omega$ does not change.

<!-- end -->

### The algebra of (18)–(19)

<!-- replace overlap_schedule_expansion_dec27.md 335 354 -->

*The change of variables at $q$.* Apply Lemma 2 and the support rule at the level $q$.
$\Lambda$ commutes with integration of densities over the levels $s<q$. Apply it before
taking the physical coefficient of all $\eta_{c,i}$. Below $q$ keep the independent
nilpotent generators of §3, with their images indicated by arrows,
$$
 \zeta_c\mapsto\eta_c,\qquad \sigma_{c,S}\mapsto\tau_c\,\eta_{c,S}\ (\varnothing\ne S\subsetneq c),
 \qquad \eta_{c,i}\mapsto\eta_{c,i}\ \text{ (from the outer sets)},              \tag{18}
$$
and the variables of $W$. The recursion (4) of Generation holds in the quotient of §3.
We may drop conflicts in positive majorants only, keeping the following restriction.

*Remark.* A set of variables that belong to one cluster $c$, without a variable $\eta_{c,i}$, is $\zeta_c$ or one
$\sigma_{c,S}$. The variables $\eta_{c,i}$ only occur in sets that meet a second group, and this remains so in all
steps. So the arrays of the sets that belong to one cluster flow linearly: they are $\widehat G_s$ of Lemma 3, and
$\widehat G_s(S)$ in (13).

*Weights for $s<q$.* Give a monomial the product of the weights
$$
  \Omega_s(\zeta_c)=\rho^kM_{\max(s,l_0),q}^{\theta-\epsilon/2},\qquad \Omega_s(\sigma_{c,S})=\rho^{|S|},\qquad \Omega_s(\eta_{c,i})=\rho\,M_{0,q}^{\theta},         \tag{19}
$$
and $r_s$ of Limits (2) for the labels of $W$. The weight of a surviving product **before substitution** is the product of the weights.
In particular if $A,B$ are arrays with coefficients indexed by sorted monomials $I,J$, then
the coefficient estimate for a product, with the spatial costs of Fixed marks §3 understood, is
$$
 \begin{aligned}
 \sum_K \Omega_s(K)\,|(AB)_K|
 &\le\sum_{I,J:\,IJ\ne0}\Omega_s(I)\Omega_s(J)\,|A_I|\,|B_J|\\
 &\le\left(\sum_I\Omega_s(I)|A_I|\right)\left(\sum_J\Omega_s(J)|B_J|\right).
 \end{aligned}
$$
The first inequality sums over all factorizations of each basis monomial. Thus the projection
killing conflicts is contractive and regrouping introduces no factor per merge. Keep the
coefficient of a complete isolated mark together with its tuned subtraction and scalar **before**
the absolute bound. This retains (14). The change of variables can also be used at different
levels. At a later merger an entry involving any earlier mark is outer for the new cluster.
Use Lemma 2 over the algebra of all earlier marks. Keep previously formed exceptional entries
as single entries with all their supports and flags. At each merge the lemma is an identity of
densities after the new linear operation. The remaining exact integrations are linear on those
densities. Repeated application therefore gives the original integral by applying the operations
in reverse merger order to the final answer. Inside the nonlinear recursion keep every earlier
mark. No commutation of $\Lambda$ with a logarithm or a connected step is needed.

<!-- end -->

### Fine labels in (24)–(25)

<!-- replace overlap_schedule_expansion_dec27.md 522 535 -->

*Fine labels.* Use the following finite construction for (24), also in a larger product.
Choose $\bar q$ leaving room for the nearest-site shifts, the supports of both profiles
and the placement at $n$ inside the separated balls. This requires only a fixed extra
factor in the separation condition. For each summand of (24) use **one occurrence**
for the difference at $n$. For the two terms use the actual field and its tuned
subtraction from Lemma 3 at the same regulators, with the unprojected map $T_n$,
old Products scalars and the net number removed. Use linearity on basis inputs.
The centered limit is $\mathsf Y_n$. Indeed the net number drops out, and the
difference of the two centered fields is exactly (24). Projection along the null
space is used only beside separated words **after** passage to the limit. The
vacuum value removed from a tuned difference costs at most its (16) bound, by
$W=1$ with fixed margin. Expanding products of centered differences uses the same
bound for each removed factor and the estimates on the surviving subsets.

At $n$ perform [the support transfer](overlap_anchor_flags_jan01.md#2-exact-replacement-on-a-fixed-configuration)
for these occurrences together, including the subtraction. Do this before the
outer merger if $n=q$. Keep all incident entries, including mixed entries made at
higher levels, and the other groups' tags. Restriction to the isolated occurrence
commutes with this operation since one may set every other source to zero.
The linear bound below $n$ is therefore Lemma 3 with $k=1$. New products involving
other occurrences are bounded by the tree estimate in that correction. They retain
the separated sites. For two or more sites in one cluster the same lower cover as
in Lemma 1 pays their sum above $q+K_0$, and below it one uses the fixed-order
product bound of that lemma. In a selected product of (24) there are at most $k$
such placements per cluster regardless of the upper levels $m_i$. All constants
for them are absorbed in the fixed powers in (8). In the units of thin labels at $n$ the coefficients are at most
$\sum_ua_n^{-u-\varepsilon'}|V_u^{[n^+]}|\le Ca_n^{-\bar w-2\varepsilon'}$. With $\theta_1=\varpi_1+1-\epsilon$ the
arrays are at most $a_n^{-\bar w-2\varepsilon'}$ times $\Xi_n^CM_{s,n}^{-\theta_1}$ for $s\le n$ and
$\Xi_n^CM_{n,s}^C$ for $s\ge n$. Put $\mu_n=M_{q,n}^{-\theta_1+1/2}$. Since $\Xi_n^C\le\Xi_q^CM_{q,n}^{1/2}$ and
$M_{s,n}=M_{q,n}/M_{q,s}$ for $q\le s\le n$, the extra factor in that interval is
$M_{q,n}^{1/2}M_{q,n}^{\theta_1-1/2}M_{s,n}^{-\theta_1}=M_{q,s}^{\theta_1}$.
For $s\ge n$, $\mu_n^{-1}\le M_{q,s}^{\theta_1-1/2}$ and $M_{n,s}\le M_{q,s}$.
Thus the label $\mathsf Y_n/(a_n^{-\bar w-2\varepsilon'}\mu_n)$ obeys (8) with a constant that
does not depend on $n$. So it is admissible for the level $q$ in the ball of $x_i$, and
$$
     a_n^{-\bar w-2\varepsilon'}\mu_n\le a_q^{-\bar w-2\varepsilon'}M_{q,n}^{-1} .                                                \tag{25}
$$
The first term in (24) is a sum of sharp thin labels at $q$ with coefficients at most
$\Xi_q^Ca_q^{-\bar w-2\varepsilon'}$. So the product in which all point masses are replaced by $\psi^{m_i,x_i}$ is a
sum over clusters of admissible labels as in Proposition 2, and by (25) the sums over the $n_i$ converge uniformly in
the $m_i$. This gives (20) with constants that do not depend on the $m_i$.

<!-- end -->

## 3. Energy norm

Use the following passages in [Energy norm](overlap_schedule_expansion_operators_dec27.md).

### Weights in (10)

<!-- replace overlap_schedule_expansion_operators_dec27.md 123 133 -->

*Weights for $s\ge l_0$.* Take the product on surviving **tagged monomials** of Expansion §3
before any evaluation. In (10) $k$ in the full weight is the actual size $k_c$ of $c$.
For example $\sigma_{c,\{1\}}\eta_{c,2}$ keeps its raw second weight even when
$\sigma_{c,\{1,2\}}$ exists. The two coefficients are added only at final evaluation. A smooth field has the
weight $r_s=r_*M_{0,s}^{-\kappa_*}$ of Operators §2. For a cluster $c$ of the scale $q_c$ let
$\rho_c=\Xi_{q_c}^{-C'}$. At $s\ge q_c$ each of its labels has the weight $\rho_cM_{q_c,s}^{-C_3}$, with $C_3$ larger
than the exponents in (8) and Lemma 1 of Expansion. At the level $q_c$ the variables of $c$ are changed by Lemma 2 of
Expansion, and for $s<q_c$ the new variables have the weights (19) there:
$$
  \Omega_s(\zeta_c)=\rho_c^{k}M_{s,q_c}^{\theta_c-\epsilon/2},\qquad \Omega_s(\sigma_{c,S})=\rho_c^{|S|},\qquad \Omega_s(\eta_{c,i})=\rho_cM_{0,q_c}^{\theta_c} .     \tag{10}
$$
Lemma 2 of Expansion is used at each level that is the scale of some cluster, for the clusters of this scale. The
labels of the clusters of other scales and the variables (10) of the clusters that are merged already count as other
labels. The lemma allows this, since it only uses that all variables are nilpotent and all terms even.

<!-- end -->

### Combining placements at (11)

<!-- replace overlap_schedule_expansion_operators_dec27.md 156 159 -->

Here are details at levels with several changes. Reserve a fixed stronger
output cover on the incoming step, as in Fixed marks, Proposition 1 and Products (7).
First perform all singleton placements of Expansion (24) scheduled at $s$ together,
then the mergers at $q_c=s$, including their support changes. Each uses a bounded
number of the tree sums of [the support rule §3](overlap_anchor_flags_jan01.md#3-bounds-needed-for-the-next-step).
Give each sum its own spare cover. The ordinary output cover is restored before
the next step. There is no iteration of a loss of cover down the levels.
The extra marked hits, including the second copies of regular entries, fit the
one-group bound by increasing $C_3,C'$ before choosing the delay. In particular
$\Xi_{q_c}^C M_{q_c,s}^C$ at a fine placement is multiplied by
$\rho_c M_{q_c,s}^{-C_3}$, using the two intervals checked at (25) of Expansion.

For an incoming mixed vertex the ratio $M_{0,s}^{Cm}$ is charged **once** for
all changed tags on that vertex. Increase $C_1$ in (9) so that
$Cm\log M_{0,s}\le(c_0/4)(m-1)M_{0,s}^{9/20}$ for $m\ge2$.
For a newly joined collection first price each isolated vertex at its actual
weight. In particular $M_{s,q_c}=1$ at the merger and an isolated raw inner
monomial has been replaced by a single merged variable. The union retains
sites of all incident groups. Its spare cover therefore pays the displayed
separation in (11), also if there was no mixed vertex before the join.
Sum the remaining weighted hits by the rooted tree estimate with room for the
fixed number of sums. The same argument applies to emitted mixed scalars
before forgetting the cover. Groups already merged keep their tags throughout.

*Levels $s<l_0$.* Several groups may lie in one block. As in Operators §2, *Small resolution*, let
$\lambda=M_{0,l_0}^{-10}$. Give every variable its weight at $l_0$ times $\lambda$, and keep it for all $s<l_0$. The
norm $h'_s$ of all nonempty sets is at most $\lambda$ times a small number at $l_0$. (14) of Operators holds for it.
So (15) there gives $h'_s\le M_{s,l_0}^2\lambda\le M_{0,l_0}^{-8}$ and $p_sh'_{s+1}\le\frac14$.

<!-- end -->

### Final coefficient in (12)

<!-- replace overlap_schedule_expansion_operators_dec27.md 168 177 -->

*Value.* As in Operators the density at the level zero is bounded by $\mathrm e^{Cd^4}$ times the inverse of the
smallest final weight of a monomial that contains all labels. For a smooth field this is
$\lambda^{-1}r_{l_0}^{-1}\le C\varepsilon^{-K}$. For a cluster the monomial contains $\zeta_c$, or one $\sigma_{c,S}$
and the $\eta_{c,i}$ with $i\notin S$, or all $\eta_{c,i}$. In each case the weight is at least
$(\lambda\rho_c)^kM_{l_0,q_c}^{\theta_c-\epsilon/2}$. Indeed the three weights are
$$
 \lambda\rho_c^{k_c}M_{l_0,q_c}^{\theta_c-\epsilon/2},\qquad
 \lambda^{1+k_c-|S|}\rho_c^{k_c}M_{0,q_c}^{(k_c-|S|)\theta_c},\qquad
 (\lambda\rho_c)^{k_c}M_{0,q_c}^{k_c\theta_c}.
$$
Here $1\le |S|<k_c\le k$, and $\lambda,\rho_c\le1$. There are
$1+(2^{k_c}-2)+1=2^{k_c}$ possible tags for the full coefficient.
Now apply the linear evaluation of Expansion §3. So the cluster costs at most
$$
        2^{k}(\lambda\rho_c)^{-k}M_{l_0,q_c}^{-\theta_c+\epsilon/2}\le C\,\Xi_{q_c}^{C}\,\varepsilon^{-30k-3(\varpi_1+1)}\,M_{0,q_c}^{-\theta_c+\epsilon/2},     \tag{12}
$$
by (9). The cutoff goes to its limit first, and the numbers $d,N$ converge on a subsequence, as in Expansion §3.
$\square$

<!-- end -->

### Joint choices in §3

<!-- replace overlap_schedule_expansion_operators_dec27.md 204 208 -->

**Simultaneous choices.** In (8) and (13) use only coefficients obtained
*together* on the lattice family. Separate cluster points do not suffice. For
example the sequence $((-1)^N,-(-1)^N)$ admits $1$ for each coordinate separately
and never admits the pair $(1,1)$. In particular taking independent minima
over possible limiting counterterms at different places would be unjustified.

Fix $r$, the finite smoothing levels, shapes, pitch, pieces at the ends and
a finite column. Include all positions **after** the shift of the planes.
List the tuning maps on basis inputs and their numbers at every required
position, the subproducts from centering, and every term of the finite
expansions (24) of Expansion. Include the continuation to all higher interior
levels used below (16). This is a countable list. Each fixed coordinate is
bounded independently of the regulators by Expansion (12)–(14), (20)–(21)
and the bound for its net number. For the finitely many inputs of a product
use multilinearity, so no limiting basis coefficients are required to define
a tuning at finite cutoff. Extract a diagonal subsequence first in cutoff at
each fixed period, then in the prescribed periods. Coordinates only defined
eventually are included from that point on. In filled cells take the actual
images of the same data under the lattice reflections, including conjugation
and word order. For (8) alone stop after the first limit. No physical
correlation or choice of periods defining the physical state is changed.

The unprojected tuned differences are those of Expansion §6. Form their
linear combinations with limiting coefficients and use null identities
only now. In the detecting integrals of Expansion (22) and below (16) keep
one limiting vector fixed and translate the entire continuum identity,
including the spectators. This uses translation invariance on separated
words. It requires neither a measurable selection of lattice tunings over
all points nor translation invariance of the finite lattice tunings.
The sum over fine levels for each occurrence is bounded by
$\sum_{j\ge0}3^{-j}=3/2$ after the factor in (25). Thus the product costs
at most $(3/2)^k$ times the corresponding fixed prefactors for those sums.

*Convention.* An identity $Y=\sum_\alpha x_\alpha$ *at $z$* means that $\omega(YW)=\sum_\alpha\omega(x_\alpha W)$ for
all words $W$ of smooth fields and simple labels with supports at distances at least $\varepsilon$ from the supports
of $Y$ and of all $x_\alpha$. The $x_\alpha$ are products of simple labels with coefficients, and the cost of such a
term is the product of the absolute values and of the costs. *The cost of $Y$ at $z$* is the infimum of the sums of the
costs **after** a common choice. Lemmas 2 and 3 give bounds for any such
choice. In Lemma 1 require pairwise separated smooth factors also in each
other cell, with a positive cell-dependent distance from each other and
the faces, as in Operators (13). This is all that will be used.

<!-- end -->

### Hypotheses for the column

<!-- replace overlap_schedule_expansion_operators_dec27.md 284 291 -->

**Proposition 2.** *Let $t=\frac1{4\mathsf m}$ with an integer $\mathsf m$, and
$\varepsilon=\frac t2\le\varepsilon_0$. For each $z\in\mathbb R^4$ let $\mathcal Y(z)=T_z\mathcal Y(0)$ be a finite
sum of products of smooth fields and numbers, with supports in $|x_4-z_4|\le\frac t4$,
$|\mathbf x-\mathbf z|\le\frac1{16}$. Suppose that $\mathcal Y(z)$ and its reflection
$(\theta\mathcal Y)(z)=T_z\mathbf\Theta\mathcal Y(0)$ admit, for every finite family of positions, simultaneous expansions
of costs at most $\kappa$ at the respective positions in the sense of §3,
with pairwise separated smooth factors within each untouched product
after numbers have been pulled out, and with labels
in the same region, at distances at least $\varepsilon$ from each other. Then the operator
$\mathbf Y[F]=[\mathcal Y(te_4)T_{2te_4}F]$ on $\mathcal D$ has a norm of at most $C\kappa$, where $C$ does not depend
on $t$ and $\mathcal Y$.*

<!-- end -->

### End of the proof of (17)

<!-- replace overlap_schedule_expansion_operators_dec27.md 316 321 -->

Choose the joint limits of §3 for this finite column. Use cost
$\kappa+\delta$ at each expanded position for arbitrary $\delta>0$.
In the end cells smooth factors within each product have positive separation
at fixed smoothing, and the endpoint pieces retain their original separation.
No uniform lower bound on these distances as smoothing is removed is needed.
Now (13) and the sums over the expansions give for the value in (17) at most
$$
        C_{F,t,\mathcal Y}\;C^{\,8nt+2}\,(\kappa+\delta)^{\,2n-n'},\qquad 0\le n'\le C_{F,t},
$$
because the column meets at most $8nt+2$ cells and the sums of absolute costs
multiply for fixed joint data. First take $n\to\infty$, then $\delta\downarrow0$,
both before removing the smoothing. Thus (17) gives $\|\mathbf Y\psi\|\le C^{4t}\kappa\|\psi\|$. $\square$

<!-- end -->

## 4. Symmetry

Use the following passages in [Symmetry](overlap_schedule_symmetry_dec26.md).

### Pair centering in (10)

<!-- replace overlap_schedule_symmetry_dec26.md 250 279 -->

*Proof.* Let $|V'|\le1$, and first let $z=o$ be a point of $\Lambda_q$. We use Generation §5 with two labels. The
label $1$ is $O(U;h)_o$, with no lower field subtracted. The label $2$ is $Y_2=O(V';\varphi)_o-O(d_2,\psi)_o$.
These two terms are one label. They are never multiplied, so the supports of $\varphi$ and $\psi$ may meet. Put
$\varpi_1=w_1-1$, $\varpi_2=\bar w-1$ and $\varpi_{12}=\varpi$. The condition (13) there is $w_1+\bar w\ge\varpi+1$,
together with $\bar w\le\varpi+1$ and $\bar w_1\le\varpi+1$ for the single labels. In Generation the vectors of the
labels are homogeneous. This is used there only for the free coefficients $d^0$ and not for the estimates below.

* The arrays of $O(U;h)_o$ have no readings below $w_1$. By the last line of the proof of Lemma 1 there they are at
  most $P_q^CM_{s,q}^{-\theta_1}$ for $s\le q$, with $\theta_1=w_1-\epsilon$.
* Lemma 3 there is stated for finite sums of labels. So there is a unique $d_2\in V_{\le\bar w-1}$ for which
  $\ell_{\bar w-1}$ vanishes on the arrays of $Y_2$, with $|d_2|\le P_q^C$. By Lemma 1 there these arrays are at most
  $P_q^CM_{s,q}^{-\theta_2}$, $\theta_2=\bar w-\epsilon$. If $\bar w$ is the lowest dimension, $d_2=0$.
* The arrays of the pair obey (4) there with $|B_s|\le P_q^CM_{s,q}^{-\theta_1-\theta_2}$, and
  $\theta_1+\theta_2\ge\theta+\epsilon$ for $\theta=\varpi+1-3\epsilon$. So Lemma 3 and Lemma 1 give a unique
  $d_{12}$, and arrays at most $P_q^CM_{s,q}^{-\theta}$ after $O(d_{12},\psi)_o$ is subtracted.

The vectors are linear in $V'$, because $\ell$ is linear and the conditions are linear. At finite regulators they are
finitely many bounded numbers for each $q$, for a basis of the $V'$ and the list of the $\varphi$. So they have limits
on a common subsequence of the regulators, as in Generation, and the limits are the vectors of the lemma. The proof of
Proposition 1 there uses only these bounds, (15) there, and Lemma 1 of Short above $q$.

**Corrected prescription.**
Use the net numbers of [Generation (14)](overlap_schedule_generation_dec26.md) on this
same subsequence, refining it for the finitely many coefficients if needed. Put
$$
 Y'_1=O(U;h)_o-N_1,\qquad Y'_2=Y_2-N_2,\qquad X=Y'_1Y'_2-O(d_{12},\psi)_o-N_{12}.
$$
The isolated singleton coefficients use the same placement as in this pair. Thus
$$
   \|[XW]\|\le C\,P_q^CM_{0,q}^{-\theta+\epsilon},\qquad
   \|[Y'_iW]\|\le C\,P_q^CM_{0,q}^{-\theta_i+\epsilon}\quad(i=1,2).                        \tag{10}
$$
Here the plane of the reflection is a grid link plane below all supports. The constants there depend on the words $W$
through the data of the class only. Taking $W=1$ and pairing with $\Omega$ bounds $|\omega(Y'_i)|$.
Centering the shifted labels gives precisely the centered labels of (9). The change in the product is
$-\omega(Y'_1)Y'_2-\omega(Y'_2)Y'_1+\omega(Y'_1)\omega(Y'_2)$, since odd means vanish.
By (10) the change beside $W$ costs at most $C\,P_q^CM_{0,q}^{-\theta_1-\theta_2+2\epsilon}$.
With (10) for $W$ and for $W=1$ the number $N_{12}$ drops out. This gives
(9), since $P_q^C\le M_{0,q}^{\epsilon}$.

<!-- end -->

## 5. Full action pair

Use the following passages in [Full action pair](overlap_full_action_pair_dec26.md).

### Field order in (5)

<!-- replace overlap_full_action_pair_dec26.md 162 198 -->

For the arrays of $U_1$ and $U_2-D$ at $s\le q$
we obtain, respectively, from Lemma 1 there
$$
             P_q^C M_{s,q}^{-\theta_1},\qquad
             P_q^C M_{s,q}^{-\theta_2}                              \tag{4}
$$
as norm bounds. For the first entry with empty
tuning space this is precisely its lowest
dimension estimate. In both rows of (1)
$$
     \theta_1+\theta_2-\theta_{12}=2+\epsilon .
$$
Hence the forcing of the pair in Generation (4)
is at most $P_q^C M_{s,q}^{-\theta_{12}}$.
Here the two bounds at $s+1$ instead of $s$
cost $L_{s+1}^{\theta_1+\theta_2}$, absorbed
in $P_q^C$ by Short (1) and the schedule.
At $q$ the bound on the paired input is $P_q^C$
by Short Lemma 1 and reanchoring in Generation
§3. The support margin applies also to $D$.
Use Generation Lemma 3 again, now on the pair
with $\psi_{12}$ and $\varpi$. Its subtraction
is $F=O(d_{12},\psi_{12})_o$, with
$|d_{12}|\le P_q^C$. Lemma 1 gives
$P_q^C M_{s,q}^{-\theta_{12}}$ below $q$.
**Corrected prescription.**
Keep the net numbers of [Generation (14)](overlap_schedule_generation_dec26.md)
after placement, including on $U_1$ and $U_2-D$ separately.
In field order this is the tuning in
$$
             X_o=(U_1-N_1)(U_2-D-N_2)-F-N_{12},                    \tag{5}
$$
where $N_{12}$ is the extracted pair scalar.
The order is Generation (14) for two labels.
Equivalently one can tune in source order,
multiplying the whole paired equation back
by the sign of moving the second source
past the first operator. This leaves the
same sign on the field and scalar subtractions
in (5) when both are expressed in field order.

<!-- end -->

### Estimates and centering in (6)–(7)

<!-- replace overlap_full_action_pair_dec26.md 205 294 -->

* The one-cell arrays below $q$ have the three
  bounds of §2, with (3) satisfying both
  inequalities of Generation (15). Above $q$
  the largest single dimension is at most
  $\varpi$. Short Lemma 1 applies to the
  finitely many decomposed shapes, with the
  two positions at fixed positive relative
  distance in every actual product. $F$ is
  a single subtraction. The upper weight
  $(\rho M_{q,s}^{-\varpi-1})^{|I|}$ of
  Generation (18) thus applies also to the
  subtraction with both labels.
* For $s<q$ the weight on the group of labels
  $I$ in one cell uses
  $M_{\max(s,l_0),q}^{\theta_I-\epsilon/2}$
  with the exponents (3). Its change is
  bounded by a fixed power of $L_{s+1}$,
  and the weights of the two singletons
  dominate the pair weight by the difference
  $2+\epsilon/2$ of the exponents. This gives
  Generation (19) with a possibly larger
  fixed power of $P_q$.
* The other groups consist of the individual
  marks of $W$, at fixed positive separations.
  The cover gain and scalar estimates of
  Generation (20) are unchanged. The number
  of labels per group is at most two.
  Choose $\rho=P_q^{-C'}$ as there, after
  paying for the finite sums. A reflected cell
  uses the reflected coefficients and the same
  bound. The scalars of (5) within a cell
  are removed with the original one-label
  subtractions and $N_1,N_2,N_{12}$ before applying
  the filled estimate.

Thus after the cutoff limit at fixed period
and then the volume limit, Generation (17)
gives
$$
             \|[X_o W]\|\le C_W P_q^C
                       M_{0,q}^{-\theta_{12}+\epsilon/2}.           \tag{6}
$$
This use of Proposition 1 needs the tuned
bounds, without the free spanning assertion of
Generation §7. The auxiliary choices in (5)
are made at fixed $q$. The $d$'s have the above
bounds and all three numbers are bounded at fixed $q$ by
the scalar estimate following Generation (16).
Choose convergent coefficients in that order
of limits on the finite bases for the shapes,
then diagonally for all the $q$ used. This
keeps the first selected functional fixed.
The same method chooses the one-label scalar
values of Products at the origin as in
Generation §6. The maps giving $D$ and $F$
are linear and bilinear respectively by the
linear tuning equation and the bilinear
forcing with two labels. The diagonal choice
therefore also applies with varying bounded
input vectors.

Pair (6) with the vacuum, and also use it with
$W=1$. Subtracting the latter times $\omega(W)$
eliminates $N_{12}$. For an insertion $X$ write
$\overline X=X-\omega(X)$. Put $Y=U_2-D$.
The shifts by $N_1,N_2$ disappear in $\overline U_1,\overline Y$.
The identity
$$
  \overline{\,\overline U_1\,\overline Y\,}
      =\overline{(U_1-N_1)(Y-N_2)}-\omega(U_1-N_1)\overline Y
                          -\omega(Y-N_2)\overline U_1
$$
uses only even numerical means since the means
of odd fields vanish. Hence we may take
$$
       D_{2,o}=\overline D,\qquad
       B_o=\overline F-\omega(U_1-N_1)\overline Y
                          -\omega(Y-N_2)\overline U_1 .             \tag{7}
$$
The singleton cases of the estimate giving (6), with $W=1$
and the same placements, bound the two shifted means by
$C P_q^C M_{0,q}^{-\theta_i+\epsilon/2}$ for $i=1,2$.
Indeed each singleton has (4) and its own scalar cancellation.
By (1), (3) both exponents $\theta_i-\epsilon/2$ are at least
$3-3\epsilon/2>14/5$. The first shift depends only on $U_1$,
the second only on $U_2$ with its linear subtraction $D$.
Every nonzero single field in (7) has the
indicated parity and top at most $\varpi$,
since $w\le\varpi$ and both first tops
are below $\varpi$. The bound in (6) is
exactly the one in (2). Changes between the
two prescriptions for one-label numbers in
external $W$ only expand it into subwords
with fixed coefficients.

<!-- end -->

## 6. Original current generation

Use the following passages in [Original current generation](overlap_original_current_generation_dec27.md).

### Reflection phases and left source order

<!-- replace overlap_original_current_generation_dec27.md 286 313 -->

**Corrected prescription.**
Use [Generation (14)](overlap_schedule_generation_dec26.md)
with the remaining numbers after placement on every nonempty
subset, as in [Output (6)](overlap_original_current_output_dec27.md).
The first input is odd, so $N_1=0$. Only a bilinear second
input can have $N_2\ne0$.

For each root $o$ take the actual tuned vector
$d_{12}(o)$ in raw reading coordinates and number
$N_{12}(o)$ for subtraction in the physical
remainder. Distinguish the two source expressions.
In the **raw operator** version of Generation
(14) call the subtracted pair entries $D,B$, with
term $-\eta_1\eta_2(D+B)$. By Reflection (14)
for two odd singles with raw singleton operators
$H_1,H_2$,
$$
 H_{12}=-H_1 H_2-D-B,\qquad
 A_{12}=\mathrm i^2(-1)H_{12}
        =(\mathrm i H_1)(\mathrm i H_2)-D-B .
$$
Here $H$ denotes left coefficients and $A$ the
physical operator. Thus $D$ is the raw field
with vector $d_{12}$ and $B=N_{12}$. In the
**Berezin** source polynomial for the same
physical remainder the uncorrected coefficient
is $-O_1 O_2$ for the physical fields $O_1,O_2$.
It acquires the positive field and number in
that coefficient before multiplying the whole
coefficient by $-1$. For an odd followed by an
even input $H_{12}=H_1(H_2-N_2)-D$, $A_{12}=\mathrm i H_{12}$
and $B=0$. This implements Short distance review
§2 with the within-label conversion of Reflection
(13). The shape $\psi$ in the tuning has no spin
index and is unrelated to the centered letters.

<!-- end -->

### Replacement in (8)

<!-- replace overlap_original_current_generation_dec27.md 337 356 -->

For any of the chosen pairs let $O_1,O_2$ denote
the two thin fields at $o$ with the two bumps,
using Products scalars. Put $M=M_{0,q}$. For
each exterior word $W$ of §1, Generation (17)
with $\theta_{12}=w+1-3\epsilon$ gives
$$
 \left\|\left[
  \big(O_1(O_2-N_2(o))-N_{12}(o)-O(d_{12}(o),\psi)_o\big)W
                    \right]\right\|
      \le C_W P_q^C M^{-w-1+7\epsilon/2}.                          \tag{8}
$$
All scalars in the estimate use the actual
tuning, including the sum over scales. For a
fixed $q$ take a common convergent choice for
the auxiliary coefficients at the finitely
many roots in a compact region, first in
cutoff and then in period, as in Generation
§5 and Norm §4. No limit of the original
functional is changed. The coefficients are
calculated on the input group alone.

<!-- end -->

### Passage to the smeared current

<!-- replace overlap_original_current_generation_dec27.md 360 377 -->

Apply the inverse in (7) to (8). This gives
the assertion of (8) with the field
$O(u,\psi)_o$ for any unit vector of $V_w$
and the corresponding combination of pairs,
single currents from $-N_2(o)O_1$ and numbers.
For any bounded smooth profile
$\varphi$ on the fixed rescaled ball, use
also $k=1$ of Generation §5 at the same $w$
to replace $O(u,\varphi)_o$ by
$O(d(o),\psi)_o+N_1(o)$ with the net number
of this singleton replacement, $|d(o)|\le P_q^C$ and
error at most $C_W P_q^C M^{-w-1+3\epsilon/2}$.
The vector $d(o)$ depends linearly on the
profile and input separately, since (7) of
Generation is linear on singleton data and
the matrix for $\psi$ is fixed. All estimates
are in a fixed finite smooth norm, as in
Generation §2. Thus the pair replacement
has error at most the right side of (8) with
a possibly larger fixed power of $P_q$.

<!-- end -->

## 7. Periodic functional

Use the following passages in [Periodic functional](../mass_gap_20261227/gap_periodic_functional_dec27.md).

### Choice of the coefficient in (9)

<!-- replace ../mass_gap_20261227/gap_periodic_functional_dec27.md 467 484 -->

**Choice of the coefficient.** Work first at $z=0$ on the common
grid. Use Expansion, Lemmas 1–3, with $\sigma=1$ in its small-scale
notation. Put $\epsilon=1/100$ and $\theta=\varpi+1-\epsilon$.
Its $\Xi_q=\exp((1+\log\log x_q)^7)$ satisfies
$\Xi_q^C\le M_{0,q}^{\epsilon'}$ eventually for any fixed
$\epsilon'>0$. Use thin units as in Short (3) with the bounded
coordinates of Expansion, Proposition 2. For each uncentered
product of thin fields with their one-label scalar extractions,
take the very same $d$ of Expansion (14) on A, the same smoothed
local subtraction and the number $N$ of Expansion §3, *The full
subtraction*. In this paragraph and the next, $d,N$ denote the
vector and scalar of Expansion. Compute both on A after the
support correction below, before inserting $W$.
Retain the original A one-label subtractions also
for the correcting field. Thus $N$ cancels the net A scalar on
the merged variable, including the change of emissions below $q$.
On P use all these A coefficients unchanged.

Keep the same left source order and phase on the common lifts.
For $b_c$ odd slots in the cluster the correcting field and $N$
enter its left coefficient with factor $-(-1)^{b_c(b_c-1)/2}$.
For two odd fields this is a plus, while the bare product has
a minus. Keep all marks distinct as in Expansion §3 and convert
to field order once for the entire word, including $W$.
The A bound is Expansion (16) applied to $W$ and the empty word.
One can also use its proof of (20) for the centered combination.
We check that the **uncentered** remainder with this number is small
in P. That check is needed before replacing the number by an A
expectation.

<!-- end -->

### Common lift at the merging scale

<!-- replace ../mass_gap_20261227/gap_periodic_functional_dec27.md 507 528 -->

A term meeting both the cluster and a distant spectator before
merging has the gain $e^{-c M_{0,s}^{19/20}}$ at $s\ge q$, by
(5) with its fixed-separation constant. A fixed power of $M_{0,s}$
absorbs the thin factors. At $q$ use the exact merging of Expansion
(9)–(12) with the original masks and disjointness tests. On both
A and P apply [the exact support change §§2–4](../overlap_adjoint_20261205/overlap_anchor_flags_jan01.md)
to the merged entries and the subtraction, including mixed entries.
When the old regular support is good and the added root is flagged,
retain the regular value inside the exceptional component containing
that flag. Regroup intersecting enlarged supports with the union
of the original assigned flags. These tests agree on common lifts.
An unmatched winding term stays in the long-cover error of §2.
The core of cover $k$ costs at most
$C(1+b_q)^4k$ sites. Its summed unmarked hits are bounded by a
constant times this count times
$\exp(-c'_j S_q^2)+\exp(-c u_q)$, where $j=J_{q+1}$.
The second term allows the change of geometry. Their exponential
is at most $e^{k/8}$ after the delay. For an isolated regular mark
on the missing branch at least one exceptional hit is required.
Telescope the product on each common component. The tree sum
with one distinguished member costs at most
$\sum_{l\ge0}(l+1)2^{-l}=4$ after the delay of the support
correction. A spare cover unit and a power of $\Xi_q$ pay the
additional polynomial in $k,b_q$. This leaves the merged difference
at most $C\Xi_q^C e^{-c'u_q}$, after reducing $c'$. The same
calculation retains the gain on a term carrying a spectator,
with a reduction in its exponent, as in Expansion (17)–(19).

<!-- end -->

## 8. Curl locality

Use the following passages in [Curl locality](../mass_gap_20261227/gap_curl_locality_dec27.md).

### Boost and division in (6)

<!-- replace ../mass_gap_20261227/gap_curl_locality_dec27.md 138 151 -->

For an even form $B$ of weight $j$ write $p_\parallel$ for the weight $+1$
null translation generator. The boosted bands are $U_\eta P_{EL}U_\eta^{-1}$
with $\eta=\log(1/(Es))$. In the convention of (5),
$$
 U_\eta^{-1}p_\parallel U_\eta=e^\eta p_\parallel,\qquad
 p_\parallel U_\eta=e^\eta U_\eta p_\parallel .
$$
Thus the corresponding transfer on the boosted vectors expands by
$e^\eta$ and the **opposite** null component contracts by $e^{-\eta}$.
Pulling the odd matrix elements back to the original bands contributes
$e^{-j\eta}$ for weight $j$. Choose a patch where the original transfer
of $p_\parallel$ has modulus at least $cEs$. Divide by this **unboosted**
transfer in the superalgebra identity. The two charges generating
$p_\parallel$ each have weight $1/2$, so each inner variation of $B$
has weight $j+1/2$. Applying (5) to it, then the outer charge and
the derivative inverse on the original bands, gives
$$
 \limsup_{E\downarrow0} E^{-j-1}
    \|P_{EL}B_{Es}P_{EL}\|
 \le c_B\, L^{1/2}s^{j+1/2}.
 \tag{6}
$$
Indeed $\sqrt{EL}(Es)^{j+3/2}/(Es)=E^{j+1}L^{1/2}s^{j+1/2}$.

<!-- end -->

## Checks and limits of the repair

Run in this directory with Python 3.12.16.

```sh
python3 -I -B -W error check_joint_anchor_flags_jan01.py
python3 -I -B -W error check_joint_cluster_marks_jan01.py
python3 -I -B -W error check_joint_construction_jan01.py
```

The first check compares all formal coefficients on 1,056 flag sets in 33
models. Its four negative controls detect missing terms, use of the old graph,
failure to include an anchor and counting a term once per witness.
The second checks 27 marked words and two successive mergers separated by an
integration and a connected expansion. Dropping incident entries fails on four
of the 16 flag sets. The third checks the 22 passages against both text digests,
18,630 ordered sign cases, shifted centering, a joint-choice counterexample
and powers. These checks do not prove an infinite-volume bound.

The next analytic question is whether the local weighted hits with the stated
spare cover and the normalized reflection estimates hold simultaneously for
all the required source families in the corrected lattice argument. The smooth
square also uses the magnetic comparison and the separated Ring input. No
individual or uniform mass gap is used to supply any of these hypotheses.

Li Botao, operator. OpenAI Codex GPT-6, including same-family AI checks of
the packing, scalar and sign conventions. No new external review is claimed.
