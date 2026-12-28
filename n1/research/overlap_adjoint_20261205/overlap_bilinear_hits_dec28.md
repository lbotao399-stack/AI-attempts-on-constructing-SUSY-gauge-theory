# The microscopic bilinear shifts with simultaneous local and transported equations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **27f6508fe806c29d30df9b17aee013c925defa6c**.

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

* [Passive (1)–(2), §§3–4](overlap_bilinear_passive_dec28.md)
  **f691370b7b9ed6e540bd48b4253ef42057ee31d1**.
* [Bilinear (1), (6)–(10)](overlap_bilinear_measured_contact_dec27.md)
  **de558f8f22bb2a9fc66af3b17f275a7d124ea5a7**.
* [Raw (1)–(2)](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Inverse (1)–(6)](overlap_local_contact_inverse_dec28.md)
  **28e779ee52c51cc72137d4a8a29db88c6a46b362**.
* [Transported (1)–(4)](overlap_local_transported_dec28.md)
  **ef06d7ab614f1104b8ceb37e93e42dcb9bf0f373**.
* [Joint (1)–(5)](overlap_local_joint_dec28.md)
  **1d0902d1b2df13be0324f647422cad232dafd3db**.
* [Equation (2)–(4)](overlap_local_equation_rows_dec28.md)
  **2ec96b8f9eaacf4e85450352b81b3383e5bb5265**.
* [Rows §§2–4](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Local §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Local cubic §§2–4](overlap_local_cubic_rows_dec28.md)
  **79cf508da1577186b163aab2caf39d550ecbc2d9**.
* [Count (1)–(5)](overlap_cubic_count_dec28.md)
  **754ab821fb82ba63845a55dbcbf29566f809fd5d**.
* [Groups (1)–(4)](overlap_local_groups_dec28.md)
  **1e74e69ee5cb73bd6d1e0c0e6728190636b4dada**.
* [Paths §§2–3](overlap_unmasked_paths_dec28.md)
  **98f06b5d4b49ec73924d374882fc102e2e5a05f1**.
* [Transport (1)](overlap_breaking_rays_graph_dec28.md)
  **ff60536f019acea0e09020f47f0f534009ff0869**.
* [Frames §§1–3](overlap_breaking_multiple_sites_dec28.md)
  **75387e15416917a6020e86a828ced895a453cea2**.
* [Projection §§2–3](overlap_cubic_projection_dec28.md)
  **4c37fdd332e5340d13ac04b75fa64ee323406e7e**.
* [Rays §§1–3](overlap_breaking_rays_contacts_dec28.md)
  **f49dbe7b9e69e638c3c9f44890d7ba02c853df76**.
* [Table §§1,4](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Moments (2)](overlap_spectrum_moments_dec25.md)
  **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.

## 1. Active shifts at the microscopic scale

Use the joint setting of Passive §1 on the cutoff selection
of Bilinear (10), with the same separated supports and bounded
reference vectors. Keep the full centered output and the original
unmasked polarizations Raw (1)–(2). Now take all the new bilinears
**active**, including every direct hit by any elementary label.
Write $Y$ for this polynomial, in the same signed units as Joint.
The operations $P,B,T,\mathcal C$ still apply to the old labels only.
A response put in by $\mathcal C$ remains passive. A bilinear
source here is a commuting square-zero label, one per occurrence.
An elementary source is odd.

Use $a=a_N$, $M=a_0/a$, $y=x_N$ and $\beta_N$ of Joint. For the
occurrence with reference vector $v$ and profile $f$, let $C$ be
the charge matrix, $B_N(v)$ the spin matrix of Bilinear (1),
$\xi,\eta$ the equation and ordinary sources, $F$ the equation
rows before the half-overlap and $r$ the ordinary input of Raw (2).
With $\kappa=C^{-1}(F^T\xi+r)$, the three terms of its action at
site $x$ in field order, including its weight, are

$$
 a f(ax)\left(
       \tfrac12\partial_x^T B_N(v)\partial_x
       +\kappa_x^T B_N(v)\partial_x
       +\tfrac12\kappa_x^T B_N(v)\kappa_x\right).                 \tag{1}
$$

Here the last two slots in the first term and the one slot in
the second are the corresponding original left differentiations
of the centered polynomial as in Bilinear (7). The color metric
is the one in (1) there. The centered output enters the argument
of that polynomial and the two output multiplications in Raw (2).
There is no raw output contribution in $\kappa$.

Use $\Gamma_N(v)=(C^{-1})^T B_N(v) C^{-1}$. The last term on
the equation sources is the extension of Bilinear (2),

$$
 \mathsf R_N(v,f)=\tfrac12 a
       \sum_{\substack{x\\\mathrm{fine\ sites}}}
       f(ax)(F^T\xi)_x^T\Gamma_N(v)(F^T\xi)_x .                    \tag{2}
$$

Use $\mathsf R_N^{\rm loc}$ for the exterior polynomial formed
by taking just the two **local** equations in (2), taking their
unmarked vacuum mean and attaching the respective bilinear label,
summed over the occurrences. The local equation columns of Table
have entries $a^{3/2}h_{i,x}$ including their deterministic weights
and spin transitions. Thus the ordered coefficient for two distinct
local labels $i,j$ at this occurrence is

$$
     a^4\sum_{\substack{x\\\mathrm{fine\ sites}}}
        f(ax)\,\mathbb E_0\big[h_{i,x}^{T}\Gamma_N(v)h_{j,x}\big].
                                                                    \tag{3}
$$

Use each pair once in that order. The two orders in (2) agree
after restoring the sources because $\Gamma_N$ is alternating.
The factors of $a$ are $1+3/2+3/2=4$ in the exponent. The sign
in (2) is positive by the two left derivatives of Bilinear (7).
It is independent of the removal of the equation self form
in Raw (1), since (2) also uses the bilinear label. By Bilinear
(10) the matrices are bounded, and Table §4 with Cauchy–Schwarz
bounds (3) uniformly. In particular both signs in the exponential
of $\mathsf R_N^{\rm loc}$ have bounded coefficients.

## 2. The reduction

Start with the assignments of Transported §1 after deleting
the all-local numerical triples as in Joint §2. In addition,
at each active bilinear do one of the following.

1. Keep it unhit as a passive bilinear.
2. Remove it and two transported equation labels. Use the
   corresponding entry of (2) on its actual paths, including the
   fine sum and the permutation into the original order.

Keep the old scalar pairs containing at least one path and all
the old double and triple hits containing a path. Retain the whole
observed space and every sign. Exhaust the elementary labels by the
indicated operations, without repeating any label. Write
$\mathcal R$ for this version of the residual sum of Transported.
All the path entries in $\mathcal R$ are still on the **original**
measure. On each extraction $I$ and for every $\epsilon>0$,

$$
 \boxed{\displaystyle
 \big\|[e^{-P-B-T-\mathsf R_N^{\rm loc}}\mathcal C Y
                           -\mathcal R]_I\big\|_{\rm TV}
       \le C_\epsilon M^{-2/15+\epsilon}.}                        \tag{4}
$$

The root and scalar-site fraction bound Transported (4)
holds on each labeled residual assignment, including a scalar
site of (2). These estimates use the prescribed $Ca^2$ site
envelopes before half powers and the original scalar budgets.
Inverse (2)–(3) below are used only on the complementary
**local** list after fixing the path record. They are not
spacing-power estimates for unrecorded path sums.

## 3. Records with an additional path

Expand all the new bilinears by (1) first. The first alternative
is Passive. In the second record the particular label and the one
remaining centered slot. In the third record both labels. Each
recorded label is unavailable everywhere else. There is no
additional hit on a recorded slot. The scalar subtraction
$\mathsf R_N^{\rm loc}$ can be grouped with the all-local
equation doubles at once. For every such double subtract its
number separately at its root as in (3). This is exact since
the removal monomials commute, repeated labels vanish, and the
factorial cancels the orders of disjoint removals. The other
subtractions operate on the complement in the original order.
The terms with an ordinary label on a bilinear have no new
subtraction.

In the old list use Transported §2. Fix all scalar pairs with
a path and all hits at each physical occurrence hit by a path.
Keep all actual paths of the new doubles as scalar paths,
and every **single transported hit on a bilinear as an unpaired
path**. Its free site is exactly the site of the bilinear.
A single local hit on a bilinear instead has a free root of its
own. Keep all local choices at their actual slot sites and
with their original color contractions. For fixed sites the
unrecorded group is precisely the local coefficient of Inverse,
extended by Passive §3, with the recorded centered coordinates
and assigned output columns. Use the same permutation in both
expansions. Indeed (1) is even in the differentiated and
external odd variables together. Taking its single term past
a spectator moves both a source and a centered differentiation,
with the signs of those actual positions.

For the site costs, use the true $a^{3/2}$ and $a^{5/2}$
per hit of equation and ordinary type, respectively, at the
prescribed widths. Up to a polynomial in $1+y$, the prices
from a new bilinear with $j'$ ordinary hits are

$$
 \begin{array}{c|c|c}
     &\text{fixed site}&\text{centered slots left}\\ \hline
 \text{one hit}& a^{5/2+j'}&1\\
 \text{two hits}&a^{4+j'}&0 .
 \end{array}                                                       \tag{5}
$$

For a subtracted double include its bounded site mean here.
Each site occurs only once in its sum. These costs include
the bilinear profile. Use the chain and face truncations of
Transported §3 on the old list only.

Use Paths §2 and Rays §2 before any absolute estimate. There
is no new witness at a single hit on a bilinear. The remaining
centered letter contracts with the transported adjoint at the
site. At a direct local hit the whole group is invariant. A
double only contributes its actual scalar path list and local
stencils. The rotations elsewhere cancel on every contracted
insertion, and an unused stretch can avoid the extra fixed
windows after expanding them for the arbitrary-power error.
Numerical removals have no observed links. As in Transported
the necessary terminal restriction is independent of all
unrecorded positions. In particular the bilinear profile
does not supply a fixed terminal.

Include every new support in the components of Transported
§4 with the same fixed positive margins. At a single
transported hit the unpaired path costs $a^{5/2}$ or better
by (5). There is **no** independent free-root count and no
physical half-power loss on its component. All other unpaired
terminals there cost at least $a^{5/2}$, since the component
contains no other physical support. Thus each small cycle of
length $s\ge2$ leaves at least $(9s-15)/4$, and a leaf or
macroscopic vertex leaves $9/4$. The same lower bounds hold
beside an untouched bilinear and beside a new scalar site.
At a single **local** hit one instead pays $a^{-3/2}$ after
the free-root count, exactly the price of a distinguished
old double. If the component contains only $l=0,1,2$
additional small ordinary two-cycles, it has $1+2l$ prescribed
centered slots. If there is an output multiplication in these
cycles its extra power $3/2$ suffices whenever $l\ge1$.
Otherwise use the full odd gain of Groups on these $1+2l$
slots, including $l=0$. A longer cycle, a third two-cycle
or a leaf pays this root directly.

All these odd groups have positive margins to every other
selected group, prescribed coordinate outside the group and
unrecorded physical support. Their slots can coincide with
unrecorded elementary positions. Use Inverse (2) on all groups
simultaneously as in Transported §4. The old exceptional cases
there are unchanged. This proves the $C a^{1/5}$ estimate
whenever an unpaired path remains, including any single
transported hit on a new bilinear.

## 4. Sites with no further unpaired paths

Suppose $p$ old doubles and $l$ new local singles remain.
At fixed placements their $p+l$ singletons are the extra
centered slots. All have the required margins for $b=0$,
also to the remaining bilinears. Use Inverse (3) and Passive
§3 on the local complement. The error gains
$M^{-3(p+l)/2-2/15+\epsilon}$, against at most
$C_\epsilon M^{3(p+l)/2+\epsilon}$ in root sums. Old triples
and scalar sites have at most polynomial cost in $1+y$ here.
Thus the only remaining assignments of the local complement
use unhit rows and the numbers $T$. The latter cancel against
$e^{-T}$ as in Joint §2. This cancellation can be done on
the original orders with no estimates on the separate
coefficients of $e^P$. A complementary occurrence stripped
out by $T$ has no other incidence. The same reasoning applies
with the smooth choices of $P$ of Inverse.

Using Inverse (2) instead gives the conditional fraction bound
$C_\epsilon v M^\epsilon$ on a fraction $v$ of these tuples,
including the scalar sites of (5). Indeed the $M^{-3/2}$ per
slot cancels each free one-slot price after summation. At
each new scalar site use $Ca^4$ times its polynomial envelope
and the counting measure on all fine sites. The bound after
replacement follows directly from Count (1) with the unhit
list, as extended in Passive §3. Use this calculation to
discard the terms with any ordinary hit on a new bilinear
by the extra $a$ in (5).

For a double with a path and a local equation, one can
already use Local cubic §3. At fixed other sites and paths
the exceptional fractions on the grid and rays are bounded
respectively by $C(1+y)^C a^{15/4}$ and $C(1+y)^C a^{9/4}$.
The local stencil is covariant and at that very terminal.
Outside the exceptions a free root rotation or a free
adjoint gives zero up to arbitrary powers. The conditional
fractions just proved suffice. Equivalently keep such a
double until after §5 and apply this estimate then.
We use this latter order so the sums of local-only roots
in §5 remain unrestricted. No exceptional condition is
ever imposed on those roots.

## 5. Summing the local-only groups before projection

First hold the old double and triple roots, their offsets,
all path scalar sites, including the new scalar sites with
a path, and all gauge sites fixed. No endpoint decision is
left on a freely summed local single or a subtracted local
double. At one such occurrence take the entire contracted
singlet in (1). It is an odd one-slot input at a single hit,
and a centered even gauge input after subtraction at a
double. Use its actual complete stencil, including the choices
at deficient rank. With $m_s=a_0/a_s$ and $H_s=M/m_s$,
the prices at a cut on all the descendants of one site are,
up to $C_\epsilon M^\epsilon$,

$$
 \begin{aligned}
   M^{-5/2} H_s^{4-7/2}&=M^{-2}m_s^{-1/2},\\
   M^{-4} H_s^{4-3}&=M^{-3}m_s^{-1}.
 \end{aligned}                                                     \tag{6}
$$

Here is the use of the unpaired gauge and fermion estimates
in (6). Each input is a single square-zero mark. Its fine
price is (5), including the number on the same root. As
in Local cubic §4 hold the union of non-tree link arguments
in the original density at the first step. Read a shared
argument only once. The fixed enlargement of the stencil
and the six density derivatives cost at most the first-step
allowance of Local §2. No rank test is differentiated.
The single slot together with the equivariant adjoint of
the local column is a gauge singlet before applying the
lowest odd weight $7/2$. The double is likewise a singlet,
with no remaining slots. Its **full** vacuum number at each
root vanishes by (3) after subtraction. Equation §3 now gives
(6) by a total-root estimate for the pure input and the one
count $H_s^4$. A remaining extracted number is minus the
vacuum continuation on exactly this descendant set. No
weight-three estimate on an open-color summand is used.

Apply Transport and Frames as in Equation §4 with the other
fixed windows, expanding positions only in the errors.
The new groups have positive margins to all other physical
supports and to the $p$ prescribed old slots. There is no
margin assumption on the fixed gauge windows. The first
eligible sites and the failure/success partition of Rows
therefore apply, with (6) on successes and (5) on terminal
leaves. An extracted scalar retains its position in the
inspection partition. Deleted mixed contributions at each
cut use the spare cover, including at extraction, exactly
as for Equation (3). Each new action or leaf can stay
unselected in Cuts. All remaining unhit odd physical rows
can be selected. Unhit bilinears use Passive §2. The
$p$ old slots retain the full $M^{-3p/2}$ by Count §1,
since no additional freely summed elementary-only block
remains. Summing first sites and descendants as in Rows §4
now gives for $l$ new singles and $q$ subtracted local doubles

$$
             C_\epsilon M^{-3p/2-2l-3q+\epsilon}                  \tag{7}
$$

before the old root prices. This bound uses the signed sum
at the new roots. It is uniform in the other fixed placements.
The original root and scalar budgets cancel the $p$ prices
as in §4. Thus every term with $l+q>0$ fits the error of (4).
This step is made on the whole remaining sum after the
unpaired terms have left. In particular no witness, exposed
end or projection choice involving a local-only summation site
is carried into (6).

We are left with exactly the two choices of §2 at every
new occurrence. The mixed double deletion of §4 now applies
with the other surviving sites fixed. Restoring any truncated
chains on the old list costs arbitrary powers as in Transported.
This proves (4). The remaining path-path contractions are
still actual functions of the links. No expectation of one
of them has been multiplied into an independently observed
marginal. This is a reduction of coefficients, with no change
of grade.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
