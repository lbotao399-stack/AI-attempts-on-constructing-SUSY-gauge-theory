# Separated groups of odd microscopic coordinates beside several Ward rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **7a3d0c13f28a10676cedc8ef61ead951d0fb5512**.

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

* [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Mixed (1)–(4)](overlap_reconstruction_windows_dec27.md)
  **fa426851e80e9e05ddf72b0c772392007ab00435**.
* [Flags (1)–(6)](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Steps (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Rows §§1–5](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Frame (1)–(2)](overlap_breaking_multiple_sites_dec28.md)
  **75387e15416917a6020e86a828ced895a453cea2**.
* [Transport §§1–4](overlap_breaking_rays_graph_dec28.md)
  **ff60536f019acea0e09020f47f0f534009ff0869**.
* [Windows §§1–4](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Source §2](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.

## 1. Extra power on the full measured graph

Use Transport (1), first line. At fixed period $d$ and retained level
$t$ let $M=a_0/a_N$, $y=x_N$. Keep the separated original physical
row list of Rows §1, all the measured products, the allowed additional
straight intervals and links, and finitely many adjoint entries on
monotone paths. Keep the whole retained history and exterior vector
with no gauge projection on the observations. Use $j$ assigned
exterior multiplications as in Rows and $b$ physical row supports near
the remaining prescribed centered microscopic coordinates.

Select $p$ disjoint groups of the latter coordinates. Each selected
group contains **an odd number** of coordinates. Require a fixed
positive physical separation of each group from every other group,
all unselected centered coordinates and the supports of all physical
rows still summed. There is no restriction on distances within a group.
The number of prescribed coordinates is fixed. The measured products
can run through any group. Write $\nu$ for the signed coefficient measure
of Transport. For every $\epsilon>0$,

$$
 \boxed{\displaystyle
   \|\nu\|_{\rm TV}
       \le C_\epsilon M^{\,b/2-5j/2-7p/5+\epsilon}.}              \tag{1}
$$

In particular the power for a single group does not require fitting
all its coordinates in a polynomially small number of fine balls.
The proof uses the sum of charged entries in Mixed (4) separately
in each group.

## 2. At the cuts

In Cuts take $0<\tau<1$, $T=\exp(y^\tau)$, $m_r=a_0/a_r$ and
$r_0$ the first level with $m_{r_0}\ge T$. Keep its selected odd
blocks, the other blocks, the individual microscopic coordinates
and the permitted failure tests. Require the same physical separation
of the new groups from every block. In the right sides of Cuts (1)
and (4) we claim the additional factor

$$
                   (m_{r_0}/M)^{7p/5}                             \tag{2}
$$

up to a fixed power of $y$. We detail the charge argument.

Take one of the two complementary complete-line readings of
Cuts §2. Give each prescribed pair in this factor its own label
at $N$ with the original individual radius. An empty list contributes
one. The combined cost without a charge gain obeys Cuts (2) and its
fixed-site estimate, including the later insertions and inspections.
Keep a record of the subset of the prescribed pair labels on every
increment. Disjoint subsets join by union. Separate the selected
groups from other coordinate labels in the connected terms down
to $r_0$ as follows.

* Delete an increment or an extracted number using labels from a
  selected group and any coordinate or block outside that group.
  Retain all meetings within a group and with neutral inspections.
  Apply the analogous deletion of Cuts §2 for selected odd blocks.
* The ancestor sites from different sets in a forbidden meeting
  are separated by at least $c m_r$ at every such level $r$.
  An increment retains the positions on its cover, including at
  extraction of a number. The spare-cover and difference estimate
  of Cuts (3) gives the same error
  $C y^C\exp(-cT/b_N-2\mathcal S)$, with $b_N$ the fine cover
  radius and $\mathcal S$ the inspection sum there. There are
  finitely many labels. This argument spends no cover for distances
  **within** one group. Products of separate increments or of
  numbers already extracted are never deleted.

For a group $I$ with odd pair count in this factor let $V_r(I)$ be
the total scaled cost of nonscalar increments carrying an odd number
of its pairs. Every such surviving increment has charge two modulo
four. A numerical scalar with that label parity is impossible.
Exceptional entries of degree zero still in the packing are
included in $V_r(I)$. The proof of Mixed (4) gives

$$
                        V_{r-1}(I)\le L_r^{-14/5} V_r(I),
                \qquad L_r=m_r/m_{r-1}.                           \tag{3}
$$

Indeed a connected output with odd count needs an input with odd
count in that same group. Sum the cost of one such distinguished
input over anchors, using the full small hit bounds on all others,
including even subsets of $I$. The inspected linear term,
additional-input terms and increase of the inspection radius
have the respective multipliers
$2C_{J_r}L_r^{-3}$, $p_{r-1}x_r^{-1/4}$ and
$2\exp(-S_r^{3/2})$ of Mixed (4). Here $J_r$ is the schedule index,
$p_{r-1}$ the scale polynomial and $S_r$ the flag parameter there.
Neutral additions alone have zero odd part. At the finitely many
new block insertions one may instead use the bounded-radius estimate
of Cuts with a distinguished old odd input. The only loss relative
to (3) is a fixed power of $y$ by Steps. In particular the estimate
does not apply a charged contraction to an even joined subset.

At $r_0$ multiply the norm weight of an increment with pair label
set $A$ by

$$
       \prod_{\substack{I\\\mathrm{groups\ of\ odd\ pair\ count}}}
            R^{\,|A\cap I|\bmod 2},
       \qquad R=\max\{1,y^{-C'}(M/m_{r_0})^{14/5}\}.              \tag{4}
$$

Take $C'$ large enough to absorb the step polynomials and preserve
the small input allowance. Each increment at this level uses at
most one such group, so (3) pays the increase. The same argument
keeps the selected block gains of Cuts, whose labels have already
been separated. Numerical exponents extracted earlier have weight
one in (4). For disjoint $A,B$ the exponent for $A\cup B$ in each
factor is at most the sum of the two exponents. Thus (4) is
submultiplicative. More explicitly one can attach to each label
monomial a copy of its parity vector in the group algebra of the
finite product of order-two groups, with weighted absolute sum
norm given by (4). Products add parity modulo two. Sums,
derivatives in the links, extraction and projection act on
components. The same norm estimates of Flags §2 therefore apply
below $r_0$ with no further deletions or growth of (4).
The required full coefficient pays one factor $R^{-1}$ per
group of odd pair count in this reading, even when pairs of
another group join it later. The error at the deletion step
allows all these powers by $M^C\exp(-cT/b_N)\le\exp(-y^2)$
eventually for each fixed $C$.

Each original group has odd cardinality. It has odd pair count
in exactly one of the complementary readings. Cauchy–Schwarz
with the same failures in both readings gives (2).
In Cuts §3 an intermediate projected action has no contraction
with these coordinates at short displacement by their separation.
The assigned output multiplications already start at the far left.
The reserved long-displacement bound there pays all the missing
powers in (2). This proves the claim for both forms of the cut.

## 3. Restoring the observed coefficient

The fixed terms, signed replacements and errors of Rows §§2–3,
Frame §§2–3 and Transport §§2–4 are unchanged. In particular the
added path reductions use only the prescribed sites and geometries
and never depend on a root still to be summed. The selected groups
need no separation from gauge windows. For the absolute bound after
reassembly the window functions are bounded by their pointwise
outcome sum and disappear. Every block from a remaining physical
row, also on a failed leaf, lies within a vanishing physical
distance of its support on the retained short displacements.
Thus all separations used in §2 hold with half their initial margins.
Use (2) in Rows (4) before summing the first eligible sites and
the failures. The factors $m_{r_0}^{7p/5}$, $e^{C_\delta y^\delta}$
for fixed $0<\delta<1$ and fixed powers of $y$ together cost at
most $C_\epsilon M^\epsilon$ for each $\epsilon>0$. Decreasing
the loss assigned to the output columns first proves (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
