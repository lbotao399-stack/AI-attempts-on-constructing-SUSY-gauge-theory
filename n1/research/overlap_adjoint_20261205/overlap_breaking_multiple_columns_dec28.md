# Local ordinary and equation columns beside the released rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **099b60a8552f05b6741ddae4538ebc90348ce12e**, with the
[one-row estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5037e2d94b340c8c76e82d4bbb906e989829982a)
at **5037e2d94b340c8c76e82d4bbb906e989829982a**.

Keep the selected massless adjoint Majorana half-overlap,
periodic SU(2) gauge links, four antiperiodic spin axes,
trivial imposed center, zero angle, the smooth collar,
the positive exponent, orientation and single original
denominator. Retain the hypotheses of the cited adjoint
estimates and their [November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the increasing schedule with its almost-every-coupling
and zero-energy selections. Take the cutoff limit at
each selected period before the period limit.

* [Frames (1)](overlap_breaking_multiple_sites_dec28.md)
  **75387e15416917a6020e86a828ced895a453cea2**.
* [Integration (1)–(4)](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Readings (1)–(4)](overlap_local_ward_readings_dec28.md)
  **e90368c5a4c856c79242d5b5336c6ac79f386690**.
* [Networks §§1–4](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Retained (1)–(7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Flags (1)–(6)](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.

## 1. Estimate

Use the notation of Frames (1), at the same
fixed $t,d$. Let all prescribed centered
coordinates and assigned output columns have
a positive physical distance from the separated
row supports. Include the $l$ local ordinary
rows and the local output multiplications of
Readings §1. These are respectively the rows
with entries $a^{5/2}h_v^T$ and the multiplications
by $F C^{-1}B_t^T$ with $F$ of entries
$a^{3/2}h_v^T$ or the corresponding extra
factor of $a$. Here $a=a_N$, $h_v$ is the
equivariant column on a fixed fine stencil
at $v$, $C$ the charge matrix and $B_t$ the
actual composed column. Use bounded deterministic
site weights with the allowed polynomial
envelopes, at fixed positive physical distance
from the row supports. There is no separation
among these additional data. Use $j$ for the
number of prescribed output columns outside
these local multiplications.

On the whole graph of Frames (1) and all
the retained output, for any $\epsilon>0$,
$$
 \|\nu\|_{\rm TV}\le C_\epsilon a^{5j/2-\epsilon}
 \begin{cases}
   a^{2l/5},& l\ge2,\\
   a^{9/5},& l=1,\\
   a^{4/5},& l=0\text{ with a local multiplication},\\
   1,&\text{otherwise}.
 \end{cases}                                                       \tag{1}
$$
The signed integration includes the rows at
their full microscopic positions. The
deterministic local sums are taken before
estimating the norm.

## 2. Reassembly at the cuts

Use the same long-piece replacements and the
same short-component outcome partitions as
Frames. For the long errors the extra local
columns can be expanded at fixed sites, excluding
the fixed stencils when selecting bonds. A
singlet local direction includes its slot
and is already invariant under the component
rotations, even if its support crosses a
short component. The norm of the reassembled
window functions is still bounded by the
outcome sum.

In Integration (3) the additional local sites
cannot affect eligibility for large $N$,
since they are separated and $D$ is polynomial
while $m_{r_0}$ exceeds every such polynomial.
Thus the comparisons can first be made for
each fixed site choice, with the corresponding
raw stencils and their ordered adjoints as
extra windows. Their signed errors
$C e^{-y^2}$ allow the fixed powers of $M$
for site sums. The main terms have the same
cut actions and indicators for every site
choice. Sum these terms into the original
local directions. On the short displacements
of Cuts §3 there is no contraction of an
adjoint at one of these levels with a local
direction, by the physical margin and the box
displacement bound of Networks §3. Likewise
a local adjoint passes a later block without
a contraction. The fine adjoints of an output
multiplication start to the left of all the
fine centered slots. Ordered deletions among
the other lists use their actual signs.
For a long displacement the proof of Cuts
allows expanding every additional position,
paying the fixed powers of $M$ there.

At this point the absolute estimate uses
only the chosen failures of Integration §4
and the ordered cut monomials, microscopic
coordinates and local directions on the
original history. Suppress the bounded window
multipliers. Bound the $j$ prescribed columns
by Retained (7) after moving them to the
output, and use Readings §2 to bound all
local multiplications pointwise except for
one when $l=0$. These pointwise bounds cost
an arbitrarily small power loss in total.
In the remaining case use Readings (2) on
the combined list of centered slots pulled
back to the fine end. The omitted line on
one of the two positive factors gives the
two adjoints in the order of Readings §2.
They have the stated disjointness from
all intermediate blocks, also for their
spin partners and color enlargements.
Thus these operations can be made at their
own levels on the original histories.

## 3. The selected positive readings

Use the radii of Readings §3: $a^{-2/5}$ per
local ordinary direction for $l\ge2$,
$a^{-9/5}$ for $l=1$ and $a^{-4/5}$
per local adjoint direction if the local
multiplication was retained. Each selected
pair has two directions at the indicated
radius. Additional prescribed fine pairs
have the radii of Readings §4. The other
blocks have the radii of Cuts §2. Use all
these radii on a given positive factor.
The proof needs per-anchor bounds on the
pure local directions, and total bounds on
the localized marks and inspections. We
verify the interaction of these two bounds.

* With no block, prescribed pair or inspection
  in a connected term, the arrays are exactly
  those of Readings (3). For $k'$ directions
  the bound at $r$ is
  $$
     Q^{2k'-1}(a_r/a)^{3k'/5}
       \prod_{\mathrm{directions}\ i}a^{d_i},\qquad
     d_i=21/10\ (l\ge2),\quad d_i=7/10\ (l\le1).
  $$
  Here $Q$ has the endpoint and scale costs
  of Readings §3 and $\log Q/\log M\to0$.
  The hit is at most $a^{1/11}$ even on
  the last level. The scalar sums are bounded
  by the two-direction calculation there
  when $l\ge2$, since $21/5-4=1/5$.
  A single pair alone has charge two.
  These scalar factors stay outside.
* A term involving a prescribed pair, a
  block or an inspection uses a total sum
  rooted at one such mark. Each other pure
  local direction array contributes just
  its hit. Thus Readings §4 and Cuts (2)
  apply to new pairs and blocks. At an
  inspection of a ball, the new terms
  coming from pure local packing entries
  alone cost at most $C y^C a^{1/11}$
  by summing the hits on the ball. This
  even pays $\exp(4S_r^{3/2})$ for the
  new inspection: $S_r\le S_N$ on the
  late range and $S_N^{3/2}/y\to0$.
  The unmarked entries have Flags (4).
  A term already carrying a total-sum mark
  uses the multiplier at most two at
  radius one. In the rooted sums of
  Flags (5) the extra hit $a^{1/11}$
  fits their smallness requirement,
  since all step polynomials on the
  interval cost less than any fixed
  positive power of $M$ eventually.
  The same seed gain applies to a new
  inspection on an old marked packing
  entry. Thus after raising inspection
  radii the total costs, including new
  numbers, are as in Cuts §2. The proof
  does not use a total sum in place of
  the first bullet's hit.
* Until the level $r_0$ discard the
  connected terms meeting a selected
  block and a pure local direction as
  well as those already discarded in
  Cuts. The local position is still
  recorded, so the same spare cover
  $e^{-c T/b_N}$ is available. In the
  difference estimate root at the term
  carrying the block or the difference.
  The remaining local inputs again cost
  only the stated hits. No charged gain
  is required on the local directions.
  On surviving terms with a selected
  block of odd pair count, only neutral
  inspections are present. Its radius
  increase in Cuts §2 is unchanged.

After taking square roots each selected
block has the gain in Cuts (1). The inverse
radii of the local directions give exactly
the cases in (1), since each ordinary row
and its partner are in just one factor,
and the extra two adjoints also occur in
just one factor. Repeated coordinates
inside a single centered list give zero.
All prescribed fine radii cost at most
$C_\epsilon a^{-\epsilon}$ for every
$\epsilon>0$. Restoring the projected
operators uses Cuts §3. Every released
row is separated from the local directions
and the prescribed coordinates. The same
holds for the remaining failed leaf blocks.
Thus the sum of (4) in Integration uses
$b=0$. Choose its $\delta<1$ and smaller
losses before the fixed products to give
(1). This argument includes arbitrary
dependence between the local columns and
the measured links on their true overlaps.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
