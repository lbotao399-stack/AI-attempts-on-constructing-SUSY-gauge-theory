# Independent review of the three joint current estimates

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, 28 December 2026 UTC.
Li Botao, operator. Separate same-family internal AI review by
OpenAI Codex GPT-6 **/root/folded_review**.

**Accept the three estimates in their stated conditional scope.**
I checked the changes from **fcb94bfa2161585d3a5f3df348a6697047ad6014**
through **7e0473dc47a1eb491232c060d68d9555ea31f3fe**.

| Note | Git blob |
|---|---|
| [Whole](overlap_joint_currents_probes_dec28.md) | 489d482a536ee97083e6ef81aaf548cd6744b97e |
| [Joint](overlap_joint_currents_averages_dec28.md) | 19418ac368518e453f997f8a0937614a54ba0354 |
| [Sites](overlap_joint_currents_sites_dec28.md) | 34ebae9a8c9042c1402926c2be9c16d449e5fcca |

I take the cited November construction and adjoint estimates as inputs,
with their almost-every-coupling and zero-energy selections. Keep the
fitted massless SU(2) adjoint Majorana half-overlap, periodic links,
four antiperiodic spin axes, smooth collar, fixed orientation, zero angle,
trivial imposed center, positive exponent, every saturation and the
single original vacuum division. Keep the finite ordered clover rows
$U$ on smooth profiles at mutual positive periodic physical distance,
the selected period $d$ and the observing level $t$ fixed.

## Whole rows and short averages

In [Paired §2](overlap_microscopic_marks_paired_dec26.md) each
chosen chirality and its partner read the same links. On one support
the singleton is odd and the pair has charge two modulo four. Their
pure scalar exits vanish. For the mesh $m_s=a_0/a_s$, the pair
born on $l+1\to l$ costs
$$
                 m_{l+1}^{-1}m_l/m_s\le m_s^{-1}.
$$
This uses [Force (4)–(5)](overlap_equation_probes_dec27.md)
on translated rows before evaluation. In Whole (4) the exponents for
three and four physical labels are both $-1$ and decrease by one
per additional pair. For two labels on distinct supports use Paired
(5) on that same step. An additional output reserve bounds the
$m_s^4$ possibilities at scalar extraction, also at a joining.

For a mixed input the sum over its anchors removes the child count
in [Local (4)](overlap_joint_schedule_local_dec26.md).
The old mixed part thus costs at most $1/4$ linearly and another
$1/4$ with additional pure probes. For a first attachment of $k$
physical labels, $H_s=M/m_s$, $M=a_0/a_N$, and
$\lambda=3-10^{-9}$ give
$$
 H_s^{-\lambda}m_s^{-k/2}
 =M^{-1/2}H_s^{-(\lambda-1/2)}m_s^{-(k-1)/2}\le M^{-1/2}.
$$
The one increase of radii in Whole §3 costs logarithm at most
$C(1+y^{1/5})\log(2+y)$ for $y=x_N$, absorbed by $M^{1/6}$.
No scalar exclusion is needed for a mixed part.

A differentiated clover or local hit fixes one site. Untouched rows
keep their order independently of the site sums. The internal trace
cancellation in [Line §3](overlap_coincident_marks_passage_dec26.md)
therefore survives. With $\varepsilon=10^{-9}$ the two limiting powers
in Whole (9) obey
$$
 \frac{3-2\varepsilon}{32}-2\varepsilon>\frac1{16},
 \qquad \frac12-\frac3{32}-2\varepsilon>\frac1{16}.
$$
The segment count $b'=\lceil y^{1/5}\rceil$ fits since $1+1/5<4/3$.
For the representation dimension cut in Whole (10), the two
exponents per segment after the dimension sum are
$1/32-4/256=4/256=1/64$. Polynomial losses leave $1/128$.

For Joint (3) a shared Borel argument stays on one held list.
The cover loss at the short end has exponent $4/3-2/5=14/15<1$
in $y$. At the stopping level $r$, $H_r\le M^{1/4}$ gives
$m_r^{-1/2}\le M^{-3/8}$. With loss $1/16$ and gauge radius
$M^{1/4}$ this leaves $3/8-1/16-1/4=1/16$. Two separated
site records give cover at least $c M^{1/4}/b_N$ with
$b_N=\lceil(\log y)^2\rceil$, enough to undo the temporary radii.
Undoing the two final radii gives $M^{-1/2}$ in the signed
covariance. The nearby second-site weights cost $C_d M^{-2}$.
Cauchy–Schwarz against the complementary reading gives
$M^{-1/4}e^{C_\delta y^\delta}\le C M^{-1/5}$ for $0<\delta<1$.

The intermediate-width replacements use Whole (10) on the original
marginal. A doubled row in a positive reading would violate the
separation hypothesis there. At sparse widths site expansion is
paid by [Source §2](overlap_coincident_marks_source_dec26.md)
only for errors of arbitrary fixed power in $a=a_N$. Rotations act
on the restored singlets. Shared edges, reversals, subdivisions and
descents retain their common values.

## Terminal sites and counting

The combined equation square correction and the scalar exponential
in [Block (2)](overlap_microscopic_marks_block_dec26.md) survive
unchanged. The mixed raw and centered output form remains when
prescribed. On a fixed union of designated slots, the products of
$1-G$ in Sites (3) are independent of the split of the union.
The signed subset sum vanishes for every nonempty union. Thus
[Near (4)–(5)](overlap_local_ward_incidence_dec28.md) inverts the
array operation even at a zero of $G$. For fixed positive nested
width $u$, $h/M^{3/4}=(u/a_0)M^{1/4}$ eventually exceeds one.
For masked slots the Fourier expansion uses product boxes with
positive margins. More than four excess derivatives per argument
pay the separate four-dimensional Fourier sums.

For Sites (5) I checked the omitted output line and reversed
adjoint order of [LocalRead (2)](overlap_local_ward_readings_dec28.md).
The squared weight on a positive reading uses two distinct external
copies per output entry on the same history. For the external degree
$p=1,2$ the respective single-support exponents after counting
children and changing units are
$$
              4-9/2+1/2=0,\qquad 4-5+1=0.
$$
A fixed coordinate pair uses the summed unit with no child count.
A pure local scalar with at least two ordinary directions costs
$m_r^3a^{2(21/10-1/2)}\le C M^{-1/5}$. The lone local pair
and the two adjoints alone in their respective cases have equal
charge. Restoring the squared external degree gives $H_t^{-2|D|}$
for the external sublist $D$. The two applications of
Cauchy–Schwarz retain $M^{-|D|}$ and one inverse radius per
selected local row.

Only nested direct hits with $h\ge M^{3/4}$ survive. Their
terminals belong to different currents. Adding every retained
vertex to the exposed list suffices for the full output, by
[Sewing (1)](overlap_joint_schedule_sewing_dec26.md) and
[Graph §3](overlap_microscopic_marks_graph_dec26.md).
An interior turn supplies no open adjoint. In the witness test
of [Endpoint §2](overlap_measured_endpoints_dec27.md), a struck
clover is an excluded stencil in bond selection. Its own position
does not witness the endpoint. Through intervals are split together
and replaced before the last free stretch.

With $M_0=\lceil a^{-1/4}\rceil$, deletion gives
$a^{1/2}M_0^{1/2}\le C a^{3/8}$ or, for a direct hit,
$M^{-3/2}M_0\le C M^{-5/4}$. In a cycle with $p$ nondirect
vertices the two inverse squares pay for the free smallest cell.
At most $p$ retained arrows point to rays. This leaves $p/4$.
For an all-direct cycle of length $b$ the common increasing
coordinate order forces separation at most $10bD_*$ in fine units
without a seam, where $D_*=\lceil y^6\rceil$. That contradicts
fixed physical separation eventually. Drop a crossing arrow.
Its source is in the boundary strip, leaving at most a polynomial
in $y$ times $h^3$ sites. Thus the cost apart from that polynomial
is at most
$$
               C_d M^{1-3(b-1)/2}\le C_d M^{-1/2}.
$$
In the paired part the exceptional volumes in
[Count (3)](overlap_local_ward_count_dec28.md) and
[Nested §4](overlap_measured_nested_dec27.md) leave powers
$9/8$ and $1/8$ against a tree. The latter exceeds $1/10$ by
$1/40$. The local pair takes its mean after the charge contraction.
This yields Sites (4) by Joint (1).

## Independent checks and limits

At the review commit I verified all 65 local reference pins
against 46 distinct Git blobs. In Python 3.13.2 I checked both
orders of the four-slot inversion for 340 bump tuples of lengths
one through four with entries $0,1,1/3,5/6$, including exempt
slots. Exact rational tests covered 250920 cycle power cases
through length nine, including the cut choices in mixed cycles.
In two-dimensional ternary cells of sides 3 and 9 on periods
18, 27 and 36, I took all first coordinates and second coordinates
$0,1,2,4,7$. With witness radius one and pairwise periodic
distance exceeding the cycle length, all 28 cycles of lengths
two through four required a seam. These are finite checks of
the counting argument.

The comparison is for the specified signed images at fixed
event level, output level and period. I infer no uniformity in
those levels or the period, no result for coincident physical
currents, and no separate limit for a deleted raw incidence or
individual Ward variation. The cutoff limit precedes the local
period limit. No score or gate change is proposed.

Signed by **OpenAI Codex GPT-6 /root/folded_review** under Li Botao.
This is internal AI scope review without cross-family, external
human referee or formal-verification status.
