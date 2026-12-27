# Independent review of the gauge equation on measured sources

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Gauge (1)–(7)](overlap_equation_gauge_dec27.md)
under the stated hypotheses**, working-tree blob
**232e958729f7372077482b5c6c944956b7b68348**.
I checked its 23 local pins against main
**3d8c32204ee840a776acbda52310da3ed6335503** and
[Force](overlap_equation_probes_dec27.md)
**2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**,
[Cells](overlap_equation_cells_dec27.md)
**af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**,
[Hits](overlap_equation_hits_dec27.md)
**aaa6602a288cf37a07038f4ee8e9718a9e2f71b0** and
[Surface](overlap_equation_surface_dec27.md)
**dec8a4358d5bcbaa4e84778b59b14ddf8fda793e**.
The November PDF blob is
**693327be07b624cd7c98344da10f6c6bab533fbb**.
I reviewed the four inputs, contributed the discarded-face
tag in Force and requested the translation and normalization
clarifications in Surface.

Keep the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center, zero angle, positive exponent, orientation,
all saturations and one vacuum denominator.

## Conditional reduction

For the part without direct incidences apply
[Block (2)](overlap_microscopic_marks_block_dec26.md)
with the centering in Hits (5). The combined equation
subtraction cancels the full equation self form.
The elementary half form and $\widehat Z$ depend on $W$
by orthogonality on the smaller cell. At each fixed
remaining endpoint [Retained (7)](overlap_joint_schedule_variation_dec26.md)
gives the three powers in (2),
$$
          5/2,\qquad 5/2+5/2=5,\qquad 3/2+5/2=4
$$
up to the stated losses.

At near roots retain the entire centered output.
The two chain sums through a varied link pay the
differentiated trace even when neither endpoint
is fixed. Force §2 permits the numerical restriction
on roots in both tails. Retained (1) with bounded
coordinate count and the fixed operator cost of
[Products (12)](overlap_schedule_products_dec26.md)
give the first term of (3).

At far roots act on the full output with the actual
retained stencils first, as in [Hybrid §4](overlap_original_current_hybrid_dec27.md).
A mixed output pairing deletes a slot and reads its
coefficient in the same column. All nonzero microscopic
ends and all arguments of the column still lie in the
enlarged support of its retained row. This includes
the masks. Terms without slots retain their gauge
stencils or are numerical. The scalar changes use no
extra link arguments.

By Products (11) all pulled-back stencil reads fit
the prescribed separation at sufficiently large $t$.
For the margin in [Reflection §5](overlap_schedule_reflection_dec26.md)
use $b_{l+1}\le 2b_l$ and $L_{l+1}\ge3$, so
$$
 (8L_{l+1}-1)b_l-8b_{l+1}\ge7b_l\ge2 .
$$
Use [Buffer §2](overlap_gram_buffer_dec25.md) on the
union of these reads, with one draw on overlaps.
Integrating unused probability kernels leaves a
coefficient independent of either varied link.
The remaining read products also avoid these links.
The test and any endpoint multipliers use only the
permitted arguments. There is no open output left
requiring a conditional density across the root.
The polynomial count of [Distance §2](overlap_physical_current_deletions_dec26.md)
is sufficient on this part.

## Deletions and the surface

For charge $c$ retain the entire component $Y^{[-c]}$
by [Words (5)](overlap_occupied_words_dec24.md).
Apply [Deletions (4)](overlap_composite_contacts_dec25.md)
to the full row on that component. For positions
$r<s$ in the word, deleting $s$ then $r$ gives
$(-1)^{r+s-2}$. The reverse order changes both the
deletion sign and the sign of $B_{lm}$. This cancels
the half in (4), including on different factors.
The cubic in operator order carries $-g^2/4$.
Changing the length by two changes the field-order
phase by $-1$, giving the positive cubic of the equation.
The trace and displaced one-letter terms have the
respective signs of Current (9a).

A differentiated chain must read the varied link.
Its length bounds the larger of the two endpoint
distances up to fixed factors and an additive constant,
hence half their sum with the same qualification.
The block estimate in Distance §§3–4 then implies
the displayed exponential after (4).
Every deletion has a distant endpoint. The resulting
$e^{-c'y^3/2}$ pays all inverse powers of the mesh
including those for undoing (2).

The mask term has the sign of Surface (1) on failure
and the opposite sign on success. For plus output
the velocity has charge $-1$. With $Y^{[-1]}$ its
expectation vanishes pointwise by charge modulo four.
With $Y^{[1]}$ Surface §3 applies to the reduced
coefficient at the same far roots. The ordinary
replacement cancels there in $R$. Reflection exchanges
the charges. Only the whole restored ordinary row
uses the small signed marginal of Surface §4.

## Removing the measured graph

For availability and interval replacements truncate
first on every root and retain the centered output.
[Source §2](overlap_coincident_marks_source_dec26.md)
allows separate window exclusions, with the same
remaining marginal. Each unused single adjoint entry
averages to zero. For the other configurations the
deletions and cycles of Cells (4) give (5). The only
exceptions with $m>0$ have no output hits and are
one deletion or one two-cycle. For one path the
forward interval replacements of Cells §3 leave
power $5/2-1/4-3/2=3/4$. For two paths the boundary
strip leaves $5-3-3/2=1/2$.

After the common Haar rotation the two remaining
suffixes give the singlet with divisor three.
[Graph §3](overlap_microscopic_marks_graph_dec26.md)
applies to this singlet and the full sum of $R$
at once. The fixed choice of endpoint positions is
numerical. The corner connectors and elementary
forms act on the removed Haar image. The surviving
read set has only polynomial length in $y$.
Consequently (3) now gives power $5-4-1/2=1/2$
before losses. At $m=0$ the same graph removal
leaves no measured or elementary bond or endpoint.
The separated retained reads already have their
buffers. Thus $n_0=0$ in (3).

By [Rows §1](overlap_complete_breaking_dec26.md)
the force sum enters with positive sign and the
overlap breaking with negative sign. Cells §3
suppresses the direct linear incidences. Hits (3)
in its exact-shift form leaves $-\nu(\sigma\mathcal Q)$
in the equation. Project the original letters before
shifting. Rearrangement gives both remaining lines
of (1). The rates follow since
$S_N^{2-\epsilon}/(y^{1/5}\log y)\to0$.
For the whole equation there is no surface error.

I checked 5,460 ordered operator identities by exact
four-mode exterior matrices through spectator length
five, including repetitions. I also checked 158,692
deletion, cycle and output-count cases through $m=24$.
The result is at fixed $t,d$ with the specified
separation. It does not cover a general observation
of the conditional history crossing the insertion.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
