# The transported-cell comparison on the physical two-point family

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input a2f5e495](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a2f5e495fa70bd728daa44368b9b78a4747fb44e).

Use [Cell means](overlap_cell_inverse_dec29.md),
[Moments](overlap_cell_moments_dec29.md) and
[Sharp](overlap_cell_sharp_dec29.md). Retain the full assumptions
of [Physical §§1–4](overlap_window_physical_dec28.md),
[Diagonal §§1–4](overlap_window_diagonal_dec28.md) and
[Hierarchy §§1–5](../mass_gap_d01_growing_rank_spatial_tests_20261229/hierarchy.md).
These include the indicated estimates of
[November §§7–16 and 118–120](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
Take the same massless four-axis antiperiodic adjoint half-overlap,
the same fitted bare parameters on the selected periods,
the same thermal divisor, orientation, clover masks and blocking
noises. In particular $c/a_N$ is still the physical window
variable. The auxiliary cell means are used only to test the
source comparison on this law.

## 1. Claim and comparison

For the delayed physical family of Physical §2, on a common
selection of Diagonal §§2–3, fix a selected period $d$.
For each fixed $b>0$ subdivide $0\le c<a_N b$ independently
in any chosen ordinary row positions $I$. Either endpoint
convention is allowed at the upper end. Use the full ordered
coefficient of [the scope test §C](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-independent-pr1571-clause-map-frozen-scope-decision-dec29.md)
with these row restrictions. Denote it by $W^B_{I,C}$ for the
original rows, with $C$ specifying one cell of each partition.
It includes the remaining unmodified output and the prescribed
physical sublist expansion. For $W^T_{I,C}$ there are two
estimates.

1. Replace exactly the selected low arguments by
   **one common row rule** $T_M$ of Cell means (5).
   Keep all other arguments with their original cuts or
   original uncut prescription. This also works with
   any subset of the selected low arguments changed.
2. To compare the full list simultaneously use Sharp (3)
   on any or all propagating arguments. On every selected
   low argument this is eventually the very same $T_M$ as
   in item 1. Outside the low interval this version permits
   independent sharp restrictions even on the remaining
   ordinary rows. On uncut arguments the three fixed parts
   are summed. The retained output can always stay original.

In both cases, for the unit physical tests of Diagonal §4,
$$
 \boxed{\displaystyle
   \lim_{N\to\infty}
   \sup_{\substack{\mathrm{unit\ tests}\\\mathrm{disjoint\ partitions}}}
       \left[\sum_{\substack{C\\\mathrm{cell\ tuples}}}
        \|W^B_{I,C}-W^T_{I,C}\|\right]=0 .}                         \tag{1}
$$
The same bound holds for a bounded joint reading of these cells
chosen on the draw. The conclusion is on **comparison error**.
The signed grouped physical low reading still has the limit of
Diagonal (3). Nothing requires that limit to vanish.

## 2. Contact and operator calculations at fixed levels

Use $l<t\le s$ as in Diagonal §1, with $s$ in the final constant
interval. Start with the finite elementary list of
[Cuts §1](overlap_window_contacts_dec28.md).
A propagating row is an actual measured ordinary row or a
bounded substitution through $B_{t,s}$ of retained rows of
$B_{s,N}$. Both comparisons are linear in the row at fixed
history. In particular substitution of the true coefficients
through level $s$ commutes with the comparison. Neither
comparison is a fit to the field being tested.

Keep the following operations in their original source order.

* On the centered coefficient, Sharp (1) applies before
  contracting the output indices. It also gives the bound
  $P_N a^{-5m}$ with no small factor for the variation of
  either centered list of length $m$, by the same coordinate
  argument without a difference. The constant at fixed
  $s,d$ can depend on $m$. In this calculation $a=a_N$.
* In the raw convention take out the ordinary unit contacts
  by the exterior exponential. On two cut positions the
  identity $E_c C^{-1}E_{c'}^T=\mathbf1_{c=c'}E_c C^{-1}$
  of Cuts §1 retains just the matched height. Here $C^{-1}$
  denotes the original charge matrix inverse. Each such
  contact costs at most $aP_N$ in absolute summed norm by
  orthogonality. The difference when one of its arguments
  changes costs at most $4^{-r}aP_N$ by Cell means (6) or
  Sharp (3), summing the three intervals separately.
  This includes contacts with an output argument, which
  remove the corresponding index in the remaining coefficient.
  At zero the cell comparison is exact. The original
  zero-contact wedge cancellation against the compulsory
  top is left in the complete form. A separately retained
  nonspectral contact instead has zero change.
* Other required high or grouped-low **pair** assignments
  are taken exactly by Cuts (1)–(3). For the latter expand
  only the removed high entries on the affected pairs.
  Each absolute high sum is bounded by $C_{b,H}P_N$
  by Edges (3)–(4) in [Edges](overlap_window_edges_dec28.md).
  Each difference on such an entry in case 2 costs
  $C_{b,H}4^{-r}P_N$ by the same orthogonal estimate on
  the three intervals. In case 1 an incident changed
  position is confined to the low interval, where the
  small row bound also holds. Contractions of two incident
  masks multiply them at the same height. The remaining
  centered coefficient always stays entire. This is the
  row version of (1), without an assertion about absolute
  sums of arbitrary separate low Wick matchings.
* Keep the equation matrix, its correction, the mixed
  incidence $F_{\rm eq}C^{-1}B^T$, common connectors, fine
  subtraction and independent births specified by
  [Contacts (1), §§2–3](overlap_joint_schedule_contacts_dec26.md).
  No spectral projector is inserted into these terms.
  In particular a slot already used by an equation contact
  is absent from the ordinary sublist. It receives no
  repeated cell sum. Equivalently perform the spectral
  marking on each actual ordinary sublist *after*
  extracting the contact. Its incident coefficients are
  exactly those of the original history, also when using
  the alternative whole incident subtraction. At these
  fixed levels every such coefficient has a pointwise
  polynomial bound as in Contacts §2 and Cuts §2.
  One can keep the full alternating action or bound its
  entries in the fixed finite output space. Here the error
  has a factor $4^{-r}$ with $r=(1+N)^2$ before taking
  polynomial costs. In particular this argument does not
  estimate a surviving uncut physical word by separating
  its divergent contacts.

Telescope each finite product. A difference on the remaining
centered list has Sharp (1). A difference on a contact or high
entry supplies $4^{-r}$ against the power bound on that list.
If no position remains there use $[P]\le C$. Thus the entire
error is smaller than every fixed power of $a$ at this stage.
It suffices to take arbitrary partitions since the height
estimate of Sharp was already before marginalization.
Finitely many chirality choices, seam signs, changes of
exterior order and all subsets of the output cost only
fixed factors. The coarse mean calculation applies to
each actual microscopic argument, including the unblocked
rays and the shrinking measurements. It does not identify
them with delayed local polynomials.

For the physical operators expand the actual ordered
stencils and all sublists of Physical §3 as in Cuts §3.
Retain the fixed reference matrices, multiple increments,
derivatives, coincident Taylor terms and scalar subtractions
of [Products (3)–(5), (8), (12)](overlap_schedule_products_dec26.md).
The maximum number of legs and the sums of absolute coefficient
costs are bounded at each fixed $t,s$ by those estimates.
A repeated row subject to two different masks has two labels
throughout. An elementary pairing already built into a stencil
is a prescribed contact. The scalar of
[Translations (5)](overlap_schedule_translations_dec26.md)
is taken from the **uncut** microscopic logarithm on the
same physical list. Its coefficient bounds in §3 apply
to every complementary sublist. This also handles the
linear changes on diagonal jets and derivative labels of
Physical §3. All these operations preserve the error estimate.
No estimate uniform in the number of stencils at $t=N$ is used.

## 3. Simultaneous selection and tests

In Diagonal §2 keep all earlier requirements. At a fixed
plateau index $J$ require the elementary estimates above
for the same finite set of levels, degree bounds, periods,
geometry bounds and graphs. Include all fixed output
coordinates, and use $1/J\le b\le J$ on the low positions
being subdivided. Demand $aJ\le1/(8M)$ and that the
elementary errors with their finite sums be at most $1/J$.
At this point $s,J,d$ and the maximal roster are fixed.
By Sharp and Moments §3 these are lower bounds on a
single candidate depth in the same recurring residue.
The choice of $M$ can be shared over this finite set.
No new equation for the bare parameters is imposed.
One may further require the additional read radii of
Cell means §4 to be at most $1/J$.

After this choice use the uncut selection of
[Fixed limit §§1–2](overlap_joint_schedule_limits_dec26.md).
For each fixed $l,t,d$ apply the bounded physical coefficient
costs just described. This gives (1) for that fixed start.
At the stage $j$ of Diagonal §3 keep its $t_j$ above the
first $j$ observations and references. Increase the onset
$N_j$ until the fixed-$t_j$ errors of (1) on these classes
are at most $1/j$ on the whole remaining selected sequence.
Use the same $t(N)=t_j$ on $N_j\le N<N_{j+1}$ for every
sublist, including the physical sublist by itself.

For a fixed graph take the absolute coordinate budgets and
the tree norms of Diagonal §4. Unit estimates here are on
whole row sums with their declared masks. Apply truncation
and telescoping to their completions. Independent choices
inside a counting sum require the corresponding absolute
coordinate budget. For joint smooth tests use the same
product charts, signs and orders as Diagonal §4. With
$q$ continuous positions and its product order $m$,
the profile Fourier coefficient of frequency
$n\in\mathbb Z^{4q}$ costs at most a constant times
$(1+|n|)^{-(m+4)q-2}$ times that seminorm. Its product
test costs at most $C(1+|n|)^{mq}$. The resulting series
in $(1+|n|)^{-4q-2}$ is summable including the contact
derivatives, so (1) holds in the stated unit classes.

## 4. Limits and boundary of the claim

Use the high estimate of Moments §4 or Cuts (4) with the
unmodified complementary word. The signed uncut limit is
the one of Fixed limit. The unweighted sharp error (1)
and Diagonal (3) give for the two grouped readings
$$
  \lim_{b\downarrow0}\lim_{N\to\infty}\omega^{\rm low}_{d,N}(b)=\omega_d,
  \qquad
  \lim_{b\downarrow0}\lim_{N\to\infty}\omega^{\rm high}_{d,N}(b)=0 .
$$
Here $\omega_d$ denotes that original fixed-period limit.
The same limits hold for the comparison with (3) of Sharp.
Apply the selected period limit of
[Volume (2)–(4)](overlap_joint_schedule_volume_dec26.md)
in the original order. Equation (1) compares two source
readings on the very same cutoff, before gauge integration.
It provides no absolute bound tending to zero for the
common low mass, no partitionwise continuum law of the
individual low heights, and no conclusion about a
Hamiltonian mass gap.

The comparison in §1 is an alternative to using the sampled
row itself under sharp masks. It needs no separation or
nonresonance premise. For the *particular* sampled map
in [Interval §1](overlap_window_interval_dec28.md), the
unweighted two-height estimate beside arbitrary other low
positions is not derived here. Nor do we deduce representation
independence for a bare microscopic insertion of each composite
or a volume-first limit. The applicability of this alternative
to the frozen [D01.2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a2f5e495fa70bd728daa44368b9b78a4747fb44e/n1/milestones/catalog.md#d012) is
a scope question separate from the calculations. No grade
or criterion is changed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
