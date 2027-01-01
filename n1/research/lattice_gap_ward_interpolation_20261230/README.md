# A common linear combination of S and T from relative Ward tests

This is a reduction of two fixed premises of [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686),
group 6, for the original adjoint overlap regulator. It concerns the separated
Ward identity in the E11 / U1.U12 work of [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
The [claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8236666399)
and the [reply about representatives](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8236701885)
give its scope. The [open list for the index root](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2da5c1c51cb4f81e8c350528488136a45413349e/n1/research/lattice_gap_open_20261230/README.md#L13-L21)
still includes `WardBesideHalf` in group 6 and lists the
[variation bound `NameDims.δ`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2da5c1c51cb4f81e8c350528488136a45413349e/n1/research/lattice_gap_open_20261230/README.md#L192)
as a condition on the names.

The [E11 entry](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c6ef42e004d3ab0d632724a3c6b106969bd4adca/n1/milestones/ledger.json#L54316-L54318)
already records separated divergence for the adjoint overlap route.
Here the question is how to choose one *raw label map* for the plateau
action with the required filtration shift across all selections.
The [U12 row](../mass_gap_h1_u1_progress_20261228/SCORE.md#L83) still
requires the full defect on the prescribed sources, a local physical
field and anomaly binding in Lean and the U04, U06 and U11 inputs.
This result does not discharge those requirements.
The operator is @studynumber, assisted by OpenAI Codex (GPT-6).
Independent review is pending.

**Main result.** [`relative_iff`](WardInterpolation/Relative.lean) tests
whether a single nonzero coefficient pair for the S and T currents can
work for every selection, weight and spin, with a common filtered variation.
A question fixes one input generator, a weight, a spin and a small block
of ordered probes. It suffices to fit **every pair of questions** to each
positive relative tolerance. Both the coefficient pair shared by the two
questions and the responses may change with the questions and the tolerance.
We measure the two errors relative to the larger coefficient magnitude.
This prevents a spurious fit by making both coefficients small.

The [coefficient comparison](WardInterpolation/Canonical.lean) identifies
the input rows of #2670 with the component convention of #2334.
The [fixed-current comparison](#relation-to-the-fixed-current-theorem)
explains the overlap with #2387 and when its commuting representatives
can be used.

**For a fixed current,** [Half.lean](WardInterpolation/Half.lean) proves
`ward_iff`. At each input weight, one can test a spanning set. For each input
one needs simultaneous approximation on **every** block of at most $r+1$
paired probes, with $r$ the joint rank of the allowed readings at the next
weight. Blocks may mix selections. Equivalently there is a common raw linear
variation giving exactly `Ordered.WardBesideHalf` with the shift required in
`Action.NameDims.δ`. The original leaf statements stay unchanged.

[Reduction.lean](WardInterpolation/Reduction.lean) gives a more concrete
criterion. With parity covariance of the ordered renormalization and odd
undotted currents, the first nontrivial layer needs six inputs, 24 possible
output coefficients, **at most 25 probes per block**, and no scalar.
`install_reduced` returns the two original types and `Construct.MirrorList`
given the other stated conditions on the names. No test estimates for an
interacting trajectory are assumed to have been established here.

For a linear combination of two current columns, [Candidates.lean](WardInterpolation/Candidates.lean)
allows one unknown complex coefficient. Fit every pair of small blocks
together at every precision. Then a single coefficient works everywhere.
The [two-column theorem](WardInterpolation/TwoColumns.lean) applies this
to the S and T construction in #2334. The [coefficient comparison](WardInterpolation/Canonical.lean)
identifies those two columns with the physical input rows of #2670.

| Doubled input weight | What is required |
|---|---|
| $k\le 5$ | Nothing. The label space vanishes. |
| $k=6$ | Six spin pairs, at most 31 paired probes without a parity assumption. With the stated parity conditions use `Trials`, at most 25 probes. |
| $k\ge 7$ | A spanning family at $k$ and every paired block of size at most $1+\operatorname{rank} A(D_{k+1})$. |

The bounds refer to the size of each block. The set of blocks can be infinite.
The common label and its coefficients are chosen before taking the two lattice
limits. There is no assertion that a particular block is sufficient.

## Source and conventions

Unless a later pin for #2334 or #2670 is given, source paths are relative to `n1/research/` at
[`c6ef42e004d3ab0d632724a3c6b106969bd4adca`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c6ef42e004d3ab0d632724a3c6b106969bd4adca/n1/research).
[sources.json](sources.json) fixes the Lean inputs by file digest, with
one-based inclusive line numbers for excerpts.

* [Schedule symmetry](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md),
  lines 58–73, 80–107 and 427–442, defines the null space and states
  Theorem 1 and the approximation (16). [Fields in all dimensions](../overlap_adjoint_20261205/overlap_fields_all_dimensions_dec25.md),
  lines 102–114, gives the first graded dimensions.
* [Fields.lean](../lattice_gap_statement_20261229/LatticeGap/Fields.lean),
  lines 25–161, uses ordered free words, the quotient by evaluation on every
  smooth field, and doubled weights. Put $D_k=$ `Label.dim k`. The filtration
  keeps total derivatives and uses no field equation.
* [Ward.lean](../lattice_gap_dag_20261229/LatticeDag/Split/Ward.lean),
  lines 37–50, defines `Plateau`, `flux` and `FluxIsVariation`.
  [WardHalf.lean](../lattice_gap_dag_20261229/LatticeDag/Split/WardHalf.lean)
  line 34 and [Scale.lean](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/Scale.lean)
  lines 79–83 are the targets. [List.lean](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/List.lean)
  lines 33 and 65–75 fix the reflected partner.
* The [earlier receiver](../native_referee_source_packet116_20261230/PR2133-actual-original-common-fixed-WardBesideHalf-OuterDecayHalf-VariationDescends-ChargesAct-dec30.md)
  and the [physical source ledger](../native_referee_source_packet120_20261230/PR2133-actual-original-StressWard-WardBesideHalf-finite-current-marked-generation-source-ledger-dec30.md)
  discuss a common section and the analytic inputs. We keep the two ordered
  limits without importing any analytic estimate as an axiom.
* [OriginalFilteredComplement](../native_referee_source_packet115_20261230/OriginalFilteredComplement.lean)
  gives internal coordinates for an exhaustive filtration. Here
  `filtered_section` splits a specified observation kernel at all
  levels, with no exhaustion hypothesis on that lemma. The related
  [finite selection in #2220](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1d40637eae59d7d3a92616d439b9d4f8e45623dd/n1/research/overlap_vacuum_test_rank_20261231/VfsSelect.lean)
  detects a reference null space after reconstruction. The extra probe
  here checks an inhomogeneous target that may be outside the image.
* The [#2190 erratum at `2dffce01c194714fef045d11a7bb3150af93e8c1`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2dffce01c194714fef045d11a7bb3150af93e8c1/n1/research/referee_source_errata_20261230/U12-original-three-current-normal-vs-plateau-derivative-erratum-dec30.md)
  distinguishes $v_{\rm phys}=v_0+b/2$ from the normal coefficient. Our flux
  uses the plateau definition. We extract no local contact coefficient.

## Relation to the fixed-current theorem

While this work was in progress, [#2387](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2387) supplied a fixed-current
[family criterion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd93c0942d8c8d4af1f711bd68fee8541ff2ae08/n1/research/mass_gap_u05_free_fields_20261231/Shells.lean#L98-L114) and its
[derivative-compatible extension](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd93c0942d8c8d4af1f711bd68fee8541ff2ae08/n1/research/mass_gap_u05_free_fields_20261231/Tests.lean#L87-L126).
In particular, patching a finite family, comparing two empty readings
to fix a scalar and retaining that scalar times the full spectator
are already present there. Its
[dimension-plus-one argument and example](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd93c0942d8c8d4af1f711bd68fee8541ff2ae08/n1/research/mass_gap_u05_free_fields_20261231/panels.md#L56-L84)
also apply without a lower bound on the interacting rank.

The questions differ in three respects.

* There the response to an origin is chosen once per family **before**
  the quantifiers in `Tiny`. Here the response may be refitted at each
  tolerance on the raw arrays. In particular the coefficients need not
  stay bounded. The block closure proof below justifies the exchange.
* There the bound uses the dimension of the label space. Here it uses
  the rank of the joint observation map. A kernel can lower that bound.
  We use arbitrary spanning inputs and all ordered spectators. The
  equivalence for the two premises here requires no `Compatible`
  hypothesis. We do not reduce the spectators to derivative generators.
* Here the two current coefficients can also be unknown. The tests
  couple different inputs at possibly different weights and spins.
  Neither an independent current on each selection nor a separate
  coefficient on each question would suffice.

**Consequence with the hypotheses of #2387 (written proof).** Fix
the same programme and assume the splitting `Splits q` and the coefficient
compatibility required by `FieldBasis.ward_test`. For a fixed list $n$,
`Realizes` here is then equivalent to
[`FieldBasis.testsHalf q`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd93c0942d8c8d4af1f711bd68fee8541ff2ae08/n1/research/mass_gap_u05_free_fields_20261231/Tests.lean#L167-L169)
on that list and renormalization. Indeed each undotted component of a
witness acts with [overhead one](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd93c0942d8c8d4af1f711bd68fee8541ff2ae08/n1/research/mass_gap_u05_free_fields_20261231/Extension.lean#L37-L38)
and has the required flux, hence gives the tests by `acts.tests`.
Conversely, apply `testsFor.build` for each spin and assemble the two
maps. Our `shift_pair` gives the barred shift. Their installation is
literally [`installPair`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd93c0942d8c8d4af1f711bd68fee8541ff2ae08/n1/research/mass_gap_u05_free_fields_20261231/Tests.lean#L145-L156),
so the new representatives can be chosen to commute with every
derivative on both sides by `bar_comm`. They may differ from the
ones constructed by the filtered section here. This applies in
particular after choosing one common current by the two-column test.
The comparison uses the published theorems of #2387 on paper. Its
source package is outside this replay.

## Statement on actual arrays

Fix a `Programme` $P$, a renormalization $R'$ of **the same** $P.\mathrm{tr}$,
and a list of names $n$. The two currents are $J_\mu=n.J\,\mu\,\alpha$,
one at a time. Selections are precisely `Selection P.R`. All arrays below
use the AP expectation of the project on $P.\mathrm{tr}$, with its original
mass and boundary conditions. There is no extra restriction on the mass
inside the trajectory type. Ordering is applied within each insertion
before subtraction of its ordered mean.

A probe $p=(s,g,F,l)$ contains a selection, two tests and an ordered word.
`Plateau g F (tests l)` requires compact separated tests, $F=1$ near the
support of $g$, and the support of $F$ disjoint from the spectators.
Choose once a reference $F_0(g)$ for the empty spectator whenever one
exists. Every admissible $p$ provides its existence. At the selected
indices $(s.p(i),s.c(N))$ write $\omega$ for `corrAO R'` and put

$$
 A_p y=\omega(y(g)\,l),\qquad W_p=\omega(l),\qquad
 B_p x=\sum_\mu\omega(J_\mu(\partial_\mu F)\,x(g)\,l).
$$

Let $H_p x$ be the same flux with $F_0(g)$ and the empty word. It depends
only on $s,g,x$ for this current. A statement holds on the tail if for
all sufficiently large $i$ it holds for all sufficiently large $N$, where
the second cutoff may depend on $i$. This is exactly the filter of `Tiny`.

For $x\in D_k$ and a finite block $S$, `TestOn` requires

$$
 \forall\epsilon>0\ \exists y\in D_{k+1}\ \forall p\in S\ \exists c_p\in\mathbb C
 \quad\text{on the tail}\quad
 \begin{cases}
 |H_p x-c_p|<\epsilon,\\
 |B_p x-(A_p y+c_p W_p)|<\epsilon .
 \end{cases}
$$

The tolerance, block and input can influence $y$. The cutoffs and the
scalar can depend on the probe. At the end there is **one** linear map
$d_\alpha$ on raw labels for every $\alpha$, independent of selection,
weight, test, plateau and spectator. Its scalar is independent of $F,l$.
The barred map is $\rho d_\alpha \rho\,\mathrm{lpar}$ with
$\rho=\mathrm{lrefl}(0-1)$. All other fields of the name list are fixed.

## Proof of the equivalence

1. **An exact fit on a finite block.** Take the algebraic quotient of all
   arrays by those tending to zero on the ordered tail. Write $[u]$ for a
   class. For fixed $S$ use the finite-dimensional column domain
   $D_{k+1}\times\mathbb C^S$. Its linear image $U$ in vector-valued
   classes uses the columns $(c_p,A_p y+c_p W_p)_p$. The target is
   $b=(H_p x,B_p x)_p$. Approximation implies $[b]\in U$ as follows.

   Map bounded arrays into the same quotient by $T$. Its kernel is closed
   in sup norm by the triangle inequality on a tail. Consequently
   $T^{-1}(U)$ is closed. In fact, modulo $\ker T$ its image injects into
   $U$, so it is a finite-dimensional subspace of a normed quotient. For
   each $\eta>0$ clip an error smaller than $\eta/2$ on a tail by setting
   it to zero wherever the bound fails. This gives a bounded array $e$
   with $\|e\|_\infty<\eta$ and $[b]-Te\in U$. Fix one such $e_0$. All
   differences $e_0-e$ are in $T^{-1}(U)$ and approximate $e_0$, so
   $Te_0\in U$ and $[b]\in U$. This proves `block_closure` and `exact_test`.
   The argument needs no boundedness of individual columns, spectators
   or fitting coefficients.

2. **Vacuum term.** Constants inject into classes since the filter is
   nontrivial. Extend their inverse linearly to a functional $\lambda$
   on all classes. Set $c=\lambda[H_p x]$ and define
   $a(y)_p=(0,[A_p y])$ and
   $b(x)_p=([H_p x]-[c],[B_p x]-c[W_p])$.
   In every exact fit $[H_p x]$ is a constant class, so the extension
   has no effect on the result. The scalar is shared across all $F,l$
   with the same $s,g$. Multiplication here is by a fixed complex scalar.
   Replacing it by the varying array $H_p x$ could amplify a vanishing
   error against an unbounded spectator. For instance take $H=1/(N+1)$,
   $W=N+1$, $B=1$ and zero insertion. Then $B-HW=0$, but the only
   possible constant is zero and the second error stays equal to one.

3. **Patching.** Put $U=a(D_{k+1})$ and $r=\dim U$. Select at most $r$
   probes separating $U$, each time cutting down a nonzero common kernel
   by a coordinate that is nonzero on it. A fit on these probes is unique
   *in $U$*. For each other probe fit the enlarged block, which has size
   at most $r+1$. It agrees in $U$ with the first fit and hence gives the
   desired reading everywhere. This includes rank zero. If fitting fails,
   `tail_obstruction` gives one block and a fixed positive tolerance for
   which every proposed label has a probe rejecting every scalar frequently
   on the tail. The bad probe can depend on the label.

   The extra probe is necessary in general. Read the $r$ coordinates of
   a vector and their sum. Ask for zero in each coordinate and one for the
   sum. Omitting any one reading makes this possible. All readings together
   are inconsistent, even to arbitrary precision. This is the example
   also given in #2387. `sharp` proves the arbitrary-tolerance statement
   in Lean for every rank, including zero. No optimality for a particular
   current is claimed.

4. **Representatives.** Linearity extends membership $b(x)\in a(D_{k+1})$
   from generators to each level. With $K=\ker a$, extend a complement of
   $K\cap D_k$ in $D_k$ to one at the next level. The union $W$ is disjoint
   from $K$ and maps onto every filtered image at its own level. A linear
   left inverse to $a|_W$ gives a single section $j$ there, extended linearly
   off the image. Then $d_\alpha=j b_\alpha$ raises the weight by at most
   one in doubled units. The same section works across all currents.
   Reflection and parity preserve the filtration, giving the required
   shift of the barred map as well.

5. **Original leaf and converse.** In [Ordered.lean](WardInterpolation/Ordered.lean),
   linearity in the required two slots follows from the original integrable
   word theorem, expectation linearity and ordered field linearity. No word
   is permuted. For the reverse implication use the reference plateau and
   the exact identities $\omega(y(g))=0$, $\omega([])=1$ on each lattice.
   This recovers the first bound from `FluxIsVariation`. Its defining
   equation gives the second. With no admissible plateau the corresponding
   universal statement is vacuous.

### Null labels and limiting estimates

For any set of probes $T$ let $N_T$ consist of labels whose insertions
tend to zero at each of those probes. Two solutions on all probes give the
same output modulo every $N_T$. A solution descends on the input quotient
by $N_T$ exactly when the corrected flux vanishes there on $N_T$.
[Classes.lean](WardInterpolation/Classes.lean) proves this equivalence
and constructs the filtered map on classes under that condition. Taking
all probes or only one selection gives different kernels in general.
Identifying these with a specific continuum null space needs the corresponding
limit and separation results. In particular, equality in this tail quotient
does not give equality at a fixed period. See also the [#2339 correction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4dfebd93dbebbd4869258ce18f46451c1dcfffc5/n1/research/native_referee_source_packet211_20261231/actual-WordInputs-LatticeLimit-join-independent-audit.md#L5).
The further hypotheses of the upstream
`descends_of_half` remain in force when using that theorem.

[Limits.lean](WardInterpolation/Limits.lean) also treats ordinary limits.
Suppose the anchor, flux, spectator and each allowed insertion have their
indicated individual limits. The iterated formulation with eventual inner
convergence suffices. On every small block it now suffices to approximate
the *limiting centred* flux to arbitrary accuracy by the same $y$ on that
block. Strict inequalities persist on a tail, so the raw test applies.
The resulting exact fit gives equality of limits by uniqueness.
For example, an estimate of the form (16) with a common representative and
errors $C_p M_{0,q}^{-9/10}\to0$ suffices on any fixed finite block.
One must verify the same representative across the selections on that
block. Separate estimates with incompatible representatives do not imply it.
For instance, take two abstract probes assigned to distinct selections,
with $A_p y=y$, $W_p=1$, $H_p x=0$ and respectively $B_p x=0,x$, all
constant arrays. At $x=1$ the two singleton fits take $y=0,1$ respectively.
A joint fit at tolerance $1/4$ would force both $|y|<1/2$ and
$|1-y|<1/2$. This illustrates the quantifier obstruction in the array
problem and makes no claim that these data arise in the lattice theory.

## The first nonzero level

[Spanning.lean](WardInterpolation/Spanning.lean) and
[Readout.lean](WardInterpolation/Readout.lean) prove the explicit isomorphism

$$
 D_6 \oplus \mathbb C^{\{(\rho,\sigma,\alpha):\rho<\sigma\}}
 \longrightarrow D_7,\qquad
 (u,c)\longmapsto u+\sum_{\rho<\sigma,\alpha}c_{\rho\sigma\alpha}
     \sum_{a=0}^2 [F^a_{\rho\sigma}\psi^a_\alpha].
$$

Here brackets mean the **classical** quotient. The six-dimensional
$D_6$ and its spin-pair basis are [MassLift.Six](../mass_gap_d01_residual_plus_transfer_20261230/Six.lean).
The 24 candidate polynomials and their invariance are the existing
[weight-seven-halves dictionary](../post100_actual_physical_source38_20261230/B7/weight-seven-halves/LatticeGap/FilledWeightSevenHalvesDictionary.lean).
The new steps are exhaustiveness, independent readout and the resulting
test bounds.

* Apply the existing sum of twelve colour rotations. On an invariant it
  acts by 12. A singleton vanishes under the four half-turn terms
  (identity included). Three letters already cost at least nine. On a
  pair, unequal colours vanish and equal colours give four times the sum
  over the common colour. The only possible pairs through seven are two
  undifferentiated gluinos or one curvature and one gluino. Smooth
  evaluation puts the curvature in the scalar algebra and makes it
  antisymmetric in its two directions. Thus the displayed list spans.
* To read one coefficient choose a real two-form $B$ supported in the
  selected oriented coordinate plane in colour zero, with entries
  $+1,-1$. Take $A_\nu(x)=\frac12\sum_\mu x_\mu B_{\mu\nu}$. Use one
  exterior generator $\theta$ as the constant gluino in the chosen spin
  component in each colour and zero in the other spin components. The potential is radial,
  the second derivatives vanish and the constant spinor solves the free
  Dirac equation. At zero the curvature is $B$. Each old bilinear is zero
  since $\theta^2=0$. Exactly the selected mixed label evaluates to
  $\theta$. Applying the left inverse of the exterior inclusion reads
  that coefficient. Subtracting all 24 leaves the original $D_6$ term.
  This gives $\dim D_7=30$, hence the first bound 31. These tests of
  classical labels supply no interacting rank assumption.

[OddWindow.lean](WardInterpolation/OddWindow.lean) shows the old labels
are even and the 24 new ones exactly span the odd part. Assume
`∀ V, fam R' (lpar V) = fpar (fam R' V)` and
`∀ μ α, lpar (n.J μ α) = -n.J μ α`. These are concrete additional
conditions only for the sharper statement. For a dictionary current
$n.J\,\mu\,\alpha=m(z_{\mu\alpha})$, oddness follows from `mix_odd`.
Conversely, `odd_exact` puts every odd component of $D_7$ in that form.
The coefficients of a distinguished physical current are still to be fixed.
By
[PairedWords.orderWord_parity](../mass_gap_u05_paired_words_20261230/OrderParity.lean)
and the monomial action of [OneMap.obsPar](../lattice_gap_dag_20261229/LatticeDag/SameLimit.lean),
ordering commutes with parity on every polynomial. The AP mean is preserved
under parity, hence so are the centered ordered products after expectation
when all labels are twisted simultaneously.

Here is the full low-weight test in the notation above. Write $x_a$ for
a spin pair, $u_q$ for one of the 24 mixed labels and $m(z)=\sum_q z_q u_q$.
[Trials](WardInterpolation/Reduction.lean) asks, for each undotted component,

$$
 \forall a\ \forall S,\ |S|\le 25 \implies
 \forall\epsilon>0\ \exists z\in\mathbb C^{24}\quad
 \forall p\in S\quad
 |B_p x_a-A_p m(z)|<\epsilon\quad\text{on the tail}.
$$

The same $z$ must fit the whole block. Different blocks or tolerances
can use different $z$. The reduction to this test uses all admissible
blocks, including the ones with parity-twisted spectators.

For even input $x$, twisting only the spectator therefore negates the flux.
The empty spectator is fixed, so its flux is **zero on every lattice**.
Twisting the spectator of an insertion amounts to replacing $y$ by
$\mathrm{lpar}(y)$. Consequently any global fit can be projected to
$(y-\mathrm{lpar}(y))/2$ without changing its readings. This lies in the
24-dimensional space. Conversely, fitting arbitrary blocks of size at most
25 in that space suffices by the same rank argument. The result applies
to arbitrary mixed spectators. It gives no vanishing claim for a general
odd input or for the full `OuterDecayHalf` leaf.

## Choosing one coefficient of the current

Suppose the raw list varies with $z\in\mathbb C$ and its undotted
current is $J+zK$. The same $z$ is used for all vector and spin
components. [Candidates.lean](WardInterpolation/Candidates.lean)
proves `line_ward_iff`. To decide existence of **some** $z$ and a
variation with the two required properties, use the following test.

A question $q$ fixes a spin $\alpha$, a weight $k$, an input $x\in G_k$
and one block $S$ at the rank-plus-one bound. For every two questions
$q,r$, including equal ones, require

$$
 \forall\epsilon>0\ \exists z\in\mathbb C,\quad
 \exists v_q,v_r\quad
 \|b_q+z h_q-L_qv_q\|<\epsilon,\qquad
 \|b_r+z h_r-L_rv_r\|<\epsilon
 \quad\text{on the tail}.
$$

Here $b_q$ and $h_q$ are the two arrays $(H,B)$ for $J$ and $K$
respectively. The linear map $L_q$ sends a label and the scalars in
that question to the columns $(c_p,A_p y+c_p W_p)_{p\in S}$. Use the
maximum norm, which imposes exactly the two inequalities above at
each probe (`testOn_iff_norm`). In particular $v_q,v_r$ are independent,
even if the questions use different weights. Neither $z$ nor the two
vectors have any prescribed bound. Only the size of each block is
bounded. This statement uses the general paired tests.

**Proof.** Linearity in the first slot gives `shell_affine` with the
current to the left of the insertion. For any one pair of questions,
apply block closure to the linear map

$$
 (z,v,w)\longmapsto (L_qv-z h_q,L_rw-z h_r)
$$

with target $(b_q,b_r)$. Thus some $z$ works at *all* precisions for
this pair. For a single question the feasible set is the inverse image
of the subspace of column classes under the affine line $[b_q]+z[h_q]$.
If two different parameters work, subtraction and division by their
difference show that $[h_q]$ and then $[b_q]$ lie in the subspace.
Hence the whole line works. If zero fails for some question, its
diagonal pair supplies a solution and the preceding argument makes
it unique. Pairing that question with any other one shows the same
parameter works everywhere. Otherwise choose zero. This is
[Affine.lean](WardInterpolation/Affine.lean). Apply `ward_iff` at the
common parameter. The converse uses its tests with that one parameter.

In particular failure admits a witness of two questions and one
positive tolerance that defeats every parameter. This conclusion
would fail with singleton questions only. For scalar arrays and zero
output space take the residuals $z$ and $1-z$.

### The two columns on the lattice

[TwoColumns.lean](WardInterpolation/TwoColumns.lean) applies the
criterion to the public representatives of [#2334](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2334).
This part adds a second source pin,
[`4dfebd93dbebbd4869258ce18f46451c1dcfffc5`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/4dfebd93dbebbd4869258ce18f46451c1dcfffc5/n1/research/overlap_lattice_symmetries_20261231/LatticeSymm).
The 102 original Lean inputs are identical at the two pins. Five
additional files at the second pin supply the declarations below.

* [Antiperiodic Ward](../overlap_adjoint_20261205/overlap_antiperiodic_ward_dec25.md),
  lines 32–44, specifies the two colour contractions.
  [Clover current](../overlap_adjoint_20261205/overlap_clover_current_dec23.md),
  lines 11–33, fixes the plane counting. We use exactly the label
  formulas of `LatticeSymm`. We do not put the physical powers of the
  lattice spacing or the coupling into those classical coordinates.
* `Pair.lean`, lines 18–30, pairs curvature followed by the gluino.
  `Action.lean`, lines 16–19, and `Currents.lean`, lines 18–38, give

$$
 S_\nu = \frac12\sum_{a,b}\gamma_a\gamma_b\gamma_\nu\,P_{ab},
 \qquad T_\nu=\sum_b\gamma_b\,P_{\nu b},
 \qquad (P_{ab})_i=\sum_c[F^c_{ab}\psi_i^c].
$$

* `Names.lean`, lines 20–25 and 39–41, gives
  $C(s,t)_{\mu\alpha}=(s S_{\mu-1}+t T_{\mu-1})_{\mathrm{upper}(\alpha)}$,
  with `upper` from `Clifford.lean`, lines 37–38. The shift is in
  $\mathrm{Fin}\,4$. We use `names s t n` as given, including its
  mirroring of the other names, before installing the variations.

The parity action on $P_{ab}$ negates its single gluino. Thus every
pair belongs to the odd output space, which is stable under the
matrix contractions and the two sums. The 24 smooth classical
readings recover each component exactly (`current_recovered`).
`current_anchor_zero` then gives zero reference flux for every
weight-six input under parity covariance of the **ordered** map $R'$.

**Coefficient test.** Put $J=C(1,0)$ and $K=C(0,1)$. In
`two_columns_iff` choose **one** of the two affine families
$J+zK$ or $K+zJ$ before applying the two-question test. The test holds
for at least one family if and only if there exists $(s,t)\ne(0,0)$
for which `names s t n` admits the common Ward variation and shift.
Indeed `line_ward_iff` treats each family. In the reverse direction,
scaling a current by $c$ scales the flux, variation and vacuum scalar
by $c$. The mirrored partner has the conjugate scale and the correct
filtration shift. Divide by $s$ if nonzero, otherwise by $t$. The
disjunction is outside the universal quantifiers on questions.
The [relative test](#a-scale-independent-test-with-no-preferred-coefficient)
below removes this prior choice.

Two facts from the same public pin clarify the scope. In
`Generators.lean`, lines 30–34, `parity_of_turn` supplies the parity
hypothesis from a lifted quarter turn on $M=\mathrm{fam}(R')$.
The independence in `Independent.lean`, lines 29–46, concerns the free
readings. These two facts are background only. Neither is used in this
replay. A nonzero coefficient pair need not give a visible or correctly
normalized current on the interacting trajectory.

### Checking the physical coefficient rows

The later [original S and T rows](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3c4721e4797237b52edd1aa2023fb0da88a9753e/n1/research/dot_original_current_flux_relative_energy_source_20261231/ActualOriginalSTCurrentCanonicalVector.lean#L14-L24)
from #2670 give a direct way to write the two tests. Here the third pin is
[`3c4721e4797237b52edd1aa2023fb0da88a9753e`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3c4721e4797237b52edd1aa2023fb0da88a9753e/n1/research).
The input to the chronological inverse is `originalSTReading`.
For $u=(s,t)$, $\nu=\mu-1$ and $i=\mathrm{upper}(\alpha)$,
[Canonical.lean](WardInterpolation/Canonical.lean) proves

$$
 \mathrm{read}_q(C(s,t)_{\mu\alpha})
    =\mathrm{originalSTReading}(u,\nu,i)_q,\qquad
 m(\mathrm{originalSTReading}(u,\nu,i))=C(s,t)_{\mu\alpha}.
$$

**Proof.** Let $q=(\rho,\sigma,j)$ with $\rho<\sigma$.
For an increasing plane the dictionary and the ordered pair give the
same raw word. Reversal changes the sign in the classical quotient by
`flip_curvature`, including zero for a repeated direction. Thus for
any spin matrix $M$ the reading of $(M P_{ab})_i$ is

$$
 M_{ij}\bigl(\mathbf{1}_{(a,b)=(\rho,\sigma)}
             -\mathbf{1}_{(a,b)=(\sigma,\rho)}\bigr).
$$

The two terms in the ordered double sum for $S$ give
$((\gamma_\rho\gamma_\sigma-\gamma_\sigma\gamma_\rho)\gamma_\nu)_{ij}/2$.
This uses the order of multiplication from `LatticeSymm.act_mul`
(`Action.lean`, lines 21–24) and exactly
[`gammaBivector`](../mass_gap_u01_finite_input_20261228/ActualMicroscopicRowsU01.lean#L49-L50).
For $T$ one gets $(\gamma_\sigma)_{ij}$ if $\nu=\rho$,
$-(\gamma_\rho)_{ij}$ if $\nu=\sigma$ and zero otherwise.
These are `originalSVector` and `originalTVector` component by component.
Linearity gives the first equality (`read_ST`). Reconstruction on the odd
subspace gives the second (`fromReading_eq`). Substitution in
`two_columns_iff` gives `original_columns_iff`, with the two tests built
directly from the physical input rows for $(1,0)$ and $(0,1)$.

This comparison ends at the input rows. It gives no equation-channel
selection of $u$, identification of `originalSelectedST` after transport,
choice of engineering scales or bound on a physical two-point function.
The full marked evolution and the normalization of the selected field
still need the [additional inputs of #2670, §§2–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3c4721e4797237b52edd1aa2023fb0da88a9753e/n1/research/dot_original_current_flux_relative_energy_source_20261231/PR2651-original-actual-current-equation-channel-selection-and-native-ST-binding-dec31.md#L11-L25).

## A scale-independent test with no preferred coefficient

The two affine families above give a convenient proof. A measurement
need not decide in advance which coefficient will be nonzero.
[Relative.lean](WardInterpolation/Relative.lean) gives a single criterion,
`relative_iff`, using the input rows of #2670 directly. Keep the same
arbitrary spanning families $G_k$ and the general paired questions.

For each question $q$ write $D_q(u)$ for the two arrays $(H,B)$ made
with the mixed label of `originalSTReading` at $u=(s,t)$. This includes
the shift of the vector and spin indices just proved. Write $L_q$ for
the insertion and scalar columns as before. Set
$\|u\|=\max(|s|,|t|)$. For **every two questions** $q,r$, including
equal ones, require

$$
 \forall\epsilon>0\quad\exists u\in\mathbb C^2\setminus\{0\}
 \quad\exists v_q,v_r\quad
 \begin{cases}
 \|D_q(u)-L_qv_q\|<\epsilon\|u\|,\\
 \|D_r(u)-L_rv_r\|<\epsilon\|u\|
 \end{cases}
 \quad\text{on the tail}.
$$

The pair $u$ may change with $q,r,\epsilon$. This is equivalent to
existence of **one** nonzero pair and a filtered variation realizing the
undotted Ward identity on all selections. The normalization in this
inequality only removes the freedom to rescale all fitting data. For
example, with no adjustable insertions and constant scalar residuals
$s,t$, every absolute tolerance admits a sufficiently small nonzero
pair. The relative test rejects this pair of questions already at
$\epsilon=1$.

**Proof.** By `errorAt_iff`, $D_q(u)=s b_q+t h_q$ for the S and T
arrays. For each question put

$$
 U_q=\{(s,t):s[b_q]+t[h_q]\in\operatorname{im}[L_q]\}
 \subset\mathbb C^2 .
$$

This is a subspace. Membership is equivalent to fitting at every
positive tolerance for that fixed pair, by `mem_allowed` and block
closure. It is possible that a single question allows no nonzero pair.

Fix $q,r$. Divide $u,v_q,v_r$ by a coefficient of maximal modulus.
This is legal because $u\ne 0$. The tolerance becomes $\epsilon$ in
both rows. Either the first affine family fits at every precision or
it fails at some $\eta>0$. In the second case test at
$\min(\eta,\epsilon)$. The second family must then fit at precision
$\epsilon$. Thus one chart works at all precisions for this pair of
questions, even though the chart could initially change. The two-block
closure proof (`freeze_pair`) now gives a nonzero element of
$U_q\cap U_r$.

If every $U_q$ is the plane, take $(1,0)$. Otherwise a proper $U_q$
has dimension one by its diagonal test. Its intersection with every
$U_r$ is nonzero, so the line is contained in every $U_r$.
This is `common_direction`. The fixed-current criterion applied to the
common vector gives the required variation (`fixed_direction_iff`).
Conversely such a vector works at each positive tolerance
$\epsilon\|u\|$. This proves the equivalence.

In particular, **failure has a witness of at most two questions and one
positive relative tolerance**. Equivalently the space of feasible
coefficient pairs is zero, a single line or the entire plane. If it
is a line, one proper question already determines its direction.
Nothing in this argument chooses which of these cases holds for the
physical trajectory, or fixes a physical scale on a feasible line.

## Review and remaining work

See [REPLAY.md](REPLAY.md) for the pinned commands, scope and Lean results.
For an independent check, inspect in particular the order of the quantifiers
in `Relative` and `Trials`, the passage to a common direction, the
multiplication by the spectator after extracting the constant, and both
directions of `reduced_iff` at the submitted head.

The missing physical step is the actual simultaneous approximation on the
specified original trajectory and all required blocks. The choice of physical
current and its normalization, the other name data, local contacts and mixing,
the common interacting limit and the mass gap remain separate obligations.
No result here changes a score, a milestone or a root theorem.
