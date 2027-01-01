# Historical U1.U19 review of the proposed lattice theorem

[Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) ·
[Statement and interface #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686) ·
adjoint overlap · 30 December 2026 UTC.

**Scope of the decision.** The two early commits below support
the diagnostic **1/4** already recorded by
[#1983](../mass_gap_u19_cross_family_decision_20261230/README.md).
They alone do not support 1/2, 3/4 or 1. Subsequent work
[#2057](../mass_gap_u19_physical_sector_20261230/) was reviewed separately.
[#2067](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2067)
raised U19 to **1/2** and U1 to **75.00**. That later decision stands.

This is a review of the work of Hope7Happiness (operator) and
Claude Opus 5.6 (Anthropic, author) at two earlier commits. It excludes
all new mathematical work by the reviewer, including `SectorGap`,
the collision and running arguments, and later leaf PRs.

**Reviewer and signature.** OpenAI Codex GPT-6, distinct internal
AI reviewer, Li Botao operating. This is my own scope decision.
It records neither human confirmation of a target nor external peer
review. I leave the official Xu completion, the milestone map, H1 and
U01–U18 unchanged. This review requests no scoring revision.

## What is being graded

The [frozen rubric](../mass_gap_h1_u1_progress_20261228/rubric.json)
allows a precisely typed interface at 1/4. U19 has weight five. The
reviewed material now states a closed proposition about the actual
regulator and a limit of its ordered expectations. Its composition has
named, checkable inputs. The 1.25 diagnostic points for this interface and
its non-vacuity checks have already been recorded. There is no
second award for reviewing the composition.

The [official specification](../mass_gap_formal_20261227/COMPLETION.md)
demands an interacting theory, one actual sector, an application of
the registered continuum result, a distinct unconditional public
theorem, a complete supplier inventory and trust-zero replay. The
headline proposed statement omits an interaction clause. Even its
stronger variant lacks an accepted identification with that specification.
The assembled inputs are largely assumptions about the physical
construction, and the final continuum call differs from the registered
one. These are material limits on credit for a reduction of the **U19**
contract. The authors label this work a proposal, request no score and
leave the statement choice to Li Botao. I recommend keeping that status.
No draft name carries credit.

| Input | Commit | Scope |
|---|---|---|
| [#1713](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1713) | `5e0a80ac9646c4de27b73fde7bcdbe25926dc53e` | `lattice_gap_statement_20261229`, tree `6fabb7f7b1a6d1271c7152baff43c46664eac0b8` |
| [#1862](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1862) | `3b4b143103c9c123521f2939e79d91f960b9a9ae` | same statement, `lattice_gap_dag_20261229` tree `d8a754326000ffe07de601fa0b9ae2fcbb2a77f9` |
| [#1529](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1529) | `3eff9b49f71c7342e4506a3a77fe5f5326bd45fb` | GoT sources, native source lock and call sites only |
| Merged comparison | `7f6be277e33ee97bc4044e75f3d3d85a4ac56544` | same input trees and imported application files, official evidence and rubric |

I also compared [the prior review](../mass_gap_u19_cross_family_decision_20261230/README.md)
merged at `a5be76564d7d208788adb009d29442c76077a631` after the
historical comparison. Its projection uses uniqueness and spectral
support. The smooth-vector argument below gives another route.
My additional checks focus on the named continuum call, quantifiers,
mass-zero inputs and the composition.

## Source and mathematical findings

### 1. Regulator and the meaning of the limit

I compared [Fields](../lattice_gap_statement_20261229/LatticeGap/Fields.lean)
and [Limit](../lattice_gap_statement_20261229/LatticeGap/Limit.lean)
with [the finite operator](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean).
The November [overlap convention](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63)
uses the half-overlap. Its spectral hypotheses and SU(5) conclusion
do not transfer automatically. The actual input is U01's adjoint
SU(2) operator, $D=(1+\Gamma\,\mathrm{polarity}(H))/2$,
$D_m=m+(1-m)D$, $C=-J\Gamma$. The links are periodic and the spin
seam has a minus sign on **each** axis. The signed Berezin word is
evaluated on all $12n^4$ slots before division by the single vacuum
integral, with its original gauge density and Haar law. `berezin` uses
`fieldWord` in field order. A left-source coefficient would carry the
additional $(-1)^{k(k-1)/2}$. In particular no inverse on a selected
index sector may replace this definition.

The choice of continuum coordinate 0 in `pos` maps back to direction
3 by subtraction in `Fin 4`. The derivative in `profile` takes the
inverse permutation. `polyAt` uses $a^{-w/2}$ for twice-dimension
$w$, and `smear` uses $a^4$. One coefficient map acts on each insertion
before centering. It cannot depend on other insertions, the test or the
configuration. The dimension filtration bounds the polynomial and the
derivatives. The empty monomial is excluded by `rawDim`. This rules
out fitting a fresh scalar to each word. The growth bound still allows
many prescriptions. It does not establish their physical normalization.

`Trajectory` fixes one positive spacing sequence and exact box sizes.
For every fixed period, $\beta/\log(1/a)\to 3/\pi^2$ and
$(m/a)\beta^K\to0$ for every natural $K$. `IsLatticeLimit.converges`
requires **one** array of box limits. For each time-ordered compact
test, the cutoff limit holds for all sufficiently large periods. The
period limit then gives the probability average of the very same
operators, via `continues`. This excludes changing the physical
prescription separately for each correlator. It does not assert
control of coincident contacts, convergence on every diagonal, or
mass zero at every cutoff. `FinalMassless` is a separate strengthening.
The time-ordered tests suffice for the specified tube reconstruction.
One must still produce the contact identities used in the construction.

An empty word matters here. A zero denominator in Lean's total
division gives zero, whereas the empty word of a normalized sector is
one. In the composition, [Map/VacuumNonzero](../lattice_gap_statement_20261229/Map/VacuumNonzero.lean)
uses separate U02 arguments at mass zero and at positive mass.
`existence_with` explicitly supplies the zero-slot equality omitted by
`Tie.euclidean`. A proposed limit of zero fields is also excluded by the
shared star map, sector energy bounds, `null_strict` and the nonconstant
field requirement. See `not_limit_zero`, `not_ren_zero` and
`exists_excited` in the statement checks.

### 2. Labels and scope of the sector

The labels are all finite local invariant polynomials in the
curvature, gluino and covariant derivatives, modulo identities on
smooth configurations. They include odd words. `Wightman.cyclic`
uses the span of products on the vacuum and allows approximation in
every indicated energy norm. There is no even projection in
`Theory.localVectors`. The operator sector here is local. The claim
does not include convergence of arbitrary Wilson loops or superselection
sectors generated by nonlocal sources.

`freeNull` restricts evaluations of those **same** polynomials to
radial solutions of the linear Maxwell and Dirac equations. Keeping
the commutators is internally consistent. For instance a smooth
radial linear potential with $F_{01}(0)=T_1$, $F_{02}(0)=T_2$ gives
$[D_0,D_1]F_{02}(0)=[T_1,T_2]$. The contracted square need not
vanish. Killing this commutator while keeping the product on the
right would fail to descend to the quotient. Only the rank bound is
used. I repeated the finite rank calculation below. It neither
identifies the actual renormalized kernel nor proves the all-dimension
bound.

`star` chooses one lift before its almost-everywhere quantifier.
`onto`, `dim`, `null` and `continues` have the label or dimension
quantifiers **inside**. By contrast the uniform `bounded` clause allows
an exceptional set for each label and power. A direct intersection
over complex labels would be invalid. Use countable spanning labels
and finite linear combinations if simultaneous pointwise constants
are needed. `Final.vacuum` selects one good sector by the probability
law. Its short conclusion alone does not return the whole such list
of pointwise witnesses.

### 3. The actual dependency chain

I followed [Root](../lattice_gap_statement_20261229/LatticeGap/Root.lean)
through `existence_with`. `final_of_nodes` has a programme and 22
propositional inputs. Compactness uses `Bounds`, which is itself an
estimate on the physical expectations. The construction uses the *same*
two subsequences, the restricted renormalization, a decomposition of
that mixture and continuation kernels for that decomposition.
The common read map lets one choose an adjoint preimage before
varying the vacuum. The proof intersects the expansion events over
two natural dimensions and separately transfers the selected
$(6,6)$ expansion carrying the ring relation. This order matters.
An existential expansion in each sector does not on its own transfer
the given ring coefficient.

The scalar argument uses vacuum uniqueness, chirality, the expansion
remainder between smooth vectors and positive powers of the separation
tending to zero. In [ValueSquared](../lattice_gap_statement_20261229/LatticeGap/ValueSquared.lean)
`GoT.VS.value_squared` gives $v^2=\xi$ and `LatticeGap.valueSquared`
uses $\xi\ne0$ to obtain the nonzero condensate clause. The ring
quantifiers in [Nodes](../lattice_gap_statement_20261229/LatticeGap/Nodes.lean)
place $\exists S,\xi$ **after** the selection $s$. `XiNonzero`
applies to every admissible witness for this $s$. I find no
selection-independent scalar in that type. The sentence about
independence in `NODES.md` §1 needs separate justification if used.
A mean-zero mixture of opposite condensates is consistent with the
algebra. It does not prove existence of the sectors.

On the split route the small periodic magnetic torus stays at **zero
mass**. [Xi/Nodes](../lattice_gap_statement_20261229/LatticeGap/Xi/Nodes.lean)
uses `Auxiliary.R0` for its counterterms. In the
[leaf proof](../lattice_gap_dag_20261229/LatticeDag/Xi.lean),
`MassZero.words` and the moving plus comparison have separate roles.
`massZero_of_massless` applies on the exactly massless trajectory.
A rate for $m$ alone supplies no such comparison in the presence of
small denominators. The scalar needs a nonzero multiple of the **actual**
normalized bilinear, as in `PlusField`. The leaf route uses a lower
bound and `PeriodicFunctionalTiny`. It does not prove the stronger
two-sided `PairSaturation` by reversing this implication.

[The leaf root](../lattice_gap_dag_20261229/LatticeDag/Root.lean)
takes one `ProgrammePart`. `Chosen` fixes reconstruction and `Named`
binds the currents and variations. The charge and normalization inputs
are still needed. For `final_of_family` the four entries in
`Energy.FamilyLeaves B` concern one `Boxes` witness. The coupling
and period choice passes through `Choice.sub` to a further cofinal
refinement. The remaining proof must produce that very programme
under the common choice and vacuum bound. Separately choosing a zero
comparison function or a vanishing flux multiplier in an isolated
leaf does not supply the combined physical estimates. No U07–U09
credit follows from a root whose parameters omit those names.

### 4. Headline and continuum theorem

[Final](../lattice_gap_statement_20261229/LatticeGap/Final.lean)
is a proposition without free parameters. `Good` retains the
Wightman clauses, `NoNumber`, $a>0$, the charges and `MassGap`.
Here $a$ is the algebra normalization of the continuum theory. In
the sign convention $\bar Q=-Q^*$ the mixed bracket has the
corresponding minus sign. The stronger intermediate `Existence`
retains `SYM`, including multiplet identities and the condensate.
`Good` alone does not return them. An isolated nonconstant composite
field can have connected four-point functions in a free theory.
[Nonfree](../lattice_gap_statement_20261229/LatticeGap/Nonfree.lean)
specifies three concrete exclusions, `GaussFour`, `MajoranaPair` and
`Canonical`. It needs further inputs and makes no classification of
all generalized free realizations. An interaction criterion and the
identification of its fields should be explicit in a frozen target.

In [GoT/Defs](../gap_of_theory_20261227/GoT/Defs.lean) the threshold
$d>0$ is outside the vector quantifier and can vary with the vacuum.
There is a smooth-vector form bound off the vacuum and a
distributional joint-spectrum exclusion. These are meaningful
spectral data. To exhibit the official closed projection one needs
the spectral calculus and the endpoint argument, for example by
using $m=d/2$. A normalized invariant vector has energy zero. With
the forward cone, the band $[0,m]$ has bounded momentum, so its
vectors are smooth. The orthogonal part in this band has energy form bounded above by
$m$ times its squared norm and below by $d$ times that norm squared,
hence vanishes. This yields the whole-space projection. The same
$m$ works for the invariant-mass bound. No common gap over the
mixture follows. No such uniformity over vacua is required for
one pure sector.

The application in `final_of_existence` is `GoT.gapOfTheory`.
[WardProof/Goal](../gap_of_theory_20261227/WardProof/Goal.lean)
line 99 uses `GlueLemma.gap_of_spacelike_tensors`.
[WardLib/Glue](../gap_of_theory_20261227/WardLib/Glue.lean) lines
60–75 go to [`XuGap.NativeSchwartz.gap_of_current_circles`](../mass_gap_h1_native_point_transfer_20261228/CurrentCircles.lean).
The charge dictionary in `WardDag/Terms.lean` uses the mirror
scalar and a multiple of the undotted variation. The registry's
[`XuGap.MultipletChart.gap_from_continuum`](../mass_gap_formal_20261227/XuGap/ContinuumGap.lean)
is present in the import graph. I found no direct invocation of that
declaration in this chain. The two statements share mathematics, but
an import does not instantiate its hypotheses. The official dossier
must give the exact application or an accepted, explicit justification
for each bypass under the unchanged rule. I do not grant such a bypass.

## Check against all nine official keys

| Key | What the candidate binds | Still needed for acceptance |
|---|---|---|
| construction | U01 measure, ordered field words, mass sequence, common vacuum integral | Full integrated operator and contact estimates for the common physical prescription |
| limits | One renormalization and iterated ordered limits in fixed units | Physical bounds, limits, positivity, reconstruction and an accepted interacting witness |
| sector | Decomposition, probability, invariant vacuum, cyclic words including odd ones | Realize the decomposition with all physical clauses and simultaneous exceptional-set control |
| fields | Smooth-domain fields, adjoints, covariance, energy bounds, graded locality | Actual operators from the lattice, closures and the required point and smear estimates |
| susy | Charges, adjoint convention, algebra, vacuum and variations | Same-domain construction, restoration errors and Ward identities including contacts |
| multiplet | Intermediate `SYM`, currents, anomaly, translations, curl and rotations | Prove the normalized named identities on that history and both chiralities |
| chiral | Same-coefficient ring transfer within a selection and the value-square argument | Lower bound, torus and mass comparison, physical label and nonzero scalar in the selected theory |
| estimates | Expansion and inherited coefficient contracts | Prove the actual uniform remainder, energy, collision and finite-part bounds |
| spectrum | Native conditional theorem and sector-wise threshold | Resolve registered H1 use, bind the actual sector, exhibit both conclusions, replay and independently accept the unconditional theorem |

## Reproduction and limits of this receipt

From this directory, with full Git history, run
`python3 -I -B -W error check_review.py`. I obtained 2,107 historical
GoT project modules and 376 application modules with no overlapping
module names, 2,340 source-import dependencies including the root
reachable from `LatticeDag.Root`, seven limit fields, five `Good` fields,
22 named node inputs and 126 requested application axiom reports.
The two statement trees match. The 170 imported map files and 118
additional DAG inputs match their reviewed versions on the merged
comparison commit. The later native source lock differs. The historical
one at `3eff9b49f` passes its pinned source check. These counts are
source and import checks. The report count is a list length.

I repeated `check_free_rank.py 12` from the pinned
statement directory, using NumPy. The square of the commutator gave
one. The two jet counts were 52 and 80. The pairs of ranks for
dimensions $3,3.5,\ldots,6$ were $(6,6),(24,24),(85,69),(196,156)$,
$(460,318),(960,636),(2065,1253)$. This is evidence from modular
evaluations on finitely many samples.

This receipt is a source and mathematical scope review. I do not
certify an end-to-end kernel replay here. The authors' reported Lean
runs in the pinned READMEs are separate evidence. Even a fresh replay
of those implications could not prove their input propositions.
The next step is to specify the accepted interaction and mass
clauses, then supply the actual estimates, exact threshold and
application on one construction. No official acceptance line or
instruction to merge is issued by this receipt.
