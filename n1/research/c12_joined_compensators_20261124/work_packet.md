# Work packet: joining strong compact collars

**Task:** `C12-joined-compensators`, [Issue 46](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/46),
continuing the construction task in Issue 27.

**Human operator:** Li Botao (`lbotao399-stack`).
**AI system:** ChatGPT, GPT-6 Astra Pro, with separately attributed author
and review subagents. These are AI reviews, not human refereeing or
machine-checked proofs.

**Regulator:** Wilson gauge action with one adjoint Majorana field,
the inherited finite volume and boundary prescription, the complete
retained/source algebra, and the exact blocking normalization.
This packet does not concern a physical mass-gap proof.

**Scientific input:** `4afe352b91ec4deee2944fc347680fc0d9c4bc6d`,
the inspected locality continuation of PR 45. PR 45 was merged into
the canonical PR 8 branch during this work. The integration base is
recorded in the resulting Git commit; the scientific input remains
the immutable revision above.

**Branch:** `work/c12-joined-compensators-20261124`.
**Research scope:** `n1/research/c12_joined_compensators_20261124/`.
The task registration, signed history and partial-evidence references
are integration changes outside that scope. Other contributors' proof
files and claims are preserved.

## Existing acceptance and the first obstruction

C12 requires a quantitative complement estimate weighted by every
needed source coefficient, spatial combinatorics and scale accumulation
in the joint norm, and retention of rough/topological configurations.
C13 additionally requires complete operator extraction and running
coefficient/remainder bounds after gauge integration. Neither full
criterion is weakened in this task.

The input already bounds a complete strong fermionic collar and
simultaneous analytic bad weights. It also gives a weighted contraction
for a genuinely product reference. The actual bosonic reference is
correlated; two strong Majorana collars do not factor; smooth weights
are not idempotent. These are the first specific joining obstructions.

The target is to prove exact joining identities and quantitative
connected estimates at their actual scope, then identify the first
remaining term in the physical measure. A bound under an assumed
complete local envelope is recorded as conditional until that envelope
is derived for the full physical factors.

## Input proofs and conventions

- `stage40_locality_20261124/compensator/complete_strong_source_bound.md`:
  all twelve Majorana coordinates per site, the inherited `h`, `Lambda`,
  complete shifted fields and every source/contact coefficient.
- `stage40_locality_20261124/review/all_compact_curvature_gap.md`:
  the corrected all-compact reference `L_j`, its actual finite-support
  inverse atoms and its exactly opposite quadratic compensator.
- `stage40_locality_20261124/background/zero_centered_compact_support.md`:
  the original correlated `H_0` in local compact coordinates, its real
  coarse domain and the inherited constants `c,alpha`.
- `stage40_locality_20261124/background/analytic_soft_partition.md`:
  the exact analytic weights, twelve local coarse coordinates, positive
  radii, simultaneous moment bound and explicit non-idempotence error.
- `stage40_followup_20261124/extraction/global_compact_interaction_algebra.md`:
  the original physical Gaussian identity, coefficient Gram control,
  source family and scalar normalization factors.

No new physical normalization is used. Auxiliary replica labels,
finite covariance comparison matrices and tree indices are defined
where used. The covariance metric used for a density comparison must
not replace the physical quadratic stability coefficient.

## Research and review allocation

| Component | AI author | Separate AI review |
|---|---|---|
| Exact binary labels and exterior sums | Coordinating agent | Literature-audit agent |
| Analytic good-weight damping | Literature-audit agent | Construction-audit agent |
| Complete strong fermion cumulants | Spectral-research agent | Literature-audit agent |
| Correlated Gaussian density and connected estimates | Construction-audit agent | Literature-audit and spectral-research agents |
| Soft-weight Gaussian corollaries | Proposal: literature-audit agent; proof: construction-audit agent | Spectral-research agent |
| Integration, evidence and invariant status checks | Coordinating agent | Scope review plus mechanical invariant comparison |

The reviewer who proposes or authors a lemma does not independently
review that lemma. The signed review identifies the exact final files
and the corrections made before acceptance of the bounded results.

## Negative controls retained

1. A non-idempotent good weight leaves a nonzero gated-expansion error.
2. Conditional independent labels can have nonzero marginal covariance.
3. Two full strong Majorana collars have a nonfactorizing scalar moment.
4. A singular physical Majorana scalar moment can have a nonzero fully
   saturated source coefficient; no inverse physical Pfaffian is used.
5. Complete correlated Gaussian cell factors need not factor.
6. Simultaneous rare-label moments alone do not prove spatial clustering.

## Delivery and remaining mathematical work

Deliver the complete proofs, executable exact finite controls, their
receipts, a separately attributed scope review and immutable GitHub
evidence. The replay record states the actual commands and environment.
Finite tests are not used to prove volume-uniform analytic estimates.

After these estimates, the remaining target is the actual joint
analytic connected logarithm: verify local envelopes for every strong
physical factor; retain the changing gauge density and all genuine
background attachments; bound the exact reference-Pfaffian ratio and
later-depth scalar compensators; close spatial and scale sums in the
unchanged joint norm. Conditional and fixed-real-law theorems do not
silently supply those hypotheses.

C12 and C13 retain their existing partial status. This packet requests
no point increase, no criterion revision and no construction or
continuum completion claim.
