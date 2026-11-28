# Map1.5 isolated implementation design

Human operator: Li Botao. Implementer: ChatGPT, GPT-6 Astra Pro,
`/root/actual_admissibility_4050`. Task `cliff40-15`, Issue149.
Input commit `a539cdbd386742764ec36ba1e963eb8bededdca7`, complete
tree `b35ef6f10718326a06236506beaf14146032525e`.

The scientific work and this accounting implementation are separate
roles. Distinct implementation/preservation reviewer:
`/root/physical_sign_4050`. The scope auditor authored the exact
criterion proposal; its separate criterion review and real publication
pins are supplied by the coordinator.

## Present state

`baseline/` preserves the input files. `baseline_manifest.json` records
their bytes and hashes. Every one of the210 milestone files was
present in and matched the complete input tree before editing. The
candidate adds the complete original milestone tree at
`n1/milestones/history/map_1_4_0/`, with its own complete manifest.
All earlier maps and historical accepted revision/update records remain.

`candidate/` is an isolated pending map1.5 implementation. Its exact
score is still `2021/50=40.42`, with86 atoms and the new supplier
open. It has no fabricated proof anchor. Both prior0.01 awards and
the complete0.08 admissibility remainder stay intact. Only the two
open sign weights change from0.05 to0.04. The new0.02 supplier can
be completed only by the actual published proof and reviews.

The canonical `susy-live` tree has not been edited.

## Code and generated files

The two managers support map1.5 without changing historical map
products. The new-proof anchor carries its actual completed atom,
and the complete credited baseline is retained. Both validators reject
repeat credit for the prior baseline or the new supplier. The ledger
validator also checks the accepted anchor's exact atomic weight and
zero accounting-only increment.

The old map1.4 regression test changes only its default input path to
the complete frozen map1.4 fixture. All original expectations remain.
Seven new tests address map1.5 preservation, all64 leaf subsets,
native separation, exact rational credit and anchor/replay rejection.
Synthetic in-memory accounting fixtures borrow real existing pins;
they neither assert science nor create prospective evidence.

The workflow retains its original gates and adds the new map1.5
test. README, catalog, assessment and the full criterion document
are generated from the candidate ledger. The revision/workflow
documents append the approved subdivision and its unchanged scope.

## Actual-pin application interfaces

The application script is
`candidate/n1/milestones/apply_current_supplier_refinement.py`.
Its CLI requires a real `--proof-commit` and at least one
`--publication-binding`; it rejects placeholders and blob mismatches.

Each binding is a JSON object with these fields:

- `repository`: the actual repository name;
- `commit`: the actual full publication SHA;
- `tree`: the complete GitHub tree object, including `sha`,
  `truncated:false`, and its complete `tree` entries;
- `files`: declared evidence entries with `role`, repository `path`,
  explicit `local_path`, exact `sha256`, `kind`, `scope`, and optional
  `sections`.

The real source-tree receipt and local reviewed bytes must agree for
every file. Required science roles are `proof`, `analytic_review`,
`scope_review`, `criterion`, and `criterion_review`. A finalized
`--accepted` application additionally requires the actually published
`implementation_review`. Multiple binding files may refer to separate
real commits. The supplied criterion JSON must match the published
criterion artifact.

Ledger phase, after real publication:

```text
python -I -B n1/milestones/apply_current_supplier_refinement.py
  --repository-root PATH_TO_CANDIDATE
  --proof-commit ACTUAL_PUBLISHED_PROOF_COMMIT
  --publication-binding ACTUAL_SCIENCE_TREE_BINDING.json
  --publication-binding ACTUAL_IMPLEMENTATION_REVIEW_BINDING.json
  --proposal ACTUAL_PUBLISHED_CRITERION.json
  --accepted
```

The uppercase words above are explanatory command arguments, never
stored commit values. The script starts from the frozen map1.4
ledger, applies the exact criterion, appends real evidence and one
`1/50` mathematical update, and invokes the milestone manager to
render and check. It preserves the entire old evidence/history prefix.
The exact bound candidate total is `1011/25=40.44`, accounting delta0.

A later actual accounting commit must contain the newly generated
assessment before coordination can cite it. Until then, coordination
keeps its real prior source. The pending binding state is an explicit
separate JSON receipt outside canonical coordination metadata.

Coordination phase, after that real accounting publication:

```text
python -I -B n1/milestones/apply_current_supplier_refinement.py
  --repository-root PATH_TO_CANDIDATE
  --proof-commit ACTUAL_PUBLISHED_PROOF_COMMIT
  --publication-binding ACTUAL_ACCOUNTING_TREE_BINDING.json
  --assessment-commit ACTUAL_PUBLISHED_ACCOUNTING_COMMIT
```

The accounting binding needs one `assessment` role for
`n1/milestones/assessment.json`. The script compares its actual
published blob against the generated local bytes, copies those bytes
exactly to coordination, preserves the previous project/PR refresh
history, and runs the coordination renderer and checker. The task
registry and human ownership are unchanged.

## Check scope and preserved failure

The current required18 coordination tests and7 map1.4 tests passed
before and after manager changes. The7 new map1.5 tests pass.
The candidate milestone renderer/checker passes at pending40.42;
the coordination checker still validates its actual prior assessment.
Final40.44 application validation waits for the real publication pins.

The previously absent legacy fractional-assessment test was retrieved
from the exact input tree without changing its bytes. It has one
pre-existing caption expectation failure among8 tests, reproduced
identically on the untouched baseline and candidate. The complete
comparison and logs are preserved in
`legacy_fractional_test_comparison.json` and the two corresponding
`.log` files. Its unrelated assertions remain unchanged. This packet
does not claim every repository test passes.

The reviewer found an omitted check on the accepted proof anchor's
accounting delta. The author added the exact-zero comparison and its
negative control before freeze. This is an attributed implementation
correction, not a scientific or criterion change.
