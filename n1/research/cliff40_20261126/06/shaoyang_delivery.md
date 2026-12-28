# Delivery: higher jets and comparable reset errors

Human operator Guo Shaoyang; author OpenAI Codex (GPT-6). Existing human issue
owner Li Botao is preserved. Tasks #140 / cliff40-06 and #148 / cliff40-14;
Wilson–Majorana, unchanged C16. Source and branch base:
`e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
Branch `shaoyang-susy-20261201-09`, draft PR to main. No public registry,
ledger, score, other workstream, GPU or main mutation.

- [Analytic higher-jet comparison and original-reference obstruction](shaoyang_higher_jets.md).
- [Comparable reset recursion, conditioning and stopping obligations](../14/shaoyang_comparison_budget.md).
- [Exact finite verifier](verify_shaoyang_higher_jets.py) and [actual output](shaoyang_verification.json).
- [Source hashes](shaoyang_source_provenance.json).
- [Distinct internal AI review](shaoyang_independent_review.md). No external human review or formal verification.

Live issue bodies, comments and the open PR inventory were read through GitHub
on 2026-11-30 UTC. Existing #140 handoff imports PR158's bounded comparison;
#148 imports PR167's coarse-alignment obstruction and W6's conditional reset.
The current author-side PRs #239, #238, #236, #227, #223, #207, #176, #175,
#166 and #53 were identified; no open-PR theorem is used as a new premise.
The relevant current source snapshots, rather than moving PR text, are hashed.
The independent work is additions within existing 06/ and 14/ directories;
no new research directory was added, so the shared index is not regenerated.

Actual commands from repository root:

```
python3 -I -B n1/research/cliff40_20261126/06/verify_determinant_curvature.py --check
python3 -I -B n1/research/cliff40_20261126/06/verify_shaoyang_higher_jets.py
python3 -I -B n1/research/cliff40_20261126/06/verify_shaoyang_review.py
python3 -I -B coordination/manage.py check
git diff --check
```

The source verifier printed:
`PASS: 4 full 12-coordinate exact Pfaffian Hessians; 5-term telescoping; 12 omission controls; 128 holonomy responses; 2 complete plaquette-incidence tori.`
The new verifier printed PASS for matrix jets through order 8, noncommuting
ordered words through order 6, 40 holonomy leading coefficients, the 3-step
comparison identity, 16-step amplification and six omission/failure controls.
Independent reviewer replay also printed:
`PASS: 18 independent determinant-polynomial leading-jet controls; varying noncommuting 2x2 reference, embedded in 12 coordinates`.
The exact final amplification was `1431655765/32768` despite the last forcing
being `1/32768`; the reset bounds were `47/833` and `214/4165`.
The coordination check printed:
`Coordination check passed: 39 tasks, 21 PR snapshots, pinned assessment intact. No scientific proof certification.`
Whitespace check produced no diagnostics. Python version is in the provenance.
These checks certify only the executed finite statements. The all-finite-order
identities and the unbounded high-winding family have separate written proofs.

A credential-scoped read via the desktop_agent helper returned HTTP 404 for
both issues. The existing authorized gh login `guoshaoyang-pku` could read them
and reports repository push permission; no saved credential/login was changed.
This was an access-scope fallback, not a scientific discrepancy.

Remaining: generated marked jets, full signed interaction/source normalization,
actual reference lattice shell, lift costs, thermal tensor agreement, physical
mass response, and common-domain next-step admission. Neither a full reset
rectangle for the actual generated measure nor an infinite-scale trajectory is
constructed. No Lean declarations/build. A failed sufficient budget is not a
physical no-go theorem. Next work must pay those suppliers on the same output.
