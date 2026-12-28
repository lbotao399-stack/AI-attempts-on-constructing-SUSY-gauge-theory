# Actual validation and handoff

Work took place on the selected local Mac computer, in isolated checkout `/tmp/shaoyang-susy-20261201-01`, branch `shaoyang-susy-20261201-01`. No GPU was used. Repository `AGENTS.md`, `n1/AGENTS.md`, `COORDINATION.md`, `CONTRIBUTING.md`, `AGENT_BRIEFING.md`, research index, milestone workflow and obstruction entries were read. Issues #149/#150 both list lbotao399-stack as assignee; existing #223/#239 were read without writes to their branches. Exact source/base pins are in README and sources.json. The generated index is the only planned shared index change; no registry, ledger, score or assessment is edited.

## Commands and observed output

From the checkout root:

```sh
gh api repos/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commits/main --jq .sha
git rev-parse HEAD c9db87be 890995fb
gh issue view 149 --json assignees,title
gh issue view 150 --json assignees,title
gh pr view 239 --json headRefOid,updatedAt
gh pr view 223 --json headRefOid,updatedAt
```

Observed main `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`; input heads match README in full. Live PR list showed existing concurrent B08 work; this new bounded companion does not claim their task ownership.

The first `python3 -c 'import sympy; print(sympy.__version__)'` failed with `ModuleNotFoundError`. A separate environment was created, leaving system Python unchanged:

```sh
python3 -m venv /tmp/shaoyang-susy-01-venv
/tmp/shaoyang-susy-01-venv/bin/pip install sympy
```

Installed SymPy 1.14.0 and mpmath 1.3.0. The following checks were actually run, with stdout captured under `results/`:

```sh
/tmp/shaoyang-susy-01-venv/bin/python -I -B n1/research/shaoyang_b08_endpoints_20261201/verify_projection.py
/tmp/shaoyang-susy-01-venv/bin/python -I -B n1/research/shaoyang_b08_endpoints_20261201/inputs/verify_actual_margin_scope.py
/tmp/shaoyang-susy-01-venv/bin/python -I -B n1/research/shaoyang_b08_endpoints_20261201/inputs/verify_complete_ward_clover_cancellation.py
```

Outputs: 11 symbolic complete-column identities plus neighborhood constant 192; two inherited exact margin groups (first improved admitted cutoff 2982, endpoint constant 9704448/64825); two inherited full-source groups at N=36 (18 complete clover evaluations, 36 full action derivatives, 329 nonzero cubic monomials in each of four spinor outputs at each of three representatives, both seam endpoints). They are exact algebra checks, not finite approximations to the physical Haar integral. The new essential-supremum extension is an analytic argument with no asserted probability lower bound uniform in N.

`replay.py` verifies byte-for-byte source hashes and reruns all three programs against saved JSON. It requires SymPy, e.g. the interpreter above. No standalone toy numerator or free-theory replacement is used.

```sh
python3 -I -B docs/maintenance/research_index.py
python3 -I -B coordination/manage.py check
```

Index generation succeeded. Coordination check passed: 39 tasks, 21 PR snapshots, pinned assessment intact; it explicitly does not certify scientific proofs. The index is regenerated again after final packet files are added.

## Failed alternatives and actual remaining work

1. Complete-current norm plus a magnetic absolute budget: the exact numerator remains a zero-centered signed mixed projection. Smaller radius cannot by itself prove its strict sign. Projection formula (3) records the exact least magnetic norm compatible with a proposed value, not an evaluated physical value.
2. Treating `m hat_delta` as an independent sign anchor: the full Ward remainder contains the cancelling offset `-mW`; dropping it is invalid.
3. Tail suppression from #223: it controls the omitted center error, not the retained signed numerator. Keep every center sector through an explicit signed remainder and seek a lower margin for the retained value.
4. Clover-relative pointwise control of the full defect: excluded on positive-measure neighborhoods of the actual Wilson configurations, even at arbitrarily small action. This does not exclude integrated Ward cancellations.
5. #239 absolute magnetic budget at the fixed positive endpoint: its sufficient determinant enclosure eventually loses to the actual exponentially small current. Its finite algebra was replayed; its asymptotic frequency theorem is an inherited analytic input, not newly verified by numerics.

No genuinely remainder-dominating endpoint, opposite endpoint, actual Haar-integral sign, regular root or admissible tuned trajectory was established. The next indispensable estimate is a signed integrated transverse projection (or the equivalent complete retained two-history numerator), with error strictly below its signed anchor and determinant regularity on the same domain. Draft status and no completion credit are essential. Distinct internal AI review is recorded in REVIEW.md, with independently rerun checks and exact reviewed file hashes. The reviewer confirms the bounded scope and explicitly records that no evaluated physical endpoint gap has been obtained.
