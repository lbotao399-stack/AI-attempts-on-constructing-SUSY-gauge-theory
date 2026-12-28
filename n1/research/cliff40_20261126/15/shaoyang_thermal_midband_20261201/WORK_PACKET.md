# Work packet and executed evidence

Human operator: Guo Shaoyang. Actual AI: OpenAI Codex, GPT-6.
Task: #149 / cliff40-15, bounded B08 Wilson–Majorana comparison contribution.
Existing Issue assignee: lbotao399-stack; no ownership claim or change.
Output directory: this directory only, plus required generated index and
append-only scientific discussion. Branch shaoyang-susy-20261201-03.
Input/main: e071c72aa4c73ff5faa50a160e38365ca1f70cc9, checked again before
publication and unchanged. Full science input SHAs are in sources.json.

The existing #236/#238/#239 PRs are read-only inputs. Independent question:
what is the sharp consequence of actual-current-relative midband data, and
can any midband choice rescue the existing absolute magnetic budget?
No new Issue, registry, scoring, accepted criterion, other branch or GPU job.

## Executed commands and outcomes

- Read AGENTS.md, n1/AGENTS.md, COORDINATION.md, CONTRIBUTING.md,
  AGENT_BRIEFING.md, n1/research/INDEX.md, milestone workflow/target and
  relevant obstruction register; fetched Issue149 with comments and current
  PR list. The live issue is assigned to lbotao399-stack, remains open.
- Local desktop_agent token helper returned HTTP 404 for Issue149. Existing
  `gh api repos/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory`
  succeeded; used this already configured access without changing credentials.
- `git clone https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory.git /tmp/shaoyang-susy-20261201-03`
  and `git switch -c shaoyang-susy-20261201-03` succeeded under the delegated
  explicit independent-checkout/branch authorization. HEAD was the base above.
- `gh pr view 236/238/239 ... --json headRefOid` resolved exactly to the full
  pins in sources.json, respectively f029481e..., d2523fc3..., 890995fb....
  Source bytes were obtained with `git show SHA:path`; recorded Git blobs
  and SHA256; no merge of source stacks into this branch.
- `python3 -I -B n1/research/cliff40_20261126/15/shaoyang_thermal_midband_20261201/verify.py`
  passed six named groups; output saved in receipt.json. 656 scalar rational
  samples are finite checks, not 656 independent scientific results.
- Default Python lacked SymPy (`PackageNotFoundError`). Created isolated
  `/tmp/shaoyang-susy-03-venv` with `python3 -m venv` and installed only
  `sympy==1.14.0` and its dependency. No global Python change.
- Reconstructed a non-Git temporary input tree `/tmp/shaoyang-susy-03-input238`
  from exact d2523fc3 Git blobs: original electric verifier, proof, frozen
  receipt, provenance, all six copied inputs and their original source paths.
  Ran `/tmp/shaoyang-susy-03-venv/bin/python -I -B /tmp/shaoyang-susy-03-input238/n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/electric/verify_complete_integrated_electric_row_bound.py`.
  Exit 0; unchanged frozen receipt matched; one original primary exact group
  and all six source bindings passed. Full stdout: input238_replay.json.
  That upstream output's author/analytic-status fields are inherited, not
  independent proof certification by this replay.
- `python3 -I -B docs/maintenance/research_index.py` regenerated 103 directory
  rows. Its parent-task row uses the newly discovered README title by existing
  generator policy; the generator was not changed. Parallel index appends may
  need regeneration upon merge; proof/verifier files are isolated.
- `python3 -I -B coordination/manage.py check` passed: 39 tasks, 21 PR
  snapshots, pinned assessment intact. No scientific proof certification.

## Alternatives tested and actual stopping boundary

The negative-part shifted square alone does not give a positive row. The
new scalar optimization supplies the exact additional quantitative threshold.
Absolute tails cannot supply relative current mass; excluding zero-gap atoms
invalidates even a two-tail argument. A complete three-state odd-source
fixture has strict derivative Gram and R/G=-1/4. These are inference
counterexamples, explicitly not Wilson counterexamples.

Independent AI review requested according to repository AGENTS.md. The reviewer
identified an overbroad fixed-band sharpness sentence; it was narrowed to the
relaxed scalar constraints, with the mu=1 upper-frequency restriction recorded.
The same reviewer rechecks the corrected packet. No self-review is labeled
independent. REVIEW.md records exact acceptance and remaining gaps.

The actual interacting midband mass and relative magnetic norm are not bounded
here. At the positive endpoint the existing absolute budget cannot certify
any such midband test eventually, by the imported actual frequency theorem.
Next step: bound rho=B/G directly on a same-mass candidate set, or supply the
mu,b inequality with actual c2 normalization. No tuned trajectory, full B08,
C15, or new ledger credit. No Lean build or declarations.
