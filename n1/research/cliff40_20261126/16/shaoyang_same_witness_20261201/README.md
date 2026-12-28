# P12 — B08/C14 at the same witness

An independent joining audit of PRs #241/#242/#245/#246/#247, under Guo
Shaoyang's authorization. Original Wilson–Majorana conventions, sources,
temporal boundary conditions and existing Li Botao ownership are retained.
Related issues: #149, #150, #147, #145, #14, #15. Primary author: OpenAI
ChatGPT, GPT-6 Astra Pro; separate internal AI review in `REVIEW.md`.

**New results:**

- Exact cancellation of the physical vacuum in the *correct* B08 relative
  numerator/determinant, including the two shared-exterior covariances.
- An unchanged-radius source comparison with an explicit signed density
  penalty, attained by a two-state, one-Majorana-pair counterexample.
- A minimal terminal-root mismatch with perfect source bounds; finite
  mass-window tests; a root-only determinant condition.
- An executable intake that rejects the current physical splice and checks
  explicitly conditional numeric candidates without awarding acceptance.

Read `PROOF.md` for the formulas, exact hypotheses, all failed shortcuts and
the shortest next supplier. `actual_inputs.json` is the source audit;
`sources.json` binds exact upstream bytes. `verification.json` and `RUNS.md`
record the executed CPU checks. No physical Haar integration, GPU, formal
verification, score change, continuum theorem or critical trajectory is claimed.

From this directory:

```sh
python3 -I -B verify.py
python3 -I -B witness.py --candidate finite_candidate.json
python3 -I -B witness.py --actual actual_inputs.json
```

The last command deliberately exits **2** with `REJECT_INTAKE`. A passing
candidate exits zero with `PASS_CONDITIONAL_INTAKE`; it validates supplied
inequalities, not their truth in the interacting theory. The candidate is a
finite algebraic fixture, not a numerical physical estimate.

From the repository root, verify the source bytes using:

```sh
python3 -I -B n1/research/cliff40_20261126/16/shaoyang_same_witness_20261201/witness.py --source-check .
```

The referenced Git objects must be present. Fetch the exact commits listed
in `sources.json` if needed; no worktree merge of another PR is required.
Files are confined to this directory plus the mechanically regenerated
research index. The draft PR targets `main` and leaves integration to the
existing process; frozen scientific acceptance remains separate.
