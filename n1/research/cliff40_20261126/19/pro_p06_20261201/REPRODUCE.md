# Reproduction and scope

## Revisions and environment

- Human operator: Guo Shaoyang (guoshaoyang-pku).
- Author system: OpenAI ChatGPT GPT-6 Astra Pro, ordinary Chat/RDC workflow.
- Main input: e071c72aa4c73ff5faa50a160e38365ca1f70cc9.
- PR #244 input: d5487df77d2434604d7d8a68dbdada8283f0f48d.
- Frozen criterion: b1ad828db63243a62941cc7416fe970710ffc654.
- Runtime actually used: Python 3.14.7, standard library only, on the
  already authorized MacBook-Pro-3.local through RDC.
- Exact arithmetic: fractions.Fraction, integer combinatorics, rational
  elimination/interpolation and positive-series tail bounds.
- No GPU, package installation, new machine, sampled gauge integral,
  cutoff extrapolation, or Lean build was used.

Own branch: shaoyang-susy-pro-20261201-p06.
Own directory: n1/research/cliff40_20261126/19/pro_p06_20261201/.
The existing #14 and #152 owner Li Botao is preserved. #153 was open and
unassigned when read; this is a separate authorized bounded continuation,
not reassignment or closure of that Issue. No shared coordination registry,
assessment, milestone criterion, score, or another author's source changed.

## Exact scientific command

From the repository root:

~~~sh
python3 -I -B n1/research/cliff40_20261126/19/pro_p06_20261201/verify.py
~~~

This prints JSON and writes nothing. The author generated the stored receipt
with the same command plus the explicit local output flag:

~~~sh
python3 -I -B n1/research/cliff40_20261126/19/pro_p06_20261201/verify.py --write-receipt
~~~

Actual final author run: exit 0; passed=true.
A separately tasked AI reviewer also ran the read-only command through RDC:
exit 0, exact parsed JSON equal to receipt.json with Python 3.14.7.
Other Python versions may differ only in the recorded environment metadata.
Seventeen immutable source files are read with git show at their FULL
commits, and their Git blob IDs and SHA-256 hashes are in the receipt.
The PR #244 object must be available locally; it was fetched using:

~~~sh
git fetch origin refs/pull/244/head:refs/remotes/origin/p06-input-pr244
~~~

The expected imported object is the fixed PR SHA above, not whichever
future head this remote ref might point to.

## What actually passed

| Check | Executed finite statement |
|---|---|
| Original Wilson two-time algebra | 98 direct 24-by-24 Majorana Pfaffian evaluations; all 49 AP and 49 periodic mass coefficients compared with an independent complete 64-state occupation formula |
| Full bilocal source contacts | AP coefficients through degree six, plus exact vanishing of degree seven; twelve original Majorana components at each endpoint retained |
| Thermal boundary negative control | Periodic vacuum zero with unnormalized saturated source 720; this control is outside the AP theorem and is never divided by its zero vacuum |
| Ordered extra time slices | Four noncommuting matrix-word examples, including unequal gaps |
| Both endpoint norm orders | A row-only shortcut returns 6/5 instead of a bound of one |
| Scalar coefficient scope | A pointwise-bounded auxiliary kernel returns 1807/1791, so its supremum alone cannot replace the admitted factorization |
| Noncommuting spatial smear kernel | Rank six in a twelve-mode ambient coherent space, exact row Gram matrix, all seven elementary coefficients including nonzero saturation |
| Source-dependent denominator | Nineteen quotient coefficients satisfy F R=N; the first normalized response is -3/2 rather than the raw numerator response 30 |
| Actual Wilson kinetic contact | Rational SU(2) character-series intervals at beta=4 prove H_(tau^2)-H_tau^2>1/16 on the trivial irrep |
| Exact radii | G(1/47)<2<G(1/46), and G(1/72)<8/5 |
| Cutoff accounting | 128 falling-factorial coefficient inequalities and four exact local-versus-smeared radius rows |
| Provenance | Seventeen imported files resolved and hashed at their specified immutable commits |

The Pfaffian fixture has identity spatial links and one spatial site.
It is a fixed-background algebra check of the original charge convention,
both temporal hoppings, complete field content, and boundary orientation.
It is not the interacting gauge integration used in the theorem.
The positive-transfer and rank-six matrix controls are auxiliary examples.
The actual interacting and cutoff-uniform claims are the analytic proof.

## Negative controls and corrected attempts

Naively exponentiating separately mapped mass operators gives coefficient
84 at degree two instead of 195/4, and 354487187/960 at degree seven instead
of zero. This detects loss of contact/saturation information.

Moving an intermediate insertion through a complete transfer gap changes
10/41 to 14/41. During script development the first negative-control
implementation moved it to a symmetry-equivalent middle position, so its
assertion correctly failed. The final script performs the actual full-gap
reordering stated here; the corrected control and independent replay pass.
No failed run is represented as a successful verification.

The independent proof reviewer found a missing k! in one explanatory
mixed-contact sentence. The displayed source envelope already had the
correct factorial. The sentence now states its full inequality explicitly.
The reviewed proof also specifies its pointwise Fock equality, zero-budget
case, real smear profiles, and fixed positive coefficient cost in the
local a^6 asymptotic.

The other failed analytic routes are preserved in
scale_and_failed_routes.md: the existing lognormal-tail majorant cannot
be summed as an exponential source, and the actual grouped Wilson kinetic
contact differs from a power of the marked operator. Neither statement is
reported as divergence of the original full physical hierarchy.

## Repository checks and publication

The following checks are used in this bounded branch:

~~~sh
python3 -I -B coordination/manage.py check
python3 -I -B docs/maintenance/research_index.py
python3 -I -B docs/maintenance/research_index.py --check
git diff --cached --check
git diff --check
~~~

The coordination check actually passed: 39 tasks, 21 PR snapshots, pinned
assessment intact. It certifies metadata consistency only.
The research index is mechanically regenerated; its single new task-19
row is the only shared integration change. If PR #244 lands separately,
regenerate that row from the combined files instead of overwriting its work.

The scientific commit and the review's exact file hashes are recorded in
review.md. The PR body records both the scientific commit and the final
published head, avoiding a self-referential output hash in a commit.
The PR is a draft for the main process. Internal AI review does not
constitute external human refereeing or a maintainer merge decision.
