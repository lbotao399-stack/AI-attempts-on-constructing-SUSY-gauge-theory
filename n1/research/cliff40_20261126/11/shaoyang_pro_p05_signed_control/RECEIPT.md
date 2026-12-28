# C14 P05 execution and review receipt

Date: 2026-12-01 (Asia/Shanghai). Human operator: Guo Shaoyang.
Execution: the user's already authorized RDC connection, existing Mac CPU.
Python: 3.14.7; the source-Gram verifier additionally uses the existing
SymPy 1.14.0 interpreter. No GPU, new machine, key transfer, score change
or task reassignment.

## Revisions and exact file scope

| Role | Full commit |
|---|---|
| Input main | e071c72aa4c73ff5faa50a160e38365ca1f70cc9 |
| Predecessor PR #246 | e5bb30e5900fd62b7ee42264d974b0359404d75d |
| Frozen rubric | b1ad828db63243a62941cc7416fe970710ffc654 |

The output is the commit published on branch
shaoyang-susy-pro-20261201-p05. Its full SHA is recorded in the draft PR
body and final handoff, after commit and remote verification. Input object
and output file hashes are in manifest.json; the manifest excludes itself
to avoid a circular digest. The command
`python3 -I -B "$P/verify_manifest.py"` rechecks every output and review
binding; adding `--check-inputs` also checks all pinned Git objects. That
latter check was executed here; a fresh clone may first need to fetch
PR246's head with `git fetch origin pull/246/head`.

Only n1/research/cliff40_20261126/11/shaoyang_pro_p05_signed_control/
is owned by this work. The generated research index adds its entry.
AGENTS, COORDINATION, CONTRIBUTING, coordination state, milestone rubric,
assessment, ledger and all existing task files are preserved.

The live main, PR246, issues #145/#14/#119, root and n1 instructions,
AGENT_BRIEFING, milestone workflow and frozen C14 requirements were read.
The earlier reflected-mass, first-order cancellation, high-determinant,
spatial-projection and canonical source results were checked before
marking any result new.

## Executed scientific commands

Working directory:
 /tmp/shaoyang-susy-pro-20261201-p05

The following commands were actually run; the five new verifiers exited
successfully and their results are committed as the corresponding JSON
files. Standard-library calculations use exact integers, fractions and
Gaussian rational arithmetic. Optional decimal readouts are labeled as
noncertificate displays.

~~~sh
P=n1/research/cliff40_20261126/11/shaoyang_pro_p05_signed_control

python3 -I -B n1/research/stage45_wilson_homogeneous_sign_20261128/verify_homogeneous_sign.py
python3 -I -B "$P/verify_negative_neighborhood.py"
python3 -I -B "$P/verify_ramp_lift.py"
python3 -I -B "$P/verify_ramp_at_witness.py"
python3 -I -B "$P/verify_spin_trace.py"
/tmp/shaoyang-susy-03-venv/bin/python -I -B "$P/verify_source_gram.py"
~~~

| Check | Observed exact result |
|---|---|
| Original negative certificate | 34 Hermitian inertia checks; one retained block has inertia 5, the others 6; full oriented Pfaffian negative |
| Quantified open neighborhood | All 34 retained blocks checked at shifted spectral endpoints; 7,952 discarded in-box blocks plus analytic outside-box bound; global singular gap greater than 9/10^14 |
| Green estimate and ramp | 47 rational residue checks for N=3,...,49; analytic tail for every N>=50; 54 scalar and nine noncommuting-form controls |
| Full source and transfer controls | All 256 eight-mode occupation subsets; 24 complementary-Pfaffian checks, including exact negative body, zero body and saturation |
| Original N=432 mass budget | 42.2963138369 < E_new < 42.2963138370; 3503058.750 < E_old < 3503058.751; exp(42.30) < 2.5*10^18 |
| Four-spin factor | 128 exact original thermal momentum blocks; 505 exact optimization checks; six noncommuting link-direction pairs |
| All-degree Gram compression | 400 even source sets; 363 strict compressions; two negative and two singular vacua; five saturation checks |
| Literal Wilson Gram entries | Nonconstant rational links on 4^4; 72 diagonal and 1,104 nearest-entry identities; seven exact complement-Gram tests |

The all-N theorem is supplied by the analytic argument plus its complete
finite residue set. Small algebraic controls are identified as such;
they are neither sampled from the physical gauge law nor substituted
for a proof of a thermal expectation.

## Negative controls and failure boundaries

- A canonical source budget equal to 39/32 is rejected; no radius is
  reduced to make it pass.
- Zero vacuum Pfaffians retain saturated coefficients of modulus one.
- Five exact examples reject applying one common vacuum attenuation
  to every source coefficient.
- The spin checks include two abstract paired-spectrum controls showing
  why a bound on the full Pfaffian does not control an unnormalized
  four-small-mode ratio.
- The independent source-Gram review supplies a period-one control;
  the literal short-walk constant is restricted to periods at least four.
- The original negative field is enlarged into a genuine open set with
  explicit Haar/action weight. This gives a finite negative-sector lower
  bound, never an upper bound or an asymptotic probability statement.
- The ramp method obstruction has exact finite controls for 3,060
  momentum/floor cases, 12 admitted logarithmic constants and all 16
  occupation sectors of a nonunitary pairing-congruence example.
  Its analytic conclusion concerns worst-slice comparison cost only.

The full methods and additional reviewer commands are in the proof and
review files. The remaining large-volume requirement is the actual joint
spectrum/occupation or negative-event determinant expectation under the
original interacting law. This packet does not locate an unconditioned
physical Ward root or supply the complete physical-resolution source
dictionary uniformly in scale.

## Independent internal review

| Result authored by | Separate reviewer | Review file |
|---|---|---|
| /root/denominator: ramp theorem | /root/review_and_new_bound | REVIEW_ramp_lift.md |
| /root/denominator: witness budget | /root/review_and_new_bound | REVIEW_witness_budget.md |
| /root/review_and_new_bound: spin trace | /root/negative_sector | REVIEW_spin_trace.md |
| /root/negative_sector with root integration: source Gram | /root/review_and_new_bound | REVIEW_source_gram.md |
| /root: negative neighborhood | /root/review_and_new_bound | REVIEW_neighborhood.md |
| /root: method obstruction | /root/negative_sector | REVIEW_scope.md |
| /root: README and integration | /root/review_and_new_bound | REVIEW_packet.md |

These are distinct-agent internal reviews by ChatGPT GPT-6 Astra Pro,
with actual independent CPU replays and analytic checks. They are not
external human, cross-model, or formal proof-kernel certification.
Normalization and domain precision comments on the README were applied
before its final review. Each review pins the files it inspected.

## Repository checks and handoff

Actually executed:
~~~sh
python3 -I -B coordination/manage.py check
python3 -I -B coordination/test_manage.py
~~~

Results: coordination check passed (39 tasks, 21 PR snapshots, pinned
assessment intact); all ten coordination tests passed. The checker
explicitly does not certify scientific proofs.

The final index generation, index consistency, whitespace and scope
checks are recorded in repository_checks.json. The workflow for changed
coordination files is not triggered by this proof-directory submission;
no absent CI result is reported as a passed scientific proof check.

The draft stays open for the existing main process. This work leaves
C14, physical-root matching, uniform scaling, task ownership and scoring
unchanged. Explicit authority to merge this particular reviewed head
and acceptance by the existing integration process have not been
established; consequently no merge is performed.
