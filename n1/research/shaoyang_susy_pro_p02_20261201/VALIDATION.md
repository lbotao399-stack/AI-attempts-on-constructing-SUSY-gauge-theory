# Validation and publication scope

## Exact inputs

| Input | Full commit |
|---|---|
| Current main at task start | `e071c72aa4c73ff5faa50a160e38365ca1f70cc9` |
| PR #247 | `6cdea086509eac8902e4d9802f6fa7638901c949` |
| PR #223 | `c9db87beb60f435f279905616445aeb4fd897132` |
| Physical positive-endpoint frequency, PR #207 | `2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6` |

Nine copied scientific inputs are byte-identical to their specified Git
blobs. `sources.json` binds their full source path, commit, Git blob and
SHA-256. It also binds twelve protected instructions, coordination and
milestone files from main. Those files are unchanged by this contribution.
The two endpoint and regularity acceptance statements were also read
directly in #223's nested B08.3.3–B08.3.5 records; no acceptance is edited.

## Commands actually executed

Scientific execution used the already authorized macOS CPU device through
RDC, with Python 3.14.7 and the standard library. No package installation,
GPU, new machine, or source-measure simulation was used.

The following five author programs ran successfully in the final packet
directory. Each uses exact rational, Gaussian-rational or integer
arithmetic; no floating-point physical estimate is presented.

```sh
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/verify_conditional_dependence.py
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/verify_source_sewing.py
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/verify_orbit_covariance.py
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/verify_complete_source_constants.py
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/verify_open_source.py
```

The two distinct reviewers supplied and independently ran three further
exact algebra programs; the integration run also replayed their unchanged bytes:

```sh
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/reviews/review_rank.py
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/reviews/review_dyson.py
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/reviews/review_frequency.py
```

All eight stdout records are saved in `results/`. Repeated executions,
content-hash checks and reused Clifford definitions are not counted as
additional independent physical evidence.

## What the finite checks establish

| Program | Exact finite evidence | Retained negative control |
|---|---|---|
| Conditional dependence | Full 24-dimensional link derivative rank/norm, unitary hopping, positive finite-law identities, rational period thresholds | Conditional independence does not delete exterior covariance |
| Source sewing | Nine noncommuting cases, direct normalized 12-mode Pfaffians and complete source cofactors, normalized density relation | Wrong matrix order, omitted remainder, omitted density correction |
| Orbit covariance | Full adjoint Haar moments, all four original spinor outputs, original four-leaf clover rank witness | Independent coefficient/payload rotations erase a retained same-orbit singlet |
| Complete source constants | Original Clifford/charge convention, full row bounds, both independent-history product errors | Missing mixed product-error terms fail exact expansion |
| Open source | Both inverse derivative orders; complete 4D shortest-path count at N=36, t=12; both seam signs | A one-traversal coefficient is lost by a vacuum-only path rule |
| Review rank / Dyson | Separately implemented rank/norm fixtures and ordered resolvent identity | Noncommuting reversed order is detected |
| Review frequency/constants | Independent Clifford/source constants, 378 rational quotient cases, rate arithmetic and threshold scope | Kernel threshold is not a finite current-relative onset |

The synthetic finite Pfaffian/cofactor fixtures check algebra only. The
N=36 clover and path fixtures check their literal original-lattice
statements, not the interacting N=36 gauge integral. Analytic proofs, not
these fixtures, establish the stated all-field and arbitrary-volume
bounds.

## Analytic dependencies and remaining gap

The physical relative-error corollary imports the actual positive-endpoint
frequency theorem at the exact PR #207 pin above. Its full source domain
and exponent arithmetic are separately reviewed. Its asymptotic statement
has no numerical onset. The finite bound N>=600006 belongs only to
`e_N/kappa<10^-12`; it is not a finite physical endpoint certificate.

Neither starred signed anchor was physically evaluated. No original
positive/negative numerator endpoint, regular root, negative-mass
probability argument, tuned trajectory, continuum theorem or new score
is claimed. The exact remaining tests are in `endpoint_handoff.md`.

## Read-only packet replay and integration gates

The final combined replay verifies saved outputs, input provenance,
protected files, packet content and the two review bindings without
writing into the repository:

```sh
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/replay.py
python3 -I -B docs/maintenance/research_index.py --check
python3 -I -B coordination/manage.py render
python3 -I -B coordination/manage.py check
python3 -I -B coordination/test_manage.py
git diff --check
git diff --cached --check
```

The final replay passed: 8/8 saved results, 9 exact copied inputs, 12
protected files unchanged, and review bindings for 24 and 10 files. The
coordination check passed for 39 tasks and 21 PR snapshots; its 10 rejection
tests passed. Index validation found 104 directories. Rendering left the
protected coordination view byte-identical. These are local CPU results;
applicable hosted checks are reported separately on the draft PR.

The scientific work is confined to the declared packet. The generated
research index adds its one row. The substantive signed discussion entry
is append-only, after checking current main. No owner, registry,
assessment, rubric or existing scientific packet is edited. Publication
uses a separate `shaoyang-` branch and a draft PR targeting main. The PR
contains the exact output SHA and observed hosted-check results; no main
merge is asserted.

Separate review attribution is in `reviews/REVIEW.md` and
`reviews/FREQUENCY_REVIEW.md`. Reviewer discovery of the frequency input
is disclosed, and a new nonauthor reviewer checks the resulting corollary.
These are internal AI reviews, not external human refereeing or Lean
verification.
