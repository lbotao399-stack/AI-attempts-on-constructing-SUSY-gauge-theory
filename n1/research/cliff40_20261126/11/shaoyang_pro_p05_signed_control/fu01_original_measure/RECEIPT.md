# FU01 reproducibility and handoff receipt

Date: 2026-12-01, Asia/Shanghai. Human operator: Guo Shaoyang.
AI: ChatGPT GPT-6 Astra Pro, root and the separately attributed agents.
This is a continuation of PR #256, not a new workstream or PR.

## Input and output identity

| Role | Full commit |
|---|---|
| Required #256 input and direct parent | 84406798eefa2d598621201d330361614a3e9d10 |
| Read and fetched main | e071c72aa4c73ff5faa50a160e38365ca1f70cc9 |
| #246 same-domain input | e5bb30e5900fd62b7ee42264d974b0359404d75d |
| #260 same-witness input | cdb55837522bedf2bc352cfccf98e98823350bd8 |
| Frozen rubric | b1ad828db63243a62941cc7416fe970710ffc654 |

The full output commit is recorded in PR #256's updated body and the
publication handoff. It is not embedded in its own commit. File bytes,
review bindings and exact input blobs are recorded in manifest.json.

Branch: shaoyang-susy-pro-20261201-p05; PR base: main.
Task: cliff40-11 / Issue #145, with C14-wilson / Issue #14 as the
existing route context. Milestone: unchanged C14, Wilson–Majorana.
Existing owners, task records and scientific scores are unchanged.
The initial missing estimate was the original-law signed reweighting
cost and its same-witness source quotient.

Only this new directory is added:
n1/research/cliff40_20261126/11/shaoyang_pro_p05_signed_control/fu01_original_measure/.
All preexisting P05 files and shared coordination/index/ledger files
remain byte-identical to the required #256 input.

## Mathematical status

The actual one-link positive-reference density has conditional mean one
and conditional endpoint ratio at most 81, uniformly in N and on the
stated negative mass cap. Explicit normalized one-sided density tails
are proved. The sharp ratio-only dual retains the actual exterior law.

The original negative product patch contributes less than
10^(-5000000000000), and its complete gauge-plus-link-center orbit
contributes less than 10^(-3300000000000), to both negative loss and the
canonical source envelope divided by the true physical signed
partition, throughout 0<=t<=1/2592 at N=432 and beta=4 log432.
The all-N orbit bound and its shrinking-neighborhood consequence are
analytic; they are not inferred from finite checks.

Full physical source/contact dictionaries keep their actual multipliers.
The remaining negative sector, signed exterior averages and source tails
are not controlled enough to improve the global ramp ratio or close C14.
The local and single-slice sigma-fields are not interchanged. Slice
positivity means (E[P given the slice])_-=0; it does not remove the
actual conditional negative part E[P_- given the slice].

## CPU environment and actual research commands

The already authorized RDC-connected macOS arm64 device was used.
System Python: 3.14.7, Clang 21.0.0, macOS 26.5.1.
All four new verifiers use exact integers, Fraction and Gaussian-rational
arithmetic from Python's standard library; no GPU, Monte Carlo, numerical
Pfaffian-sign replay, or floating-point evidence is used.

From the repository root, the root-agent research runs were:
~~~sh
P=n1/research/cliff40_20261126/11/shaoyang_pro_p05_signed_control/fu01_original_measure
python3 -I -B "$P/verify_conditional_split.py" > "$P/conditional_split_results.json"
python3 -I -B "$P/verify_obstruction.py" > "$P/obstruction_results.json"
/tmp/shaoyang-susy-03-venv/bin/python -I -B "$P/verify_density_bounds.py" > "$P/density_bounds_results.json"
python3 -I -B "$P/verify_gauge_orbit.py" > "$P/gauge_orbit_results.json"
~~~

All four exited successfully and their saved JSON says PASS.
The density script also ran independently under system python3 in the
author/reviewer sessions. The existing virtual-environment path above
records the root run; no package installation is needed to replay it
with python3. Distinct reviewer commands and findings are recorded in
the signed review files.

| New verifier | Exact evidence retained |
|---|---|
| conditional_split | 20562 new plaquette checks; 10281 single-slice checks; 27 central-adjoint identities; odd-period failure; exact original-patch low-action budget |
| obstruction | Literal SU(2) commutator traces; original torus incidence; 310 character-parity checks; 510 rational beta factors; actual range and failed lambda=0 budget |
| density_bounds | 64 endpoint Wilson updates including both seam signs; 495 Haar identities; noncompact rank negative control; original temporal-staple moments with degree-320 certified tails; entire-cap patch bound |
| gauge_orbit | 324 noncommuting gauge-covariance checks; 324 center pushforwards; 244 telescoping checks; exact two independent orbit covers and all mass/cap/net budgets |

Old finite-box positive examples and original N=432 inertia routines
executed in this followup: **zero**. The density script imports only
pinned gamma/quaternion definitions and reads old witness data without
calling the inherited verifier main routine.

## Negative controls and failed routes

- The uniform center plaquette flip fails on odd periods.
- A noncompact endpoint update violates the compact rank argument;
  compact SU(2) is an essential hypothesis.
- The inherited scalar signed-loss budget fails the lambda=0 global
  range test even at ratio 3, before the actual N^(9V) lower range.
- The blind conditional-TV error is 8/5 for K=81; its best certified
  asymptotic budget is 42/29. Neither can certify a denominator bounded
  above by one using only that absolute error.
- Omitting residual root conjugation fails on 244 tested free links;
  omitting free-link center signs fails on 60.
- The low-action negative patch is below the reflected high-action
  tail threshold. No inference removes this remainder.
- Complete center integration still has a proved range at least
  cosh(beta)^(3V), hence N^(9V) at beta=4 logN. This does not refute the
  optimized normalized dual; signed correlations remain decisive.

## Distinct internal AI review

| Scope | Author | Distinct reviewer / record |
|---|---|---|
| Actual local density, source comparison and fixed patch | fu01_density | fu01_obstruction / REVIEW_density_dual.md |
| Normalized conditional dual | root | fu01_obstruction / REVIEW_density_dual.md |
| Slice split and weighted action tail | fu01_conditional | fu01_density / REVIEW_conditional.md |
| Global and center-conditioned range obstruction | fu01_obstruction | fu01_conditional / REVIEW_obstruction.md |
| Gauge/center orbit cover | root and fu01_conditional | fu01_obstruction / REVIEW_gauge_orbit.md |
| Final integration and domain/normalization scope | root | fu01_density / REVIEW_packet.md |

The review files state authorship overlap and their exact accepted scope.
They are internal distinct-agent AI reviews, not external human review
or machine-checked formal proof. No Lean declaration or build is claimed.
The existing Gemini comment on #256 explicitly reviewed only 84406798;
it is not counted as review of this new followup.

## Repository checks and explicit integration exception

Actual commands and stdout/stderr are in repository_checks.json:
~~~sh
python3 -I -B coordination/manage.py check
python3 -I -B coordination/test_manage.py
python3 -I -B docs/maintenance/research_index.py --check
~~~

The coordination check passed: 39 tasks, 21 PR snapshots, pinned
assessment intact. All 10 coordination rejection tests passed.
These certify metadata only.

The read-only index check returned exit 1: INDEX.md is stale after
adding this subdirectory. The current user instruction explicitly says
not to change the shared index. Therefore no regeneration was run and
its existing bytes are preserved. This is an openly deferred integration
check, not a passing gate. No scoring, ownership or shared-history edit
is made to resolve it.

The provenance verifier is:
~~~sh
python3 -I -B "$P/verify_manifest.py"
~~~
It checks all recorded file/input hashes, distinct review bindings and
the bounded change scope. The staged diff is checked with git diff
--cached --check; its path list is checked against this directory only.
Publication will retain draft status. No merge is attempted.

## Next mathematical input and handoff gate

For the actual Q_eta and pi_s of normalized_dual.md, estimate
delta_N=-E_pi_s U_81^Q_eta(-P) from below, keeping its sign. Then bound
the actual conditional excess U_81^Q_eta(M_T-rP) under the same pi_s.
The degree-eight one-link Pfaffian moment representation gives
E_Q(wP)=E_Q p/E_Q p_s once its global coefficients are supplied; it does
not compute E_Q(p/p_s) or the optimized positive-part integrals by a
ratio of moments. Bounding the actual E_pi_s E_Q(wP) is another route.
Global signed cofactor/tail bounds and the actual exterior average
still require control. A source-radius or exterior-law substitution is
not an admissible replacement.

The new local bound and orbit estimate do not establish scale-uniform
physical-source integrability or identify a tuned Ward root. C14 remains
open. The PR is handed back as a bounded draft: the shared-index
integration check is deferred by instruction, and this followup has no
new external review or requested merge authorization.
