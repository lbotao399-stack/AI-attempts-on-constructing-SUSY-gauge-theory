# Actual validation record

Human operator: Guo Shaoyang. Execution: already authorized
MacBook-Pro-3.local through RDC. Date: 1 December 2026, Asia/Shanghai.
All scientific verification was CPU-only. No full N=36 gauge integral,
GPU run, new machine, credential transfer or mode change was used.

## Immutable inputs

- main: e071c72aa4c73ff5faa50a160e38365ca1f70cc9.
- PR #245: 6e08bd5efbb9995ed377675402aa3961b269e509.
- PR #223: c9db87beb60f435f279905616445aeb4fd897132.

The ten complete imported files are pinned by commit, path, Git blob
and SHA256 in sources.json. The distinct reviewer independently
compared each with git show COMMIT:PATH. All matched.

## Exact scientific replay

Actual author command, from the isolated checkout:

    cd /tmp/shaoyang-susy-pro-20261201-p03
    /tmp/shaoyang-susy-01-venv/bin/python -I -B n1/research/shaoyang_b08_correlated_histories_p03_20261201/verify.py

Environment: Python 3.14.7, SymPy 1.14.0.
The existing environment was reused; no project dependency was upgraded.

| Program | What it checks | Result |
|---|---|---|
| verify_covariance.py | Noncommuting rational SU(2) forest/cycle coordinates, AP color covariance, full clover singlet identity, exact Haar moments and degree constants, bilinear covariance subtraction | PASS |
| verify_alignment.py | Original 3/4 and 12 Casimirs, complex Dirichlet minimization, exact alignment, forbidden variable-lambda control | PASS |
| verify_product_tail.py | All four product-pole quadrants, logarithmic tail coefficient, moment threshold, log-squared divergence, correct physical/current normalization | PASS |
| verify_fractional_moment.py | Exact layer-cake split, two independent histories, all-link exponent, one-link fractional exponent and retained scales | PASS |

The aggregate author's initial run passed with ten source files,
ten protected inherited files and zero packet writes. The distinct
reviewer ran the same full checker independently and obtained PASS,
then bound 23 scientific files in review_bindings.json.

After those bindings were written, the author's final bound-byte
replay also passed: four exact programs, ten sources, ten protected
files, 23 reviewed-file bindings, zero packet writes, no GPU.
The actual machine-readable output is verification.json. Replays
of the same programs do not count as new primary scientific evidence.

## Negative controls that are actually exercised

- Noncommuting quaternion products detect incorrect tree-gauge order.
- A cycle-dependent lambda with F=(1,h), G=hF gives covariance -1/4,
  despite pointwise parallelism. Only a constant lambda may be removed.
- The complete complex fixture has covariance 1/4-I/4 and derivative
  Gram 589/1152; real-only covariance handling would change it.
- K=st cancels the two fieldwise poles and removes the tail.
- K=-1 retains the product pole; deleting log R gives a false asymptotic.
- Sharing the diagonal instead of two independent histories gives
  R^(-1), rather than R^(-2)log R.
- The allowed fractional exponents stay below two; no L2 conclusion
  follows from the all-link or one-link sublevel theorem.

These are finite algebra and integration controls. Their finite
measures are not substituted for the original physical law. The
physical claims rely on the written proofs and the byte-pinned
analytic inputs at their stated scope.

## Corrections and unsuccessful harness attempts

The first standalone fractional-moment checker did not simplify a
square of positive symbolic powers to the identical expression, even
though the unsquared integral difference simplified to zero. The
checker was corrected by canonical positive-base power simplification;
the mathematical estimate was unchanged. Its subsequent author and
independent replays passed.

The reviewer identified a nonportable absolute source path in the
product-tail checker. Both source checks now use the vendored files
relative to the script. The reviewer also required the explicit
Pf(CD_W)/Pf(C) orientation and corrected the sign wording of u
in m=-u. The bound final files contain these changes.

The quantitative route still lacks the actual B08 cycle-source
second moments or their signed cancellation. That is a missing
physical estimate, not a failed finite script. The physical L2 route
has a proved obstruction on the specified nonexceptional masses.

## Repository checks and file preservation

Actually run from the checkout:

    python3 -I -B coordination/manage.py check
    python3 -I -B docs/maintenance/research_index.py
    python3 -I -B docs/maintenance/research_index.py --check
    git diff --check

The coordination check preserves 39 tasks, 21 historical PR snapshots
and the pinned assessment. It certifies bookkeeping only.

Only this packet and its single generated research-index row are
in scope. Ten protected inherited files include the ledger,
assessments, task ownership registry and shared discussion. Their
Git blobs remain equal to the input main. Output commits, remote
readback and the draft PR are recorded in the publication handoff.
