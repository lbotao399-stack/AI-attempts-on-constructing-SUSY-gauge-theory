# Reproducibility and verification scope

**24 November 2026.** The analytic claims are in the proof documents and
the independent review records. The programs below check exact finite
algebra, signs, source coefficients, and the recorded rational factors.
They do not establish the uniform analytic estimates by numerical testing.

## Reproduce

From the repository root:

```bash
python -I -B n1/research/stage25_20261124/verify.py
```

The driver checks the directory's SHA-256 manifest, runs the four
programs, and compares their complete JSON outputs with the committed
certificates. It uses the current Python executable in isolated mode and
disables bytecode output. The calculations use exact rational or Gaussian
rational SymPy arithmetic. They do not use stochastic sampling or
floating-point tolerances.

The replay environment is Python 3.12.14 with SymPy 1.14.0. The source
programs use the repository's existing SymPy dependency and avoid the
newer integer `bit_count` method. No new numerical or simulation package
is required.

## What each program checks

| Program | Exact checks | Independence and scope |
|---|---|---|
| `verify_physical_sources.py` | 30 complete Majorana source/trace comparisons at one, two, and three time slices; both temporal closures; a nontrivial rational SU(2) holonomy; 12 full Fock conjugation identities; 24 positive principal minors; a zero-vacuum/nonzero-source case | Uses the preceding contribution's full Majorana assembly and Pfaffian routine; compares its complementary minors with the newly derived Fock source expression |
| `verify_source_signs.py` | Every source monomial in a three-slice one-mode chain and a two-slice two-mode chain: 64 + 256 = 320; odd insertions, complex non-diagonal slice matrices, pairing terms, and coincident contact order | Separate graded exterior-algebra implementation; no shared Majorana assembly or Pfaffian code |
| `verify_full_native_determinant.py` | 18 coefficients through degree six in three nonlinear-average examples with unblocked zero modes; required fifth-link-degree contributions from operator degrees one through four; nonlinear curvature polynomial; rational heat/Taylor constants | Recursive Pfaffians provide the independent scalar coefficients; these finite structural examples do not replace the analytic native operator |
| `verify_native_sources.py` | Six complex Gram cases plus dependent tests; all 128 even source subsets; 28 nonlinear two-parameter coefficients through degree six; all 64 retained coarse/source coefficients at a singular coarse kernel | Independent exact matrix and exterior-polynomial calculations; no inverse of the zero coarse kernel |

The two singular cases answer different bookkeeping questions. The
Wilson complete-Majorana test has vacuum coefficient zero and saturated
twelve-field coefficient `-1/4096`. The native finite Schur test has a
gapped fine operator, an identically zero coarse quadratic kernel, vacuum
coarse integral zero, and saturated two-source coefficient `-6`. They
verify that source information survives a vanishing vacuum coefficient.
Neither case is offered as evidence for a nonzero continuum correlation.

## Analytic review

The Wilson proof was reviewed separately for its source ordering,
half-conjugation estimate, physical trace and holonomy, Hamiltonian domain,
and fixed-spacing spacetime subsequence. The coordinating proof of
source quasilocality was independently checked, including all displayed
constants and uniform finite-range approximations.

The native determinant proof received two independent agent reviews of
the complex relative heat comparison, localized smoothing trace bounds,
Cauchy estimates, tree sums, and cutoff qualifications. Its source module
was independently checked for the exterior-power Gram estimate, source
counting, exact derivative partitions, and common-domain compatibility.

The original reconstruction and native gap remain pinned analytic
inputs. The contribution does not claim that every theorem in those
sources was reconstructed independently in this stage. These reviews
are agent reviews, not external human refereeing or formal verification.

## Publication integrity

The starting tree is the exact tree of commit
`11cdc3207decc85fb4fb053057bf122dde6e9be2` from pull request 6. Its main
ancestor is `f554a6aee0f0eb2e94b859e9d5c4d917a316ff73`.

Before publication, main advanced to
`918102f0e7b1760d0ef2eda197b018b5b2d87963`. All eight changed Git blobs
were verified in an isolated read copy. An independent reviewer read
the new center-anomaly and supercurrent additions and ran their two
companion exact programs successfully. The pinned analytic inputs used
by this contribution were unchanged. The newer main files are not
included as modifications in this contribution.

`manifest.json` records the SHA-256 of every other file in this directory;
the manifest excludes itself. The publication procedure separately
compares each GitHub blob SHA against the hash of its local bytes. The
working repository is left with an exact committed snapshot. Existing
research notes and previous certificates are not overwritten.
