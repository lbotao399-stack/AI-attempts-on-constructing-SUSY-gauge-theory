# Reconstructed sectors on a coupling interval

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), D07.2, D08, D09, D12 and the U10, U13, U17 interfaces.
Guo Shaoyang is the human operator. OpenAI GPT-6.3 Astra (Codex) wrote and tested the formalization.

[`SourcedLimits.almost_every`](FaeEnd.lean) proves the following **conditional**
statement using the [original lattice targets](../lattice_gap_statement_20261229/LatticeGap/Final.lean).
Assume the lattice, energy, point and dynamical estimates in
[`EveryClaim`](FaeInput.lean#L45), together with one successful test for
scalar fields per selected programme. Then one family on the cut interval
has, for almost every coupling, a continuum and infinite-volume limit
along subsequences. Almost every vacuum of each such limit is pure, is
a Wightman theory, satisfies `SYM` and `NoNumber`, and has `Good`.
In particular this yields `FinalAE`, `Existence` and `Final`.

The two almost-everywhere quantifiers are nested. The subsequences can
depend on the coupling. The gap can depend on the vacuum. The family
retains the original geometry and inverse coupling at every index.
Residual masses on retained lattices come from the actual programme.
The theorem allows a new choice of residual masses on the full family.
It does not assert `FinalMassless` or identify a predetermined massive
family with the resulting one.

## Where to start

| Question | Statement | Proof |
| --- | --- | --- |
| What holds before supercharges enter? | [Selected limits](SelClaim.lean) | [Pure Wightman limit](SelEnd.lean) |
| How much of the disintegration is canonical? | [Two families over one centre](TwnClaim.lean) | [Unique packet unitary](TwnEnd.lean) |
| What can be checked with mixture data alone? | [Event measurements](MnuReport.lean) | [Finite report equivalence](MnuResult.lean) |
| Where do the lattice data enter? | [Ordered estimates](KrnClaim.lean) and [limit estimates](SglClaim.lean) | [Choice of mixtures](KrnEnd.lean) and [dynamics](SglEnd.lean) |
| How does a successful measurement give a limit? | [One programme](FaeInput.lean) | [Actual renormalization](FaeRead.lean) |
| How is the coupling interval preserved? | [Interval and thinning](FaeClaim.lean) | [Energy](FaeChoice.lean), [regulator](FaeRestore.lean), [family](FaeFamily.lean) |

The [proof guide](PROOF.md) lists the remaining hypotheses, gives the
order of choices in the finite tests and explains which earlier results
supply the closed inputs. In particular, no successful numerical report,
lattice estimate for the physical model, or unconditional mass gap is
claimed here. No score or construction scope change is requested.

## Reproduction

Use Lean 4.19.0 and the libraries pinned by the
[GoT verifier](../gap_of_theory_20261227/verify.py). Run from this directory.

~~~sh
python3 -I -B -W error junction.py --sources-only
python3 -I -B -W error junction.py --jobs 8
~~~

Use `--lean FILE` and repeated `--library DIR` for a separate toolchain.
The first command checks sources and generates the client. The second
compiles from source, recompiles the statement dependencies in a separate
directory, compares object bytes and replays the project in the kernel.
`--replay-only DIR` instead takes matching source and object files for
the first compilation. It still runs the independent statement build
and the kernel checks.

The [verifier](junction.py) extends the
[local polynomial density package](../overlap_local_cyclicity_20261230/README.md).
[Upstream pins](upstream.tsv) add 734 modules, including the native
lattice statement, DAG, sector and reconstruction proofs. If those
sources have moved, append `--upstream-at BASE_COMMIT` with the full
40-character local Git commit ID of the input revision listed below.
This reads only the named upstream blobs and applies the same SHA256
checks. The working tree is untouched. The two exact local notation
lines in `Recon.Proof.TowerSmooth` and `Recon.Proof.Contraction1` are
handled separately by the inherited lexical check. Both original files
reach Lean byte for byte.

The [declaration list](declarations.tsv) and [file hashes](SHA256SUMS)
cover 105 new Lean modules with 188 theorems, 112 definitions,
17 structures and 2 abbreviations. The client checks the exact types
of 55 endpoints against their pinned propositions.

### Verification record

The pinned inputs are present at
`8c62196c7e912322676b88bcccc40e9c2cefc553`. The Lean 4.19.0
(`6caaee842e94`) run used 112 workers for the independent statement
build and 128 workers for a separate full rebuild from the sources.
The project files compiled with `--trust=0`. The replay with matched
objects and the full rebuild produced the following results.

- The kernel accepted 4,343 project modules, 102,221 constants
  and 4,131 declaration checks. The 2,697 statement and support modules
  compiled separately with identical object bytes. An independent
  rebuild of all 4,343 project modules also matched every object.
- The transitive dependency check found only `propext`, `Classical.choice`
  and `Quot.sound` as axioms. Of the 55 new endpoints, 35 have no
  dependency on `GoT.SYM`, three refer to it without using a field,
  and 17 reach all 56 projections. Eight of those paths include
  `LocalStress.OneWard`. The lattice proof obtains the Ward input by
  [the current and charge identities](SglWard.lean), subject to the
  dynamical hypotheses above.
- The generated replay client has SHA256
  `9cb8b40cdb9a8823b407c416103bc8de3eb9a0901c2f0590dc5822a3357375e9`.
