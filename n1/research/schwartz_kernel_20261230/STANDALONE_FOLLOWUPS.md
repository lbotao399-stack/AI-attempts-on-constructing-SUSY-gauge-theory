# Independent general-analysis followups

Five new exact general-analysis proof modules, independent of the typed
sector/DAG leaves, accompany the previous 18-module standalone archive.

* PR #1898 at `8c07e30b304ebcff3ed2924d9a081b7198ac0252`: `Shell.Finite`,
  `Shell.Smear` only. Finite-dimensional pointwise linear-form limits and
  separating-form convergence to zero; compactly supported convolution
  smearing and shrinking-support, bounded-L1 approximate identity.
* PR #1869 at `e57715237f73582b6d82d6c81555c076af7d51e9`:
  `SectorRoot.Root` only. A positive bounded Hilbert operator has a
  selfadjoint square root in the closure of its real generated algebra.
* PR #1876 at `85c0327f2c3d84d7bbc86c35d0b2fcdff64b5117`:
  `PointForm.Limit`, `PointForm.Rapid` only. Local shrinking-density limit
  for a sequence of functionals with uniform atom decay and pointwise
  convergence, and rapid-decay estimates closed under finite sums.

The exact proof-directory hashes were checked against the respective
reported author/independent same-model replay commits `2073ffd59`,
`89a1620c1`, `db30ecb1a`; all proof file hashes in each directory
matched their latest head. The physical leaves, statements about
ShellLimit, LocalWard, AuxiliaryTransfer, Localization, ProductsConverge
and their GoT/WardLib/LatticeDag imports are deliberately excluded.
No node realization, sector assumption, #1713 scope decision or score
is claimed.

Run from the repository:
```bash
python3 n1/research/schwartz_kernel_20261230/verify_general_analysis_followups_standalone.py --sources-only
python3 n1/research/schwartz_kernel_20261230/verify_general_analysis_followups_standalone.py --project n1/research/mass_gap_formal_20261227 --lean lean --jobs 1
```

The new wrapper verifies the exact previous standalone extension wrapper
and manifest (which in turn verify the base archive), the five new
proof source hashes, and the closed import graph. An optional fresh
compilation uses only pinned external built dependencies and 23 exact
project sources, Lean 4.19.0 trust-zero, with 21 exact fully qualified
general-analysis axiom reports. No precompiled project objects or
physical leaves supplied. The source-only check was executed; the new
wrapper's full build is not claimed as locally replayed. Upstream
reported replays remain separately attributed.
