# Independent general-analysis extensions

This archive adds six exact general-analysis modules from PR #1849 (head
`e0106b71bab913caf3268461b7142bcba22d1417`) and one from PR #1861 (head
`81f246a2e661e48bf6ebfd31284c6c3c8ce606b7`) to the prior 11-module
standalone Schwartz kernel archive. The same proof file Git blob hashes
are present at the reported independently replayed commits
`034ebfe92` and `a5447b63c`, respectively.

* `SchwartzKernel.Flat.constant`: a locally bounded separately linear
  functional of two compactly supported Schwartz test functions, with
  support differences avoiding a closed countable set, is a common
  constant times their two integrals if it vanishes on derivatives.
  The domain is an open convex set in a finite-dimensional real inner
  product space of dimension at least two.
* `PointForm.Tame.exists_limit`: a linear functional in a subspace of
  Schwartz functionals with a common seminorm order and derivative
  closure has the same limit on all shrinking probability density
  sequences at a given point. The proof uses the already archived
  reproducing formula, rapid frequency decay and dominated convergence.

The physical leaves `SchwartzKernel/Pair.lean`,
`SchwartzKernel/Leaves.lean` and `PointForm/Field.lean` are deliberately
not archived here. They depend on LatticeDag interfaces and are outside
this independent general-analysis scope. No leaf realization, DAG scope
decision, construction assumption, or score is claimed.

From the repository:

```bash
python3 n1/research/schwartz_kernel_20261230/verify_general_extensions_standalone.py --sources-only
python3 n1/research/schwartz_kernel_20261230/verify_general_extensions_standalone.py --project n1/research/mass_gap_formal_20261227 --lean lean --jobs 1
```

The new wrapper first verifies the precise prior independent wrapper and
manifest, then checks all 18 source pins and the closed import graph. Its
optional fresh build checks 13 fully qualified general-analysis axiom
reports against the standard allowlist with Lean 4.19.0 and the pinned
built Mathlib dependencies. Neither Stack/DAG sources nor project
precompiled objects are accepted as inputs.

Validation provenance: the upstream author and independent same-model
reviewer report successful trust-zero builds on the checked source
commits. This archive independently verified exact source pins, closed
imports and the scientific scope. The new wrapper's source-only check
was executed; its full fresh build is not claimed as independently
replayed here. The original upstream full replay results are not
retrospectively attributed to the new wrapper.
