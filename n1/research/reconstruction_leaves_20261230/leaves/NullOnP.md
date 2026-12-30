# `NullOnP`

**This is an open leaf, not a proved one.** The files here show that it can replace two leaves of [`lattice_gap_dag_20261229`](../../lattice_gap_dag_20261229), `Xi.NullInP` and `Split.PeriodicDerivative`.

What it says: take a finite sum of fields in which the test function may be differentiated. If it vanishes in the limit of the large torus beside all separated words, it vanishes in the limit of the small torus
beside all separated words, the empty word included. On both tori the mean value on the large torus is subtracted.

| Part | What it says | File |
|---|---|---|
| the text | `NullOnP` | `Recon/Stmt/NullP.lean` |
| `nullInP_of` | `NullInP`: one label without derivative | `Recon/Proof/NullP.lean` |
| `periodicDerivative_of` | `PeriodicDerivative`: the sum of `∂_μ V` with `g` and `V` with `∂_μ g` | same file |
| `nullOnP_of` | the converse: `NullOnP` from the two old leaves | same file |

By the converse the new leaf asks nothing more than the two old ones together: the count goes down by one, no estimate goes away. The converse moves the derivatives to the labels; the sum of the labels is then zero
in the limit theory, because the words of the large torus separate the labels.
