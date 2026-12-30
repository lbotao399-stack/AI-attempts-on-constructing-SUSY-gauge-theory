# Lean verification and fresh replay instructions

The input revision for the upstream files is `373b9d492b2b61ca2f368438e932fe07c28f9c23`. The local modules live beside this file. [sources.json](sources.json) identifies every source by path, SHA-256, direct imports and number of axiom queries. The default dependency location is the sibling formal project with its locked Lake dependencies built for Lean 4.19.0. Run from the repository root.

```sh
p=n1/research/overlap_connected_scalar_and_chiral_windows_20261230
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --jobs 1 --out "$(mktemp -d)/proofs"
```

The integrated check used Linux x86-64, Python 3.10.12 and Lean 4.19.0 at `6caaee842e94`. It used an absolute `--lean` path and one `--library` per dependency build root from the same manifest, with one thread per Lean process. The commands above reproduce the result from sources. For the recorded integration we reused 33 previously checked project modules after verifying every source, object and individual report against [the archived identities](objects.tsv). Only the new entry and the combined audit file were compiled in this integration. The verifier checks the dependency graph, rejects unexpected output, and uses `--trust=0`. A second file imports only `XuGap.ConnectedChiralWindows` and repeats the 133 package axiom queries. The allowed axiom set is `propext`, `Classical.choice` and `Quot.sound`.



```text
PASS 33 prior modules matched by source, object and report hashes. New entry checked with 133 queries from one import, standard axioms only.
Elapsed 54.7s
```

| Artifact | SHA-256 |
| --- | --- |
| Lean executable | `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023` |
| Lake manifest | `ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936` |
| Source lock | `d0c0c859b3653529347e36b9745f5f1421e6952375d0fda6b900fac72273e12d` |
| Verifier | `c496ab4ec7337e0c2543e2a3e95fd016fb4c52c11128f2c267e549eabe299f76` |
| Public check log | `888549cd3262763f2c666c5597c62bfbcc3f9ab7dddfcd39c850a3ed2bf2e9eb` |
| Archived run input inventory | `e1496e3bc577eaf25758ead1dfcf4a8adebaf3491a9ebbe5ea8d6321d00fc6d1` |
| Archived run receipt | `ba34d2412d9a99e8591848755f3eba33c300df1790bc14bd920e3a6bf8967bf2` |

The object and original report inventory has SHA-256 `ced433e76b424f0603c5ef7c7764e035a81c492c98a94bfc9c1d5987528c4c48`. The archive inventories include run-specific data such as timing and the execution wrapper. A fresh run can compare source hashes, names and axiom sets directly. Elapsed times can vary.
