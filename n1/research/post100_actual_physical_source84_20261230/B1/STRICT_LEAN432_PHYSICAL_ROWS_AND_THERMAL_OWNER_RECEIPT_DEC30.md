# Exact Lean 4.32 physical row and thermal owner replay

Author B1 source lane, 2026-12-30 UTC; Li Botao operator. No gate/score claim. Restored exact target compiler and pinned Mathlib by D01 setup lane after executor reset. Verified compiler `Lean (version 4.32.0, x86_64-unknown-linux-gnu, commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35, Release)`; Mathlib Git HEAD `81a5d257c8e410db227a6665ed08f64fea08e997`. Direct CPU1 isolated replay against that exact official unpacked cache, no shared Lake project changes.

Command, for each named module in dependency order:
```bash
L=${WORKSPACE}/referee-exact/run/elan/toolchains/leanprover--lean4---v4.32.0/bin/lean
P=${WORKSPACE}/referee-exact/run/project
D=${WORKSPACE}/b1-native432
export LEAN_PATH="$D:$(printf '%s:' "$P"/.lake/packages/*/.lake/build/lib/lean)"
"$L" -j1 --trust=0 -DwarningAsError=true --root="$D" -o "$D/$N.olean" "$D/$N.lean" > "$D/$LOG" 2>&1
```
Each final named command actually exited **0**; exact logs contain only the declared axiom reports, all [propext, Classical.choice, Quot.sound], no sorryAx. The output object pins below are recorded for provenance, not required for a source-only archive. Original source/log earlier pass on 4.19 is not the 4.32 replay; exact compiler commands above were executed anew.

| Module | Source SHA256 | Log file, SHA256 | Object SHA256 | Reports, exit |
|---|---|---|---|---|
| OriginalActualSixPhysicalRows851 | c14787cccf1b43b85cbd811c9d49ad7bd794c4e66892c235c24ff50968141fe9 | OriginalActualSixPhysicalRows851.v432-v2.log; 594e5c09cd7d3a005b88c2f1f2852119ffa62bd502a44e654d9a5123845c09f4 | c915efd25d859a23a4543300638ffd1d696eeb5fc97bd35ff53ad799de493d7c | 3, 0 |
| OriginalActualEnergyOccurrence851 | 06f9658af696cdf7635e45c642b9a2f4cbda98d93a0387a465dd5f000d2c83ed | OriginalActualEnergyOccurrence851.v432.log; 68ceed1ce6b9b79a494f0504401d7752028109bb699c22bf8634a19ceead63e7 | 4bd40041c69aa47c5f2ad747621fef89664d940393aa4911f8ba9aa5fad7620b | 1, 0 |
| OriginalActualThermalGlobalOwnerContraction851 | d9b992c93c4856654d29f56aa61cef4af0c008eada291bbc6f1a2f4d5163ca14 | OriginalActualThermalGlobalOwnerContraction851.v432-final.log; dc8816c20eb72c1cddca69b07820d82c9223c392157083c20c9e5a7ee306f07d | 5437af724b85c08ec6f490a0b9bd89f7fb297a9c69e9c5f864ee68c6e187edde | 4, 0 |
| OriginalActualThermalWeightedInnovation851 | 8ddc777e818a81a6cd2973c718b03898a93f2d2e293d3fd4fa8c71e5bbb5ce87 | OriginalActualThermalWeightedInnovation851.v432-final.log; 38fef14b0708ee70f11943aceed6a7c548273b9b19eaf1ae576d09018ead650c | a0e2d0951c7c01b2d93786f2dee222fef97bf0aa170514f44ce223cd6a2d963d | 4, 0 |

Six physical rows: exact archived 4.19 source from #2013 SHA 867c148ccaeb87414da5b1a573ad09a0e4452c1916a1d0df8c86f7c69cc4ad11; **only** removed newly unused `Finset.sum_add_distrib` simp argument for 4.32 linter. Actual typed fine/noise/coarse, mismatch, complement and defect signed identity, no independent isometry assumed. Reports dot_adjoint, dot_gram, sixRows_identity. EnergyOccurrence is EXACT original #2017 source 06f9658; imported the replayed six-row module; report rawAllRows. Distinct true energy types and same selected affine minus, mean plus retained in actual finite label sum, no quantitative physical price inferred.

Global owner: literal physical input owner partition and unique Option-valued outgoing physical W column owner, unassigned columns zero, true Q cross block and M output assignment imply exact sum of quadratics and global contraction from local contraction. Reports quad_parts, outColumn_part, outSq_parts, global_owner_contraction. Local weighted innovation: Z=diag(w)T, P=ZBZᵀ with true symmetric left inverse of Gram, G actual symmetric idempotent retained marker, A actual normalized outgoing columns AᵀA=I, 0≤w≤1 physical square-root weights. Exact Q=GPG and M=G(1−P)diag(w)A satisfy quadratic Q+MMᵀ≤I; no extra local contraction premise. Reports weightedP_symm, weightedP_idem, innovation_contract, actual_weighted_innovation. Actual physical gap, normalized column construction and pre-integration output owner join still named, no entire selected source or grade. B7 independent static scientific ACCEPT both final corrected-header hashes above, actual global/local scope; no own replay claimed. Previously independent B7 static ACCEPT archive six-row and EnergyOccurrence; six-row theorem unchanged except lint.

All four above source files and logs are exact final current files in b1-native432. No other toolchain or temporary failing candidate credited.
