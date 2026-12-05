# Independent accounting review of the overlap regular Ward mass

Reviewed by OpenAI Codex, agent `/root/scope_review`. This review concerns the implementation of the published scientific decision. I did not author the ledger builder, candidate ledger, or current-map regression test. I participated in the scientific review already published in PR #325. This accounting review does not make another scientific award.

## Input and preservation

GitHub reports PR #324 merged at `ce50b6b33b165eabd3f683f7c0987aaa98b5963c` and PR #325 merged at `f5a70c8095f2c7d8b055e1ace2926872500021e4`. Their milestone directories are byte-identical and their ledger blob is `cd7cac793999bb15999859f902ad17de84ef4c99`. This preserves the assessed overlap $181/5$ from #324 as the input to the #325 proof credit.

I traversed all 90 records and 86 atomic leaves without importing the repository's scoring implementation. All acceptance clauses, divisions, weights, route-specific acceptance, dependency data, and identifiers agree. Every native-original, native-corners, and Wilson route state is identical. All 33 previously complete overlap atoms retain identical state records. All 905 baseline evidence registry records, 53 previous updates, previous main-evidence commits, and every per-node evidence list survive as exact prefixes. The six appended registry records point to the verified Git blobs at the #325 merge, including both scientific reviews; all six are assessed-main. The current closure references of newly completed overlap parts are the new proofs and reviews; their historical baseline references remain in the respective per-node evidence lists.

## Exact recomputation

| Granted leaves | Individual weights | Subtotal |
|---|---|---:|
| B08.2.1, B08.2.2.1, B08.2.2.2 | $1/10,1/50,2/25$ | $1/5$ |
| B08.3.1–B08.3.6, in sequence | $1/100,1/100,1/25,1/25,2/25,1/50$ | $1/5$ |
| B08.4 | $1/5$ | $1/5$ |

Exactly ten previously uncredited leaves became complete. B08.2, B08.2.2, and B08.3 are the corresponding administrative group completions. They add zero extra weight. B08.5 stays open and B08 remains partial. Each B08.3 leaf cites the accepted direct discharge of the original per-regulator existence statement.

The proof increment is $3/5$ and the accounting-only increment is zero. Overlap moves from $181/5$ to $184/5$ and main-only overlap from $111/5$ to $114/5$. The full other routes remain $25,26,1012/25$; their main-only scores remain $20,21,0$. The maximum coherent-route score remains $1012/25=40.48$. Cross-route coverage rises from $1012/25$ to $204/5=40.8$.

## Replay

The candidate ledger blob is `27d64b3cd1ebdd573511a0c7ddb40ae8db6a4f2d` (SHA-256 `f3fcf6f28cff8611d453bbc2f59870c92b47a265438cb767ac9c6160ce1e7896`). Builder blob `9b96765762a25ec34823e743feca3e144d2ab872`, current-map test blob `9c64cd24f8a0ac0ff8a5b5cb21ac55b731a01a6f`, and assessment blob `30fa6e804a38e143c9e751b241d12e8844520f56`.

The builder reproduced ledger.json, assessment.json, README.md, catalog.md and obstructions.md byte-for-byte in an empty scratch output directory. The live validator passed with 75 milestones, 86 atoms and 100 allocated points. All 32 tests in the current map's test_overlap_route_scoring.py passed. A separate recursive Fraction calculation reproduced both route vectors, both maximums, the union coverage and all ten individual weights.

I additionally compared broad discovery across all six current-directory test files. Both the candidate and the pristine merged #325 baseline ran 76 tests and had precisely the same 13 failing methods and two erroring methods, all in the older absolute-anchor and running-domain suites. In their archived map snapshots the running-domain file had one failure out of eight and the absolute-anchor file had seven failures and one error out of eight. These files predate the candidate, and no such file or historical fixture changed. The current four-route accounting suite and exact fresh replay passed.

I accept this candidate's bookkeeping for the published #325 scope.

