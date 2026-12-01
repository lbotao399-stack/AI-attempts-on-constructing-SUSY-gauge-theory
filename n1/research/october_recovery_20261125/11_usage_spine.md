# 11 — Quantitative dependency spine (October pure Yang–Mills build)

Source root for Lean pointers: `submissions/openai-20261028/submission/` (paths below are relative to it; `verification/…` is `submission/verification/…`).
Machine-readable companion: `11_usage_spine.json` (same directory).

Tags: **FORMAL** = transcribed from a Lean statement/definition or from a generated verification file; **DERIVED** = computed or read from the files named; **ASSESSMENT** = assessment text (not used in this digest).

Headline codes (order of `verification/joint-headlines.txt`):

| code | headline theorem | file:line | $\lvert W_k\rvert$ | $\lvert\bigcup_{j\ge k}\mathrm{cl}(H_j)\rvert$ | modules in import closure |
|---|---|---|---|---|---|
| H1 | `YangMills.jointExistence` | `Solution.lean:4` | 1 | 100168 | 9467 |
| H2 | `YangMills.constructed` | `Construction.lean:15` | 1 | 100167 | 9466 |
| H3 | `YangMills.su2Simple` | `ConcreteSU2.lean:12` | 1 | 100166 | 9469 |
| H4 | `YangMills.su2Theory` | `ConcreteSU2.lean:15` | 344 | 100165 | 9469 |
| H5 | `YM.Nonperturbative.existence` | `YM/Nonperturbative/Headlines.lean:19` | 36 | 99821 | 9456 |
| H6 | `YM.Nonperturbative.continuum` | `YM/Nonperturbative/Continuum.lean:52` | 1 | 99785 | 9454 |
| H7 | `YM.Nonperturbative.continuum_with_position_tests` | `YM/Nonperturbative/Continuum.lean:28` | 27484 | 99784 | 9454 |
| H8 | `YM.Contacts.Solstice.celestial` | `YM/Contacts/Solstice/Result.lean:78` | 1683 | 72300 | 5632 |
| H9 | `YM.Pert.Position.finite_leading` | `YM/Pert/Position/Crest.lean:13` | 1 | 70617 | 5375 |
| H10 | `YM.Pert.Position.normalized_four` | `YM/Pert/Position/Four.lean:56` | 5 | 70616 | 5382 |
| H11 | `YM.Pert.Parity.parityEndpoint` | `YM/Pert/Parity/End.lean:21` | 1795 | 70611 | 5391 |
| H12 | `YM.Pert.Parity.low_read` | `YM/Pert/Parity/EvenLow.lean:44` | 491 | 68816 | 5386 |
| H13 | `YM.Pert.Asymptotics.comparison` | `YM/Pert/Asymptotics/RawAxis.lean:36` | 9 | 68325 | 5392 |
| H14 | `YM.SharpGram.habitat` | `YM/SharpGram/Measured.lean:11` | 63770 | 68316 | 6118 |
| H15 | `YM.SharpGram.inletFirst` | `YM/SharpGram/Clauses.lean:126` | 132 | 4546 | 5506 |
| H16 | `YM.SharpGram.outletFirst` | `YM/SharpGram/Clauses.lean:120` | 199 | 4414 | 5506 |
| H17 | `YM.Independent.Core.point` | `YM/Independent/Core.lean:49` | 4215 | 4215 | 6184 |

$W_k$, cl: see 0.1. Last column: number of project files in the transitive import closure of the headline's file (DERIVED, 0.3).

---

## 0. Content of the usage files and of the derived graphs

**0.1 FORMAL** (`verification/Usage.lean:24-39`).

```lean
  let mut todo := roots.toArray.map fun n => (n, n, Name.anonymous)
  ...
  while !todo.isEmpty do
    let (n, root, parent) := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    ...
    used := used.insert n (root, parent)
    let mut refs := ci.getUsedConstantsAsSet
    if let .inductInfo i := ci then
      for other in i.all do refs := refs.insert other
    for child in refs do todo := todo.push (child, root, n)
```

**DERIVED** (same file). Let $\mathrm{cl}(H)$ be the set of project declarations reachable from $H$ through the constants of types and values.
1. `declaration-usage.tsv` has one row per declaration; `immediate_user` is the parent in one depth-first tree, `headline_witness` its root (l.35, l.57-58). The set of all users of a declaration is not in the file.
2. Roots are taken from the back of `todo`: order $H_{17},H_{16},\dots,H_1$. Hence $W_k:=\{d:\ \text{witness}(d)=H_k\}=\mathrm{cl}(H_k)\setminus\bigcup_{j>k}\mathrm{cl}(H_j)$; $W_{17}=\mathrm{cl}(H_{17})$; $\sum_{j\ge k}\lvert W_j\rvert=\lvert\bigcup_{j\ge k}\mathrm{cl}(H_j)\rvert$.
3. A directory all of whose used rows have witness $H_k$ contains no declaration of $\mathrm{cl}(H_j)$, $j>k$; membership in $\mathrm{cl}(H_j)$, $j<k$, is not recorded.

**0.2 FORMAL** (`verification/usage.log`): `USAGE_PASS headlines=17 project=250319 used=100168 outside=150151 modules=9469 modulesWithNoUsedDeclaration=2946`. Status counts in the TSV: `used` 100151, `headline` 17, `outside` 150151.

**0.3 DERIVED** (parse of the `import` lines of all `.lean` files under `YM/` and at top level; `verification/` excluded). 9473 files (9457 under `YM/`, 16 at top level); 22449 project-internal import edges; 2221 import lines naming a `Mathlib` module, 5 naming `Lean`.

**0.4 DERIVED** (textual reference graph; built from the source files and the `source_line` column).
- Nodes: declarations with a source line; indented fields/constructors of an inductive type are merged into the type. 119601 nodes, 63002 of status `used`/`headline`.
- Text of a node: from its line to the next declaration line of the file, cut at the first command line (`variable`, `open`, `namespace`, `section`, `end`, `include`, `notation`, …); comments and strings removed.
- Edge kinds. **N**: an identifier resolved by the namespace rule (prefixes of the declaring namespace, then `open`ed namespaces; target in the import closure; names bound in the declaration or by `variable` skipped). **V**: a section variable named in the signature (theorems) or text (definitions) whose type contains the reference. **P3**: field notation `x.f` with a unique candidate `T.f` such that `T` is referenced by the same declaration. **P1**: unique declaration `….f` in the import closure. **P2**: unique candidate in the namespace chain or an opened namespace. **P4**: unique candidate with `T` referenced in the same file.
- Not represented: constants inserted by elaboration (instances, coercions, `simp` sets, notation, tactics).
- Check against the TSV: of 70377 pairs (declaration, immediate_user) with both ends at source level, 62532 are edges of the graph (0.8885). Of 679837 edges leaving a used node, 1412 end in an `outside` declaration (necessarily false); rate by kind: N 0.0012, V 0.0007, P3 0.0016, P1 0.0077, P4 0.0022, P2 0.0386.
- Transitive closures of this graph are not used for counts: $\lvert\mathrm{cl}(H_{17})\rvert$ at source level is 2312 (TSV), the closure in the textual graph has 6086 nodes. Used below: single edges, and paths each edge of which is cited with file and line.

---

## 1. (a) Top-level directories

**1.1 DERIVED** (`verification/module-usage.tsv`, `verification/declaration-usage.tsv`; grouping by the first path component of the module). Columns: files (files with $\ge1$ used declaration); declarations; used (including headlines); witness attribution of the used rows ($W_k$ of 0.1).

| directory | files (with used) | declarations | used | witness attribution |
|---|---|---|---|---|
| `YM/FullVolume` | 653 (632) | 23548 | 6826 | H7:6826 |
| `YM/Next` | 693 (542) | 23424 | 15655 | H14:15448, H17:112, H11:50, H7:37, H4:5, H16:3 |
| `YM/PhysicalNext` | 874 (709) | 20949 | 8743 | H14:8690, H17:36, H7:13, H11:4 |
| `YM/RG08` | 857 (467) | 20187 | 6915 | H7:6915 |
| `YM/Push` | 553 (225) | 15009 | 4833 | H14:4265, H7:494, H11:37, H17:34, H12:2, H16:1 |
| `YM/TraceExtension` | 718 (708) | 14551 | 9051 | H7:8850, H17:200, H11:1 |
| `YM/UVExtension` | 509 (491) | 13112 | 5742 | H14:5742 |
| `YM/RemainderComparison` | 322 (128) | 12492 | 1295 | H7:1295 |
| `YM/AnalyticNext` | 554 (352) | 10615 | 4671 | H14:4348, H7:307, H17:16 |
| `YM/AnalyticBridge` | 421 (254) | 10245 | 4413 | H14:4402, H7:11 |
| `YM/MergeProof` | 428 (426) | 8534 | 3291 | H14:3060, H17:172, H11:50, H7:6, H16:3 |
| `YM/Further` | 284 (51) | 7982 | 789 | H14:761, H7:28 |
| `YM/Extra` | 232 (120) | 6648 | 1973 | H14:1816, H12:49, H17:46, H7:38, H11:17, H16:6, H15:1 |
| `YM/Planned` | 197 (81) | 4841 | 1315 | H14:1222, H7:87, H17:4, H11:2 |
| `YM/OPE` | 211 (186) | 4410 | 2216 | H14:1318, H7:601, H17:258, H8:28, H16:6, H5:5 |
| `YM/WilsonBulk` | 161 (46) | 4065 | 386 | H7:386 |
| `YM/Work` | 169 (166) | 3442 | 2990 | H14:2650, H17:285, H11:47, H16:5, H7:3 |
| `YM/MultipleContact` | 150 (8) | 3300 | 131 | H8:122, H4:9 |
| `YM/SectorNext` | 133 (67) | 3269 | 1249 | H14:1234, H7:14, H11:1 |
| `YM/Pert` | 115 (114) | 3147 | 2140 | H11:1491, H12:440, H7:168, H14:26, H13:9, H10:5, H9:1 |
| `YM/Contacts` | 75 (62) | 2748 | 1561 | H8:1532, H4:29 |
| `YM/RG05Readout` | 70 (19) | 2640 | 134 | H7:134 |
| `YM/UVNext` | 96 (51) | 2481 | 1097 | H14:738, H7:185, H16:111, H11:57, H15:6 |
| `YM/MultiNext` | 89 (26) | 2264 | 370 | H14:370 |
| `YM/Progress` | 63 (22) | 1559 | 391 | H14:387, H7:4 |
| `YM/RG12` | 75 (64) | 1531 | 588 | H7:588 |
| `YM/ProjectorNext` | 66 (4) | 1449 | 18 | H14:18 |
| `YM/Primitives` | 56 (15) | 1295 | 220 | H14:218, H7:2 |
| `YM/Extension` | 57 (0) | 1239 | 0 |  |
| `YM/PertExtension` | 33 (6) | 1150 | 98 | H7:95, H16:3 |
| `YM/Bid` | 18 (18) | 870 | 611 | H14:537, H17:66, H11:5, H16:2, H7:1 |
| `YM/EveryPhase` | 34 (34) | 833 | 628 | H14:528, H17:97, H5:2, H4:1 |
| `YM/SectorTools` | 34 (20) | 774 | 210 | H14:210 |
| `YM/RG` | 10 (10) | 766 | 524 | H17:269, H14:242, H7:8, H11:4, H16:1 |
| `YM/SharpGram` | 27 (27) | 720 | 337 | H14:268, H7:34, H16:29, H15:6 |
| `YM/R2I` | 20 (14) | 704 | 136 | H7:136 |
| `YM/ProofPorts` | 18 (5) | 594 | 58 | H14:56, H16:2 |
| `YM/Euclid` | 14 (13) | 585 | 381 | H17:198, H14:172, H15:6, H16:4, H8:1 |
| `YM/Slice` | 15 (15) | 534 | 443 | H14:443 |
| `YM/Cells` | 17 (17) | 505 | 364 | H14:271, H17:93 |
| `YM/Trace` | 16 (1) | 472 | 18 | H7:18 |
| `YM/Lattice` | 10 (10) | 422 | 346 | H17:202, H14:136, H16:6, H7:2 |
| `YM/Extraction` | 22 (22) | 392 | 313 | H14:264, H17:46, H16:3 |
| `YM/Pressure` | 7 (7) | 390 | 270 | H14:265, H17:5 |
| `YM/Shift` | 8 (8) | 388 | 263 | H14:169, H17:94 |
| `YM/Fields` | 7 (7) | 382 | 253 | H14:141, H17:108, H5:4 |
| `YM/Org` | 4 (4) | 325 | 163 | H14:147, H17:15, H11:1 |
| `YM/Branch` | 9 (9) | 320 | 234 | H14:232, H17:2 |
| `YM/Integration` | 32 (21) | 308 | 135 | H7:116, H17:12, H5:7 |
| `YM/Maxwell` | 9 (9) | 307 | 278 | H17:151, H15:95, H14:31, H7:1 |
| `YM/Source` | 6 (6) | 296 | 211 | H17:143, H14:57, H7:6, H16:3, H15:2 |
| `YM/Climb` | 4 (4) | 285 | 185 | H14:185 |
| `YM/Mink` | 4 (4) | 282 | 233 | H17:173, H14:59, H7:1 |
| `YM/Overlay` | 9 (7) | 279 | 56 | H14:50, H17:6 |
| `YM/Gauge` | 8 (8) | 277 | 257 | H17:209, H14:47, H16:1 |
| `YM/Ward` | 12 (12) | 276 | 240 | H14:239, H7:1 |
| `YM/Phase` | 6 (6) | 272 | 209 | H14:143, H17:66 |
| `YM/PREC` | 6 (6) | 269 | 177 | H14:111, H17:66 |
| `YM/Price` | 3 (3) | 264 | 140 | H14:110, H17:30 |
| `PublicTheory.lean` | 1 (1) | 262 | 89 | H4:89 |
| `YM/Labels` | 6 (6) | 246 | 210 | H17:195, H14:8, H16:6, H7:1 |
| `YM/Dash` | 7 (7) | 214 | 149 | H17:76, H14:73 |
| `YM/Analysis` | 11 (11) | 208 | 177 | H14:109, H17:53, H15:14, H7:1 |
| `YM/PCalc` | 4 (4) | 204 | 123 | H14:65, H17:57, H7:1 |
| `YM/OS` | 8 (8) | 199 | 144 | H14:91, H17:53 |
| `YM/RG17` | 11 (8) | 197 | 37 | H7:37 |
| `YM/Marker` | 3 (3) | 188 | 171 | H17:116, H14:54, H7:1 |
| `YM/Space` | 3 (3) | 180 | 154 | H17:127, H14:24, H7:3 |
| `YM/SNAG` | 5 (5) | 173 | 161 | H14:161 |
| `YM/Ground` | 5 (5) | 163 | 139 | H14:136, H17:3 |
| `ChallengeSpec.lean` | 1 (1) | 158 | 67 | H4:67 |
| `YM/Spin` | 6 (6) | 157 | 141 | H14:141 |
| `YM/Frontier6` | 3 (3) | 131 | 6 | H7:6 |
| `YM/Distribution` | 2 (2) | 130 | 103 | H17:51, H14:51, H7:1 |
| `YM/Compact` | 3 (3) | 125 | 119 | H14:119 |
| `YM/Corona` | 4 (4) | 119 | 119 | H14:116, H17:3 |
| `YM/Heat` | 5 (5) | 119 | 106 | H17:79, H14:26, H7:1 |
| `YM/Complex` | 3 (3) | 118 | 86 | H14:86 |
| `YM/Shoot` | 3 (3) | 117 | 74 | H14:31, H11:24, H17:19 |
| `YM/CellFourier` | 4 (4) | 116 | 86 | H14:75, H17:11 |
| `YM/UVExt` | 6 (1) | 115 | 2 | H7:2 |
| `YM/Laurent` | 4 (4) | 110 | 94 | H14:84, H17:9, H7:1 |
| `YM/Boundary` | 1 (1) | 105 | 50 | H17:31, H14:19 |
| `YM/Contact` | 3 (1) | 96 | 7 | H7:7 |
| `YM/Spec` | 1 (1) | 90 | 49 | H17:23, H14:16, H11:4, H16:4, H5:1, H15:1 |
| `YM/Exterior` | 3 (3) | 85 | 74 | H14:47, H17:25, H7:2 |
| `YM/Ovens` | 1 (1) | 83 | 50 | H14:50 |
| `YM/Ac` | 3 (3) | 71 | 59 | H14:58, H17:1 |
| `YM/Tree` | 2 (2) | 70 | 55 | H14:41, H17:14 |
| `YM/Nonperturbative` | 3 (3) | 69 | 22 | H5:14, H4:5, H7:2, H6:1 |
| `YM/Paley` | 4 (4) | 61 | 39 | H14:39 |
| `PublicView.lean` | 1 (1) | 60 | 49 | H4:46, H7:3 |
| `YM/Spectral` | 2 (2) | 56 | 24 | H14:16, H17:8 |
| `YM/Hilbert` | 1 (1) | 54 | 26 | H14:15, H17:11 |
| `YM/Vac` | 3 (3) | 52 | 43 | H14:37, H17:6 |
| `YM/Trace2` | 1 (1) | 51 | 1 | H15:1 |
| `PublicWilson.lean` | 1 (1) | 48 | 30 | H4:30 |
| `YM/Wilson` | 2 (2) | 43 | 41 | H17:21, H14:19, H7:1 |
| `YM/TimeKernel` | 2 (2) | 39 | 32 | H14:32 |
| `YM/Axis` | 2 (2) | 33 | 32 | H14:32 |
| `YM/LocalH` | 2 (2) | 28 | 26 | H14:26 |
| `YM/Examples` | 1 (1) | 24 | 21 | H4:21 |
| `YM/Spark` | 2 (2) | 20 | 18 | H14:18 |
| `HierarchyBridge.lean` | 1 (1) | 18 | 13 | H4:13 |
| `WilsonBridge.lean` | 1 (1) | 17 | 14 | H4:13, H17:1 |
| `YM/Analytic` | 3 (2) | 16 | 13 | H14:13 |
| `YM/Lane` | 1 (1) | 16 | 15 | H14:12, H17:3 |
| `TraceBridge.lean` | 1 (1) | 15 | 7 | H4:7 |
| `YM/Independent` | 2 (2) | 15 | 10 | H17:4, H7:3, H5:3 |
| `ContactSpec.lean` | 1 (1) | 5 | 5 | H4:5 |
| `ConcreteSU2.lean` | 1 (1) | 4 | 4 | H4:3, H3:1 |
| `YM/Integrated.lean` | 1 (1) | 4 | 4 | H14:3, H17:1 |
| `Construction.lean` | 1 (1) | 1 | 1 | H2:1 |
| `ContactBridge.lean` | 1 (1) | 1 | 1 | H4:1 |
| `Solution.lean` | 1 (1) | 1 | 1 | H1:1 |
| `YM/B70FreeStationaryConnection.lean` | 1 (0) | 1 | 0 |  |
| `YM/B70NonflatLogdetConnection.lean` | 1 (1) | 1 | 1 | H14:1 |

Totals: 9469 files with declarations, 250319 declarations, 100168 used. Files without rows in `module-usage.tsv`: `Challenge.lean`, `Verify.lean`, `VerifyJoint.lean`, `YM.lean`.

**1.2 DERIVED** (1.1 and 0.1 item 3). Directories whose used rows all have one witness:
- H1: `Solution.lean` (1).
- H2: `Construction.lean` (1).
- H4: `PublicTheory.lean` (89), `ChallengeSpec.lean` (67), `PublicWilson.lean` (30), `YM/Examples` (21), `HierarchyBridge.lean` (13), `TraceBridge.lean` (7), `ContactSpec.lean` (5), `ContactBridge.lean` (1).
- H7: `YM/FullVolume` (6826), `YM/RG08` (6915), `YM/RemainderComparison` (1295), `YM/WilsonBulk` (386), `YM/RG05Readout` (134), `YM/RG12` (588), `YM/R2I` (136), `YM/Trace` (18), `YM/RG17` (37), `YM/Frontier6` (6), `YM/UVExt` (2), `YM/Contact` (7).
- H14: `YM/UVExtension` (5742), `YM/MultiNext` (370), `YM/ProjectorNext` (18), `YM/SectorTools` (210), `YM/Slice` (443), `YM/Climb` (185), `YM/SNAG` (161), `YM/Spin` (141), `YM/Compact` (119), `YM/Complex` (86), `YM/Ovens` (50), `YM/Paley` (39), `YM/TimeKernel` (32), `YM/Axis` (32), `YM/LocalH` (26), `YM/Spark` (18), `YM/Analytic` (13), `YM/B70NonflatLogdetConnection.lean` (1).
- H15: `YM/Trace2` (1).

**1.3 DERIVED** (0.3; exact). Number of files of a directory in the import closure of the headline's file, for directories where at least one of the five columns is 0. A zero means that no declaration written in a file of the directory is in $\mathrm{cl}$ of that headline.

| directory | files | H7 | H8 | H11 | H14 | H17 |
|---|---|---|---|---|---|---|
| `YM/RG08` | 857 | 857 | 0 | 0 | 0 | 0 |
| `YM/TraceExtension` | 718 | 718 | 0 | 0 | 0 | 718 |
| `YM/FullVolume` | 653 | 653 | 0 | 0 | 0 | 0 |
| `YM/UVExtension` | 509 | 509 | 0 | 0 | 509 | 0 |
| `YM/RemainderComparison` | 322 | 322 | 0 | 0 | 0 | 0 |
| `YM/OPE` | 211 | 211 | 116 | 0 | 205 | 138 |
| `YM/WilsonBulk` | 161 | 161 | 0 | 0 | 0 | 0 |
| `YM/MultipleContact` | 150 | 150 | 150 | 0 | 0 | 0 |
| `YM/Pert` | 115 | 115 | 0 | 100 | 9 | 0 |
| `YM/Contacts` | 75 | 75 | 75 | 0 | 0 | 0 |
| `YM/RG12` | 75 | 75 | 0 | 0 | 0 | 0 |
| `YM/RG05Readout` | 70 | 70 | 0 | 0 | 0 | 0 |
| `YM/Extension` | 57 | 57 | 0 | 0 | 0 | 0 |
| `YM/EveryPhase` | 34 | 34 | 0 | 0 | 34 | 34 |
| `YM/PertExtension` | 33 | 33 | 0 | 0 | 30 | 0 |
| `YM/Integration` | 32 | 32 | 0 | 0 | 0 | 1 |
| `YM/SharpGram` | 27 | 27 | 0 | 0 | 25 | 0 |
| `YM/R2I` | 20 | 20 | 0 | 0 | 0 | 0 |
| `YM/Trace` | 16 | 16 | 0 | 0 | 13 | 0 |
| `YM/RG17` | 11 | 11 | 0 | 0 | 0 | 0 |
| `YM/UVExt` | 6 | 6 | 0 | 0 | 0 | 0 |
| `YM/Contact` | 3 | 3 | 0 | 0 | 0 | 0 |
| `YM/Frontier6` | 3 | 3 | 0 | 0 | 0 | 0 |
| `YM/Nonperturbative` | 3 | 1 | 0 | 0 | 0 | 0 |
| `YM/Independent` | 2 | 2 | 0 | 0 | 0 | 1 |
| `ChallengeSpec.lean` | 1 | 0 | 0 | 0 | 0 | 0 |
| `ConcreteSU2.lean` | 1 | 0 | 0 | 0 | 0 | 0 |
| `Construction.lean` | 1 | 0 | 0 | 0 | 0 | 0 |
| `ContactBridge.lean` | 1 | 0 | 0 | 0 | 0 | 0 |
| `ContactSpec.lean` | 1 | 0 | 0 | 0 | 0 | 0 |
| `HierarchyBridge.lean` | 1 | 0 | 0 | 0 | 0 | 0 |
| `PublicTheory.lean` | 1 | 0 | 0 | 0 | 0 | 0 |
| `PublicView.lean` | 1 | 0 | 0 | 0 | 0 | 0 |
| `PublicWilson.lean` | 1 | 0 | 0 | 0 | 0 | 0 |
| `Solution.lean` | 1 | 0 | 0 | 0 | 0 | 0 |
| `TraceBridge.lean` | 1 | 0 | 0 | 0 | 0 | 0 |
| `WilsonBridge.lean` | 1 | 0 | 0 | 0 | 0 | 0 |
| `YM/Examples` | 1 | 0 | 0 | 0 | 0 | 0 |
| `YM/Trace2` | 1 | 1 | 0 | 0 | 1 | 0 |

Check of 0.3 against the TSV: of the 100168 used rows, 5 have a module outside the import closure of the file of their witness; all 5 are generated equation lemmas without source line (`YM.Extraction.Order.smears.eq_1` under `WilsonBridge`, witness H17; `YM.Boundary.Fields.edits.eq_1`, `evaluates.eq_1`, `evaluates.eq_2` under `PublicView`, witness H7; `YM.UVNext.FreeStress.stand.eq_1` under `YM.TraceExtension.Atlas.Center`, witness H11).

Import closures of H5, H6 coincide with that of H7 up to the files `YM/Nonperturbative/{Headlines,HeadlineSpec}.lean`; H1, H2, H4 add top-level files (JSON: `import_closure_files`).

**1.4 DERIVED** (textual graph of 0.4; not exact). From H7 no path reaches a used declaration of `YM/UVExtension` (509 files of it are in the import closure of H7) or of `YM/TimeKernel`; from H14 paths reach all used source-level declarations of both.

---

## 2. (b) Directory-level import order

**2.1 DERIVED** (0.3). Directed graph on 121 nodes (105 entries of `YM/` incl. 3 single files, `YM.lean`, 15 top-level files): $X\to Y$ iff some file of $X$ imports a file of $Y$; 826 edges. Strongly connected components with more than one node: {`YM/PCalc`, `YM/PREC`, `YM/Pressure`}; {`YM/Cells`, `YM/Extraction`, `YM/Slice`}; {`YM/Dash`, `YM/Fields`, `YM/Ground`, `YM/Phase`, `YM/Shift`}; {`YM/Climb`, `YM/Spin`}; {`YM/Overlay`, `YM/Vac`}; {`YM/EveryPhase`, `YM/Next`}. Layer $\ell(X)$ := length of the longest import path from the component of $X$ in the condensation; $0\le\ell\le41$.

**2.2 DERIVED.** Layers, grouped into bands. "Hubs" = declarations of the table in 3.2 (rank in parentheses) and declarations of section 4 located in the band.

| band | $\ell$ | directories ($\ell$; components in braces) | hubs / chain declarations |
|---|---|---|---|
| B0 | 0–3 | `PublicTheory` (0), `YM/Gauge` (0), `YM/Space` (0), `YM/Complex` (0), `PublicWilson` (1), `YM/Lattice` (1), `YM/Mink` (1), `ChallengeSpec` (2), `YM/Wilson` (2), `YM/Distribution` (2), `YM/Corona` (2), `Challenge` (3), `YM/RG` (3), `ContactSpec` (3) | `YM.Gauge` (1), `YM.Lattice.Side` (2), `YM.Lattice.Site` (3), `YM.RG.StepData` (4), `YM.Wilson.Config` (5), `YM.Axis` (6), `YM.RG.Rep` (8), `YM.E4` (13), `YM.Lattice.Support` (14), `YM.RG.BudgetPoint` (15), `YM.Points` (16), `YM.RG.StepData.ratio` (17), `YM.Signed` (18), `YM.Lattice.Cover` (19), `YM.RG.StepData.patch` (22), `YM.RG.Patch` (23), `YM.Gauge.Color` (27), `YM.RG.Directions` (29), `YM.RG.Clip` (31), `YM.RG.PathData` (35), `YM.Lattice.separation` (36), `YM.RG.Patch.L` (40), `YM.Gauge.ColorIndex` (41), `YM.RG.Levels` (42), `YM.RG.Rep.p` (43), `YM.RG.StepData.Choices` (44), `YM.Gauge.El` (45), `YM.RG.KernelChoices` (50), `YM.RG.BudgetPoint.threshold` (51), `YM.Lattice.step` (52), `YM.RG.Rep.activities` (55), `YM.RG.Patch.Branches` (57), `YM.RG.Healthy` (59); `YM.RG.History.Selected` |
| B1 | 4–6 | `YM/Branch` (4), `YM/Ac` (4), `YM/Price` (5), `YM/Shoot` (6) | `YM.RG.Supply.Rolls` (58); `YM.RG.Shoot.Recipe.Issues`, `YM.RG.Shoot.Recipe.races` |
| B2 | 7–10 | `YM/Laurent` (7), `YM/Analysis` (7), `YM/Marker` (7), `YM/CellFourier` (8), `YM/Labels` (8), `YM/Hilbert` (8), `YM/TimeKernel` (8), `YM/Spark` (8), `YM/Exterior` (9), `YM/Maxwell` (9), `YM/Paley` (9), `YM/Spectral` (9), `YM/Tree` (10), `YM/Euclid` (10), `YM/Compact` (10) | `YM.Tree.Forest` (10), `YM.Table` (12), `YM.Register` (20), `YM.Labels.Frame` (34), `YM.Bloch.Momentum` (39), `YM.DiffPlan` (60) |
| B3 | 11–13 | {`YM/PCalc`, `YM/PREC`, `YM/Pressure`} (11), `YM/OS` (11), `YM/SNAG` (11), `YM/Boundary` (11), `YM/Contact` (11), `YM/Frontier6` (11), `YM/Heat` (12), `YM/Source` (12), `YM/Ovens` (12), `YM/LocalH` (12), `YM/Analytic` (12), `YM/Ward` (13), {`YM/Cells`, `YM/Extraction`, `YM/Slice`} (13), `YM/Axis` (13) | `YM.Pressure.Tube` (7), `YM.Family` (9), `YM.Pressure.Teller` (11), `YM.Pressure.radiusB` (30), `YM.Pressure.Stores` (32), `YM.Extraction.Order` (37), `YM.Pressure.Bond` (38), `YM.Source.Hol` (46), `YM.Precision.ChartRatio` (48), `YM.Pressure.temp` (54), `YM.Family.S` (56); `YM.Family.Makes`, `YM.Input.Directed` |
| B4 | 14–19 | {`YM/Dash`, `YM/Fields`, `YM/Ground`, `YM/Phase`, `YM/Shift`} (14), {`YM/Overlay`, `YM/Vac`} (14), `YM/Lane` (14), `WilsonBridge` (14), {`YM/Climb`, `YM/Spin`} (15), `YM/Spec` (15), `PublicView` (15), `YM/Org` (16), `YM/Bid` (17), `YM/Work` (18), `YM/Integrated.lean` (19) | `YM.Org.Metals` (25), `YM.Org.Alloy` (26), `YM.Org.Alloy.B` (47); `YM.Org.Bolt` |
| B5 | 20–21 | {`YM/EveryPhase`, `YM/Next`} (20), `YM/Progress` (21), `YM/Push` (21), `YM/Extra` (21), `YM/B70FreeStationaryConnection.lean` (21), `YM/UVExt` (21) |  |
| B6 | 22–24 | `YM/AnalyticNext` (22), `YM/SectorNext` (22), `YM/UVNext` (22), `YM/ProjectorNext` (22), `YM/MultiNext` (22), `YM/Planned` (22), `YM/AnalyticBridge` (23), `YM/Further` (23), `YM/Primitives` (23), `YM/ProofPorts` (23), `YM/SectorTools` (24), `YM/B70NonflatLogdetConnection.lean` (24), `YM/PertExtension` (24) | `YM.ConnectedActivityE6.Target` (21), `YM.ConnectedActivityE6.Target.Order` (24), `YM.ConnectedActivityE6.Cash` (28), `YM.ConnectedActivityE6.Coat` (33); `YM.AnalyticBridge.VerifiedReset.Use.Machine.run` |
| B7 | 25–26 | `YM/PhysicalNext` (25), `YM/MergeProof` (26) | `YM.PhysicalNext.Repeat.Roost.Factor` (49); `YM.PhysicalNext.Repeat.Mallow.Spring.moves`, `YM.PhysicalNext.Repeat.Graces.winnow`, `YM.PhysicalNext.Repeat.Legato.bally` |
| B8 | 27–29 | `YM/MultipleContact` (27), `YM/Pert` (27), `YM/FullVolume` (27), `YM/UVExtension` (27), `YM/TraceExtension` (27), `YM/Trace` (27), `YM/Extension` (27), `YM/OPE` (28), `YM/RG08` (28), `YM/RemainderComparison` (28), `YM/WilsonBulk` (28), `YM/Contacts` (29), `YM/RG12` (29), `YM/Trace2` (29), `YM/RG05Readout` (29) | `YM.FullVolume.Ray.sun` (53); `YM.Pert.deeper`, `YM.FullVolume.rodB`, `YM.FullVolume.Arc.bought`, `YM.UVExtension.Spire.Uses.exists_bolt`, `YM.Contacts.Solstice.celestial` |
| B9 | 30–35 | `ContactBridge` (30), `YM/SharpGram` (30), `YM/RG17` (31), `YM/R2I` (32), `YM/Integration` (33), `YM/Independent` (34), `YM/Nonperturbative` (35) | `YM.PhysicalNext.Repeat.Legato.R2I.RG05Joint.engageWithCustodyFactor`, `YM.Independent.constructionRun`, `YM.Nonperturbative.continuum`, `YM.SharpGram.habitat` |
| B10 | 36–41 | `HierarchyBridge` (36), `YM/Examples` (36), `YM` (36), `TraceBridge` (37), `Verify` (37), `Construction` (38), `Solution` (39), `ConcreteSU2` (40), `VerifyJoint` (41) | `YangMills.constructed`, `YangMills.jointExistence`, `YangMills.su2Theory` |

Top-level names without `YM/` are single files (`PublicTheory.lean`, …); `YM` is `YM.lean`.

**2.3 DERIVED.** Direct directory imports of the directories carrying the ultraviolet iteration (all edges in the JSON, `dir_edges`):
- `YM/RG` ($\ell=3$) $\to$ `YM/Gauge`, `YM/Lattice`, `YM/Wilson`.
- `YM/Shoot` ($\ell=6$) $\to$ `YM/Price`.
- `YM/PCalc` ($\ell=11$) $\to$ `YM/Shoot`, `YM/PREC`.
- `YM/Org` ($\ell=16$) $\to$ `YM/Extraction`, `YM/Dash`, `YM/Fields`, `YM/Overlay`, `YM/Phase`, `YM/Shift`, `YM/Climb`, `YM/Spec`, `YM/Spin`.
- `YM/PhysicalNext` ($\ell=25$) $\to$ `YM/Complex`, `YM/Ac`, `YM/Price`, `YM/Pressure`, `YM/Analytic`, `YM/Ovens`, `YM/Axis`, `YM/Slice`, `YM/Overlay`, `YM/Vac`, `YM/Org`, `YM/Bid`, `YM/Work`, `YM/Next`, `YM/B70FreeStationaryConnection.lean`, `YM/Extra`, `YM/Progress`, `YM/Push`, `YM/AnalyticNext`, `YM/MultiNext`, `YM/Planned`, `YM/ProjectorNext`, `YM/SectorNext`, `YM/UVNext`, `YM/AnalyticBridge`, `YM/Further`, `YM/Primitives`, `YM/ProofPorts`, `YM/B70NonflatLogdetConnection.lean`, `YM/SectorTools`.
- `YM/MergeProof` ($\ell=26$) $\to$ `YM/Ac`, `YM/Marker`, `YM/Work`, `YM/Next`, `YM/Extra`, `YM/Progress`, `YM/Push`, `YM/AnalyticNext`, `YM/MultiNext`, `YM/Planned`, `YM/ProjectorNext`, `YM/SectorNext`, `YM/UVNext`, `YM/AnalyticBridge`, `YM/Further`, `YM/Primitives`, `YM/ProofPorts`, `YM/PhysicalNext`.
- `YM/FullVolume` ($\ell=27$) $\to$ `YM/Shoot`, `YM/Analysis`, `YM/Extraction`, `YM/Vac`, `YM/Work`, `YM/EveryPhase`, `YM/Next`, `YM/Extra`, `YM/Push`, `YM/AnalyticNext`, `YM/MultiNext`, `YM/Planned`, `YM/SectorNext`, `YM/Further`, `YM/PhysicalNext`, `YM/MergeProof`.
- `YM/Integration` ($\ell=33$) $\to$ `YM/PhysicalNext`, `YM/FullVolume`, `YM/TraceExtension`, `YM/RG08`, `YM/RemainderComparison`, `YM/WilsonBulk`, `YM/RG05Readout`, `YM/RG17`, `YM/R2I`.
- `YM/Independent` ($\ell=34$) $\to$ `YM/EveryPhase`, `YM/OPE`, `YM/RG12`, `YM/R2I`, `YM/Integration`.
- `YM/Nonperturbative` ($\ell=35$) $\to$ `YM/FullVolume`, `YM/Pert`, `YM/OPE`, `YM/Contacts`, `YM/Independent`.

---

## 3. (c) Declarations with the most users

**3.1 DERIVED** (`declaration-usage.tsv`). The column `immediate_user` takes 40960 distinct values on the 100151 `used` rows. Number of rows naming a declaration as `immediate_user` (= number of its children in the depth-first tree of 0.1), largest values:

| rows | declaration | file:line |
|---|---|---|
| 49 | `YM.UVExtension.Lacing.repriseQ` | `YM/UVExtension/Lacing/Reprise.lean:48` |
| 44 | `YM.UVExtension.Reward.ceilings` | `YM/UVExtension/Reward/Heal.lean:25` |
| 41 | `YM.PhysicalNext.Repeat.Legato.uv_log` | `YM/SharpGram/Assembly/Flowers.lean:75` |
| 38 | `YM.MergeProof.Acme.glistens` | `YM/MergeProof/Summit.lean:17` |
| 38 | `YM.RG.Supply.Wait.engine` | `YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Pane/Divisors.lean:26` |
| 37 | `YM.PhysicalNext.Repeat.Legato.havens_log` | `YM/SharpGram/Assembly/SameFactory.lean:60` |
| 36 | `_private.YM.Corona.Fit.0.YM.Lattice.Corona.enlarge` | `YM/Corona/Fit.lean:9` |
| 34 | `YM.UVExtension.Case.sailsV` | `YM/UVExtension/Case/Wing.lean:95` |
| 34 | `YM.Next.Rank.East.minting` | `YM/MergeProof/East/Eupho.lean:17` |
| 31 | `YM.RG08.Sideshow.harbor` | `YM/RG08/Sideshow/Orbit.lean:81` |
| 30 | `YM.PhysicalNext.Repeat.Sienna.reaches` | `YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Sienna/Canvas.lean:44` |
| 29 | `YM.PhysicalNext.InteractingRank.Pump.foreshadows` | `YM/PhysicalNext/AFTERNOON_INTERACTING_RANK_COMPARISON/Opacity/Gush.lean:96` |

This number is not the number of users of the declaration (0.1 item 1).

**3.2 DERIVED** (textual graph of 0.4; statements read in the files cited). For a used declaration $D$: $u(D)$ := number of distinct used source-level declarations with an edge to $D$ (all kinds); $u_0(D)$ := the same with kinds N, V, P3 only. The 60 largest $u$:

| # | declaration | file:line | $u$ | $u_0$ | statement (FORMAL) | paraphrase |
|---|---|---|---|---|---|---|
| 1 | `YM.Gauge` | `YM/Gauge/MatrixGroup.lean:23` | 32487 | 32487 | `structure Gauge where n : ℕ; imageGroup : Subgroup (GaugeU n); closed_imageGroup : IsClosed (imageGroup : Set (GaugeU n))`, `GaugeU n := Matrix.unitaryGroup (Fin (n+1)) ℂ` (l.21) | closed subgroup $G\subseteq U(n+1)$ given in a fixed unitary representation |
| 2 | `YM.Lattice.Side` | `YM/Lattice/Site.lean:17` | 22138 | 22138 | `abbrev Side := ℕ+` | lattice side length $n\in\mathbb N_{>0}$ |
| 3 | `YM.Lattice.Site` | `YM/Lattice/Site.lean:19` | 8551 | 8551 | `abbrev Site (n : Side) := Four (Per n)`, `Per n := ZMod n.val` (l.18), `Four R := Axis → R` (`YM/Space/Index.lean:21`) | $\Lambda_n=(\mathbb Z/n)^4$ |
| 4 | `YM.RG.StepData` | `YM/RG/Block.lean:22` | 7583 | 7583 | `structure StepData (c f : Side) where patch : Patch; kernel : KernelChoices; sizes : f.val = c.val * patch.L.val` | data of one blocking step from fine side $f$ to coarse side $c$, $f=c\,L$ |
| 5 | `YM.Wilson.Config` | `YM/Wilson/Law.lean:24` | 7248 | 7248 | `abbrev Config (G : Gauge) (n : Side) := Links (Per n) G.El`, `Links R K := Edge (Four R) → K` (`YM/Lattice/Path.lean:21`), `Edge X := X × Axis` (`YM/Lattice/Site.lean:21`) | link configurations $U:\Lambda_n\times\{0,1,2,3\}\to G$ |
| 6 | `YM.Axis` | `YM/Space/Index.lean:18` | 4839 | 4839 | `abbrev Axis := Fin 4` | index set of the four coordinate directions |
| 7 | `YM.Pressure.Tube` | `YM/Pressure/Rows.lean:94` | 4117 | 4117 | `structure Tube (G : Gauge) {c f : Side} (S : StepData c f) where R : Towers S.patch.L; up : PathData G; high : Clip; down : PathData G; low : Clip` | per-step record: a `Towers` at block size $L$, and path data with clip constants twice (`up`,`high`; `down`,`low`) |
| 8 | `YM.RG.Rep` | `YM/RG/History.lean:165` | 4029 | 4029 | `structure Rep (G : Gauge) (n : Side) where path : PathData G; clip : Clip; activities : Activities G n; p : BudgetPoint; beta : ℝ; v : ℝ` | parametrisation of a density on configurations of $\Lambda_n$: leading-action data, remainder activities, norm point, real $\beta$, real $v$ (`eval`, l.179) |
| 9 | `YM.Family` | `YM/Source/Construction.lean:24` | 3505 | 3505 | `structure Family (G : Gauge) where path : History G; params : Hol G; labels : Frames G; localSection (d : ℕ) : SectionData (labels.level d); ref : ℕ → ℕ; factory (d N p : ℕ) : TransferData (labels.level d) path N p` | a `History` together with `Hol`, `Frames`, and for each degree $d$ a `SectionData` and `TransferData` (observables `Family.O`, l.42) |
| 10 | `YM.Tree.Forest` | `YM/Tree/Pines.lean:24` | 3505 | 3505 | `structure Forest (g : Ratio c f) where up : Site f → Step; height : Site f → ℕ; bound i : height i ≤ 4*g.count.val; rise i : leaf g i → height (i+(up i).vec) < height i; stays i : leaf g i → g.parent (i+(up i).vec) = g.parent i` | spanning forest of the fine lattice: every non-centre site has a step to a site of the same block with smaller height $\le 4L$ |
| 11 | `YM.Pressure.Teller` | `YM/Pressure/Seeds.lean:89` | 3187 | 3187 | `structure Teller (G : Gauge) where bind : KernelChoices; top : Stage; below : Stage; j : ℕ; η : ℝ; C : ℝ; width : 0 < η` | parameter record of one step: kernel constants, stage constants of the two levels, stage index $j$, reals $\eta>0$, $C$ |
| 12 | `YM.Table` | `YM/Euclid/Table.lean:55` | 3135 | 3135 | `structure Table where value {n : ℕ} (d : Caps n) (x : Points n) : Moment L n d`, with `variable {G : Gauge} (L : Register G)`, `Moment L n d := MultilinearMap ℂ (fun i => L.Ref (d i)) ℂ` (l.51), `Caps n := Fin n → ℕ` (l.19) | table of $n$-point functions: for degrees $d\in\mathbb N^n$ and points $x\in(\mathbb R^4)^n$ a $\mathbb C$-multilinear form on the coefficient spaces of the labels |
| 13 | `YM.E4` | `YM/Space/Configurations.lean:24` | 3001 | 3001 | `abbrev E4 := EuclideanSpace ℝ Axis` | $\mathbb R^4$ with the Euclidean norm |
| 14 | `YM.Lattice.Support` | `YM/Lattice/Support.lean:16` | 2538 | 2538 | `abbrev Support (n : Side) := Finset (Site n)` | finite subsets of $\Lambda_n$ |
| 15 | `YM.RG.BudgetPoint` | `YM/RG/Masks.lean:125` | 2485 | 2485 | `structure BudgetPoint where power : ℕ; order : ℕ; supportExponent : ℝ; B : ℕ; threshold : ℝ; power_ge : 2 ≤ power; order_ge : 6 ≤ order; exponent_pos : 0 < supportExponent; B_pos : 0 < B; threshold_pos : 0 < threshold; threshold_le : threshold ≤ 1` | norm parameters: `power` $\ge2$, `order` $\ge6$, `supportExponent` $>0$, `B` $>0$, `threshold` $\in(0,1]$ |
| 16 | `YM.Points` | `YM/Space/Configurations.lean:56` | 2204 | 2204 | `abbrev Points (n : ℕ) := PiLp 2 (fun _ : Fin n => E4)` | $(\mathbb R^4)^n$ with the $\ell^2$ product norm |
| 17 | `YM.RG.StepData.ratio` | `YM/RG/Block.lean:30` | 2182 | 1825 | `def ratio : Ratio c f := ⟨S.patch.L, S.sizes⟩` (for `S : StepData c f`) | the subdivision $f=c\cdot L$ of the step |
| 18 | `YM.Signed` | `YM/Space/Index.lean:23` | 2005 | 2005 | `structure Signed where perm : Equiv.Perm Axis; flip : Axis → Bool` | element of the hyperoctahedral group $B_4$ (axis permutation and sign flips) |
| 19 | `YM.Lattice.Cover` | `YM/Lattice/Site.lean:20` | 1935 | 1935 | `abbrev Cover := Four ℤ` | $\mathbb Z^4$ |
| 20 | `YM.Register` | `YM/Euclid/Register.lean:17` | 1911 | 1911 | `structure Register (G : Gauge) where grid : Frames G; space (d : ℕ) : ℝ; positive (d) : 0 < space d` | coherent bases of the local-field labels of each degree with a positive real `space d` per degree |
| 21 | `YM.ConnectedActivityE6.Target` | `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/OptionCost.lean:62` | 1826 | 1826 | `structure Target (G : Gauge) (P : Teller G) where ε exp δ rate : ℝ; halo : ℕ; buys : 500 ≤ halo; table : ChartRatio G; table_exists : LocalRatio table; usable : 0<ε; pos : 0<δ; bound : 0 ≤ exp; start : -(1/2) < rate; stop : rate < 0; grants : 4*ε < P.top.supportExponent ∧ 8*ε < P.top.width ∧ 8*ε < P.below.width` | record of constants: $\varepsilon,\delta>0$, `exp` $\ge0$, rate $\in(-\tfrac12,0)$, halo $\ge500$, a `ChartRatio` with `LocalRatio`, and $4\varepsilon<$ `P.top.supportExponent`, $8\varepsilon<$ `P.top.width`, `P.below.width` |
| 22 | `YM.RG.StepData.patch` | `YM/RG/Block.lean:23` | 1786 | 1498 | field `patch : Patch` of `StepData c f` | the `Patch` of the step (block side $L$, integer $J$) |
| 23 | `YM.RG.Patch` | `YM/RG/Patch.lean:29` | 1783 | 1783 | `structure Patch where L : Side; J : ℕ; order_cut : 4 ≤ J; coarse : 3 ≤ L.val; odd_side : Odd L.val` | block side $L\ge3$ odd and integer $J\ge4$ |
| 24 | `YM.ConnectedActivityE6.Target.Order` | `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Issue.lean:33` | 1725 | 1725 | `structure Order (G : Gauge) (W : ℝ) where eta gap ample indexPay K γ cap a ξ : ℝ; f : Torch eta gap ample; large : 0<a; gamma : γ*K ≤ a; rare : 0<ξ` | record of nine real constants indexed by $W$, with a `Torch eta gap ample`, $a>0$, $\gamma K\le a$, $\xi>0$ |
| 25 | `YM.Org.Metals` | `YM/Org/Input.lean:37` | 1650 | 1650 | `structure Metals (G : Gauge) where p : Sheet G; K : MapPrices; O : ChartRatio G; oga : LocalRatio O` | record `Sheet G` (kernel constants, `Branches`, stage profile, `floorL`), `MapPrices`, `ChartRatio` with `LocalRatio` |
| 26 | `YM.Org.Alloy` | `YM/Org/Input.lean:47` | 1642 | 1642 | `structure Alloy {G : Gauge} (M : Metals G) (D : Rolls M.p) where post : PostCost D; θ : Protection D; delay : Delays θ; bar : Bar delay; asks : Wait bar; prices : Priced delay; B : Directed G asks M.O M.K post` | constants fixed after the block ratios `D`, ending with `B : Directed …` (levels `B.a`, recipe `B.bake`) |
| 27 | `YM.Gauge.Color` | `YM/Gauge/Colors.lean:43` | 1576 | 1131 | `abbrev Color := EuclideanSpace ℝ G.ColorIndex` | $\mathbb R^{\dim\mathfrak g}$ (Euclidean), $\mathfrak g=$ `G.Alg` |
| 28 | `YM.ConnectedActivityE6.Cash` | `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Batch.lean:82` | 1558 | 1558 | `structure Cash (W x μ : ℝ) (L : Side) (R : Target G P) (o : Target.Order G W) (C : ℝ) (T : Tube G S) (I : Rep G f) where alarms : ℝ; laws : Target.Invoices W x μ L R o C T I; v : ℕ→ℝ; w : LogIndex c f→ℝ; fares : …; pos : 0 ≤ alarms; quotes : ∀ (F : Forest S.ratio) (Y : Coat T F), Y.x=x → Y.width=o.K → Y.manifest → …` (l.82-97) | for one representation `I` and real $x$: constants `alarms` $\ge0$, $v_i$, $w_p$ with $\lvert$`bag`$\rvert\le v_i$, $\lvert$`farLog`$\rvert,\lvert$`raiseAir`$\rvert\le w_p$, $\lvert$`Pack`$\rvert\le$ `steamP`, for every forest `F` and every `Coat T F` with `Y.x = x`, `Y.width = o.K`, `Y.manifest` |
| 29 | `YM.RG.Directions` | `YM/RG/Masks.lean:115` | 1477 | 1477 | `abbrev Directions (G : Gauge) (n : Side) := Edge (Site n) → G.Color` | Lie-algebra valued link fields (directions of left-increments $U_e\mapsto e^{A_e}U_e$) |
| 30 | `YM.Pressure.radiusB` | `YM/Pressure/Seeds.lean:22` | 1425 | 1422 | `def radiusB (x : ℝ) := Nat.ceil ((Real.log x)^2)` | $B(x)=\lceil(\log x)^2\rceil$ |
| 31 | `YM.RG.Clip` | `YM/RG/PathActions.lean:139` | 1402 | 1402 | `structure Clip where direct linear relaxation : ℝ; quadratic_pos : 0 < direct; tail_pos : 0 < linear; kink : linear < direct / 16; radius_pos : 0 < relaxation` | constants of `clipped c t s` $=$ direct$\cdot s^2/2$ if $s\le t$, else linear$\cdot t\,s$, and of `kept` (chord $\le t\,e^{\mathrm{sep}/\mathrm{relaxation}}$) (l.210-219); linear $<$ direct$/16$ |
| 32 | `YM.Pressure.Stores` | `YM/Pressure/Seeds.lean:34` | 1394 | 1394 | `structure Stores (S : StepData c f) where costs : Finset (Cell f); aisles : Finset (Bond c); flags : Support c` | a finite set of fine plaquettes, of coarse bonds and of coarse sites |
| 33 | `YM.ConnectedActivityE6.Coat` | `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Coat.lean:49` | 1375 | 1375 | `structure Coat {S : StepData c f} (T : Tube G S) (F : Forest S.ratio) where seeds : Stores S; x : ℝ; χ : Chi; width : ℝ; V : Config G c; k : S.Choices; Y : F.Slice G` | record: `Stores`, real $x$, `Chi`, real `width`, coarse configuration $V$, tags $k$, `Y : F.Slice G` (`Slice G := A.Free → G.El`, `YM/Tree/Cut.lean:19`) |
| 34 | `YM.Labels.Frame` | `YM/Labels/Basis.lean:50` | 1354 | 1354 | `structure Frame (G : Gauge) (d : ℕ) where extra : ℕ; basis : Module.Basis (Fin (extra+1)) ℂ (Label G d); starts_unit : basis 0 = unit G d; grades : Fin (extra+1) → ℕ × ℕ; realForm i : realBar (basis i) = basis i; bound i : (grades i).1 ≤ d; pure i : basis i ∈ Grade (grades i)` | basis of the finite-dimensional space `Label G d`, real (`realBar`-fixed), graded with first grade $\le d$, first vector `unit G d` |
| 35 | `YM.RG.PathData` | `YM/RG/PathActions.lean:150` | 1256 | 1256 | `structure PathData (G : Gauge) where row : PlaqAxes → ℕ → (ℝ × Slot); loop : ℕ → Atom G 2; cubic : ℕ → Atom G 3; quartic : ℕ → Atom G 4` | for each plaquette type a sequence of (real, `Slot`); sequences of `Atom G k`, $k=2,3,4$ ($k$ `Slot`s and real coefficients indexed by colour indices, l.84-86); `Slot.eval U` $=\mathrm{Ad}(\text{transport along walk})\,\mathcal F(U_p)\in\mathfrak g$ (l.52-53) |
| 36 | `YM.Lattice.separation` | `YM/Lattice/Site.lean:81` | 1252 | 1252 | `def separation (x y : Site n) := pdist (x-y)`, `pdist x := Finset.univ.sup fun i => (lift x i).natAbs` (l.78) | $\ell^\infty$ distance on the torus $\Lambda_n$ |
| 37 | `YM.Extraction.Order` | `YM/Extraction/Orders.lean:34` | 1249 | 1249 | `structure Order where mesh : Sequence; per : Sequence`, `Sequence` = strictly monotone $\mathbb N\to\mathbb N$ (l.20-22) | a pair (`mesh`, `per`) of strictly increasing maps $\mathbb N\to\mathbb N$ |
| 38 | `YM.Pressure.Bond` | `YM/Pressure/Rows.lean:23` | 1207 | 1207 | `abbrev Bond (n : Side) := Edge (Site n)` | links of $\Lambda_n$ |
| 39 | `YM.Bloch.Momentum` | `YM/CellFourier/Mesh.lean:15` | 1192 | 1192 | `abbrev Momentum := Laurent.Phase Axis`, `Phase α := α → ℂ` (`YM/Laurent/Eval.lean:26`) | $\mathbb C^4$ |
| 40 | `YM.RG.Patch.L` | `YM/RG/Patch.lean:30` | 1172 | 750 | field `L : Side` of `Patch` | block side |
| 41 | `YM.Gauge.ColorIndex` | `YM/Gauge/Colors.lean:42` | 1167 | 904 | `abbrev ColorIndex := Fin G.lieDim`, `lieDim := Module.finrank ℝ G.Alg` (l.41) | index set $\{1,\dots,\dim\mathfrak g\}$ |
| 42 | `YM.RG.Levels` | `YM/RG/History.lean:131` | 1087 | 1087 | `structure Levels (G : Gauge) where clock : Calendar G; fits : clock.Fits; blocks : ∀ m p : ℕ, clock.BlockControl m p` | a `Calendar` (schedule, kernel constants, $\bar\beta>0$, stages, `J`, …; l.64-73) with `Fits` and, for all $m,p$, `BlockControl m p` (`Branches`; invariance of `density` under `pull s b` and under gauge transformations; l.120-128) |
| 43 | `YM.RG.Rep.p` | `YM/RG/History.lean:169` | 1078 | 878 | field `p : BudgetPoint` of `Rep G n` | norm point of a representation |
| 44 | `YM.RG.StepData.Choices` | `YM/RG/Block.lean:34` | 1074 | 856 | `abbrev Choices := S.SitesChoice × S.BondChoice`, `SitesChoice := Site c → S.patch.FrameTag`, `BondChoice := Edge (Site c) → S.patch.Points` (l.32-33) | index set of the sum in `density β U V = ∑ t, likelihood U t * noise β (prediction U t) V` (l.71-72) |
| 45 | `YM.Gauge.El` | `YM/Gauge/MatrixGroup.lean:78` | 1069 | 732 | `abbrev El := ↥G.imageGroup` | the group $G$ as a type |
| 46 | `YM.Source.Hol` | `YM/Source/Local.lean:55` | 1049 | 1049 | `structure Hol (G : Gauge) where flow (d : ℕ) (J : Jet G) (h : ℝ) (l : Edge Cover) : ℝ → G.El; solves d J h l : SolvesLink (flow d J h l) (partConnection d J h l)` | for each degree $d$, jet $J$, real $h$ and link $l$ of $\mathbb Z^4$ a curve $\mathbb R\to G$ satisfying `SolvesLink` for `partConnection d J h l` |
| 47 | `YM.Org.Alloy.B` | `YM/Org/Input.lean:54` | 999 | 920 | field `B : Directed G asks M.O M.K post` of `Alloy M D` | the `Directed` record (levels, kinetic data, recipe) of an `Alloy` |
| 48 | `YM.Precision.ChartRatio` | `YM/PCalc/Loop.lean:23` | 970 | 970 | `structure ChartRatio (G : Gauge) where J : G.Color → ℝ; scale : ℝ; radius : ℝ` | a function $J$ on $\mathfrak g$, a scale and a radius; `LocalRatio` (l.28-31): scale $>0$, radius $>0$, `lieExp` injective on the ball of that radius |
| 49 | `YM.PhysicalNext.Repeat.Roost.Factor` | `YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Roost/Foundry.lean:26` | 964 | 964 | `structure Factor {G} {M : Metals G} {D : Rolls M.p} (A : Alloy M D) where exchange book scout scoutL post walls rider target expense duration shape house v t span booth prices menu recordP auxiliary; pledging : Roof.Sheltered … A house v t span booth menu recordP auxiliary shape scout (1/16) (1/16) (1/8) exchange post scoutL; settles : ∀ j i, (target j i).table = M.O; inn : WorksIn shape A.post A.delay scout; floor : AsDivisors A.B.a.S` (l.26-50) | record of constants with `pledging : Roof.Sheltered …`, `settles`, `inn`, `floor`; argument of `Mallow.Spring.moves`, `Graces.hops` (4.3 A17, 4.5 B4) |
| 50 | `YM.RG.KernelChoices` | `YM/RG/Patch.lean:37` | 921 | 921 | `structure KernelChoices where penalty frame_cut predictor_cut axial_factor : ℝ` with all four $>0$ (l.37-45) | constants of the block kernel |
| 51 | `YM.RG.BudgetPoint.threshold` | `YM/RG/Masks.lean:130` | 900 | 780 | field `threshold : ℝ` of `BudgetPoint` | small-field threshold $t\in(0,1]$ |
| 52 | `YM.Lattice.step` | `YM/Lattice/Site.lean:26` | 882 | 874 | `def step {S : Type*} [Zero S] [One S] (i : Axis) : Four S := Pi.single i 1` | unit vector $\hat\imath$ |
| 53 | `YM.FullVolume.Ray.sun` | `YM/FullVolume/Ray/Gain.lean:22` | 848 | 848 | `def sun := Set.Icc (-1:ℝ) 1` | $[-1,1]$ |
| 54 | `YM.Pressure.temp` | `YM/Pressure/Seeds.lean:25` | 824 | 815 | `def temp (x : ℝ) := (Real.sqrt x)⁻¹ * Real.exp ((Real.log (Real.log x))^2)` | $x^{-1/2}\exp((\log\log x)^2)$ |
| 55 | `YM.RG.Rep.activities` | `YM/RG/History.lean:168` | 816 | 529 | field `activities : Activities G n` of `Rep G n` | remainder activities $(E_i,K_i)$ with their addresses |
| 56 | `YM.Family.S` | `YM/Source/Construction.lean:34` | 811 | 674 | `abbrev S := C.path.levels.S` (for `C : Family G`) | the schedule (block ratios and periods) of a family |
| 57 | `YM.RG.Patch.Branches` | `YM/RG/Patch.lean:182` | 783 | 423 | `structure Branches (C : KernelChoices) (G : Gauge) : Prop where frame_unique : ∀ U, P.usesMin C U → ∃! h, P.minimizing U h; predictor_unique : ∀ Y, P.usesBest C Y → ∃! u, ∀ v, P.bondCost Y u ≤ P.bondCost Y v; axial_exists : ∀ U, (P.eligible C U).Nonempty` | unique `minimizing` frame when `usesMin`; unique minimiser of `bondCost` when `usesBest`; `eligible` nonempty |
| 58 | `YM.RG.Supply.Rolls` | `YM/Price/Intent.lean:50` | 772 | 772 | `structure Rolls (p : Sheet G) where L : ℕ → Side; large : ∀ j, Large p j (L j); grow : Monotone fun j => (L j).val` | block ratios $L_j$ per stage, monotone, each satisfying `Large p j` (odd, $\ge3$, $\ge$ `floorL j`, drift$_j/\log L_j\le b_\ast/4$ and $\le j^{-2}$, …; `YM/Price/Intent.lean:39-48`) |
| 59 | `YM.RG.Healthy` | `YM/RG/Masks.lean:41` | 766 | 766 | `def Healthy (t : ℝ) (X : Support n) (U : Config G n) := Disjoint X (flags t U)`, `flags t U` = sites touching a plaquette $p$ with `t < G.chord (faceValue U p)` (l.34-36) | small-field condition on $X$: no plaquette touching $X$ has chord norm $>t$ |
| 60 | `YM.DiffPlan` | `YM/Euclid/Differential.lean:20` | 763 | 763 | `structure DiffPlan (S : Table L) where rise {d e : ℕ} (h : d ≤ e) : S.Field d →ₗ[ℂ] S.Field e; deriv (d : ℕ) (a : Axis) : S.Field d →ₗ[ℂ] S.Field (d+1)` | degree-raising and coordinate-derivative maps on the field spaces of a table |

All 60 are definitions, structures or structure fields; by band of 2.2: B0: 33, B1: 1, B2: 6, B3: 11, B4: 3, B6: 4, B7: 1, B8: 1.

**3.3 DERIVED** (same graph). Theorems and lemmas with the largest $u_0$ (first line of the statement as in the source):

| $u_0$ | $u$ | declaration | file:line | statement, first line (FORMAL) |
|---|---|---|---|---|
| 373 | 373 | `YM.Lattice.separation_comm` | `YM/Lattice/Site.lean:93` | `theorem separation_comm (x y : Site n) : separation x y = separation y x` |
| 330 | 330 | `YM.Lattice.separation_triangle` | `YM/Lattice/Site.lean:103` | `theorem separation_triangle (x y z : Site n) :` |
| 253 | 253 | `YM.Lattice.halo_spec` | `YM/Lattice/Support.lean:46` | `theorem halo_spec {M : ℕ} {X : Support n} {y} : y ∈ halo M X ↔ ∃ x ∈ X, separation x y ≤ M` |
| 215 | 256 | `YM.ConnectedActivityE6.Rate.mul_left` | `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Numerics.lean:49` | `theorem mul_left (h : Rate G L a w) (c : ℝ) : Rate G L a (fun x => c * w x)` |
| 190 | 190 | `YM.RG.masked_eq` | `YM/RG/Masks.lean:74` | `@[simp] theorem masked_eq [Zero X] (t : ℝ) (P : Support n) (F : Config G n → X) (U : Config G n)` |
| 180 | 180 | `YM.ConnectedActivityE6.Rate.add` | `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Numerics.lean:55` | `theorem add (h : Rate G L a w) (k : Rate G L a v) : Rate G L a (fun x => w x + v x)` |
| 180 | 180 | `YM.Push.AbsoluteSums.budget_mono` | `YM/Push/ABSOLUTE_SUMS/Basic.lean:48` | `lemma budget_mono (h : SumBudget f C) (hg : ∀ i, 0 ≤ g i) (he : ∀ i, g i ≤ f i) :` |
| 176 | 176 | `YM.ConnectedActivityE6.Rate.mul` | `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Numerics.lean:41` | `theorem mul (h : Rate G L a w) (k : Rate G L b v) : Rate G L (a+b) (fun x => w x*v x)` |
| 172 | 172 | `YM.Lattice.separation_self` | `YM/Lattice/Site.lean:83` | `@[simp] theorem separation_self (x : Site n) : separation x x = 0` |
| 159 | 159 | `YM.RG.masked_ne` | `YM/RG/Masks.lean:77` | `@[simp] theorem masked_ne [Zero X] (t : ℝ) (P : Support n) (F : Config G n → X) (U : Config G n)` |
| 149 | 195 | `YM.ConnectedActivityE6.Blaze.Brush.climb` | `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Brush.lean:53` | `lemma climb (hx : u ≤ v) (hh : d ≤ e) : Brush k v e f x` |
| 135 | 186 | `YM.Gauge.mat_mul` | `YM/Gauge/MatrixGroup.lean:106` | `@[simp] theorem mat_mul (u v : G.El) : G.mat (u*v) = G.mat u * G.mat v := rfl` |
| 134 | 134 | `YM.Work.E01.radiusB_tendsto` | `YM/Work/E01.lean:210` | `lemma radiusB_tendsto : Tendsto radiusB atTop atTop :=` |
| 125 | 125 | `YM.Push.AbsoluteSums.budget_scale` | `YM/Push/ABSOLUTE_SUMS/Basic.lean:52` | `lemma budget_scale {x : ℝ} (hx : 0 ≤ x) (h : SumBudget f C) :` |
| 124 | 124 | `YM.Lattice.wrap_lift` | `YM/Lattice/Site.lean:53` | `@[simp] theorem wrap_lift (x : Site n) : wrap n (lift x) = x` |

---

## 4. (d) Chains from the headlines to the ultraviolet iteration

Notation: $\bar\beta=$ `a.clock.bar`, $\hat\beta_m=$ `a.clock.hatBeta m`, $s_m=$ `a.S.scale m`, $L_m=$ `(a.S.block m).val`, $b_\ast=$ `G.slopeConstant`.

### 4.1 Proofs of `History.Selected` in the source

**DERIVED** (text search for `path_shared :=`, `.Selected :=`, `Selected:=`, `Selected where`, and for applications of `RG.Shoot.trajectory`; status and witness from the TSV).

| location of the proof | enclosing declaration | TSV status | consumer (file:line) |
|---|---|---|---|
| `YM/Shoot/Race.lean:75-82` | `YM.RG.Shoot.Recipe.races` (l.67) | used, witness H11 | `Graces.winnow`, YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Graces/Eagles.lean:46 |
| `YM/FullVolume/Stage/Rods.lean:39-45` | `YM.FullVolume.rodB` (l.26) | used, witness H7 | `…RG05Joint.engageWithCustodyFactor`, YM/Integration/RG05Preconstruction/PeriodConstruction.lean:40 |
| `YM/UVExtension/Spire/Spark.lean:84` | `YM.UVExtension.Spire.Uses.exists_bolt` (l.78): `∃ Q : Bolt A, Q.history = S.realBeat 0 ∧ Graces.Nest R Q` | used, witness H14 | `Legato.havens_log`, YM/SharpGram/Assembly/SameFactory.lean:96 |
| `YM/FullVolume/Shroud/Vigil.lean:54-68` | `YM.PhysicalNext.Repeat.Legato.Campaign.Spirit.bornMeet`: `(R.alloy.B.bake.make (spirit T F)).Selected` | used, witness H7 | `Legato.Campaign.cant`, YM/FullVolume/Shroud/Script.lean:48 (TSV immediate user); proof of `bornMeet` not read |
| `YM/Planned/ATOM_GUARDED_LAYOUT/Guards.lean:263` | private `GuardedAtom.Guard.choice (h : H.Selected) : (display H).Selected` (transport of a given `Selected`) | used, witness H11 | not traced |
| `YM/FullVolume/Rods.lean:72-78` | `YM.FullVolume.rod` (l.61) | outside | `Legato.Run.ramp`, YM/FullVolume/Cross.lean:57 (outside) |
| `YM/Progress/DIRECTED_RECIPE/Rollout.lean:222` | `YM.Progress.DirectedRecipe.fresh` (l.203) | outside | — |
| `YM/Extra/MULTISOURCE_TRAJECTORIES/Hangers.lean:136-140` | `YM.Extra.Trajectories.Hangers.selected` (transport of a given `Selected`) | outside | — |
| `YM/Extra/SOURCE_HISTORIES/PaddedBolt.lean:105` | `YM.Extra.Histories.Pads.enriched` (transport of a given `Selected`) | outside | — |

`Recipe.races` is applied at `YM/PCalc/Band.lean:83,108` (`Input.Directed.actually`, `.holding`; outside), `YM/Extension/UV/Canon/Core.lean:87` (outside) and `YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Graces/Eagles.lean:46` (`Graces.winnow`; used); no other occurrence of the identifier as an application of this lemma (search for the token `races` in `YM/` and the top-level files).

### 4.2 Which headline reaches which proof

**FORMAL** (parent chains of `declaration-usage.tsv`; every arrow is a row `declaration ← immediate_user`):
- `Recipe.Issues.advances` ← `RG.Shoot.steps` ← `RG.Shoot.successful` ← `Recipe.races` ← `Graces.winnow` ← `Legato.bally` ← `Legato.himalayas` ← `Pert.deeper` ← `Pert.fromBaseline` ← `Pert.firstTarget` ← `Pert.Position.crestTarget` ← H11.
- `FullVolume.Arc.bought` ← `FullVolume.rodB` ← `…RG05Joint.engageWithCustodyFactor` ← `…selectRunWithTreasuryPeriod_preselected_quote_orders_postnumeric_of_prediction` ← `…selectRunWithTreasuryPeriod_preselected_quote_orders_postnumeric` ← `Independent.constructionRun` ← H7; `Roof.Lyrics.supplier` ← `FullVolume.rodB`.
- `RG.Shoot.trajectory` ← `UVExtension.Spire.Uses.exists_bolt` ← `Legato.havens_log` ← `Legato.jointOffers` ← `Legato.uv_log` ← `SharpGram.coordination` ← `SharpGram.common` ← H14.
- `RG.History.Selected` ← `Family.Makes.mk` ← `Family.Makes` ← `Spec.Seed.mk` ← `Spec.Seed` ← `Spec.Final.mk` ← `Spec.Final` ← `OPE.Orbits.algebraError._proof_6` ← `OPE.Orbits.algebraError` ← H17 (the type `Selected` enters $\mathrm{cl}(H_{17})$ through the hypothesis type `Final`).

**DERIVED** (exact; 0.1 item 2, 0.3). `Recipe.races`, `Recipe.Issues`, `Issues.advances`, `RG.Shoot.narrow`, `Graces.hops`, `Mallow.faces` have witness H11: none of them is in $\mathrm{cl}(H_j)$, $j=12,\dots,17$ (in particular not in $\mathrm{cl}(H_{14})$). `FullVolume.rodB`, `FullVolume.Arc.bought`, `Roof.Lyrics.supplier` have witness H7: not in $\mathrm{cl}(H_j)$, $j=8,\dots,17$. `UVExtension.Spire.Uses.exists_bolt` has witness H14: not in $\mathrm{cl}(H_j)$, $j=15,16,17$; its file is not in the import closure of the files of H8–H13. `Mallow.Spring.moves`, `Use.Machine.run`, `Roost.Factor`, `RG.Shoot.trajectory`, `History.Selected.steps` have witness H14; `History.Selected` has witness H17.

**DERIVED** (users of each declaration enumerated by text search of its name; edges cited in 4.3–4.5; limits of 0.4 apply to the negative statements not covered by the previous paragraph).

| proof of `Selected` | headlines with a cited path to it | path |
|---|---|---|
| `FullVolume.rodB` | H7, H6, H5, H2, H1, H4 | 4.3, 4.4; H6 → H7 (`Continuum.lean:63`); H5 → H7 (`Headlines.lean:22`); H2 → H5 (`Construction.lean:32`); H1 → H2 (`Solution.lean:6`); H4 → H1 (`ConcreteSU2.lean:18`) |
| `Recipe.races` | H11, H10, H8 | 4.5; H8: `Contacts.Solstice.celestial` (`YM/Contacts/Solstice/Result.lean:79`) → `Contacts.Layers.signed_placements` (`YM/Contacts/Layers/Conclusion.lean:22`) → `OPE.single` (`YM/OPE/Single.lean:58`) → `OPE.through_final` (`:33`) → `Legato.noel_columns` (`YM/OPE/Rough/Supply.lean:37`) → `Legato.himalayas_columns` (`YM/OPE/Columns/Ledger.lean:29`) → `Legato.bally_columns` (`YM/OPE/Columns/Bank.lean:56`) → `Graces.winnow` |
| `UVExtension.Spire.Uses.exists_bolt` | H14 | TSV chain above; `YM/SharpGram/Assembly/SameFactory.lean:96` |

The set of used declarations from which `Recipe.races` is reachable in the textual graph has 17 elements: `races`, `winnow`, `bally`, `bally_columns`, `himalayas`, `himalayas_columns`, `Pert.deeper`, `noel_columns`, `Pert.fromBaseline`, `OPE.through_final`, `Pert.firstTarget`, `OPE.single`, `Pert.Position.crestTarget`, H10, `Contacts.Layers.signed_placements`, H11, H8; the remaining textual occurrences of these names are in `outside` declarations (`bally_light`, `ballyT`, `bunch_pay`, `grantor`, `noel`, `noelCoordinates`, `uv_delivery_secure`, `OPE.Measuring.assembled`, `Trace.echo_with_services`, `OPE.Orbits.foundation`, `OPE.subpower`). H1–H7 and H9 are not among the 17. From H1–H7 no path to `exists_bolt` was found in the textual graph. H3, H9: no path to any of the three proofs.

### 4.3 `YM.Nonperturbative.continuum` → `Recipe.Issues.advances`

20 intermediate declarations A1–A20. Order: A0 → A1 → A2 → A3 → A4 → {A5, A6}; A6 → A8 (→ A7, A9, A10); A8 → A11 → {A12, A13}; A8 → A15 → {A13, A14, A16, A17}; A17 → A18; A19, A20 = hypothesis bundles produced by A5.

**A0. `YM.Nonperturbative.continuum`** — `YM/Nonperturbative/Continuum.lean:52-66` — theorem (headline H6) — FORMAL.

$\forall G$, `hG : G.Simple`, $b>0$; $R:=$ `fundedRun hG hb`: `R.family.path.levels.clock.kernel.penalty = b` $\wedge\ \forall p$ `: Extraction.Order` $\exists\,q$, `S : Table R.family.book`, `F : Final R.family (p.refine q) S`, `L : EveryPhase.Almanac F`, `Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin`, `M : Contacts.Devices F.sector.derivatives`: `(Order.mk Sequence.full (p.refine q).per).Ordered R.family S` $\wedge$ `FullVolume.PositionsUV R.family Sequence.full` $\wedge$ `Core hG F L Q` $\wedge$ `OPE.Nesting.Uniform F Q` $\wedge$ `M.basis = Q.port` $\wedge$ `MultipleLight F M` $\wedge$ `Nonempty (Contacts.Transport.SystemBasis M)` $\wedge$ `Nonempty (Thresholds M)`.

Uses: A1 at l.63 (the last conjunct of A1 is dropped, l.65-66).

**A1. `YM.Nonperturbative.continuum_with_position_tests`** — `YM/Nonperturbative/Continuum.lean:28-48` — theorem (headline H7) — FORMAL.

Same hypotheses and conclusion as A0, with the additional conjunct `∃ X : Climb.Scaling S, Pert.FirstExtension F X ∧ Pert.Position.FourMeters F X` (l.39).

Uses: `fundedRun` (l.29); `(constructionRun hG hb).choose_spec` $\to$ `T, W, penalty, funded` (l.40); `(R2IGoals.fromFunded W hG funded).refine p` (l.44; `YM/R2I/Campaign/Accepted.lean:150`); `contacts_on` (l.45); `Core.of_receipts` (l.47); `Pert.Position.four_on` (l.48). TSV rows: `constructionRun`, `fundedRun`, `R2IGoals.fromFunded` have immediate user A1.

**A2. `YM.Independent.constructionRun  (and YM.Independent.fundedRun)`** — `YM/Independent/ConstructionRun.lean:14-28, 30-31` — theorem, def — FORMAL.

$\forall G$, `hG : G.Simple`, $b>0$: $\exists$ `R : Run G`, `T : Campaign R`, `W : Campaign.Pillars R T`: `R.family.path.levels.clock.kernel.penalty = b` $\wedge$ `R2I.Funded (garment10 G) R T` $\wedge$ `ActualRunNativeComponentRecipe.Attached R`. `fundedRun hG hb : Run G := (constructionRun hG hb).choose`.

Uses: A3 at l.21-27, with arguments `(RiderResourceDynamics.defaultDynamics G).cultivate`, `CustodyR.minted G`, `garment10 G`, `b`, `hb`, `hG`, `hTrue : R2I.EventuallyPaid (fun _ : RG.Levels G => True)` (l.18-19), `Demand := fun s _ => NativeComponentRecipe.Choice s`, `NativeComponentRecipe.available hG`, `NativeComponentRecipe.floor`, `.numeric`, `ActualRunNativeComponentRecipe.postnumeric`.

**A3. `YM.PhysicalNext.Repeat.Legato.R2I.RG05Joint.selectRunWithTreasuryPeriod_preselected_quote_orders_postnumeric`** — `YM/Integration/NativePreselectedPostnumericPeriodRun.lean:99-114` — theorem — FORMAL.

$\forall$ `Ω : RemainderComparison.Chron.Contemple G`, `ℋ : CustodyR G`, `Λ : Levels G → Prop`, `Δ : Decal G`, $b>0$, `h : G.Simple`, `hL : EventuallyPaid Λ`, `Demand : Sheet G → Precision.MapPrices → Type v` with `∀ s q, Nonempty (Demand s q)`, `extra`, `numeric`, `postnumeric`: $\exists$ `R : Run G`, `T : Campaign R`: penalty $=b$ $\wedge$ `PostnumericPreselection Demand extra numeric postnumeric R` $\wedge$ $(\forall j:\ j\le$ `(R.metals.p.profile j).order` $\wedge\ j\le$ `(R.metals.p.profile j).power`$)$ $\wedge$ `Λ R.family.path.levels` $\wedge$ `CalendarTreasuryPurchase.TreasuryFunded R.family.path.levels` $\wedge$ `CommonPeriodPurchase.Funded R.metals.K R.metals.O R.family.path.levels` $\wedge$ `Nonempty (Pillars R T)` $\wedge$ `Funded Δ R T` $\wedge$ `Stagehands.News R.kit Ω` $\wedge$ `ReadoutPurchase R.b` $\wedge\ \exists\,Θ,v$: `ℋ.items R.alloy.post R.y R.w Θ R.family.path.levels ∧ Sky R T Θ v`.

Uses: A4 at l.111-114 with `prediction := FundedPredictionSupply.Always`.

**A4. `YM.PhysicalNext.Repeat.Legato.R2I.RG05Joint.selectRunWithTreasuryPeriod_preselected_quote_orders_postnumeric_of_prediction`** — `YM/Integration/NativePreselectedPostnumericPeriodRun.lean:49-96` — theorem — FORMAL.

As A3 with the additional hypotheses `prediction : FundedCompanySelection.Prediction G`, `paid : FundedPredictionSupply.AllPrices prediction` and the additional first conjunct `prediction R.kit`.

Uses: A5 at l.64-65 (with `Q i := i+2`, l.63); A6 at l.66-67.

**A5. `YM.PhysicalNext.Repeat.Legato.R2I.RG05Joint.allFactorWithTreasuryPeriod_preselected_quote_orders_postnumeric_of_prediction`** — `YM/Integration/NativePreselectedPostnumericPeriodClock.lean:44-65 (statement)` — theorem — FORMAL (statement), DERIVED (first proof lines).

Hypotheses: `hG : G.Simple`, `Ω`, `ℋ`, $0<\beta$, `δ : Decal G`, `PB : ℕ→ℕ` monotone with $\forall i,\ 2\le$ `PB i`, `Λ` with `EventuallyPaid Λ`, `Demand` (nonempty), `extra`, `numeric`, `postnumeric`, `prediction`, `paid`. Conclusion: $\exists$ `s : Sheet G`, `T : MapPrices`, `chosen`, `n`, $\exists$ `M : Metals G`, `P : Rolls M.p`, `A : Alloy M P`, `X : Factor A`, `Y : ℕ→ℝ`, `K : Bid.Worth`, `b : Bandage X Y K`: `prediction X` $\wedge$ `M.p = ThroughLaunch.raise s n` $\wedge$ `M.K = ThroughLaunch.raging s T` $\wedge\ \dots\ \wedge$ `A.B.a.clock.kernel.penalty = β` $\wedge\ \dots\ \wedge\ (\forall i,$ `(A.B.a.params i).supportExponent = 100`$)\ \wedge\ \dots\ \wedge\ \exists\,\xi,t,\tau,a,\ \exists$ `V : Roof.Lyrics X t t`: `Muse.Plato V ξ a a τ` $\wedge\ \dots$ (l.53-65).

Uses: `YM.Axial.viable G β h` (l.66); `v : Orders := ⟨4, fun i => 6+i, fun i => 2+i, fun _ => 100⟩` (l.67); `Muse.concert.exists` (l.72); `plentifulWithPrediction` (l.76; `YM/Integration/RG05Preconstruction/Bardo.lean:26`). Remainder of the proof not read.

**A6. `YM.PhysicalNext.Repeat.Legato.R2I.RG05Joint.engageWithCustodyFactor`** — `YM/Integration/RG05Preconstruction/PeriodConstruction.lean:30-47` — lemma — FORMAL (statement), DERIVED (proof lines).

Section variables (l.28): `M : Metals G`, `P : Rolls M.p`, `A : Alloy M P`, `X : Factor A`, `Y`, `K`, `b : Bandage X Y K`. Hypotheses (l.30-33) include `h : G.Simple`, `L : Roof.Lyrics X u u`, `Φ : Muse.Plato L c t t τ`, `h100 : ∀ i, (A.B.a.params i).supportExponent = 100`, `hv : ∀ i, 100 ≤ (A.B.a.budget i).supportExponent`, `prediction`, `hPrediction : prediction X`. Conclusion (l.34-36): $\exists$ `R : Run G`, `T : Campaign R`: `prediction R.kit` $\wedge$ `R.metals = M` $\wedge$ `Locrian R` $\wedge$ `Jams.Wild R.kit.shape R.alloy.delay` $\wedge$ `Nonempty (Pillars R T)` $\wedge$ `R.family.path.levels = A.B.a` $\wedge$ `Mallow.AccordV R.kit.shape R.Q R.alloy.delay` $\wedge$ `Extras Ω Δ R.b` $\wedge$ `Attentive R.b R.Q` $\wedge\ (\forall i,$ `(R.alloy.B.a.params i).supportExponent = 100`$)$ $\wedge$ `Tendsto R.Q atTop atTop` $\wedge$ `Mallow.FrameAccord R.kit.target R.rolls R.alloy.delay` $\wedge\ \exists Θ$: `ℋ.items R.alloy.post R.y R.w Θ R.family.path.levels ∧ Sky R T Θ v`.

Uses: `obtain ⟨T,⟨Z⟩,hD⟩ := FullVolume.rodB X Φ` (l.40) = A8; `Boutique.taste h hZ (hD N p) hm` (l.43); `Bandage.coming h b hZ s ht U` (l.45); the run is the literal `R : Run G := ⟨M,P,A,X,Y,K,b,q,hU.ahead,T,Z,s,ht,ease U,V,hC,…,hY⟩` (l.45). TSV: `FullVolume.rodB` has immediate user A6.

**A7. `YM.PhysicalNext.Repeat.Legato.Run`** — `YM/FullVolume/Cross.lean:30-48, 53` — structure — FORMAL.

Fields: `metals : Metals G`, `rolls : Rolls metals.p`, `alloy : Alloy metals rolls`, `kit : Factor alloy`, `y`, `w`, `b : Bandage kit y w`, `Q`, `bought : Ahead b Q`, `T : Bolt alloy`, `tuning : FullVolume.Chosen kit T`, `t : ℕ→ℕ`, `accepts`, `doors`, `stories`, `makes : (Family.mk (Issue.trail T) (hol G) (Labels.frames G) (localSection G) t stories).Makes`, `carries`, `books`. `Run.family := Family.mk (Issue.trail R.T) (hol G) (Labels.frames G) (localSection G) R.t R.stories` (l.53); `Issue.trail V := A.B.bake.make V.history` (`YM/Extra/SOURCE_HISTORIES/Issue.lean:102`); `Family.Makes.wilson : C.path.Selected` (`YM/Source/Construction.lean:45`).

Uses: The field `T` is filled by A8 (A6, l.40, l.45).

**A8. `YM.FullVolume.rodB`** — `YM/FullVolume/Stage/Rods.lean:26-47` — lemma — FORMAL (statement), DERIVED (proof).

$\forall$ `X : Factor A`, reals $\xi,t,\tau,a$, `V : Roof.Lyrics X t t`, `Φ : Muse.Plato V ξ a a τ`: $\exists$ `T : Bolt A`: `Nonempty (Chosen X T)` $\wedge\ \forall N\,n$: `Competes V.tunes n N 0 (T.history N n)`.

Uses: (1) $C_{p,N}:=$ `Classical.choice (Arc.bought p N (V.supplier Φ.SimpleR) Φ.SimpleR Φ.firm 0 _)` `: Arc V.tunes p N 0` (l.28) = A11 applied to A15; (2) $E_{p,N}$ `: Arc (still X) p N 0` with the same data, `trials` through `V.disappears` (l.29); (3) `(E p N).covers (interior_subset (centers A.B.a))` (l.30) and choice of $k_{p,N}\in[\text{left},\text{right}]$ with `((E p N).replay (k p N) 0).beta = B.a.clock.bar` (l.31); (4) $Y_{N,p}:=$ `(E p N).replay (k p N)` (l.32), `A.B.Move` for $m<N$ (l.34), `A.B.bake.Stays Y` (l.35); (5) `U := A.B.bake.make Y`, `hd : U.Selected` (l.36-45) with `steps := hP` from `Move.ident` and `(A.B.links hm _).drift` (l.38), `reaches := fun N p => hz p N`, `running := trajectory U (fun N p => hz p N) hP` (l.45; statements in A10); (6) `⟨⟨X.worksNow h, Y, he, hd, fun N m p => hg N p m⟩, ⟨E,k,hx,…⟩, …⟩` (l.46-47). TSV: `Arc.bought` and `Roof.Lyrics.supplier` have immediate user A8.

**A9. `YM.Org.Bolt  (and YM.FullVolume.Chosen)`** — `YM/Org/Input.lean:57-62; YM/FullVolume/Rods.lean:53-58` — structures — FORMAL.

`Bolt A`: `program : A.B.Program`, `history : ℕ → ∀ i, Trail A.B.a i`, `sticks : A.B.bake.Stays history`, `choice : (A.B.bake.make history).Selected`, `moves N m p : m < N → A.B.Move N m p (history N p m) (history N p (m+1))`. `Chosen X T`: `arc (p N) : Arc (still X) p N 0`, `beta (p N) : ℝ`, `found : beta p N ∈ Icc (arc p N).left (arc p N).right`, `central : (arc p N).replay (beta p N) = T.history N p`, `receipts : Nest X T`.

Uses: `choice` is `hd` of A8.

**A10. `YM.RG.History.Selected  (with Conv, Transfer, Running)`** — `YM/RG/History.lean:234-240 (213-218, 223-227, 229-230)` — structure, defs — FORMAL.

For `A : History G`, $\beta_{N,p}(m):=$ `(A.rep N p m).beta`. `Selected`: (`path_shared`) $m\le N\Rightarrow$ `(A.rep N p m).path = (A.rep N q m).path`; (`represents`) $m\le N\Rightarrow$ `A.Conv N p m`; (`starts`) `(A.rep N p N).v = 0 ∧ (A.rep N p N).eval = bare (A.β N p N)`; (`steps`) $m<N\Rightarrow$ `A.Transfer N p m`; (`reaches`) $\beta_{N,p}(0)=$ `A.levels.clock.bar`; (`running`) `A.Running`. `Transfer N p m`: `(A.rep N p m).eval = (C.op m p).push (A.β N p (m+1)) (A.rep N p (m+1)).eval` $\wedge\ \lvert\beta_{N,p}(m+1)-\beta_{N,p}(m)-b_\ast\log L_m\rvert\le$ `(C.params (m+1)).drift`, $b_\ast=$ `G.slopeConstant`, $L_m=$ `(A.S.block m).val`. `Running`: $\forall\varepsilon>0\ \forall^\infty m\ \forall N,p:\ m\le N\Rightarrow\lvert\beta_{N,p}(m)-\hat\beta_m\rvert\le\varepsilon\,s_m$ (`hatBeta`, `scale`). `Conv N p m`: `p = budget m`, `clip = (params m).clip`, `Lawful …`, $\beta_{N,p}(m)\in[\hat\beta_m/2,2\hat\beta_m]$.

Uses: `running` is proved by `RG.Shoot.trajectory` (`YM/Shoot/Race.lean:23-24`): `(∀ i j, H.β i j 0 = H.levels.clock.bar) → (∀ N p j, j<N → H.Transfer N p j) → H.Running`.

**A11. `YM.FullVolume.Arc.bought  (with Arc, low, high, nearby)`** — `YM/FullVolume/Arc.lean:95-128 (58-67, 21-24)` — theorem, structure — FORMAL (statement), DERIVED (proof).

`bought (p N) (hh : R.Issues N p) (h : G.Simple) (H : Drifting a) (m : ℕ) (hm : m ≤ N) : Nonempty (Arc R p N m)`. `Arc R p N m`: reals `left ≤ right`, `replay : ℝ → Trail a p` with, for $x\in[\text{left},\text{right}]$: `Competes R p N m (replay x)`, `(replay x N).beta = x`; for $m\le i\le N$: `Curve (a.budget i) (fun x => replay x i) (Icc left right)`; `(replay left m).beta = low a m`, `(replay right m).beta = high a m`. `low a m` $=\tfrac34\bar\beta+\tfrac58 b_\ast s_m$, `high a m` $=\tfrac54\bar\beta+\tfrac32 b_\ast s_m$, `nearby a` $=[\texttt{low }a\,0,\texttt{high }a\,0]$.

Uses: `Nat.decreasingInduction` on $m\le N$ (l.96). Base: `hh.initial` (l.98) on `Icc (low a N) (high a N) ⊆ band a N` (`fits`, l.31, l.99). Step $k+1\to k$: `hh.advances k hk W.left W.right W.nonempty (fun x => W.replay x (k+1)) (W.priced _ le_rfl hk) (fun x hx => (W.trials x hx).prices _ le_rfl hk)` (l.108-109) = A13.`advances`; `crosses` (l.75-82) at both ends (l.110-111); `narrow W.nonempty ht.beta …` (l.112) = A12.

**A12. `YM.RG.Shoot.narrow`** — `YM/Shoot/Reach.lean:18-20` — lemma — FORMAL.

$f:\mathbb R\to\mathbb R$ continuous on $[x,y]$, $x\le y$, $f(x)\le d\le u\le f(y)$ $\Rightarrow$ $\exists z\in[x,y],\ \exists w\in[z,y]$: $f(z)=d$, $f(w)=u$, $f([z,w])\subseteq[d,u]$.

Uses: `intermediate_value_Icc` (l.23).

**A13. `YM.RG.Shoot.Recipe.Issues  (fields initial, advances)`** — `YM/Shoot/Criteria.lean:99-106 (Recipe 67-71, Lives 74-79, Relays 88-91, Starter 93-96, Curve 51-57, band 63); YM/Shoot/Reach.lean:95-98 (Competes), 70-71 (Drifting)` — structure (Prop) — FORMAL.

For `R : Recipe a`, $N,p$. (`initial`) $\exists F$: `Curve (a.budget N) F (band a N)` $\wedge\ \forall\beta\in$ `band a N`: `(F β).beta = β` $\wedge$ `Lives R N N p (F β)` $\wedge$ `R.Starter N p (F β)`. (`advances`) $\forall m<N,\ \forall l\le u,\ \forall Q$: `Curve (a.budget (m+1)) Q (Icc l u)` $\to$ $(\forall x\in[l,u]$: `Lives R N (m+1) p (Q x)` $\wedge$ `(Q x).beta ∈ band a (m+1)`$)$ $\to\ \exists T$: `Curve (a.budget m) T (Icc l u)` $\wedge\ \forall x\in[l,u]$: `Lives R N m p (T x)` $\wedge$ `R.Relays N m p (T x) (Q x)`. `Relays N m p u v`: `u.eval = (a.clock.op m p).push v.beta v.eval` $\wedge\ \lvert v.\beta-u.\beta-b_\ast\log L_m\rvert\le$ `(a.params (m+1)).drift` $\wedge$ `R.next N m p u v`. `Starter N p u`: `u.v = 0`, `u.eval = bare u.beta`, `R.first N p u`. `band a m` $=[\hat\beta_m/2,\,2\hat\beta_m]$. `Drifting a` $:\ \forall i$: `(a.params (i+1)).drift` $/\log L_i\le b_\ast/4$.

Uses: Instance on this chain: A15.

**A14. `YM.PhysicalNext.Repeat.Roof.Lyrics  (with Lyrics.tunes, FullVolume.still)`** — `YM/FullVolume/C/Songbook.lean:62-66, 71-74; YM/FullVolume/Rods.lean:26-29` — structure, defs — FORMAL.

`Lyrics R c c₁` (for `R : Factor A`): `prim N m n : m<N → Chord R N m n c c₁`; `start (N p) : ℝ → Rep G (A.B.a.S.side N p)`; `origins (N p)`: `Curve (A.B.a.budget N) (start N p) (band A.B.a N)` $\wedge\ \forall\beta\in$ band: `X.beta = β ∧ Lives A.B.bake N N p X ∧ A.B.bake.Starter N p X ∧ HasSlots X.p X.activities` with `X := start N p β`. `still X : Recipe A.B.a := { A.B.bake with next := fun N m p u v => A.B.Move N m p u v ∧ Protected X N m p u v ∧ Accurate A.B X.post N m p u v, first := fun N p v => A.B.bake.first N p v ∧ HasSlots v.p v.activities }`. `V.tunes := { still R with next := fun N m p r u => (still R).next N m p r u ∧ ∃ h : m<N, (V.prim N m p h).sails r u, first := fun N p u => (still R).first N p u ∧ V.start N p u.beta = u }`.

Uses: `Lyrics.disappears : Competes V.tunes n N m u → Competes (still R) n N m u` (Songbook.lean:93-95); `Lyrics.deterministic` (l.89-92): two `Competes V.tunes n N 0` trails with equal $\beta$ at level $N$ agree at all $m\le N$.

**A15. `YM.PhysicalNext.Repeat.Roof.Lyrics.supplier`** — `YM/FullVolume/C/Songbook.lean:76-88` — lemma — FORMAL (statement), DERIVED (proof).

`supplier (hG : G.Simple) : V.tunes.Issues N n` (for `V : Lyrics R c c₁`, all $N,n$).

Uses: `initial`: `V.origins N n` (l.78-80). `advances`: `(V.prim N m n hm).spores a s H Q hv …` (l.82) = A16 gives `X : Spring R N m n a s Q`; `X.moves hG hm` (l.83) = A17; `Relays.drift` from `(A.B.links hm h).drift` (l.86; `Directed.links`, `YM/PCalc/Band.lean:57-63`, uses `B.support.kinetic N m hk`).

**A16. `YM.PhysicalNext.Repeat.Roof.Chord.spores  (with Chord, Roofing)`** — `YM/FullVolume/C/Songbook.lean:53-58; YM/FullVolume/C/Ribbon.lean:30-37, 29` — lemma, structure — FORMAL.

For `W : Chord R N m n c c₁`: $\forall r\le v,\ \forall Q$, `Curve (A.B.a.budget (m+1)) Q (Icc r v)`, $(\forall x\in[r,v]$: `Lives A.B.bake N (m+1) n (Q x) ∧ (Q x).beta ∈ band A.B.a (m+1)`$)$: $\exists$ `H : Spring R N m n r v Q`: `(H.ordinal = W.order (listIn (Q r)) ∧ H.W = W.tone)` $\wedge\ \forall x\in[r,v]$: `W.sails (H.result x) (Q x)`. `Chord R N m n c c₁`: `paid : m<N`, `earns : Roofing R c c₁`, `tone : Zeal R.target R.shape A N m`, `order`, `city`, `credit`, `towards`. `Roofing R c c₁ := Roof.Sheltered … R.shape R.scout c c₁ (1/8) R.exchange R.post R.scoutL`.

Uses: `Chord.acquires (h : Roofing R c c₁) (ht : m<N) : Nonempty (Chord R N m n c c₁)` (Ribbon.lean:40-43; TSV immediate user `Tent.verses`).

**A17. `YM.PhysicalNext.Repeat.Mallow.Spring  (with Spring.result, Spring.moves)`** — `YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Mallow/Pediment.lean:33-40, 52, 58-59` — structure, def, lemma — FORMAL (statements), DERIVED (proof term).

`Spring R N m n l v Q`: `waves : Curve (A.B.a.budget (m+1)) Q (Icc l v)`, `knows : ∀ x ∈ Icc l v, Lives A.B.bake N (m+1) n (Q x) ∧ (Q x).beta ∈ band A.B.a (m+1)`, `H : Roof.Embrasure … Q (Icc l v) l`, `W : Zeal R.target R.shape A N m`, `ordinal : ℕ`, `O : Return.Wood A.B m n`, `funds`. `Spring.moves` (hypotheses `g : G.Simple`, `hm : m<N`): `Curve (A.B.a.budget m) H.result (Icc l v)` $\wedge\ \forall x\in[l,v]$: `A.B.Move N m n (H.result x) (Q x)` $\wedge\ \lvert$`(H.result x).beta`$-$`predictor A.B N Q x`$\rvert\le$ `width A.B.a m R.post` $\wedge$ `threshold`$^2\cdot\lvert\cdot\rvert\le$ `forecastE A.B.a m` $\wedge$ `(H.result x).v = Collection.vac (H.V' x) (H.τ x)`.

Uses: Proof term (l.59): `R.machine.run hm H.knows g H.O (Opera.forum A.B R.shape) Chi.canonical (H.spans hm _) (H.core hm) (H.cmpd hm) H.waves` = A18, with `core := Rain.varnish R.pledging …` (l.54), `spans := Rain.sprint R.pledging …` (l.55), `cmpd := Rain.blinking R.pledging …` (l.56).

**A18. `YM.AnalyticBridge.VerifiedReset.Use.Machine  (with Machine.run)`** — `YM/AnalyticBridge/VERIFIED_RESET_STEP/Downstream.lean:41-49, 65-69` — structure (Prop), lemma — FORMAL.

`Machine B E A η q f r b`: `ready : B.bake = recipe B.kin E F (permissions B.a)`, `shops`, `coverage`, `cubic`, `prices : PricedReset B.a η q`, `ring`, `bill`. `Machine.run`: given `hm : m<N`, `hL : ∀ x∈l, Lives B.bake N (m+1) p (Q x) ∧ (Q x).beta ∈ band B.a (m+1)`, `g : G.Simple`, `ha : ∀ x∈l, atlas B N T d χ r (Q x) X (v x) (τ x)`, `hh : ∀ x∈l, Local X (B.a.budget m) (v x) (forecastE B.a m) (forecastK B.a m A (Q x).beta)`, `hr : Compared X (B.a.budget m) v l`, `hc : Curve (B.a.budget (m+1)) Q l`; with `z := result B N Q X v`: `Curve (B.a.budget m) z l` $\wedge\ \forall x\in l$: `licensed B N T d χ r (Q x)` $\wedge$ `B.Move N m p (z x) (Q x)` $\wedge\ \lvert$`(z x).beta`$-$`predictor B N Q x`$\rvert\le$ `width B.a m q` $\wedge$ `threshold`$^2\lvert\cdot\rvert\le$ `forecastE B.a m` $\wedge$ `(z x).v = vac (v x) (τ x)`.

Uses: Proof term (l.69): `reset g hm (M.passes hm hL).1 hh hr M.prices T d χ M.ring M.bill ha (M.passes hm hL).2 hc hL`. `reset` not read.

**A19. `YM.PhysicalNext.Repeat.Roost.Factor  (with Factor.machine, Factor.worksNow) and YM.PhysicalNext.Repeat.Roof.Sheltered`** — `YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Roost/Foundry.lean:26-50, 57, 59; YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Roof/Income.lean:20-29` — structures, lemmas — FORMAL.

`Factor A` (20 data fields, l.27-46) with `pledging : Roof.Sheltered (C:=prices) (B:=rider) A house v t span booth menu recordP auxiliary shape scout (1/16) (1/16) (1/8) exchange post scoutL`, `settles : ∀ j i, (target j i).table = M.O`, `inn : WorksIn shape A.post A.delay scout`, `floor : AsDivisors A.B.a.S`. `Factor.machine := R.pledging.conducts.machine : Use.Machine A.B …` (l.57). `Factor.worksNow (hG) : A.B.Program := UVNext.CouplingReset.program R.machine.prices (Use.supplier hG R.machine R.offering R.originsHere)` (l.59). `Sheltered` (Prop): `conducts : Touring …`, `agenda`, `range : Opera.Treble U.delay`, `pipes : Pew …`, `peak : Height.Rich Y c₁ U.delay`, `jewels : Height.Tenement Y U.delay`.

Uses: On this chain `X : Factor A` is produced by A5. Producers of `Sheltered` in the text: `YM/FullVolume/Stage/Tap.lean:32,58`, `YM/FullVolume/Stage/Trading.lean:33`, `YM/FullVolume/Roll/{Spindle,Linger}.lean`, `YM/MergeProof/{Retreat,Trading}.lean`, `YM/UVExtension/Case/{Retreat,Trading}.lean`, `YM/Integration/NativeSelection/FundedCompanySelection.lean:40-65` (statements containing `Sheltered` in the conclusion; not read).

**A20. `YM.PhysicalNext.Repeat.Muse.Plato`** — `YM/FullVolume/Gain/Motion.lean:49-60` — structure (Prop) — FORMAL.

`Plato (L : Lyrics R t t) (q v d a : ℝ)`: `Shears : Degree R.shape R.scout A.delay`, `Saved : Savvy R.scout R.target A.delay q v d t`, `earn : 2*d ≤ FullVolume.Amp.glint`, `voices : choir q`, `Clever : Tent.Credit A.delay a`, `Lead : Planned.Port.AtTop A.B.kin`, `largeG : Search A.B.a q v`, `gate : 2*(4*a) ≤ FullVolume.Amp.glint`, `begins : L.start = launch (A:=A)`, `SimpleR : G.Simple`, `firm : Drifting A.B.a`.

Uses: A8 uses `Φ.SimpleR` and `Φ.firm` (Stage/Rods.lean:27-28).

Excerpt (`YM/FullVolume/Stage/Rods.lean:26-28, 36, 39, 43-46`):

```lean
lemma rodB (X : Factor A){ξ t τ a:ℝ} {V:Roof.Lyrics X t t}(Φ : Muse.Plato V ξ a a τ) :∃ T : Bolt A, Nonempty (Chosen X T) ∧ ∀ N n, Competes V.tunes n N 0 (T.history N n):=by
  have h:= Φ.SimpleR
  let C (p N:ℕ): Arc V.tunes p N 0:= Classical.choice (Arc.bought p N (V.supplier Φ.SimpleR) Φ.SimpleR Φ.firm 0 (Nat.zero_le _))
  ...
  let U:=A.B.bake.make Y
  have hd : U.Selected:= {
    ...
    steps := hP
    reaches := fun N p=> hz p N
    running := trajectory U (fun N p=>hz p N) hP }
  exact ⟨⟨X.worksNow h,Y,he,hd,fun N m p=> hg N p m⟩,
```

### 4.4 `YangMills.constructed` → `Recipe.Issues.advances`

Intermediate declarations: K1, K2, then A1–A20 of 4.3 (22 in total).

**K0. `YangMills.constructed`** — `Construction.lean:15-40` — theorem (headline H2) — FORMAL.

$\forall$ `g : GaugeGroup`, `hg : g.IsSimple`, $b>0$: $\exists$ `C : YM.Family g.core`: `C.path.levels.clock.kernel.penalty = b` $\wedge$ `C.Makes` $\wedge$ `WilsonRegularity (wilsonFamily C)` $\wedge\ \forall p\ \exists\,q,S,F,L,Q,M,X$: `(hierarchy F Q).Properties (p.refine q).per` $\wedge$ `(hierarchy F Q).Contacts` $\wedge$ `(Order.mk Sequence.full (p.refine q).per).Ordered C S` $\wedge$ `FullVolume.PositionsUV C Sequence.full` $\wedge$ `Spec.Calibrated C` $\wedge$ `Independent.Core (GaugeGroup.coreSimple hg) F L Q` $\wedge$ `Headline.Reconstruction F L` $\wedge\ (\forall i,$ `(view (L.actors i)).Axioms`$)$ $\wedge$ `Headline.SeparatedOPE F Q` $\wedge$ `Headline.NestedOPE F Q` $\wedge$ `Headline.TraceExclusions F` $\wedge$ `M.basis = Q.port` $\wedge$ `Contacts.Solstice.MultipleLight F M` $\wedge$ `Nonempty (Contacts.Transport.SystemBasis M)` $\wedge$ `Nonempty (Contacts.Solstice.Thresholds M)` $\wedge$ `Pert.FirstExtension F X` $\wedge$ `Pert.Position.FourMeters F X`.

Uses: K1 at l.32 (`Nonperturbative.existence g.core (GaugeGroup.coreSimple hg) b hb`); `regular C hg makes` (l.33; `HierarchyBridge.lean:16`); `wilsonLimit`, `publicReconstruction`, `publicOPE`, `publicTrace`, `contactDistribution`, `view_axioms` (l.36-39).

**K1. `YM.Nonperturbative.existence`** — `YM/Nonperturbative/Headlines.lean:19-36` — theorem (headline H5) — FORMAL.

`existence (G) (hG : G.Simple) (b) (hb : 0 < b) : Headline.WilsonExistence G hG b`; `WilsonExistence G hG b` $:=\ \exists$ `C : Family G`: penalty $=b$ $\wedge$ `C.Makes` $\wedge\ \forall p\ \exists\,q,S,F,L,Q,M,X$: `Ordered` $\wedge$ `PositionsUV` $\wedge$ `Spec.Calibrated C` $\wedge$ `Independent.Core hG F L Q` $\wedge$ `Reconstruction F L` $\wedge$ `SeparatedOPE F Q` $\wedge$ `NestedOPE F Q` $\wedge$ `TraceExclusions F` $\wedge$ `M.basis = Q.port` $\wedge$ `MultipleLight F M` $\wedge$ `Nonempty (SystemBasis M)` $\wedge$ `Nonempty (Thresholds M)` $\wedge$ `Pert.FirstExtension F X` $\wedge$ `Pert.Position.FourMeters F X` (`YM/Nonperturbative/HeadlineSpec.lean:143-155`).

Uses: `R := Independent.fundedRun hG hb` (l.21) = A2; A1 at l.22; witness `⟨R.family, penalty, R.makes, …⟩` (l.23), `R.makes` = field `makes` of A7; `F.calibration` (l.26).

**K2. `YM.Family.Makes`** — `YM/Source/Construction.lean:44-62` — structure (Prop) — FORMAL.

`Makes` (for `C : Family G`): `wilson : C.path.Selected` (l.45), `sections`, `stages`, `places`, `priced`, `calibrated`.

Uses: For the witness `C = R.family`: `C.path = Issue.trail R.T = R.alloy.B.bake.make R.T.history` (A7), whose `Selected` is `R.T.choice` (A9) = `hd` of A8. Then A1–A20.

### 4.5 The chain through `Recipe.races` (headlines H11, H10, H8)

Order: B0 → B1 → B2 → B3 → B4 → B5 → B6 → `Issues.advances` (A13).

**B0. `YM.Pert.Parity.parityEndpoint`** — `YM/Pert/Parity/End.lean:21-25` — theorem (headline H11) — FORMAL.

$\forall G$ simple, $c>0$: $\exists$ `C : Family G`: penalty $=c$ $\wedge$ `Extraction.Wcmain C` $\wedge$ `MergeProof.Ribbons.Materials C` $\wedge$ `MergeProof.Ribbons.Plenty C` $\wedge\ \forall f\ \exists g,S,$ `b : Final C (f.refine g) S`, `X : Scaling S`: `FirstExtension b X ∧ Crest X ∧ ∃ n Q φ J, CleanProfiles Q ∧ BoardAttains Q X φ ∧ Resident b X φ ∧ Fair Q J ∧ ParityFields φ`.

Uses: `crestTarget hg hc` (l.25; `YM/Pert/Position/Crest.lean:55`), which uses B1 (Crest.lean:59). H10 `YM.Pert.Position.normalized_four` (`YM/Pert/Position/Four.lean:56`) uses B1 at Four.lean:60.

**B1. `YM.Pert.firstTarget`** — `YM/Pert/FirstTarget.lean:62-65` — theorem — FORMAL.

$\forall G$ simple, $b>0$: $\exists$ `C : Family G`: penalty $=b$ $\wedge$ `Extraction.Wcmain C` $\wedge$ `Materials C` $\wedge$ `Plenty C` $\wedge\ \forall f\ \exists g,S,$ `h : Final C (f.refine g) S`, `X : Scaling S`: `FirstExtension h X`.

Uses: `fromBaseline hg hb` (l.65; `YM/Pert/Construction.lean:34`), which uses B2 (Construction.lean:41).

**B2. `YM.Pert.deeper`** — `YM/Pert/Deeper.lean:25-33` — theorem — FORMAL (statement), DERIVED (proof lines).

$\forall G$ simple, $b>0$: $\exists$ `C : Family G`: penalty $=b$ $\wedge$ `Ribbons.Plenty C` $\wedge$ `Ribbons.Materials C` $\wedge$ `Spec.Calibrated C` $\wedge$ `C.Makes` $\wedge$ `Extraction.Wcmain C` $\wedge$ `Acme.Aroma C` $\wedge\ (\forall F,$ `Cells.CellHyp C F → Grill C F ∧ MergeProof.East.CompleteWeak C F`$)\ \wedge\ \forall f\ \exists g,A,L,R,T,E$: `Next.Extract.Base C (f.refine g) A L R T E` $\wedge\ \exists$ `s : Spec.Seed C (f.refine g) T`: `Maxwell.Ranks T s.kernel.spin`.

Uses: `YM.Axial.viable G b h` (l.27); `v : Orders := ⟨4, fun i => 6+i, fun i => 2+i, fun i => 100+i⟩` (l.28); `himalayas hG hp he (fun _ => 1) … hE` (l.33) = B3.

**B3. `YM.PhysicalNext.Repeat.Legato.himalayas  (and Legato.bally)`** — `YM/MergeProof/North/Bardo.lean:24-25; YM/MergeProof/North/Bourse.lean:22, 50` — lemmas — FORMAL (statement prefix), DERIVED.

`himalayas` (hypotheses `hG : G.Simple`, `hK : ∀ p : Patch, p.Branches K G`, `hp : ThroughLaunch.Draft v`, `Q` monotone $\ge1$, `he : ∀ i, 100 ≤ v.supportExp i`): $\exists$ `s : Sheet G`, `T : MapPrices`, `Y`, `K'`: `s.kernel = K` $\wedge$ `WithStage s v` $\wedge\ \exists\tau\ge$ `s.floorL` $\forall k\ge\tau$, `M := ThroughLaunch.currency s T k`: `Nonempty (Rolls M.p)` $\wedge\ \forall P\ \exists U\ \forall w\ge U\ \forall Qt,E\ \exists F\ \forall\theta_0>0\ \exists\theta\le\theta_0\ \dots\ \forall$ `a : Levels G`, `Paid W' a → AsDivisors a.S →` $\exists$ `h`, `B : Directed G W' M.O M.K F`, `B.a = a` $\wedge\ \exists$ `X : Factor (Alloy.mk F θ V' D W' h B)` $\dots$ (l.24).

Uses: `bally hG hK hp Q hQ hQ' he` (Bardo.lean:25); `bally` contains `obtain ⟨Y,hy⟩ := Graces.winnow hG R` (Bourse.lean:50) = B4.

**B4. `YM.PhysicalNext.Repeat.Graces.winnow  (with Nest, hops; Mallow.faces)`** — `YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Graces/Eagles.lean:33-49 (29-31, 22-23); YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Mallow/Pediment.lean:41` — lemma, structure — FORMAL (statements), DERIVED (proof).

`winnow` (variables `g : G.Simple`, `R : Factor A`): `∃ V : Bolt A, Nest R V`. `Nest R V`: `born N p : HasSlots (V.history N p N).p (V.history N p N).activities`; `held N m p (h : m<N) : Protected R N m p (V.history N p m) (V.history N p (m+1)) ∧ Accurate A.B R.post N m p (V.history N p m) (V.history N p (m+1))`. `hops (N p)`: $\exists F$: `Curve (A.B.a.budget N) F (band A.B.a N)` $\wedge\ \forall\beta\in$ band: `(F β).beta = β ∧ Lives A.B.bake N N p (F β) ∧ A.B.bake.Starter N p (F β) ∧ HasSlots (F β).p (F β).activities`. `Mallow.faces`: $l\le v$, `Curve (A.B.a.budget (m+1)) Q (Icc l v)`, $(\forall x\in[l,v]$: `Lives … (Q x) ∧ (Q x).beta ∈ band A.B.a (m+1)`$)$, $m<N$ $\Rightarrow$ `Nonempty (Spring R N m n l v Q)`.

Uses: Recipe `Y := { A.B.bake with next := Move ∧ Protected ∧ Accurate, first := A.B.bake.first ∧ HasSlots }` (l.35-36; same record as `FullVolume.still`); `hp N p : Y.Issues N p` (l.38-45): `initial` from `hops R N p` (l.40), `advances` from `faces R Q hl hc … hm` (l.43) and `H.moves g hm` (l.44) = A17; `Y.races g hp (Drifting.pay A.B.valid)` (l.46) = B5; Bolt `⟨R.worksNow g, T, hz, H, hM⟩` (l.49).

**B5. `YM.RG.Shoot.Recipe.races`** — `YM/Shoot/Race.lean:67-82` — lemma — FORMAL.

`races (h : G.Simple) (H : ∀ N p, R.Issues N p) (hA : Drifting a) : ∃ T, R.Stays T ∧ (R.make T).Selected`; `R.make T := ⟨a, T⟩ : History G` (l.56), `R.Stays T := ∀ N p, Competes R p N 0 (T N p)` (l.61).

Uses: `choose f hf hZ using fun N p => successful p N (H N p) h hA` (l.69) = B6; `Selected` literal (l.75-82) with `running := trajectory X hZ ht` (l.82).

**B6. `YM.RG.Shoot.successful  (and YM.RG.Shoot.steps)`** — `YM/Shoot/Reach.lean:156-159, 112-116` — lemmas — FORMAL (statements), DERIVED (proof).

`successful (p N) (hh : R.Issues N p) (h : G.Simple) (hA : Drifting a) : ∃ T, Competes R p N 0 T ∧ (T 0).beta = a.clock.bar`. `steps (p N) (hh) (h) (hA) (m) (hm : m ≤ N)`: $\exists l\le u,\ \exists F:\mathbb R\to$ `Trail a p`: $(\forall x\in[l,u]$: `Competes R p N m (F x)`$)$ $\wedge$ `Curve (a.budget m) (fun x => F x m) (Icc l u)` $\wedge$ `(F l m).beta = floorBeta a m` $\wedge$ `(F u m).beta = ceilBeta a m`; `floorBeta a m` $=\bar\beta+\tfrac{b_\ast}{2}s_m$, `ceilBeta a m` $=\bar\beta+2b_\ast s_m$ (l.57-58).

Uses: `successful` := `steps … 0` at the left end (l.158-159). `steps`: `Nat.decreasingInduction` (l.117); base `hh.initial` (l.119); step `hh.advances i ik l u hw (fun x => F x (i+1)) hc …` (l.133) = A13.`advances`; `gates` (l.81), `narrow` (l.18).

### 4.6 Common node of the three branches

**DERIVED** (files of 4.3–4.5). `Issues.advances` is discharged by `Mallow.Spring.moves` (A17) in `Roof.Lyrics.supplier` (`Songbook.lean:83`) and in `Graces.winnow` (`Eagles.lean:44`); the `Spring` comes from `Roof.Chord.spores` (`Songbook.lean:82`) resp. `Mallow.faces` (`Eagles.lean:43`). `Spring.moves` reduces to `Use.Machine.run` (A18) with `R.machine = R.pledging.conducts.machine`, `R : Roost.Factor A` (A19). `Issues.initial` is `Roof.Lyrics.origins` (`Songbook.lean:78`) resp. `Graces.hops` (`Eagles.lean:40`; `hops` uses `R.pledging.conducts.starts N p`, l.24).

**FORMAL** (TSV rows). `Use.Machine.run ← Mallow.Spring.moves ← UVExtension.Guild.voyaging` (`YM/UVExtension/Guild/Hull.lean:38`) `← UVExtension.Orchard.filled ← UVExtension.Orchard.ray ← … ← UVExtension.Oasis.Floral ← SharpGram.common ←` H14. `Recipe.Issues` is not in $\mathrm{cl}(H_{14})$ (4.2).

---

## 5. Not read

- Assessment text (`assessment1.txt`): not used.
- Digests `02_rg_step.md`, `03_norms_induction.md` of this directory were read for names; every statement reused from them was re-read in the Lean source at the lines cited. The other digests were not read.
- `checks/*.lean`, `docs/examples/*.lean`, `docs/*.md`, `evidence/`, `provenance/`, `runs/`, `scripts/verify.py`: not opened. `verification/` of the submission: only `Usage.lean`, `Inventory.lean` (l.1-30), `usage.log`, `archive-graph.log`, the two TSV files and `joint-headlines.txt`.
- Section 1–3: no Lean file was read beyond the lines quoted in table 3.2 and their immediate context; the statements of 3.3 are first lines only.
- Section 4, not read (bodies unless stated otherwise): `…allFactorWithTreasuryPeriod_preselected_quote_orders_postnumeric_of_prediction` beyond l.66-80 (in particular where `V : Roof.Lyrics X t t` and `Muse.Plato V …` are produced), `plentifulWithPrediction`, `Boutique.taste`, `Bandage.coming`, `R2IGoals.fromFunded` beyond l.150-165, `Legato.Campaign.Spirit.bornMeet`, `GuardedAtom.Guard.choice`, `UVExtension.Spire.*` except `Spark.lean:60-85`, `Legato.havens_log`, `jointOffers`, `uv_log`, `SharpGram.common`, `coordination`, `Legato.bally` (body except l.50), `himalayas` (body except l.25), `bally_columns`, `himalayas_columns`, `noel_columns`, `OPE.through_final`, `OPE.single`, `Contacts.Layers.signed_placements` (each: only the line of the cited application), `Pert.fromBaseline`, `crestTarget`, `normalized_four` (bodies), `reset`, `Machine.passes`, `Rain.varnish`, `Rain.sprint`, `Rain.blinking`, `Roof.Embrasure`, `Zeal`, `Touring`, all producers of `Roof.Sheltered`, `Chord.acquires` (body), `Tent.verses`, `Directed.Program`/`UVNext.CouplingReset.program`, `Use.supplier`.
- Headlines H3, H9, H12, H13, H15, H16, H17: statements not read.
- Exact sets $\mathrm{cl}(H_k)$ for $k<17$ and exact user counts of declarations: not obtainable from the files read (0.1); no Lean process was run.
