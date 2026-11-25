# Comparison of recompiled declarations with the October release

The independent source build started with no project build directory and used the pinned external dependency cache. It rebuilt all 9,470 public modules from the submitted Lean files. Of these, 8,426 objects are byte-identical to the October release. In the remaining 1,044, Lean read back all 33,281 public declaration records and found them equal. [Declaration comparison](source_object_comparison.json)

The rebuilt manifest SHA-256 is `3ae3f2a344341cb257af73d0c9c78f2aba2e98e6a7b95b37d098dbd854353137`. Before these comparisons, the authenticated release alone predicted that digest, both object counts and exactly 169,823 serialized pointer adjustments. Applying the source-path relocation to the release reproduces every rebuilt byte, including extension payloads and padding. [Prediction](october_source_prediction.json) · [Observed whole-file comparison](october_source_path_comparison.json)

The checker verifies the release object manifest. For each unequal pair of files it uses Lean 4.32.0 to read both public modules and compares their imports, declaration names, constant records, types, theorem and opaque bodies, and the right sides of recursor rules. Expression comparison retains binder names and annotations. It also compares the names and entry counts of the persistent environment extensions. For example, the two encodings of `YM.Contacts.Solstice.JetLocal` contain different absolute source paths. All 65 public constant records agree. The extension payloads are outside this comparison. [Lean comparison](CompareOctoberDeclarations.lean) · [File and manifest check](compare_october_objects.py)

The positive control compared a module to itself. Two negative controls changed the binder name in an otherwise identical declaration and replaced a reflexivity proof by its transitive composition with itself. Both failed at the changed declaration.

With the pinned Lean binaries on the executable search path, compile the comparer and pass the two public object directories. On a source build in progress, add `--in-progress` to obtain a partial receipt.

```sh
lean -j1 -o OctoberObjectEquality.olean -c OctoberObjectEquality.c OctoberObjectEquality.lean
LEAN_PATH=. lean -j1 -c CompareOctoberDeclarations.c CompareOctoberDeclarations.lean
leanc -O1 -o compare-october-declarations OctoberObjectEquality.c CompareOctoberDeclarations.c
python3 compare_october_objects.py /path/to/release/.lake/build/lib/lean \
  /path/to/source-build/.lake/build/lib/lean ./compare-october-declarations comparison.json
```

The submitted Lake targets import 4 and 9,469 project modules, respectively. The overlap consists of `ChallengeSpec`, `PublicWilson` and `PublicTheory`, so their union has $4+9{,}469-3=9{,}470$ modules. For all 9,470 release objects the serialized import names agree with the frozen Lean sources, including the compiler’s implicit import of `Init`. [Source and object import check](check_october_release_closure.py) · [Verified sets](october_release_closure.json)

### Whole-file comparison

The second check accounts for every byte of each available public `.olean`, including extension payloads and padding. For each unequal pair, the release object contains exactly one serialized string with the release source root followed by that module’s relative `.lean` path. Replacing this string shifts subsequent compact-region objects by the difference in their padded string sizes. The checker adjusts the root pointer and each affected constructor or array pointer. It preserves every scalar field, including integers whose bits equal a pointer. It verifies that the root reaches the path string and every parsed suffix object, then compares the entire predicted file with the rebuild. The receipt records only the hashes of the two source roots. [Whole-file check](compare_october_object_paths.py) · [Receipt](october_source_path_comparison.json) · [Controls](test_compare_october_object_paths.py) · [Pinned Lean object layout](https://github.com/leanprover/lean4/blob/8c9756b28d64dab099da31a4c09229a9e6a2ef35/src/include/lean/lean.h)

```sh
python3 test_compare_october_object_paths.py
python3 compare_october_object_paths.py "$RELEASE_OBJECTS" "$REBUILT_OBJECTS" \
  "$REBUILT_SOURCE_ROOT" comparison.json
```

`REBUILT_SOURCE_ROOT` is the absolute source directory recorded by Lean. The full command requires all 9,470 release modules. Supplying `--in-progress` permits a partial receipt with the exact missing count.

### Joint kernel replay from source

The kernel accepted 22 simultaneous proof replacements, covering 17 published theorems, two committee theorems and three stationary inputs to the joint existence theorem. It replayed 100,479 declarations against 14,432 distinct external library declarations and recorded zero aliases. All 31 reconstruction modules compiled in one fresh run using the 9,470 source-built submission objects and 43 freshly compiled committee objects. The receipt records the source and object hashes, the 19 public and committee theorem pairs, and the three stationary dependency paths. [Source replay receipt](october_source_joint_kernel_replay.json) · [Replaced declarations](OctoberJointStationaryReplay.lean) · [Kernel procedure](OctoberKernelReplacement.lean)

Run the following from this directory with Elan and Python 3.10 or newer. The pinned committee checkout supplies the original submitted source, its external dependency pins and the review source. The final command prints the kernel verdict. [Pinned committee package](https://github.com/yang-mills-group/YM/tree/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028) · [Replay driver](replay_october_endpoints.py)

```sh
run=$(mktemp -d)
git clone https://github.com/yang-mills-group/YM.git "$run/YM"
git -C "$run/YM" checkout --detach b379615f559643d30b49fb2e05e1efb83d755fc8
kit="$run/YM/submissions/openai-20261028"
export LEAN_NUM_THREADS=1
python3 "$kit/scripts/verify.py" build --run-dir "$run/build"
python3 "$kit/scripts/verify.py" review --run-dir "$run/review"
python3 replay_october_endpoints.py "$kit/submission" "$run/review/review-objects" \
  "$run/replacements" --joint-stationary --through OctoberJointStationaryReplay
cat "$run/replacements/OctoberJointStationaryReplay.log"
```

### Original verification programs

All seven original programs passed against the independent build. They are `YM.lean`, `verification/CompactCheck.lean`, `verification/Inventory.lean`, `verification/Comparator.lean`, `verification/Usage.lean`, `Verify.lean` and `VerifyJoint.lean`. Inventory scanned 249,713 declarations, with zero direct uses of `sorryAx` and zero project axioms. The SU(2) comparator reproduced both endpoint axiom lists. The original 13-root kernel replay checked 99,822 project declarations with 14,327 external dependencies and one duplicate alias for `ContinuousLinearMap.det.eq_1`. The 17-root joint kernel replay checked 100,168 project declarations, 14,364 external dependencies and zero duplicate aliases, and matched the frozen type of `YangMills.jointExistence`. Both runs reproduced the release endpoint axiom lists and counts. [Program inputs, outputs and hashes](october_original_source_audit_replay.json)

Usage counted 250,319 declarations in 9,469 modules. The 17 headlines and 100,151 further dependencies account for 100,168 used declarations. The other 150,151 are outside the headline closure. The module table is byte-identical to the release. Every declaration, owner, status, witness, parent and row position agrees. Three source line numbers differ. Each regenerated number locates the unique lemma in the pinned source. [Usage program](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/verification/Usage.lean) · [Pinned declarations](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/F05/PiDensity.lean#L15-L57)

| Declaration in `YM.Work.F05.PiDensity` | Release TSV | Rebuilt TSV and pinned source |
|---|---:|---:|
| private `lprodFin` | 17 | 19 |
| `lprod` | 43 | 45 |
| `piDensity` | 51 | 53 |

From this directory, set `REBUILT_SOURCE_ROOT` to the pinned submission with both Lake targets built from source. With its pinned Lean 4.32.0 on the executable search path, the first command runs all seven original programs serially, including the 13-root `Verify.lean` and 17-root `VerifyJoint.lean`. Set `AUDIT_DIR` to a fresh directory name. The second command repeats the table comparison using the generated files. [Replay driver](replay_october_original_audits.py)

```sh
python3 replay_october_original_audits.py run "$REBUILT_SOURCE_ROOT" "$AUDIT_DIR"
python3 replay_october_original_audits.py tables "$REBUILT_SOURCE_ROOT" "$AUDIT_DIR"
```

#### Checking the witness edges in the project objects

The 17 roots and 100,151 recorded parent edges reach all 100,168 used declarations. Reading their selected declaration records gives 1,640,827 directed edges within the project and 6,216,411 directed edges to 14,364 distinct external names. Every recorded parent edge occurs in those records. Every project dependency of a reached declaration is reached. These two inclusions identify the exact closure for the dependency rule used in `Usage.lean`. [Graph receipt](october_original_usage_graph.json) · [Object reader](ReadOctoberUsageEdges.lean) · [Closure check](check_october_usage_graph.py)

Lean keeps the first owner of a theorem name and can select a later proof of the same statement. In the serialized import order of 9,469 project modules, 193 used names have 616 theorem records. All 423 later records agree with the first in name, universe parameters, statement and mutual declaration list. Five proof terms differ from the first, all for `YM.RG.leftDerivs.eq_def`. Its first owner is `YM.Work.G07.Calculus`. Its sixth and final proof is in `YM.Further.DENSE_MIXED_KERNELS.Shift` and refers to that module’s private splitter, as the usage table records. [Lean import rule](https://github.com/leanprover/lean4/blob/8c9756b28d64dab099da31a4c09229a9e6a2ef35/src/lean/Lean/Environment.lean#L2209-L2217) · [Owner and proof selection](https://github.com/leanprover/lean4/blob/8c9756b28d64dab099da31a4c09229a9e6a2ef35/src/lean/Lean/Environment.lean#L2273-L2286)

```sh
lean -j1 -c "$AUDIT_DIR/ReadOctoberUsageEdges.c" ReadOctoberUsageEdges.lean
leanc -O1 -o "$AUDIT_DIR/read-october-usage-edges" "$AUDIT_DIR/ReadOctoberUsageEdges.c"
python3 check_october_usage_graph.py "$REBUILT_SOURCE_ROOT/.lake/build/lib/lean" \
  "$AUDIT_DIR/verification" "$AUDIT_DIR/read-october-usage-edges" "$AUDIT_DIR/usage-graph.json"
```

The source-built declaration graph also distinguishes the two paths to run selection. After 22 replacements, nine of the 19 public and committee roots still reach the published selection, and 11 reach the recovered selection along a path that avoids the published one. Four roots reach the recovered acceptance proof. All paths and duplicate declaration owners can be reproduced from the same objects. [Run selection and acceptance](run_acceptance/README.md)
