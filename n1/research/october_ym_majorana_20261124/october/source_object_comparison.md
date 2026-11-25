# Comparison of recompiled declarations with the October release

The two authenticated archive parts contain 9,470 public Lean objects. The independent source build started from the submitted Lean files and the pinned external dependency cache. The [comparison receipt](source_object_comparison.json) gives the number of objects available at the time of comparison, the byte-identical count, and the number examined declaration by declaration.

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
