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
