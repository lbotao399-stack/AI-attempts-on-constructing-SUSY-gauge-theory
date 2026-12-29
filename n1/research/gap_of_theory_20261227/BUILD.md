# Checking the proof

`GapOfTheory.lean` proves `GoT.GapOfTheory`, the statement in `GoT/Defs.lean`. To rebuild everything from source, use Lean 4.19.0
and a checkout in which the Lake dependencies of `n1/research/mass_gap_formal_20261227` are built (`lake exe cache get` there).
From the repository root:

```bash
python3 n1/research/gap_of_theory_20261227/verify.py --jobs 8
```

- `--sources-only` checks hashes, imports and forbidden words in seconds, without Lean.
- `--out DIR` keeps sources, objects and one log per module in the new directory `DIR`.
- `--replay-only DIR` repeats only the final step on the objects of an earlier `--out DIR`.
- `--lean PATH` and repeated `--library DIR` name the compiler and the dependencies explicitly.

## What it does

1. **Sources.** It takes the modules here and the upstream modules that they import. Each upstream file must have the hash pinned in
   `mass_gap_h1_native_point_transfer_20261228/sources.json`; `GoT/Defs.lean`, `GoT/Stmt/Root.lean` and `GoT/Compat.lean` have pinned
   hashes too. In our other files strings, notations, macros, commands that run code, and unusual attributes and options are refused.
2. **Compilation.** Everything is copied to an empty directory and compiled with `--trust=0`. Then the two statement files are compiled
   once more in a directory of their own, and must give the same objects.
3. **Replay.** `Replay.lean` runs as a separate program that imports only Lean. It reads the compiled files as data, without loading
   their extensions or running their code. It takes the list of modules from the compiled files and refuses a project module that is
   not in the list of step 1. It sends `GoT.gapOfTheory` and all constants below it, Mathlib and core included, through the kernel,
   starting from an empty environment. It demands that
   - the theorem has the type `GoT.Stmt.Root`, which is `GoT.GapOfTheory`, without hypotheses;
   - the axioms are among `propext`, `Classical.choice` and `Quot.sound`;
   - no constant is unsafe or partial, and none makes the kernel run compiled code;
   - the project constants in the statement come from the two statement files alone.

This step takes about 15 minutes on one core and 8 GB of memory. The result rests on it. The text checks of step 1 are only a second line.

## What is still trusted

- The Lean 4.19.0 program with its kernel, and its core library. The replay uses the same kernel, not an independent one.
- That no source file writes files or changes programs while it is compiled. Lean can run code during compilation; the text checks
  refuse this in our files, but the replay cannot exclude it.
- That the definitions in the compiled Mathlib are those of its source. The replay checks every Mathlib proof again, but it cannot
  know whether a definition says what its name promises. By default the package revisions are checked; with `--library` nothing is.
- The reader's judgment that `GoT/Defs.lean` says what it should.
