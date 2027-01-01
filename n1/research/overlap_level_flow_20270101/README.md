# From the readings at a chosen scale to the lattice charge test

For each doubled weight $d$, choose a basis of the homogeneous labels **before** the period and the cutoff. On each sufficiently large lattice, match the columns on this finite basis using one common chart at that weight. The lattice map and the matched columns may differ by terms of exterior value zero. Under the input conditions below, this suffices for the field `turn` in [IndexRoot](../lattice_gap_index_root_20270101/). No lower bound on the number of generators, and no spanning hypothesis on the set `D.G`, is needed.

## What to supply

Use [`LevelFlow.Supplied o.R0`](LevelFlow/Supply.lean) on the **chosen mass-zero map**. For every $d$, for all late periods $i$ and then all late cutoffs $N$, supply the following.

1. One [chart](LevelFlow/Chart.lean) for these three indices. At each stage give the incoming averages, the joint reading tests of [#2829](../overlap_reading_fit_20270101/), successful computed diagonal pivots, the two nonzero scale ratios, and the spin and transfer laws [`Layer.aligned`](LevelFlow/Level.lean). The chart also uses the [regular projected Wick start](LevelFlow/Initial.lean), its raw transfer law, two filtered lifts and a nonzero reference spacing.
2. For each of the `finrank` [basis elements](LevelFlow/Basis.lean), a coefficient list which [matches the readings](LevelFlow/Recognition.lean) after transport to the starting scale. Include the undifferentiated top reading. There is no demand to exhibit the inverse of any fitted matrix.
3. [Compare](LevelFlow/Target.lean) the chosen lattice polynomial with the emitted list in every derivative slot, at every link field and site on this lattice. The difference must vanish after evaluation in the exterior algebra. All basis tests at the weight use the same chart. The threshold for $N$ may depend on $i$.

The proof computes the coefficients, proves uniqueness, and obtains `NullTwist.exteriorTest o.R0 D.G`. Its application to the charge selection rule also uses the supported index theorem of [#2815](../overlap_lattice_links_20270101/). This is a sufficient test. We have no proof that the chosen interacting fields pass it.

## Lean results

| Entry | Conclusion |
| --- | --- |
| [`six`](LevelFlow/Equation.lean), [`down`](LevelFlow/Inversion.lean) | The matrix of Columns (6) on any finite set of profile positions and its two-sided inverse from the fitted pivots. |
| [`Five.success`](LevelFlow/Local.lean), [`Five.profile`, `Five.cost`](LevelFlow/Scale.lean) | The local assumptions in Columns (5) and a quantitative reference bound give the pivots in finite dimensions. A row sum controls the inverse at each output order. |
| [`seven`](LevelFlow/Seven.lean), [`same_start_iff`](LevelFlow/Reference.lean) | The ordered products and volume factors in Columns (7). Equality after any common continuation identifies the same initial coordinates. |
| [`Chart.identify`](LevelFlow/Recognition.lean), [`Chart.filtered`](LevelFlow/Chart.lean) | The matching test at the starting scale identifies a unique list. Each emitted derivative has the required native degree. |
| [`Supplied.exterior`, `applied`](LevelFlow/Supply.lean) | The test on the family and the charge selection rule. |
| [`LevelRoot.Apply`](LevelRoot/Apply.lean) | Four calls to #2823 with `columns` in place of `turn` on the same witness. Both ways of supplying the renormalization work in the massless and positive-mass cases. |

[Proof, units and source references](PROOF.md) · [Verification](RECEIPT.md) · [Flow replay](VERIFIED.txt) · [Consumer replay](CONSUMERS.txt)

This changes neither the shared lists nor the score. The final assertions retain the other data and estimates of #2823, including the different contact hypotheses. We do not construct the physical history, prove the uniform estimates of Columns (5), or identify the fitted map with the chosen physical renormalization.

[Group 6 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8272424658), adjoint overlap [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), E15.2. Operator Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2829 instructions](../overlap_reading_fit_20270101/README.md#reproduction) and keep all the absolute input directories. Set `$READINGS` to its first verified output directory. Set `$RUN`, `$COLD` and `$APPLICATION` to new locations and execute the following here with the direct Lean executable.

```sh
PACKET="$PWD"
python3 -I -B compare.py
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" \
  --pressure "$PRESSURE" --running "$RUNNING" --wave "$WAVE" --scalar "$SCALAR" \
  --trace "$TRACE" --axial "$AXIAL" --alignment "$ALIGNMENT" \
  --frame "$FRAME" --symmetry "$SYMMETRY" \
  --character "$CHARACTER" --finite "$FINITE" \
  --index "$INDEX" --spin "$SPIN" --comparison "$COMPARISON" --split "$SPLIT" --affine "$AFFINE" --four "$FOUR" --links "$LINKS" \
  --twist "$TWIST" --weight "$WEIGHT" --columns "$COLUMNS" --readings "$READINGS" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
python3 -I -B -u consumer.py --lean "$LEAN" --run "$RUN" --out "$APPLICATION"
```

For the last command one can reuse a verified #2823 build by adding `--index-root "$INDEX_ROOT"`. Otherwise it compiles the three `IndexRoot` files in order. Both options check the source and object hashes in [INDEX.sha256](INDEX.sha256). The application has its own import and empty-kernel check.
