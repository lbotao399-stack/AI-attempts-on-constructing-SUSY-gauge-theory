# Weight-dependent period starts in the construction

A fixed weight may need a long period before its contact and reflection estimates hold. Can one use these estimates in the construction, even when the later hypotheses quantify over **every** choice of points and continuum fields? The answer is yes for the full list in [IndexRoot](../lattice_gap_index_root_20270101/IndexRoot/Inputs.lean), in the precise sense below. The [original question](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1905#issuecomment-8270101010) concerns the order of the period and the alphabet.

## What to prove on the lattice

Use the original field maps, scalars and magnetic auxiliary data. There is one local test per branch. They can be proved separately from the seventeen other common inputs. See [`zero_inputs` and `open_inputs`](NativeStages/Other.lean).

* At exact zero prove [`NativeWindow.ZeroTests`](../overlap_native_window_20270101/NativeWindow/Zero.lean). It consists of the contact estimate at zero and the reflected matrix test at zero.
* In general prove [`NativeWindow.BoundedTests`](../overlap_native_window_20270101/NativeWindow/Exact.lean). Include the contact estimate at the trajectory mass. The ordinary mass comparison is a separate input.

For every doubled weight $d$, eventually in the period $i$ the tests hold on the **whole** label space of weights through $d/2$. The period threshold precedes the finite alphabet, length, separation, seminorm bound, accuracy, and the choice of all rows and coefficients of the reflected matrix. The cutoff may come later. The contact orders $r_d(A,n)$ must work independently of the period and continuous test parameters. [The tests of #2843](../overlap_native_window_20270101/README.md#the-tests-before-projection) give the full quantifiers. Starting separately for each length or separation would be an additional problem.

## One cap chosen before reconstruction

[`robust_zero` and `robust_open`](NativeStages/Onsets.lean) characterize the tests assuming the labels and reflections respect the weight projections. Pick any lower bound $k$. There is a nondecreasing cap $m(i)\ge k$ tending to infinity. **Every** sequence of natural numbers $l(i)$ tending to infinity and eventually below the cap works, even when it oscillates. Precompose each label input with the same projection $W_{l(i)}$ in both masses and every scalar. The ordinary comparisons and full reflected matrices now hold at the original uniform period onset. Conversely, one successful diverging sequence suffices to recover the bounded tests. The zero theorem uses neither mass comparison nor the equalities between the two masses.

Indeed, at a sufficiently late $i$ all levels through $m(i)$ work. This follows by the finite intersections and staircase of #2843. Apply its finite maximum of contact orders on the projected images of each alphabet. In the reverse direction fix $d$ first and wait until $l(i)\ge d$. All the inputs from that space are then fixed simultaneously.

[`transfer_zero` and `transfer_open`](NativeStages/Transfer.lean) put the cap **before** the moves, auxiliary model and name list. For the full application take the cap itself with $k=6$. This preserves the plus label at every period. A slower sequence that eventually respects the cap need not keep that label at early periods. The all-lattice plus convention is used separately in the full application.

## Why the later quantifiers are preserved

For a candidate family of point functions or theories on the projected map, [pull it back](NativeStages/Reindex.lean) along the bijection of selections. The two strict subsequences and their Schwinger function are exactly the same. The pullback preserves the separated words, chosen fields, naming and charge witnesses. Thus each old universal hypothesis can be applied to that *particular* family. [`StageData.give`](NativeStages/Rebuild.lean) transports its conclusions.

1. For a fixed finite word, eventually in the period every cutoff gives the original reading, both on [ordinary and magnetic lattices](NativeStages/Readings.lean). The [ordered limits](NativeStages/Limits.lean) keep the cutoff inside the period. This also keeps [the null test on the magnetic torus](NativeStages/ZeroP.lean).
2. [Lattice facts](NativeStages/Points.lean) and [box flux](NativeStages/Box.lean) use the same words. [Calibration](NativeStages/Current.lean) takes the finite intersection over current components and both chiralities before transporting the nested frequent events. No positive lower bound is lost. [The charged readings](NativeStages/Spectra.lean) use the exact Schwinger criterion in `SparseRunning.raw_iff` in both directions.
3. [`StageZero.supply` and `StageOpen.supply`](NativeStages/Supply.lean) recover the original inputs on that one projected programme. [Restriction](NativeStages/Restrict.lean) is the reverse implication on the same original fields.

The [massless](NativeStages/ExactZero.lean) and [general](NativeStages/ExactOpen.lean) theorems compare *attainable observations* under either the direct or averaged scalar convention. They preserve the trajectory, name list, generators, reflections, spacing, magnetic side, lattice, normalizer and two test profiles. They preserve the whole [joint range](NativeStages/Observations.lean) of the period subsequence, cutoff subsequence, Schwinger function, assigned mixture and moves. Keeping just the separate ranges would lose their matching. Equality of this record does not imply equality of the two maps on early lattices.

## Applications

| Branch | Construction before the gap theorem | Conditional gap application |
| --- | --- | --- |
| Zero, direct | [ExistMassless](NativeStages/ExistMassless.lean) | [Massless](NativeStages/Massless.lean) |
| Zero, averaged | [ExistMasslessAverage](NativeStages/ExistMasslessAverage.lean) | [MasslessAverage](NativeStages/MasslessAverage.lean) |
| General, direct | [ExistOpen](NativeStages/ExistOpen.lean) | [Open](NativeStages/Open.lean) |
| General, averaged | [ExistOpenAverage](NativeStages/ExistOpenAverage.lean) | [OpenAverage](NativeStages/OpenAverage.lean) |

The left column concludes `LatticeGap.Existence` via the character and the finite index theorem. The right column concludes `LatticeGap.Final` via #2823. The hypotheses on the pressure family, the selected coupling and the two stages of thinning are unchanged. The results give no construction of the two local tests, the magnetic signal or the other outstanding physical inputs. They remove no physical estimate from the list.

[Verification](RECEIPT.md) · [Log](VERIFIED.txt) · [Group 6 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8274717417) · [Adjoint overlap #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), E15.2. Construction research only. No score or shared input-list change. Operator Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2843 instructions](../overlap_native_window_20270101/README.md#reproduction) and keep all the absolute input directories. Set `$WINDOWS` to its verified NativeWindow output directory. Also set `$INDEX_ROOT` to the verified #2823 output containing `IndexRoot/{Clause,Inputs,Final}.{lean,olean}`. The [#2831 instructions](../overlap_level_flow_20270101/README.md#reproduction) describe this additional build. Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

```sh
PACKET="$PWD"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" \
  --pressure "$PRESSURE" --running "$RUNNING" --wave "$WAVE" --scalar "$SCALAR" \
  --trace "$TRACE" --axial "$AXIAL" --alignment "$ALIGNMENT" \
  --frame "$FRAME" --symmetry "$SYMMETRY" \
  --character "$CHARACTER" --finite "$FINITE" \
  --index "$INDEX" --spin "$SPIN" --comparison "$COMPARISON" --split "$SPLIT" --affine "$AFFINE" --four "$FOUR" --links "$LINKS" \
  --twist "$TWIST" --weight "$WEIGHT" --columns "$COLUMNS" --readings "$READINGS" --flow "$FLOW" \
  --visible "$VISIBLE" \
  --native "$NATIVE" \
  --bounds "$BOUNDS" \
  --delay "$DELAY" \
  --windows "$WINDOWS" --index-root "$INDEX_ROOT" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
