# Which samples determine the charge test?

On one physical history the incoming columns can obey the quarter turn on all the readings used by the fit without obeying it on the entire response space. [`VisibleFlow.Checked`](VisibleFlow/Supply.lean) suffices in place of [`LevelFlow.Supplied`](../overlap_level_flow_20270101/LevelFlow/Supply.lean). The proof constructs another representative, preserving the pivots, the ordered matrices, the initial fit on pure labels, and each comparison with the chosen lattice field. The two **existence** tests are equivalent. On a specified representative the sample condition can be strictly weaker.

## Input on the chosen map

Fix doubled weight $d$. For all sufficiently late periods $i$ and then all sufficiently late cutoffs $N$, take one [chart](../overlap_level_flow_20270101/LevelFlow/Chart.lean) for this triple. Keep its pivot obligations, both filtered lifts and the reference scale. Use [the following tests](VisibleFlow/Finite.lean).

* At every layer, including the initial one, identify the spin on homogeneous labels with the quarter turn. For every positive $n\le d$, use the fixed basis of weight $n$. For each basis column compare its retained bare samples with those for the rotated input. The multiplier is the phase of the sampled word. Test through **$d$**, even on columns of smaller weight.
* On the extra raw transfer at the start, use only weight $d$ and only the original projected Wick fields of the basis labels at that weight. Use their actual raw quarter turns as the second inputs.
* At weight $d$ use exactly the [basis matching and exterior comparison](../overlap_level_flow_20270101/LevelFlow/Target.lean) on the **same** map `o.R0` as in #2831. This still tests every derivative slot, site and link configuration modulo exterior evaluation. A finite label basis does not imply a finite set of probes.

[`Checked.supply`](VisibleFlow/Supply.lean) feeds [all four applications](../overlap_level_flow_20270101/LevelRoot/Apply.lean) by replacing the proof of `columns`. [`Checked.exterior` and `charged`](VisibleFlow/Supply.lean) give the field condition and the mass-zero charge rule directly. The positive-mass programme still tests its chosen zero-mass field and has its own contact hypotheses.

## Boundaries

[The proof](PROOF.md) does not identify a corrected representative with a physical averaging history. [An exact example](COUNTEREXAMPLE.md) shows that testing each column only to its own weight can miss a failure on the last pivot. It uses the given symbols on the periodic box, with freely chosen incoming linear maps.

The [qualification on #2831](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2831#issuecomment-8273090374) applies here. Matching uses the derivative units of the supplied chart. To use a raw lift written with $\rho_s^{|\gamma|}\partial^\gamma f$, account for this multiplier in every derivative slot. Neither the physical scale identities nor the interacting comparisons follow from the sample identities. The physical inputs and the shared lists are unchanged.

[Kernel checks](RECEIPT.md) · [Log](VERIFIED.txt) · [Group 6 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8273004779) · [Adjoint overlap #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), E15.2. Operator Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2831 instructions](../overlap_level_flow_20270101/README.md#reproduction) and keep all the absolute input directories. Set `$FLOW` to its verified LevelFlow output directory (no consumer build is needed). Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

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
  --twist "$TWIST" --weight "$WEIGHT" --columns "$COLUMNS" --readings "$READINGS" --flow "$FLOW" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
