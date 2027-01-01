# Three occupation probabilities for the fitted charge-two response

Construction research for [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686). The setting is the original four-antiperiodic finite regulator, its vacuum and its ordered, renormalized fields at zero mass. The extra measurement uses a positive mass on the same gauge fields. Only the measurement changes mass.

For every fixed odd $j$, read probabilities $p_0,p_j,p_{j+1}$ of three **total** occupations from one positive vacuum law at mass $m=a_N$, the lattice spacing. The required inequality is

$$
  (p_0+p_{j+1})^j p_j\le p_0^{j+1}.
$$

It must hold at every sufficiently late period and then at every sufficiently fine cutoff. Both thresholds may depend on $j$ and the second may depend on the period. This single family pays the exceptional index contribution for **every** fixed fitted word, including its centered products and all the contact subtractions. No coefficient bound on the final corrected word or reference estimate for the even sea is required as a separate input.

## Lean entry points

All declarations are in `FittedMoments`.

| Statement | Content |
| --- | --- |
| [physical_iff](FittedMoments/Physical.lean) | Exact equivalence with all fixed power tests on adjacent vacuum coefficients. |
| [physical_leakage](FittedMoments/Physical.lean) | With the probability test, the original relative condition is equivalent to vanishing of the signed matching discrepancy in the same selected limits. |
| [physical](FittedMoments/Physical.lean) | With eventual matching and the test, supplies the literal `ChargeTwo P G (zeroWords o)` of the construction. |
| [finite](FittedMoments/Finite.lean) | Finite bound for the exceptional reading with all slot factors. |
| [estimate](FittedMoments/Estimate.lean) | Its norm goes to zero at fixed sufficiently late period. |
| [scan_iff](FittedMoments/Scan.lean) | A high enough passing order, allowed to vary with both cutoffs, suffices. |
| [three](FittedMoments/Three.lean) | Alternative finite test for any positive mass with explicit powers of the mass. |

The [proof](PROOF.md) distinguishes the order of the limits and the inputs used in each result. The physical inequality itself remains open. This work gives neither a rate of successful sampling nor a uniform bound on a positive-mass partition function. It leaves the [OrderedIndex](../overlap_ordered_index_20270101/) signed test conditional. The [receipt](RECEIPT.md) records 24 exact and 25 residual estimates as before, with no score change.

## Reproduction

Use Linux x86-64 and Lean 4.19.0 with the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2798 instructions](../overlap_odd_vacuum_20270101/README.md#reproduction). Keep the absolute paths of all previous input directories through `$SEA` and set `$ODD` to the first verified output directory of #2798. Set `$RUN` and `$COLD` to new locations. Run here with the direct Lean executable.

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
  --index "$INDEX" --sea "$SEA" --odd "$ODD" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
