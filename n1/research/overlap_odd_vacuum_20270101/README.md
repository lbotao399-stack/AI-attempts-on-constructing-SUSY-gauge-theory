# Odd vacuum coefficients detect finite ordered charge windows

A single derivative of the original vacuum detects the entire exceptional sector visible at a given dimension. At fixed odd order $j$, rapid decay of the Taylor coefficient is equivalent to uniform rapid decay of the exceptional readings of all unit tests of dimension at most $6j$. This is a construction result for the charge input in [#2789](../overlap_ordered_index_20270101/). The actual decay on the interacting trajectory is open.

## Results

* [Support](OddVacuum/Support.lean) and [Readout](OddVacuum/Readout.lean) identify the fields detected by the derivative. [Witness](OddVacuum/Witness.lean) finds a **single ordered word**, independent of the gauge field, detecting a nonempty exceptional window. Its letters come in same-site and same-colour pairs with the original charge matrix.
* [Bound](OddVacuum/Bound.lean) gives a pointwise estimate without dividing by the massless density of a field. [Tests](OddVacuum/Tests.lean) bounds the optimal unit-test estimate from both sides. If $s_j$ denotes the absolute Taylor coefficient of $Z(z)/Z(0)$, the bounds are $j!s_j/(6n^4)^j$ and $2^{\lfloor j/2\rfloor+1}(2j)!\,s_j$ for odd $j$ with $2j+2\le12n^4/199$ on an even box of side $n\ge4$. [TwoOrders](OddVacuum/TwoOrders.lean) bounds an unrestricted reading using orders $j$ and $j+1$ with the corresponding extra capacity.
* [Uniform](OddVacuum/Uniform.lean) proves the equivalence in the first paragraph with cutoff-dependent choices of tests. [Orders](OddVacuum/Orders.lean) gives the exact vanishing alternative. [Source](OddVacuum/Source.lean) supplies `OrderedIndex.Relative` for the actual renormalization map under late matching, rapid decay of the odd coefficients and a polynomial bound on the corrected raw observables. The matching condition and these quantitative inputs must be established for that map. Existence of the physical fields, the other estimates and the full mass gap do not follow from this result alone.

## Scope and sources

Read [the proof](PROOF.md) for the mass choice, order of quantifiers and comparisons. These are [adjoint axial](../overlap_adjoint_20261205/overlap_schedule_axial_anomaly_dec27.md) estimates for the original finite regulator. The [earlier vacuum work](../mass_gap_u05_vacuum_disk_20261230/) supplies the polynomial, its parity and its positive recurrence. [BoundaryWords](../mass_gap_u05_boundary_words_20261230/) supplies the raw-to-ordered norm estimate. [OrderedIndex](../overlap_ordered_index_20270101/) supplies the finite character calculation, including the ordered contact correction. For comparison, the [fixed centre-sector calculation](../overlap_formal_center_sector_20261230/conditional_excess_counts/README.md) in #1655 counts half the complex nullity and identifies the first possible mass power. Here the test is for all active fields of the original regulator, without a fixed flux hypothesis.

The [verification receipt](RECEIPT.md) gives the locks and the kernel replay. The outer estimate counts stay at 24 for exact zero mass and 25 for the residual route. This packet does not change a score or claim an unconditional gate.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2789 instructions](../overlap_ordered_index_20270101/README.md#reproduction). Retain the previous absolute paths through `$FINITE` and set `$INDEX` to the first checked output of that packet. Use new empty locations for `$SEA`, `$RUN` and `$COLD`. Run from this directory with the direct Lean executable. The optional `--cache DIR` on `sea.py` validates any reused objects against [SEA.tsv](SEA.tsv).

```sh
PACKET="$PWD"
python3 -I -B -u sea.py --lean "$LEAN" --jobs 3 --base "$INDEX" --out "$SEA"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" \
  --pressure "$PRESSURE" --running "$RUNNING" --wave "$WAVE" --scalar "$SCALAR" \
  --trace "$TRACE" --axial "$AXIAL" --alignment "$ALIGNMENT" \
  --frame "$FRAME" --symmetry "$SYMMETRY" \
  --character "$CHARACTER" --finite "$FINITE" \
  --index "$INDEX" --sea "$SEA" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
