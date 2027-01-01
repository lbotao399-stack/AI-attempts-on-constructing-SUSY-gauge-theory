# SU(2) links on a trisected edge

For a pair of SU(2) links $u,v$, [point](AffineLinks/Normalize.lean) takes the affine segment between their two-dimensional matrices and divides by its radius. The choice at a vanishing radius is immaterial. All applications below have $\|u-v\|\le1$, so the [radius is positive](AffineLinks/Cost.lean). All distances use the operator norm on the fundamental representation.

The [three estimates](AffineLinks/Budget.lean) take $0\le b\le1$ and link distances at most $b/96$. They give the following bounds on the actual group elements.

| Reading | Bound |
| --- | --- |
| From the lower and upper ends at height $t\in[0,1]$ | $t b/95$ and $(1-t)b/95$ |
| Between heights $t$ and $t+1/3$ in that interval | $\|u-v\|/3+b/4608$ |
| Error around a transverse square whose lower and upper path errors are each at most $e$ | $e+b/4608$ |

For the upper path the [transport](AffineLinks/Carry.lean) uses the longitudinal link on the left and the inverse longitudinal link on the right. This is the link convention of [IndexFour.Split](../overlap_index_four_copies_20270101/IndexFour/Statements.lean). Both [endpoints](AffineLinks/Metric.lean) are exact, including when the input links coincide.

See the [proof](PROOF.md) and [verification receipt](RECEIPT.md). These are finite link estimates. The site recursion, frame identification, invariant index of a whole tower and continuum measurements require further arguments. The estimate counts stay at 24 for exact zero and 25 for positive residual mass. No score change is proposed.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2810 instructions](../overlap_split_index_20270101/README.md#reproduction). Keep all its absolute input directories and set `$SPLIT` to its first verified output directory. Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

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
  --index "$INDEX" --spin "$SPIN" --comparison "$COMPARISON" --split "$SPLIT" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
