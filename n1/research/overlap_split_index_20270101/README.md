# Splitting a Wilson shift into child rows

[SplitIndex.child_index](SplitIndex/Split.lean) proves equality of the mass-one sign index before and after a split with exact copies of the transverse shifts. The child set may be any finite type with a distinguished element. Its longitudinal permutation may have any cycle structure. The original frame needs the six commutator bounds of $1/48$. The construction proves the same bounds for the copied frame.

In particular, use the cycle $0\to1\to2\to0$ and distinguish child $0$. Only **row 2** uses the old longitudinal shift. The first two rows use identities. The [trisection theorem](SplitIndex/Trisect.lean) then allows a new transverse shift in each of the other three directions with operator error at most $1/6$ apiece. It requires a second tight frame, the exact longitudinal identity, and a unitary identification preserving spin and chirality. The comparison permits different orderings of the slots. [The physical application](SplitIndex/Original.lean) starts with the original nonzero gauge density and allows all circular seam phases.

| Step | Lean result |
| --- | --- |
| Remove the transverse terms from a negative longitudinal slot | [slide_path](SplitIndex/Slide.lean) and [empty_zero](SplitIndex/Empty.lean) |
| Rotate one shift by a self-adjoint unitary | [pulse_unit](SplitIndex/Reflection.lean) and [turn_index](SplitIndex/Turn.lean) |
| Change the sign to get a stationary slot of index zero | [hold_index](SplitIndex/Hold.lean) |
| Add any finite number of such slots | [sum_index](SplitIndex/Slots.lean), [stack_index](SplitIndex/Stack.lean) and [parent_index](SplitIndex/Hold.lean) |
| Permute the longitudinal rows | [compose](SplitIndex/Children.lean) and [child_index](SplitIndex/Split.lean) |

See the [proof](PROOF.md), [scope audit](Audit.lean.in) and [verification receipt](RECEIPT.md). This is the dimension-changing step of the [agreed division](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8268638053). The site permutation, interpolated SU(2) links, round estimates and comparison with four copies still require separate proofs. The charge test and the 24 and 25 open estimates are unchanged. No score change.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2808 instructions](../overlap_wilson_comparison_20270101/README.md#reproduction). Keep all its absolute input directories and set `$COMPARISON` to its first verified output directory. Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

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
  --index "$INDEX" --spin "$SPIN" --comparison "$COMPARISON" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
