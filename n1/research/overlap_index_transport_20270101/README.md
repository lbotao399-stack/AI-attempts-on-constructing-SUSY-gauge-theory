# Spin holonomy and the physical overlap index

This is a finite-dimensional result on **every** configuration with nonzero original gauge density. Fix the regulator and the links. Choose any of the four directions for time, or prescribe periodic or antiperiodic boundary conditions independently in all directions. For the resulting mass-one Hermitian Wilson matrix $H_s$,

$$
 \operatorname{Tr}\operatorname{sign}(H_s)=-2\,\mathrm{indexValue}(r,U).
$$

Here the integer on the right is the difference of the two kernel dimensions of the original four-antiperiodic operator. Its definition does not change with $s$. The proof also permits independent circular multipliers on the four seams, including non-real ones.

This supplies the spin comparison needed to use the [centre-index argument](../overlap_adjoint_20261205/nonabelian_center_index.md) with the [actual ordered-source test](../overlap_ordered_index_20270101/). The actual periodic links have no inserted binary twist. The paper uses thermal spin, while the original finite regulator inserts the antiperiodic sign on all four axes. No equality of the vacuum densities or of insertion laws under a change of spin is claimed.

## Interfaces

Use namespace `IndexTransport`. A Boolean `true` retains the antiperiodic sign.

| Import | Declarations |
| --- | --- |
| [Sign](IndexTransport/Sign.lean) | `matrixSign` and `signIndex` use the original binomial series on an arbitrary finite carrier. `sign_slot` and `index_slot` hold by definition. |
| [Integral](IndexTransport/Integral.lean) | `Covered.rank` and `Covered.integral` give the negative rank formula and integrality in even complex dimension. |
| [Transport](IndexTransport/Transport.lean) | `path` and `transport` keep the index constant on a preconnected parameter space. `Small` requires the six shift commutator bounds of $1/40$. |
| [Holonomy](IndexTransport/Holonomy.lean) | `on_support` takes the original gauge density premise and arbitrary circular phases. |
| [Spin](IndexTransport/Spin.lean) | `literal`, `rotated` and `four` identify the entries and both endpoint kernels. |
| [Identity](IndexTransport/Identity.lean) | `gap`, `exact_trace` and `multiple` give the squared gap of $1/4$, trace and divisibility test. |
| [Support](IndexTransport/Support.lean) | `same_test` and `late_test` are equivalences. `of_thermal` supplies the existing charge-two conclusion given matching and the thermal multiple-of-eight test. |

See the [proof](PROOF.md), [verification receipt](RECEIPT.md) and [scope audit](Audit.lean.in). This packet uses the original U01 estimates and U02 trace. It does not import an index theorem or assume an interacting continuum field. The multiple-of-eight assertion, the link refinement, the comparison with four fundamental copies and the matching of the fitted generators remain separate obligations. The estimate counts remain 24 and 25. No score change.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2789 instructions](../overlap_ordered_index_20270101/README.md#reproduction). Keep all its absolute input directories and set `$INDEX` to its first verified output directory. Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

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
  --index "$INDEX" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
