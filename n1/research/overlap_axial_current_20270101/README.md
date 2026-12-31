# The first supercurrent variation from the dotted equation

[AxialCurrent.restore](AxialCurrent/Restore.lean) proves the undotted variation of the axial current on the original mixture. At each selection with zero energy it preserves the real coefficient \(a\) of the dotted supercurrent equation and constructs one complex \(r\) for all components. There is no need to supply \(r\), its sign or a lower bound on a measured norm.

## Which local statements remain

[TwoT](AxialCurrent/Data.lean) retains exactly `chiral` and `δbJ`. [TwoMultiplet](AxialCurrent/Data.lean) also checks that the current lies at doubled level seven. For arbitrary names this is a genuine restriction. The old three equations already imply it on the built theory by [TraceSpin.degree](../overlap_trace_spin_20270101/TraceSpin/Support.lean) with the existing name dimensions. [Previous](AxialCurrent/Previous.lean) converts the old inputs to the new ones.

For the original current, the level check is automatic. Fix \(x,y\in\mathbb C\) and use the first chiral block of \(xS+yT\) in every component as in [#2334](../overlap_lattice_symmetries_20261231/LatticeSymm/Names.lean). Then [AxialCurrent.clover](AxialCurrent/Columns.lean) proves the quarter rotations and supplies the entire `twoMultiplet` field from [Measured](AxialCurrent/Columns.lean). The latter asks only for the two stated equations, with one real witness. [original](AxialCurrent/Columns.lean) also supplies the name conditions for the mirrored list from the indicated positive name and dimension checks. The other measurements must concern that very list, including its symmetrized axial and stress names. This does not select a fit or prove that a prescribed interacting fit has these representatives.

The new [input field](AxialCurrent/Inputs.lean) receives `LatticeFacts` for the given functions and limit theories. [Programme](AxialCurrent/Programme.lean) passes `geo.facts_at t`, already obtained in [Ordinary](AxialCurrent/Ordinary.lean) from the original comparisons. This allows the raw level check to pass to the quotient using `Built.dim`. No extra reconstructed theory or conditional choice of columns occurs. In the clover entry the two equations themselves are asked of every `Theories` witness, before the level check.

## Construction and gap

Access the eight roots through [AxialCurrent.Final](AxialCurrent/Final.lean). Replace `*` by the route name. [Verification](RECEIPT.md) includes the signature audit and proof dependency checks.

| Route | [Construction](AxialCurrent/Existence.lean) | [Gap](AxialCurrent/Final.lean) | Estimate fields | Other data conditions |
| --- | --- | --- | ---: | ---: |
| `massless` | `existence_of_*_dotted` | `final_of_*_dotted` | 24 | 69 |
| `massless_averaged` | `existence_of_*_dotted` | `final_of_*_dotted` | 24 | 68 |
| `open` | `existence_of_*_dotted` | `final_of_*_dotted` | 25 | 65 |
| `open_averaged` | `existence_of_*_dotted` | `final_of_*_dotted` | 25 | 64 |

The change concerns a single local input. With [#2718](../overlap_mass_scalar_20270101/) and [#2732](../overlap_trace_spin_20270101/), four of the six equations in [HalfT](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/Half.lean) now follow on the selected mixture. The outer estimate and data counts stay fixed. They count fields under the existing traversal and make no claim about the number of independent physical problems. Both routes still need the actual construction inputs. The contact comparison at exact zero is distinct from the small residual and its contacts. No score or ledger change.

## Order of inputs

1. Supply the lattice and Ward data, the stress readings, the level-seven bound, the dotted supercurrent equation and the comparison of rotation representations. These must be independent of the mixed algebra, the charge square, both derived variations and both transformation laws. The undotted and dotted charge operators are selected if they exist. No choice of numerical coefficients implementing the complete multiplet enters here.
2. [AxialCurrent.early](AxialCurrent/Early.lean) uses the quarter turns and [RotationComparison](../overlap_charge_square_20261231/ChargeSquare/Rotation.lean) to obtain current spin. From the dotted equation at the given selection and the Ward measurements it derives the mixed identity. It then obtains the charge implementation, operator square and label algebra as in [Before](AxialCurrent/Before.lean). It does not use chirality of the mass name. [square_of_three](AxialCurrent/Early.lean) gives the square directly for the previous three-equation list using its implied current degree. The older `ChargeSquare.from_ordered` takes the full half multiplet and is unnecessary here.
3. The remaining parts of `ShortDistanceFrame` can follow the square. Supply the chiral equation, the charged samples and the other measurements independently of the conclusions they will be used to prove. In particular, do not obtain the frame or its charge comparison from the trace, the axial law or any of the other restored identities. In this packet the chiral equation is an input. Derive scalar covariance from the rotation data and the mass name. The [proof](PROOF.md) of the axial law uses separation on the mixture, the level-seven free algebra and only the high tests for nonvanishing. It requires neither axial vector covariance nor the supercurrent trace.
4. Restore the trace by #2732, then use #2718 for the transformation laws and [the original conclusion](AxialCurrent/Programme.lean). The sector free limit enters downstream of the new proof. The original operator and growth estimates, nonzero signal, vacuum measurements and the two remaining local equations are still physical inputs.

## Provenance

[Group 5 claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8260988269) under [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686). Adjoint overlap. Operator Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. See the [previous order discussion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8261026108), [source argument](PROOF.md) and [receipt](RECEIPT.md). The estimate records and construction wrappers adapt #2732. The core calculation uses the locked statements cited in the proof.

## Reproduction

Use Python 3.10 or newer, Linux x86-64 and the toolchain and Mathlib of the [formal project](../mass_gap_formal_20261227). Set absolute paths. Follow [the preceding packet](../overlap_trace_spin_20270101/README.md#reproduction) through the verification of #2732. Name its verified output directory `$TRACE`, retain all its inputs including `$TRIAL`, `$MATCHING`, `$SHARE`, `$PRESSURE`, `$RUNNING`, `$WAVE` and `$SCALAR`, and use two new output directories here. In addition, `$SYMMETRY` must contain the matching `LatticeSymm` directory, with the 17 Lean sources and their objects from [#2334](../overlap_lattice_symmetries_20261231/RECEIPT.md). It can be the same directory as `$INPUTS` if that directory has these exact modules. Verified dependency trees can be reused.

```sh
PACKET="$PWD"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 4 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" \
  --pressure "$PRESSURE" --running "$RUNNING" --wave "$WAVE" --scalar "$SCALAR" \
  --trace "$TRACE" --symmetry "$SYMMETRY" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```

The last command checks the packet again in a fresh directory. It links only the external objects and compares source bytes, compiled objects and individual reports. Use the toolchain binary for `$LEAN`.
