# Which charge test survives a change of polynomial representative?

The charge test in [#2817](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2817) asks whether the **chosen** ordered map at mass zero has the prescribed raw coefficients under a quarter turn. Two maps can give exactly the same lattice observations at every cutoff and disagree on this test.

This packet proves two ways to use the original observations.

* [`NullTwist.charge`](NullTwist/Tests.lean) proves `LatticeCharacter.ChargeTwo P D.G (zeroWords o)` directly. It suffices to test the error of turning each projected generator in one slot of separated centred moments against a stable space of spectators. [`NullTwist.lifted_charge`](NullTwist/Represented.lean) gives an alternative using the existing plain null space and the contact comparison.
* [`NullTwist.exterior_iff`](NullTwist/Criterion.lean) characterizes exactly when the raw condition can be achieved by changing representatives while preserving every local exterior value. The criterion tests the **given** map. The witness agrees at every cutoff in the exterior algebra and eventually agrees as a polynomial on each fixed label with the quarter average. There is no common threshold over labels of unbounded dimension.

The [proof](PROOF.md) gives the precise quantifiers. The [counterexample and repair](REPRESENTATIVES.md) explain the effect on the two construction routes. The proofs are in Lean 4.19.0. One can import `NullTwist.Endpoint` for the whole package.

## How to use the result

Write `R = o.R0`. For the direct route, fix a complex linear space `A` of coefficient families containing the images of the projected generators and stable under `familyQuarter`. The whole space is legal, but asks for many tests. Given `h : NullTwist.compatible R D.G A`, stability `s` and containment `a`, use `NullTwist.charge (o := o) h s a`. No replacement of a field or scalar occurs. If the local exterior test is available, use `NullTwist.exterior_charge` directly. These two terms have the consumer type of the former charge leaf. The [client](Audit.lean.in) checks this.

| Question | Lean entry |
| --- | --- |
| Do finite products with coincident insertions survive an exterior replacement? | [`Equivalent.plain` and `Equivalent.ordered`](NullTwist/Readings.lean) |
| Is matching each generator equivalent to a uniform test up to each fixed dimension? | [`literal_iff`](NullTwist/Uniform.lean) |
| Which quotient does the quarter average preserve? | [`average_modulo` and `average_iff`](NullTwist/Average.lean) |
| Can the same data admit a passing and a failing raw choice? | [`zero_boundary` and `open_boundary`](NullTwist/Endpoint.lean) |
| What can be deduced for the original continuum auxiliary fields with the existing additional inputs? | [`physical`](NullTwist/Tests.lean) |

The local counterexample uses a mixed spin singlet in the exterior kernel. It disproves a deduction about **every representative**. It leaves open whether the particular renormalization constructed in the notes already has the raw property. The existence of a compatible physical map, together with the contact, positivity, Ward and other construction estimates, still has to be established. The implication from separated null tests to the charge conclusion has no converse here.

## Scope and credit

[Group 6 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8269516666), adjoint overlap #305. Operator Shaoyang Guo (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra. The question about the replacement for `turn` came from [Hope7Happiness](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8269601785). This uses the original [one-map construction](../lattice_gap_dag_20261229/LatticeDag/OneMap.lean), the [label character](../overlap_lattice_character_20270101/), [ordered products](../overlap_ordered_index_20270101/) and [finite index theorem](../overlap_lattice_links_20270101/). It changes no shared theorem, list or score. The [verification record](RECEIPT.md) distinguishes the base counts from the new condition in #2817.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2815 instructions](../overlap_lattice_links_20270101/README.md#reproduction). Keep all its absolute input directories and set `$LINKS` to its first verified output directory. Set `$FOUR` to a verified #2811 directory containing `IndexFour/`, or to a nonexistent sibling path where the verifier will build it from the checked-in sources. The same [source and object hashes](FOUR.sha256) are required in either case. Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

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
  --index "$INDEX" --spin "$SPIN" --comparison "$COMPARISON" --split "$SPLIT" --affine "$AFFINE" --four "$FOUR" --links "$LINKS" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
