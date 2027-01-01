# The same-chirality charge square from the mixed action and rotation weights

Adjoint overlap, [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8246401590), Group 6. Operator Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. Independent mathematical review requested.

## Result

The lattice construction previously required a separate proof that one supercharge variation squares to zero on the axial current. [`supply_square`](ChargeSquare/Restore.lean) supplies that exact field, `NameList.RSquareHalf`, from the other hypotheses of the same programme. [`programme_square`](ChargeSquare/Original.lean) proves more. At each selected theory of zero energy, $Q_0^2=0$ on the full smooth domain and $\delta_0^2 V=0$ for **every** label.

The proof uses a weight bound in the free polynomial model to obtain local nilpotence of one variation. On the actual field domain, commutation with the opposite charge follows from the mixed Ward relation. Positivity turns local nilpotence into vanishing. [PROOF.md](PROOF.md) gives the argument and source references.

## Use before the full frame

The key intermediate statement is [`from_ordered`](ChargeSquare/FromWard.lean). Its only short-distance comparison hypothesis is [`RotationComparison`](ChargeSquare/Rotation.lean), the equivalence of the filtered rotation representations in Schedule symmetry, Theorem 3(c). There is no scale, phase, charge limit, size estimate or thin-field shell hypothesis in that comparison. Its [operator-level form](ChargeSquare/Vanishing.lean) needs only the action of one torus element once the current spin has been established.

To avoid circularity, first obtain the rotation comparison, the half multiplet including the mixed current variation, the stress identity and the remaining hypotheses independently of the same-chirality square. The square may then be used for other clauses in a construction of the frame. The full original frame remains a leaf for the rest of the programme. This packet makes no claim to have proved it.

## Consumer comparison

The [inputs](ChargeSquare/Inputs.lean) omit exactly `rSquareHalf`. The [direct](ChargeSquare/Final.lean) and [averaged](ChargeSquare/Averaged.lean) applications use the original eight estimates. The [combined applications](ChargeSquare/Selected.lean) use the [seven estimates](../overlap_energy_selection_20261231/SlopeSelection/Seven.lean) of #2368. All eight conclude `LatticeGap.Final`.

| `ChargeSquare` entry with selection | Original | #2368 alone | Square alone | Both | Data conditions at each step |
| --- | ---: | ---: | ---: | ---: | ---: |
| `final_of_massless_seven` | 29 | 28 | 28 | **27** | 73 |
| `final_of_massless_averaged_seven` | 29 | 28 | 28 | **27** | 72 |
| `final_of_open_seven` | 30 | 29 | 29 | **28** | 69 |
| `final_of_open_averaged_seven` | 30 | 29 | 29 | **28** | 68 |

Each combined count includes seven family estimates. The programme now needs nineteen common estimates plus `contactZero` in the massless case, or plus `massComparison` and `contact` in the small-mass case. The columns use the same data types throughout. The counts exclude data conditions and do not incorporate the alternative data presentations of #2334 or #2340.

[Audit.lean.in](Audit.lean.in) checks the full dependent types along both paths. It compares each retained direct or inherited projection, verifies the omitted fields and computes the rosters. [original.txt](original.txt) is the historical census of the original eight-estimate [consumers](../lattice_gap_open_20261230/LatticeOpen/Final.lean) at revision `1b2ac16f7701e00fb5547afc59b7e750000beab4`. The verification keeps this reference fixed when the live list is updated.

This is a reduction in independent assumptions. The family estimates, the remaining field and renormalization group inputs, and the actual continuum and sector identifications still require physical proofs. The massless consumer continues to require the exact zero-mass data. No change to official scores is requested.

## Reproduction

Use Python 3.10 or later and the x86-64 Linux Lean 4.19.0 toolchain of [the formal project](../mass_gap_formal_20261227), with its locked libraries already built. Run from this packet. Use absolute paths. Each output directory must be new.

```sh
python3 -I -B inputs.py
python3 -I -B upstream.py
python3 -I -B upstream.py --lean "$LEAN" --jobs 3 --out "$INPUTS"
python3 -I -B -u ../overlap_energy_selection_20261231/verify.py \
  --lean "$LEAN" --jobs 3 --objects "$INPUTS" --out "$ENERGY"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 2 \
  --objects "$INPUTS" --selection "$ENERGY" --out "$RUN"
```

The first two commands check the historical graph and source hashes. Skip the third if the verified 3,065-module tree is available. Skip the fourth if the [source and object pairs](../overlap_energy_selection_20261231/MODULES.sha256) of #2368 are already available. The last command checks these inputs, compiles the new modules, compares per-module and joint axiom reports, checks the leaf and data counts, and reruns the proof dependencies from an empty kernel. The optional `--resume` is for the specific first-stage outputs in [prefix.sha256](prefix.sha256). Omit it for a fresh build.

[Verification record](RECEIPT.md) and [full verifier output](VERIFIED.txt).
