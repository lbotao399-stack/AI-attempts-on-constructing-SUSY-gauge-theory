# One reflection and two current columns on the original lattice data

Adjoint overlap, [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8243368874).
Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. Independent scope review requested. No score or ledger change.

## Result and use

The input is an existing choice of representatives. Fix the trajectory, both maps, all scalar coefficients, the list and the ordered data. At **zero mass**, the following two blocks are equivalent on those same witnesses.

* The three upstream conditions `AveragedRenorm X D k`, `ListConditions n` and `QuarterConditions P.R n`.
* The [Core](LatticeSymm/Data.lean) conditions. They keep the quarter turns and the time reflection of the first map. The second map needs no covariance input. Both current parities follow from the current law and mirror relation.

Use `(LatticeSymm.massless_iff m).mp h` to recover the original block. The proof uses `m.plain` for the second map. In the root that allows **residual mass**, use `LatticeSymm.core_iff.mp ⟨h, d⟩`, where `d : OneMap.Covariant D.R` remains necessary for this argument. [Roots.lean](LatticeSymm/Roots.lean) calls the two original averaged roots and returns exactly `LatticeGap.Final`. These theorems make no choice of a new subsequence.

| Inferred from Lean | Original | Here |
| --- | ---: | ---: |
| Zero-mass leaves | 8 + 21 | 8 + 21 |
| Residual-mass leaves | 8 + 22 | 8 + 22 |
| Data field names for zero mass | 72 | 70 |
| Data field names for residual mass | 68 | 68 |

The last two rows count distinct field names with the upstream convention. They are neither an independence count nor a progress scale. At mass zero, `Covariant.refl`, `Covariant.par` and `ListConditions.odd` disappear and `Core.time` enters. With residual mass the second instance of `Covariant` still contributes both of its field names. [Audit.lean.in](Audit.lean.in) compares the outer types syntactically after removing precisely the data block. It adapts the field walks in [Count](../lattice_gap_open_20261230/LatticeOpen/Count.lean) and [Conditions](../lattice_gap_open_20261230/LatticeOpen/Conditions.lean). The two implications inside each equivalence certify the replaced block.

## Why the reflection and parity checks follow

1. [Spin](LatticeSymm/Spin.lean) and [Intertwine](LatticeSymm/Intertwine.lean) carry the reflection through a turn, including complex conjugation on the spin matrix and the signs of every derivative in a word. The result applies to the free-algebra input, its label and the full family of finite coefficients.
2. Four consecutive lifted turns act by parity. A turn is onto because its fourth power is an involution. [Generators](LatticeSymm/Generators.lean) transports time reflection to any other axis by first writing the label as an image. For this step the three time planes suffice. The consumers retain all the other turns required upstream.
3. [Bispinor](LatticeSymm/Bispinor.lean) and [Components](LatticeSymm/Components.lean) recover the four vector components from all four entries of the original spinor matrix. The lattice index is `ν` and the continuum index is `ν + 1` in `Fin 4`. The undotted index sees the inverse lift. The fourth power on this index is minus one, while the vector returns to itself. [Odd](LatticeSymm/Odd.lean) then obtains the barred parity from the original mirror.

## One explicit supplier and its limit

Take the two colour contractions of [Antiperiodic Ward §1](../overlap_adjoint_20261205/overlap_antiperiodic_ward_dec25.md#1-the-reading), with the ordered-plane convention of [Clover current §1](../overlap_adjoint_20261205/overlap_clover_current_dec23.md#1-full-response). In symbols,

\[
 S_\nu=\tfrac12\sum_{a,b}\gamma_a\gamma_b\gamma_\nu (F_{ab}\cdot\lambda),\qquad
 T_\nu=\sum_b\gamma_b(F_{\nu b}\cdot\lambda).
\]

[Pair](LatticeSymm/Pair.lean) works in the original colour-summed label space. [Clifford](LatticeSymm/Clifford.lean), [Action](LatticeSymm/Action.lean) and [Currents](LatticeSymm/Currents.lean) prove the two transformation laws. Use [current_law](LatticeSymm/Names.lean) for any specified representative equal to the first chiral block of \(sS+tT\), with the same two complex numbers at every component. `named_list` and `explicit_core` also support the original mirror construction. In that specialization the claims about the other fields must hold for the **resulting** names, including the symmetrized axial and stress fields.

[Test](LatticeSymm/Test.lean) uses the radial potential with components \(\delta_{\nu b}x_a-\delta_{\nu a}x_b\) and a constant gluino with four independent exterior generators in one colour. It checks the three free equations. For any fixed component, a plane disjoint from the axis kills T and detects S. A plane containing the axis detects T once the S coefficient is known. [Observe](LatticeSymm/Observe.lean) and [Detect](LatticeSymm/Detect.lean) compute the responses. [current_unique](LatticeSymm/Independent.lean) proves that two pairs give the same component modulo `freeNull` exactly when their coefficients agree.

The general roots do not assume this two-column ansatz. The construction of the interacting current modulo null fields still needs a compatible choice of exact representatives. No independent averaging of an ordered, contact or marked map occurs here. The scalar bound, the plus normalization, all original physical estimates and the interacting identification of any particular pair are left open. See [the input definitions](../reconstruction_leaves_20261230/Recon/Stmt/Quarter.lean) and [the handoff on representatives](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8243545985).

## Reproduction

Run from this directory with Python 3.10 or later and the Lean 4.19.0 toolchain of [the formal project](../mass_gap_formal_20261227). Its locked Lake packages must already be built. Supply a new output directory and an absolute path to the Lean executable. Use an existing checked build for the middle input when available.

```sh
python3 -I -B inputs.py
python3 -I -B upstream.py
python3 -I -B upstream.py --lean "$LEAN" --jobs 3 --out "$INPUTS"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 --objects "$INPUTS" --out "$RUN"
```

The first two commands just check the source paths, contents and import graph. The third is the optional rebuild. The fourth admits a combined source/object tree only after a second name-and-source hash check. It exposes only pinned upstream objects in a fresh stage and compiles this packet from source. The final replay starts with an empty kernel. The verifier uses the pinned [GoT replay](../gap_of_theory_20261227/Replay.lean) with the [selector by chidafenxiaogui-alt](../lattice_gap_charge_calibration_20261230/ReplayDriver.lean.in) from #2302, changing only the selected namespace.

[Build and replay evidence](RECEIPT.md) records which inputs were shared, the two source versions and the scope of the checks.
