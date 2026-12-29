# Stress traces, symmetry and conservation from the two spinor traces

The [first target](SpinClaim.lean) concerns a single theory on the adjoint
overlap route. In its original label space, `TraceBalance.derive` proves
$$
 \sum_\mu\Theta_{\mu\mu}+\tfrac32\mathrm{div}R
     =-(\bar r/a)F,\qquad
 \sum_\mu\Theta_{\mu\mu}-\tfrac32\mathrm{div}R
     =-(r/a)\bar F,\qquad
 \Theta_{\mu\nu}=\Theta_{\nu\mu}.
$$
Here $\bar r$ denotes the original parameter `rb`. The proof does not assume
a conjugacy relation between the two parameters. It uses the
[15 original seed fields](../overlap_stress_translation_20261230/StressClaim.lean)
and three more, `charge_anti`, `J_trace` and `Jb_trace`. In particular neither
stress symmetry nor the scalar traces enter the premises.

## Source and proof correspondence

Use [the original current formulas (17), (18) and their derivation](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md#L320-L413)
with the [fixed Lean conventions](../gap_of_theory_20261227/GoT/Defs.lean#L503-L545).
All entries in this table are statements about the same labels and normalization.

| Input or target | Formal argument |
| --- | --- |
| Charge adjoint, same chirality anticommutator and variations | [SpinAnti](SpinAnti.lean) obtains the dotted anticommutator from the undotted one by adjunction on the common smooth domain. [SpinTensor](SpinTensor.lean) gives the antisymmetric second variations. |
| `J_trace`, `Jb_trace` and mixed current variations | [SpinWeights](SpinWeights.lean), [SpinVariation](SpinVariation.lean), [SpinRead](SpinRead.lean) and [SpinDivide](SpinDivide.lean) contract $\Theta\pm C^1/2+C^3/4$ with the row and column spin tensors. The results are respectively $\epsilon_{ab}(-r/a)\bar F$ and $\epsilon_{ab}(-\bar r/a)F$. Only $a$ is divided out. |
| `trace` and `trace_mirror` | [SpinScalar](SpinScalar.lean) extracts half the difference of slots 01 and 10. The two improvements give the opposite signs of $\tfrac32\mathrm{div}R$. |
| `Θ_symm` | The signed determinant in [VolumeSign](VolumeSign.lean) and [VolumeSwap](VolumeSwap.lean) gives $C^3_{ij}=C^1_{kl}-C^1_{lk}$ for $(ij,kl)=(01,23),(02,31),(03,12),(12,03),(13,20),(23,01)$ in [SpinDual](SpinDual.lean). [StripRows](StripRows.lean) and [StripColumns](StripColumns.lean) cancel the improvements for 00, 11 and the sum of 01 and 10. [UnpackSpin](UnpackSpin.lean) inverts all six equations. [SpinSymmetry](SpinSymmetry.lean) and [SpinDerive](SpinDerive.lean) assemble the result. |
| Conservation in the two chiralities and `Θ_conserved` | [SpinConservation](SpinConservation.lean) supplies the derived traces to the [undotted and stress proof](../overlap_current_conservation_20261230/README.md). [BarDescent](BarDescent.lean), [BarPair](BarPair.lean) and [BarConservation](BarConservation.lean) give the dotted identity as well. |

For the last row write
$W_a=\mathsf D_{0a}\lambda_1-\mathsf D_{1a}\lambda_0$.
The dotted sign matters. The proof gives
$\bar\delta_a\mathrm{div}R=-(2\bar r/3)W_a$ and
$2\mathrm{div}\bar J_a=-2\bar\delta_a\mathrm{div}R-(4\bar r/3)W_a$.
The two terms cancel. The [combined statement](ConservedClaim.lean)
takes the seed, nine core fields and the three spin fields with `charge_anti`
in common, hence 26 distinct fields. These are label identities. The argument
does not identify time-ordered contact terms.

## Full conditional interface

[TraceSupply](TraceSupply.lean) constructs `GoT.SYM T` from
[52 unchanged original fields](TraceClaim.lean) and
[OneWard](../overlap_stress_translation_20261230/OneClaim.lean).
Compared to the original 59 fields it derives `trace`, `trace_mirror`,
`Θ_symm`, `J_dim`, `Θ_dim`, `Θ_conserved` and `stress_charge`.
The last step uses a compact local charge witness at each admissible scale
and normalized time profile on every single label in the smaller diamond.
The equivalence `recovered` fixes this extra witness. The count measures
interface fields, with no minimality claim.

[TraceEnd](TraceEnd.lean) gives both the original conditional gap and the
[sharp threshold conclusion](../lean_h1_physical_threshold_20261230/README.md).
The remaining physical inputs include the spectrum, vacuum, cyclicity, field
and charge laws, nonvanishing, rotation, curl, short-distance expansion, ring
and condensate data. This does not construct a model satisfying these inputs.

## Reproduction

With Lean 4.19.0 and the library roots of the original verification,
run the following commands in this directory.

```sh
python3 -I -B -W error spin.py --sources-only
python3 -I -B -W error spin.py --jobs 8
```

Use `--lean` to select the compiler and repeated `--library` options for the
library roots. A regular run compiles the complete project closure.
`--replay-only DIR` reuses matching sources and objects. Both modes recompile
14 statement modules in isolation and compare their objects byte for byte.
The inherited progress line naming two files refers to the original pair.
The kernel client checks the original root and all previous targets, the
five new endpoint types and the [declaration list](declarations.tsv).

The recorded run used independently compiled, hash-checked objects. The fresh
kernel checked 2,248 project modules, 10,192 modules including libraries,
and 71,879 constants. Of the 274 names checked across the extensions,
86 are new in 35 modules (69 theorems, 14 definitions and three structures).
Only `propext`, `Classical.choice` and `Quot.sound` occurred.
An independent traversal of types and bodies reached 259 project declarations
for `derive` and 407 for `conserved`. Neither closure contains `GoT.SYM` or
`LocalStress.OneWard`. The kernel client SHA-256 was
`6864f9bb34184eee8b86423ab7bc1439a52bb3ba35d3a2a1d5073214572081ee`.
