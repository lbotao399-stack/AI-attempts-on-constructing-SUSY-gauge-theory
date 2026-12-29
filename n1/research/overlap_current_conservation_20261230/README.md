# Recovering current dimensions, conservation and the full stress action

This is a conditional construction result for the adjoint overlap route.
The [independent target](BalanceClaim.lean) is a statement about labels in the
original theory. The proof of `CurrentBalance.derive` requires only
[15 Seed fields](../overlap_stress_translation_20261230/StressClaim.lean)
and [11 Data fields](BalanceData.lean) from
[the original interface](../gap_of_theory_20261227/GoT/Defs.lean#L424-L575).
It gives the bounds for both current dimensions and the stress dimension,
and the label identities
$$
\sum_\mu\partial_\mu J_{\mu\alpha}=0,\qquad
\sum_\mu\partial_\mu\Theta_{\mu\nu}=0.
$$
These are identities in `T.L`, with the original complex derivative convention.
In particular they apply to every test under the given field map. They do not
specify time-ordered contact terms. The first equation here concerns the
undotted current.

## From source formulas to Lean

The normalization of the spin matrices and improvements is from
[the current multiplet, equations (17) and (18)](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md#L320-L413).
The proof uses the original variation law, the label injection on compact tests,
and the adjoint, translation and energy estimates on the common smooth domain.
It works with the fields of one given theory throughout.

| Original clause | Lean declaration and argument |
| --- | --- |
| [`J_dim`, `Θ_dim`](../gap_of_theory_20261227/GoT/Defs.lean#L503-L504) | [`current_dim`](CurrentDimension.lean) inverts the four spin components of the axial variation for both chiralities. [`stress_dim`](StressDimension.lean) uses the mixed variation of the current and the two derivative improvements. The filtration counts twice the physical dimension. |
| [Field and charge rules](../gap_of_theory_20261227/GoT/Defs.lean#L451-L500) | [`BalanceDerivative`](BalanceDerivative.lean), [`BalanceGenerator`](BalanceGenerator.lean), [`BalanceMomentum`](BalanceMomentum.lean), [`ChargeExpansion`](ChargeExpansion.lean) and [`mixed`](BalanceMixed.lean) transfer derivative commutation, nilpotence and the mixed superalgebra to labels. The mixed operation equals $a\,\mathsf D_{\alpha\dot\beta}$. |
| [Trace pair](../gap_of_theory_20261227/GoT/Defs.lean#L533-L536) | [`axial_trace`](AxialTrace.lean) subtracts the two given trace identities to get $3a\,\mathrm{div}R=r\bar F-\bar r F$. [`kill_top`](CurrentSquare.lean) and [`axial_descent`](AxialDescent.lean) give $\delta_\alpha\mathrm{div}R=-(2r/3)W_\alpha$, with $W_\alpha=\mathsf D_{\alpha0}\bar\lambda_1-\mathsf D_{\alpha1}\bar\lambda_0$. |
| [Axial variation and mixed current variation](../gap_of_theory_20261227/GoT/Defs.lean#L516-L532) | [`DivergencePair`](DivergencePair.lean), [`ChargePair`](ChargePair.lean) and [`CurrentPair`](CurrentPair.lean) give $2\,\mathrm{div}J_\alpha=2\delta_\alpha\mathrm{div}R+(4r/3)W_\alpha$. The two terms cancel exactly. |
| [`Θ_conserved`](../gap_of_theory_20261227/GoT/Defs.lean#L544) | [`FirstDivergence`](FirstDivergence.lean) uses commuting derivatives. [`ThirdDivergence`](ThirdDivergence.lean) swaps rows zero and two in the determinant. Both improvements have zero divergence. [`StressFromCurrent`](StressFromCurrent.lean) varies the conserved current and uses $a>0$. [`ChargeConservation`](ChargeConservation.lean) and [`derive`](BalanceDerive.lean) assemble the result. |
| [`stress_charge`](../gap_of_theory_20261227/GoT/Defs.lean#L546-L553) | [`restore_all`](BalanceSupply.lean) uses the previous [local stress result](../overlap_stress_translation_20261230/README.md) with the original radius and test class. |

The manipulations on the smooth domain specialize the arguments of
[Labels](../gap_of_theory_20261227/GoT/Lib/Labels.lean),
[Move](../gap_of_theory_20261227/GoT/Lib/Move.lean),
[Deriv](../gap_of_theory_20261227/GoT/Lib/Deriv.lean) and
[FieldTranslation](../gap_of_theory_20261227/GoT/Proof/FieldTranslation.lean)
to the stated subset of inputs. The project attribution of those arguments
is retained in the original sources.

## Exactly what is conditional

For the full interface [`Supply`](ReducedClaim.lean) adds
[29 further fields](BalanceAdditional.lean) and [`OneWard`](../overlap_stress_translation_20261230/OneClaim.lean).
This gives 55 unchanged fields out of 59 and a separate local Ward hypothesis.
For every admissible scale and normalized time profile, that hypothesis
requires a compact plateau witness for both graded variations on **all** single
labels in the smaller diamond. The result `recovered` is an equivalence
*with that hypothesis fixed*. No implication from the original 59 fields to
the existence of this witness is used or claimed.

The two [conditional endpoints](BalanceEnd.lean) now follow by applying the
[original mass gap theorem](../gap_of_theory_20261227/README.md) and the
[sharp threshold theorem](../lean_h1_physical_threshold_20261230/README.md)
to the reconstructed interface. [`ReducedSharp`](BalanceSharp.lean) retains
the full original conclusion. Neither theorem constructs the theory or supplies
the remaining physical inputs. In particular the spectrum, vacuum, locality,
cyclicity, anomaly and nonvanishing data, rotation and curl assumptions,
short-distance expansion, ring and condensate requirements remain explicit.
No count here is a score or a minimality claim.

## Replay

Use Lean 4.19.0 and the library roots specified for the original mass gap
verification. Run in this directory

```sh
python3 -I -B -W error balance.py --sources-only
python3 -I -B -W error balance.py --jobs 8
```

Select the executable with `--lean` and supply the library roots with repeated
`--library` options. The source check compares the 55 retained fields and the
sharp conclusion with the originals and checks the input pins. A regular run
builds the entire import closure. `--replay-only DIR` reuses a directory of
matching sources and objects. In both modes ten statement files are recompiled
in isolation and compared byte for byte, then a fresh kernel checks the original
root, the sharp threshold, the plateau theorem, all four new endpoint types,
and the listed declarations. The inherited progress line naming two files
refers to the original statement pair.

The recorded run used hash-checked objects from independent compilation.
It checked 2,213 project modules, 10,157 modules including libraries, and
71,663 constants. The 188 declarations across the three extensions include
[55 here](declarations.tsv) in 28 modules (47 theorems, six definitions and
two structures). Only `propext`, `Classical.choice` and `Quot.sound` occurred.
A separate traversal of types and bodies found neither `GoT.SYM` nor
`LocalStress.OneWard` in the dependency closure of `CurrentBalance.derive`.
The extended kernel client had SHA-256
`d0da2e648df4a0997453d5b2fb928ddc6cbd581adc59b18c9644775b8e176228`.
