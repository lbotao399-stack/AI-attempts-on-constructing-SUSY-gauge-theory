# Strict native source leaves: weighted Near, actual local-rotation roster, AP spin, forest root

All five new source files replayed with Lean 4.32.0 commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35, mathlib 81a5d257c8e410db227a6665ed08f64fea08e997 and exact same packages, single thread --trust=0 -DwarningAsError=false. Exit 0 on all; attached logs contain 24 explicitly audited standard-axiom declarations, only propext, Classical.choice, Quot.sound. Linter warnings do not affect kernel status. These are actual finite/source-array leaf contracts, not the entire multiscale or actual conditional Haar factor integration.

- `OriginalActualLocalGaugeComparison851`: actual SU2 adjoint colour spin-mode roster of local even gauge comparison; determinant coefficient bound ≤12!, word length ≤48, complete roster ≤8^12. `OriginalActualLocalGaugeCoefficientTotal851`: absolute coefficient total ≤8^12·12!, and every literal word bound.
- `ActualMeasuredNearWeightedInverse432`: exact ordered occurrence-list inverse using physical site close factors η; no division or distinct-label assumption. The actual field coefficient source is separate.
- `ActualMeasuredForestRootOrbit432`: exact held oriented edge recursion on root rotations and two sign-axis invariance implies zero open colour vector. The actual SU2 axis elements and native conditional Haar argument are a subsequent leaf, not claimed here.
- `ActualAPSignedSpinCoisometry432`: preserves the previous actual 81-site spin pairing with the physical AP sign incorporated into the real unitary transport.

## Pinned dependencies / compilation

Use Lean 4.32.0/mathlib above. Compile `XuGap.ActualSU2HaarU01`, `XuGap.ActualFiniteSU2OverlapU01`, `XuGap.ActualU1GaugeAdmissionU01`, `XuGap.ActualU1AdjointAlgebraU01` in that order from [the exact prior U01 sources](../post100_actual_physical_source87_20261230/B1/XuGap/). Local source Git blob hashes verified equal main: 7f48375d8e14cfa82d8d0c33c8e61921c2bee424, 387f776c46101b6a23d1dc074ed084261e0468b5, 3eea8d4dbb57fa6a272ff28db5cc3b3fb1d9407d, 635d7ac8545257e6d8222d139484ca7f0ad06028. For AP source, compile spin/Gram/coisometry dependencies from [the strict measured spin packet](../actual_native_spin_and_local_empty_CAR_20261231/). Then compile the five local modules in filename/dep order using `lean --trust=0 -j1 -DwarningAsError=false -o NAME.olean NAME.lean`.

## Exact new source/log SHA256

- `ActualAPSignedSpinCoisometry432.lean`: `640d476ccf73fc09495df4c26809cc700ac2e99f60218e5a7fdb72777b38833c`
- `ActualAPSignedSpinCoisometry432.log`: `46d7171cf2c25e6c845a508b803e3d1d3944e37583952d85b03199f98a0bb1d0`
- `ActualMeasuredNearWeightedInverse432.lean`: `bdd5be685857d5d266cd8e781c2ff73332809a24a5a289d28185f96d65fdc378`
- `ActualMeasuredNearWeightedInverse432.log`: `79f43f00be6f6e7d64b6ec324435f3fcc4c66a27c4173ed2a97a0a48e1bc4a90`
- `ActualMeasuredForestRootOrbit432.lean`: `ddb5c01c3400e24380c59c02ac662a556e3a356144375971becf763fcea22e93`
- `ActualMeasuredForestRootOrbit432.log`: `c7718c2eafcad8b476e90a8bca1d3634ecafa1c1301198246d571116017af695`
- `OriginalActualLocalGaugeComparison851.lean`: `37896aad8aac5e8aca3a62caa4fb3e74efe800f508ed68555f5ace0a7763c9af`
- `OriginalActualLocalGaugeComparison851.retry3.log`: `24fd50d779e5e855a6ca153f1e6bf6caae77117b82cfb25ca07f2b6c20527386`
- `OriginalActualLocalGaugeCoefficientTotal851.lean`: `35a253ea690be3c29d97de56a2682b02d0964290c5e0e2ce3d08725feddb4497`
- `OriginalActualLocalGaugeCoefficientTotal851.log`: `273945227fc4409d4325b4178b57e7201ea8738ea9b28eec06158529079521fb`
