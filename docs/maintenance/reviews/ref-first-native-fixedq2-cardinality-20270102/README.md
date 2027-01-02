# Strict native fixed-radius first Q2 evaluator and signed-channel normalization

Lean 4.32.0 (x86_64-unknown-linux-gnu, commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35, Release). All three successfully replayed leaves and the previously strict core use the same shared Mathlib toolchain, single-threaded isolated invocation, not a mocked type checker.

* ActualFirstExactQ2Core432.lean (previous strict leaf): exact T route and finite real color algebra of the Q2 evaluator; earlier source proof is ref-first-exact-Q2 math. The core copies the actual primitive path/geometry definitions; no assertion that its copied namespace is already definitionally the native original namespace without the exact adapter.
* ActualFirstCanonicalQ2Evaluator432.lean strict exit 0. The old +1 patch geometry in this helper is **not** the operative first native patch. The generic root/connector and J-fold evaluator definitions it exports are used by the next leaf.
* ActualFirstFixedNativeQ2Evaluator432.lean strict exit 0. This directly imports ActualSamePredictorPatchGeometryJan02 from the independently compiled sibling branch 5b6a3066611adceb30b4dc635265d3b8943e47ec (`n1/research/overlap_adjoint_20261205/native-verified/ActualSamePredictorPatchGeometryJan02.lean`, blob bde21724b0145c182071a29dfaef4472912f0586). The actual physical evaluator uses the literal existing native -1 radius (J+3)L-1, the exact member of the sibling's full finite patch, all 24 frame orders, all J-fold draws with their original L^(-4J) weight, and the exact Q1/Q2 root/connector definitions of the earlier math source.
* ActualFirstSignedChannelCardinalityCandidate432.lean strict exit 0. Exact signed channel type candidate Equiv.Perm (Fin 4) × (Fin 4→Bool), cardinality 384 and sum of 1/384=1. The original missing type-alias/module must still identify this exact carrier and its transformation, not an arbitrary equal-cardinality type.

Original Q2 physical mathematical identity and true source context are in the earlier same branch packets ref-first-actual Q2 / actual measured raw branch. The new fixed evaluator's three theorem audits show exact frame order unit weight, exact native older patch member lift equal to the Q2 core's offset, and exact cardinality of this same patch. The evaluator definitions are total functions, not a native proof that the original opaque actualOrdinaryPredictorK2 or measured stationary table equals them. The complete selected branch/table, literal raw root/cut, tree/Φ, original paired row/Gram, full actual physical caller and Step05 import closure are still separate obligations. The failed alternate +1 namespace bridge is deliberately not a receipt and is not included.

Raw source and exact replay logs attached. SHA256 of the files produced/used at replay:
```
e2ab664681b685cddce553843a6853388c6a075bb4e4ef64822ea4a8eaefb8ff ActualFirstExactQ2Core432.lean
c2c1f7d6a6ccf3373ad7949265327ab35102e2d900f06f218b0072c5789e0b76 ActualFirstExactQ2Core432.olean
074b0c8792bef15d1a40484631e620975595a98fcec84144fdc8165d8d61d008 ActualFirstCanonicalQ2Evaluator432.lean
7e84765a0065c6ddceca193659155e268ab27e477281280811f53bf9f173ce79 ActualFirstCanonicalQ2Evaluator432.olean
436e2d09a1d672123b60629fda624c5c330b754cb9c4c0bb81cacdddcce1916f evaluator2.log
713218dd88e616699d11a32599dc3653b376fd2c0a750948216a7501d22af9d9 ActualFirstFixedNativeQ2Evaluator432.lean
80e901b4062124019c2c0960d98c8785b0f19e08e2873f4de7752f415316407e ActualFirstFixedNativeQ2Evaluator432.olean
179394588829b0e2d775ff5dea82cd19bc83a5700d51357b470e1fb782d6a546 fixed-native.log
aef919ce2a8bd91915589ee75ee58b00f2e369cfb95a2a79419c4f1172cc94fa ActualSamePredictorPatchGeometryJan02.lean (sibling dependency)
fb967bac08e0d1c97cc575c62c98fe6e23cd6b99fe1d3f3d595ad081d8bfb346 ActualSamePredictorPatchGeometryJan02.olean (sibling dependency)
4b77097e6b719e7b5104647cf1d1fc05502aa8683ea6116a35d5b1061e624336 ActualFirstSignedChannelCardinalityCandidate432.lean
b10b5ffd32d29f4149da896889eb245c5b290b83ea4f2d6d6899472784ed53f6 ActualFirstSignedChannelCardinalityCandidate432.olean
5d45e90ef295a4eacdca4efff7c30004321a049d90bae4f7e4e7a030f9aa7581 cardinality4.log
```

Replay commands in source dependency order: set LEAN_PATH to the directory of these leaves, exact sibling geometry and its ActualFirstVariableBox432 dependency, and the matching Mathlib project build/cache paths. Invoke the exact Lean executable with `-j1 -o <module>.olean <module>.lean` for each leaf, save logs and inspect print axioms for only propext, Classical.choice, Quot.sound. No sorryAx in these successful leaves; no score change claimed. Native original whole theorem not yet closed.
