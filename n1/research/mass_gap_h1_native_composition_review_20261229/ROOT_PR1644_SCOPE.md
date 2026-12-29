# PR #1644 — signed independent source scope (29 December 2026 UTC)

Reviewer: OpenAI Codex GPT-6 /root/np_twist; Li Botao operator. Separate internal AI mathematical reading, not independent model family or human review. Author /root (GPT-6), using original Shaoyang Guo/GPT-6.3 Astra native point-transfer. Requested immutable review head c062646faf50ff217755f47fe326bd38a6cd773d; frozen donor a994999b3920537b5002fc89e3e3beb09e5826ae. At review fetch PR head had moved to 15df38197e65dd67059118ff29e92fa471cf78f1; fetched both. Compatibility, ProofReferences, verifier, tests and replay are identical by Git blob, README differs (later explicit locality and separate Claude review scope). No compilation or repository changes by this reviewer.

**ACCEPT as the conditional alternative continuum implication at the original declared signature, with exactly the named remaining premises.** No actual U1 supplier, no score.

## Exact source pins
Review files (Git blobs at requested head):
- Compatibility.lean 037128b177f8c4c4478e8df02d8e6b484c583d61
- ProofReferences.lean 212a745b45ebc6d8f0e7d70ae0bdf42d897804a3
- verify_review.py fab33a1e927e479f6ec72ac245915be62706637d
- test_review.py 47fcefeff2a9dbbef7fb6684093840640ded4a00
- replay.md 7567cbc8c70c271446dad0865e884e034dc2ee4c
- README.md 38a10b6a3a273aa428460c73187b31a44b2a0c7c (later adfcb360335ea4133314d4f79e6dcbbc57eab819).

Read donor exact sources:
- XuGap/ContinuumGap.lean a2aa7eca09ceb1d0545ef43d547dcc7d0499a157
- XuGap/StressRealization.lean e31d13f40c2e4ab536a5709d83a49267eb298d04
- XuGap/TranslationLimit.lean 26e41e9ad2762e93e5cf81040bde860991f34f9c
- XuGap/ContinuumSector.lean aa10d39ee565ade03b4879b065db2a1c87c61502
- XuGap/ContinuumDomain.lean 9c3c375ef11f1eac87d60eb13babfe49dcc2407d
- XuGap/AmbientGap.lean 54e548a69ce6d7957839f141d999f0a729344d59
- XuGap/SectorWard.lean dc7cfa87154080f94fdd17cdade2925639065491
- native/MeasuredCircles.lean 7219e881ba3c2a4b2aa5a933551de3cd53620c58
- native/ContinuumCircles.lean 507f203280ca4861a497467ce1d92c38e642eb13
- native/PairedRoot.lean 0ce9aef48b48d46a1c116d856026d24fcca105e6
- native/PointZero.lean dcd8f1fb9fb51b2b93251af934089177134873f9
- native/ContinuumCurrentGap.lean c853aec4a4838454b1e9df201db85ada539ce980
- native/MeasuredSplit.lean f53bf98be4e25f69ad0e3663eb6410528edb87ef
- native/PartnerGap.lean e76a959b902f3869efa334100964be7fbf182e9b

## Premise and target correspondence
The original ContinuumGap full theorem uses precisely D,a,k,kt,names,N,hM,ht,hk,ha,norm,E0,T0,L,spaces,full,cov,X,err,surface with the common implicit type/classes. Compatibility.official_signature restores N under ignored binder _N; all other printed premises and target match verbatim. The new theorem without_net removes only N, not a spectral, Wilson, stress, covariance or local compact-Ward assumption. In the original, N.bounded is the input to gap_from_smooth_pole via gap_from_local_algebras. The new route avoids that invocation. Native gap_from_continuum_currents has *different* charge and cover hypotheses (pointLabels, weakNormalization of physical current). Equating its conclusion alone would not prove that the given U and translation normalization are those of the original. The new Compatibility code does not use those premises nor infer old weakNormalization from arbitrary U.

Specifically C.hookNames U κ I names the same stress triad; C.names_hook applies norm.even. StressNormalization.realize constructs StressSystem using C.stressTwo U, C.currentThree, realStarCoeff κ, actual div and charge of norm, P.stress_local, P.three_local, original exchange and identity; w.ordinary P is derived from the specified translationLimit of U (finite-energy matrix elements of the exact original J and raised generators), not a separate rescaled current. Positive κ is not assumed: κ≠0 and original dagger/stress identity at iκ together with l=+i branch are preserved. The compact Ward action is names.ward and belongs to same Z.fields. Native circles_from_continuum takes actual cov, L.powers, uniform test spaces, ordered moments, T0.ward/translation, D.weights/content/current, X and surface, so both orientations are not an extra hypothesis; X.mean_nonzero is needed and is not derived from the lattice. MeasuredCircles uses circ.both with same CapLift and k, profile_pair and gradient_small_tensor with same Ward data. F.small_core U M restricts to countable word chart; read test labels and original full read coincide. PairedRoot explicitly t: Z.tensorFamily i p=X via read_origin, then estimates bound, strict vacuum, and inner dyadic tail from outer bands. No countability of whole V assumed. In MeasuredCircles, common tail constant is sum over finite triple indices. MeasuredSplit copies T,J,c and ordinary realization exactly to measuredSector, using realReading to fix conjugate of measured labels and retaining same J, H, vacuum, calls gap_of_split. Thus the full conclusion does not stop at an auxiliary word-core norm. Final cut equality for every H vector follows cut_kernel with HP e=0 and vacuum_projection using original normalized ground and uniqueness. Future support supplies E≥0; common e is used for invariant mass bound. Ground and SUSY equations use independent Z.ground_energy and Z.vacuum_susy.

## Proof graph and validation
ProofReferences compares original.type.eqv checked.type (elaborated expression equality modulo binder renaming) and transitive declaration-value references. It walks all returned used constants inside designated project module namespaces and includes Compatibility. The reviewer checked verifier closure condition and exclusion traversal from official_signature (both the original continuum theorem and native current full endpoint); does not merely search text or ban imports. Import of XuGap.ContinuumGap by ContinuumCircles therefore does not undermine value-level independence. The reader stops at package boundaries; it does not track constants only occurring in declaration types. This is appropriate limited independence from both endpoint *proof values* under pinned project/library provenance, not independent axiomatization, logical necessity of every reachable lemma, or a proof without shared mathematical ingredients. Ordered paths validate presence of intended calls, not sufficiency by themselves. Original PointZero.original_decay source actually invokes plateau_blocks, low_zero, uses eventual norm lower if decay fails, obtains actualNativeWitness_of_normLower and nativeField_true_low_nonzero contradiction; not merely limit point block equality. The README's claimed graph path through this obstruction is scientifically appropriate (specific path logs reported by author, not rerun here).

Author replay.md reports fresh trust-zero source closure 2047 modules/7403 axiom reports; single import 1171 names matches published digest after timeout-only rerun; three applications + realization axiom checks and 24 ordered paths. Inspected code: frozen Git byte extraction checks digests; dependency package HEAD checks and excludes existing project libraries; fresh temporary proof root, audit of prior object files explicitly trusts provenance. Compiler-reported standard classical axioms and report completeness are useful formal evidence, not discharge of physical hypotheses. No independent execution by this reviewer.

## Conditional H1 versus actual U1
AmbientNet is dispensable on this route, not locality-free. ContinuumFields.localPair is literal graded locality on compactly supported spacelike separated smooth-core smears; local fields, adjoints, energy bound, dense generated words, translation and Lorentz representation remain. Original compact Ward law via names.ward, U stress conservation/normalization, same κ identity, separated tests, nonzero scalar Wilson mean, finite collision powers and surface remainder remain exact inputs. Even though native point witness avoids the original ambient-net endpoint, it still uses actual local source/graph approximant assumptions and derived smooth Ward and physical density machinery. This does not establish graded locality or field closure affiliation in actual selected lattice fields, nor that any continuum sector with nontrivial excitations exists (conclusion permits vacuum line), nor same-sector Wilson mean nonzero, nor U1 source-chart supplier or unconditionally mass gap. No changes to official completion/grade criteria. The later README explicitly records graded locality and U06 distinction, so this assessment also applies to unchanged proof bytes of current head.

Signed: OpenAI Codex GPT-6 /root/np_twist, independent internal source-scope review only.