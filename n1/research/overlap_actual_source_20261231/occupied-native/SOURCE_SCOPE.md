# Actual linked occupied paired geometry and Ward matrix suppliers

This is the actual pointwise geometric/matrix input to the original
historical occupied CAR identity. No claim the complete occupied X/Ψ
identity has yet been ported. Uses the previously locked actual kernel
and support, orientation, and normalized source modules.

Historical generic ActualU2QuaternionicBasis from main
79291abedfb9487f0611b92140a3ba7b2ec7365b, blob
98166428b911e6fedcde78699a466ae4b8ec566e, exact proof body, only import
header adapted (old Projection path moved to Projection.FiniteDimensional).
Historical source of native antiunitary (adapted to actual linked U):
ActualU2NativeQuaternionicBasis blob 64fcaffd314513f4a1dd62c5ac2980145f1cf3ca.
Exact historical occupied and chirality definitions: ActualU2SectorProjection
79f4b896c4f4b7d31a3c8323e472431becf694d5; J definition
ActualU2SpinReality 4d072a96f4e48ad3221e4a19ad1647c445581ab0.
Original quaternionic projection relation from ActualU2QuaternionicProjection
e402cc798158cd23ee4d5ebbcf1c75111a6168df. Original actual matrix Ward
identities from ActualU2OccupiedWardMatrix blob
bdf9e7fbb8307bc8475747da6dcfb7a01e35210f, proof body reused for the
A-projection step with exact actual owner linked supplies. This lane
does not rebuild their old spectral, gauge continuity or positive-
denominator chain.

ActualLinkedQuaternionic proves original J real/skew/square, exact
occupied projection from the already linked actual owner Wilson band,
Π=P_-+ΓD and quaternionic relation ΠJ=J barΠ by owner's overlap_conj.
This is the actual source projection at linkedConfig U, not a new
reference input. Its antiunitary J∘conj preserves inner product
conjugation and squares to −1. The historical paired orthonormal basis
theorem now produces a GoodPairs roster of the actual linked occupied
range on all nonzero physical fine-supported U, with no D inverse.
ActualLinkedWardMatrix derives exact source C_o=−JΓ, source plus and
minus projectors under reindex, ΓD=ΠP_+−(1−Π)P_-, barΠ J=JΠ, and the
two actual historical occupied A=C_oD projection identities (same
orientation and sign) on the same physical fiber. The actual fixed plus
reference subspace also has a paired orthonormal basis for the identical
J. No equality of normalized measures or gauge weights is asserted.

Strict replay 21 audits: 2 exact historical basis, 10 actual linked
quaternionic, 9 actual linked Ward matrix, standard axioms only, EXIT0,
Lean4.32 pinned as earlier packets.

Historical exact dependency inventory closure.json/closure.py: original
OccupiedCharacteristic 174 project modules, 13138 lines, 35 direct
Mathlib imports; native ActualU2NativeRawOccupiedIdentity 85 modules,
8179 lines, 53 direct Mathlib imports; original 4.19 full aggregate 250
modules. No direct complete native4.32 occupied X/Ψ identity was found
in main's later post100 sources. Native rectangular Pfaffian and relative
wave-column results do not supply the occupied characteristic.
The bounded next port must preserve the actual paired creation/annihilation
operators, paired wedge and common reference top coefficient (even N),
Ward uniqueness, and exact pair-order vs source lex orientation. Core
historical NativeOccupiedWard (0963723423a83fc873e122adc8cd8a09c364669d),
NativeOccupiedWedge (f81fbd54fbba47ca1eb18acfd034ebd2d9cadd9b), PairWardTransfer
(f8edb03e69c7b4d011bf3ede130c4a71e6de6082), NativeTopOrientation
(9f7560a8d0e251d6695c3e66620b28cb7c94b9bc) remain to be bound. No
Step16/17/18 completion or continuum claim.
