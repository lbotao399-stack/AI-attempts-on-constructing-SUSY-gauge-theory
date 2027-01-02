# Strict Lean 4.32 physical footprint receiver

Lean 4.32.0 Release (8c9756b28d64dab099da31a4c09229a9e6a2ef35).
All four modules replayed successfully to oleans with no sorryAx.
The original Sprint23 finite gas conclusions are unchanged; these
compatibility copies adjust proof syntax/lemmas, not statements.
The corrected final footprint module adds the actual Complex.Basic
instance import that the first trial lacked. Final replay EXIT=0;
all six printed axiom sets are exactly the standard three
(propext, Classical.choice, Quot.sound). See exact captured log.

Source SHA256:
- XuGap/Sprint23RegularGas.lean: 304bab9d1a4366a10b9fbce011879f3fd27aaa2a8a8d0c02714b9324228ebdd7
- XuGap/Sprint23ExclusionEstimates.lean: c21f319ca5c5c739ed9658bc366f34e144260d2539c957df8074506102ab30cf
- XuGap/Sprint23ConnectedExclusion.lean: 643af8ded5b84fe6524072e5fd263b69555b05ae718a58df432e0da13ae26c36
- ActualU03PhysicalComponentGasJan02.lean: 656cd60c3349893ca3f1de84e59af848280cc95b6384aeb240d1c7bd4ca2b867
- footprint-replay-jan02.log: a89806256bbbfe3ffd8235a2173694a9e753dbd5058134d7a16bc1c63bca6df7

Olean SHA256:
- RegularGas: 227010c6decce37c41549ace1df12ae13770d62f55c94233cc389d7b13515bd3
- ExclusionEstimates: f1cf574f8696d589dbb0f73d083e0c3e4a4b8fecd13c483b529cd97cb75c9bd8
- ConnectedExclusion: 6be5649d124daf2993cdbe4bc0c9243444f4de774f23d92ae1a44db3a100c026
- PhysicalComponentGas: 700813c2f0ad951a1595e7677eb922d82d25d8a9086ecf45e2ea6a82a2732092

Reproduce with the same mathlib 4.32 environment, setting LEAN_PATH
to include this source/olean root, compiling in this order:
1. lean -o XuGap/Sprint23RegularGas.olean XuGap/Sprint23RegularGas.lean
2. lean -o XuGap/Sprint23ExclusionEstimates.olean XuGap/Sprint23ExclusionEstimates.lean
3. lean -o XuGap/Sprint23ConnectedExclusion.olean XuGap/Sprint23ConnectedExclusion.lean
4. lean -o ActualU03PhysicalComponentGasJan02.olean ActualU03PhysicalComponentGasJan02.lean

The new strict theorem physical_footprint_gas_unit uses the full
physical periodic four-dimensional footprint and its actual finite
cover witness, not an arbitrary cardinality hypothesis. It still
requires the actual nonempty full supports and genuine rooted
component occurrence price hcap. It proves finite gas is a unit
and the exclusion bound at its actual support radius. This is
NOT proof of actual generated Epre component coefficients,
positive physical density, all-depth RG or rubric promotion.
