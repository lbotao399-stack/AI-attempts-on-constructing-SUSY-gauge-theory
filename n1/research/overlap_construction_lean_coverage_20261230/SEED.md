# Five inputs to the mixed-vacuum argument

[Seed](../overlap_mixed_weak_forms_20261230/AmClaim.lean#L15-L23)
is a predicate on an existing GoT theory. It is a useful way to trace
the interface between D07–D09 and D12. Neither it nor the larger
[GoT field list](../gap_of_theory_20261227/GoT/Defs.lean) specifies a
construction from the lattice by itself.

| Field | What a construction must supply | Checked result and direction of implication |
| --- | --- | --- |
| `spectrum` | The joint translations of this same theory have support in the closed forward cone. | [The charge route](../overlap_spectrum_condition_20261230/README.md) gives a sufficient algebraic condition. Using that route before constructing the charges requires independently justifying their existence. |
| `vacuum_trans` | The class of the empty word is fixed by the **whole** real translation group. | [Vacuum recovery](../overlap_vacuum_recovery_20261230/README.md) uses the translation information to recover further clauses. It does not produce the translation representation from the reflected form. |
| `field_star` | The specified conjugate test and starred label are adjoint in matrix elements on all smooth vectors. | [Weak commutation](../overlap_mixed_weak_forms_20261230/AmEnd.lean) uses this law. A proof on separated compact words still needs extension to the indicated domain. |
| `field_trans` | Real translations of a smeared field and a smooth input agree with the translated test and translated input. | [The core construction](../overlap_translation_core_20261230/CoreClaim.lean#L28-L32) takes this together with vacuum invariance as translation data. |
| `total` | The original span of compact real-time words applied to this vacuum is norm dense. | [The graph approximation](../overlap_translation_core_20261230/README.md) promotes norm totality to stronger graph conclusions. It needs norm totality first. |

## Join to check

1. Start with [the reflected words](../overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md#L760-L801).
   Retain the reversed order, spin signs and the actual limiting functional in every Gram entry.
   The norm of the empty word must survive passage to the separated quotient.
2. Use [the same semigroup](../overlap_adjoint_20261205/overlap_full_action_outer_dec26.md#L90-L115)
   to identify Euclidean shifts and the heat operators of the real-time representation.
   An unrelated representation with a forward spectrum would leave this identification open.
3. Establish the [insertion formulas](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md#L442-L483)
   and the compact test laws on those classes. Prove that the classes used to test the fields
   approximate in the graph norms required for the extension. Avoid assuming the totality
   of the very real-time words these formulas are meant to construct.
4. Once all five clauses refer to one theory, [the purity criterion](../overlap_sector_values_20261230/PuClaim.lean#L44-L50)
   still uses a unit vacuum and [graded locality](../overlap_mixed_abelian_20261230/AmLocality.lean).
   A criterion for extremality leaves the selection of an actual sector and its infrared
   boundary conditions as separate construction obligations.
