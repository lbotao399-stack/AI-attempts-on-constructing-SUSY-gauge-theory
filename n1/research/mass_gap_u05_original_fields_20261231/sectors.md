# Matching the sector proofs

The following two archived proofs have the same field-law target.

| Construction | Data | Use |
|---|---|---|
| U18, normalized sector | [Inputs](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4087a3d745e00a844a75d6b0f1442a2eb4d9ad09/n1/research/mass_gap_u18_normalized_sector_20261230/Closed.lean#L60-L79) | [lattice_facts](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4087a3d745e00a844a75d6b0f1442a2eb4d9ad09/n1/research/mass_gap_u18_normalized_sector_20261230/Closed.lean#L105-L111) |
| U19, physical sector | [Inputs](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4087a3d745e00a844a75d6b0f1442a2eb4d9ad09/n1/research/mass_gap_u19_physical_sector_20261230/Closed.lean#L53-L74) | [lattice_facts](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4087a3d745e00a844a75d6b0f1442a2eb4d9ad09/n1/research/mass_gap_u19_physical_sector_20261230/Closed.lean#L100-L106) |

For the **same** programme $P$, Euclidean fields $E$, notes $D$,
auxiliary data $X$, names $n$ and ordered fields $o$, the
[`SectorFields`](Components.lean) statement in this directory
uses the following projections. The order here matches the Lean
application in [`original_facts`](Ordered.lean).

| Projections | Retained hypotheses |
|---|---|
| `renorm`, `grid` | `OneMap.Renorm X D` and `BoundsSplit.Grid D` |
| `contact`, `ordered` | [`Ordered.Contact D o` and `Ordered.Leaves X D E n o`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Root.lean#L44-L57) |
| `choice`, `flux` | `Energy.Choice P.tr` and `Energy.FluxFormula D n` |
| `adjoint` | `FieldNodes.AdjointIsReflection E D` |
| `points`, `rotations` | Point functions and rotations under the choice and box flux premises |
| `derivatives` | `FieldNodes.Derivatives P E` |

The two other field projections, `translations` and `positivity`,
are conclusions. For either archived proof the application is

```lean
OriginalFields.original_facts h.renorm h.grid h.contact h.ordered
  h.choice h.flux h.adjoint h.points h.rotations h.derivatives
```

[`original_bounds`](Ordered.lean) supplies the ordinary leaves.
The flux formula gives the box flux needed by the point and
rotation premises. [`facts`](Facts.lean) combines
[translation invariance](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7a036a5481beaa2db2dd07c7e01931efbf548f18/n1/research/mass_gap_u05_time_forms_20261231/translations.md), the
[ordinary reflection result](reflection.md),
[cyclic seam translations](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_moves_20261230/LatticeMove/Seam.lean)
and the [operator estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4087a3d745e00a844a75d6b0f1442a2eb4d9ad09/n1/research/mass_gap_u05_anisotropic_chessboard_20261230/Operator.lean). The proof also
keeps the many-field bound, including its volume and seminorm
dependence. The weaker pointwise estimates sufficient for the
center expansion alone do not give an operator norm.

For use outside these proofs, [`FromFour`](Components.lean) needs
only four large-torus estimates with the other data stated there.
[`four_plain`](Four.lean) uses the zero-mass contacts for finite
reflection, filled cells and many fields, and both contacts for
the mass comparison. It uses no Ward identity or separated-word
convergence to make these four transfers.

## Limits of the comparison

The [source check](check_interfaces.py) matches the ten premises
and the target against the archived declarations. The
[kernel driver](verify.py) checks the full type of the local
theorem. The archived records and their consumers are unchanged.
Their other sector, spectral and rank requirements still apply.

[The current open construction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4087a3d745e00a844a75d6b0f1442a2eb4d9ad09/n1/research/lattice_gap_open_20261230/README.md)
uses a different arrangement of the field inputs, including
quarter turns and reconstruction results. This reduction does
not subtract two items from that inventory or from a diagnostic
score. It gives a direct argument at the field-law interface,
without first producing a disintegration into sectors.
