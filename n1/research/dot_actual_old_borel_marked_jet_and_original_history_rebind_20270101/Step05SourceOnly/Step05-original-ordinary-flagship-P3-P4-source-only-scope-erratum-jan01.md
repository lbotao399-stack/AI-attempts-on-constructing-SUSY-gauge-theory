# Explicit source-only erratum: original ordinary P3/P4 scalar summand grouping

Historical source files must remain immutable. The below is an explicit correction of the intended mathematical summand grouping in three earlier source-only ordinary classical emitter drafts. This is the same binder-scope issue already caught and native-regressed for the direct raw top initializer (#2835). These prior ordinary drafts import missing old F/NoiseJet definitions and have not been native-replayed here. Their unparenthesized syntax must not be treated as proof of the intended scalar formula, and this erratum does not claim equality to any accidental auto-implicit expression.

## Immutable pins

1. n1/research/dot_actual_marked_branch_reference_bare_cubic_Ward_sources_20261231/ActualFlagshipBareJointP3Physical432.lean — Git blob642baf91aac379a9ef3da2242b9c6ab305b7c635, SHA256365f1262c41655ea1f970a69f67963efdcccb102f3e089686570a23cbb513d36. `actualFlagshipBareJointFineP3_432` line26.
2. n1/research/dot_actual_flagship_bare_C3_C4_chronological_force_sources_20261231/ActualFlagshipBareC3ChildFromMeshes432.lean — Git blob50f3eb559e418b76e40b571c474a392943f36c43, SHA2564e63078acbf9ddf7115567329439ad009758f84296dd20326034e2ac0e19e7c4. `actualFlagshipBareOutputBaseCubic432` line33 and dependent residual.
3. n1/research/dot_actual_flagship_bare_C3_C4_chronological_force_sources_20261231/ActualFlagshipBareJointP4Physical432.lean — Git blob709970037f655a98ae933ccfe4c78e0ed44f2692, SHA256b1ec80d96995f0826e3d923a21234c804f7d7f82a4fe38e4fcdcac20c004f6ee. `actualFlagshipBareFineQuarticAtCenter432` lines45–50 and `actualFlagshipBareJointP4_432` line67.

## Intended complete terms (explicit parentheses in any future native replacement)

For each actual signed physical h, with the original row coefficients F1,F2,F3 and E1,E2,E3, the fine P3 summand is the COMPLETE
  ∑ p:Paper.Lattice N×HistTwo×Fin 3,
     (row.cdfine * F1 p * F2 p + E1 p * E2 p).
The outgoing cubic base uses the same formula on the coarse physical lattice M with row.cdout and the actual appended ordinary history. Both complete terms are INSIDE the original signed channel sum, divided by |H| once.

The fine P4 is the COMPLETE expression inside each signed channel:
  ((∑ p:Paper.Lattice N×HistTwo×Fin 3,
     (row.cdfine * (F1 p * F3 p + (1/2:ℝ) * (F2 p)^2)
      + E1 p * E3 p + (1/2:ℝ) * (E2 p)^2))
   + (row.cdfine/8) * (∑ p:Paper.Lattice N×HistTwo,
       ((∑ c:Fin 3, (F1 (p.1,p.2,c))^2)^2))).
Only the direct compact Wilson part carries this quartic chord term; the ell row is an ordinary color skew square. The full physical scalar, including direct quartic correction, lies inside the original average, not an unbound term outside all h. On a noise row the intended quartic square is
  step.κ * (∑ b:ActualStationaryLink M×Fin 3,
     (n1 b * n3 b + (1/2:ℝ) * (n2 b)^2))
  + (step.κ/8) * (∑ b:ActualStationaryLink M,
       ((∑ c:Fin 3,(n1 (b,c))^2)^2)).
The noise is not averaged by the fine signed channel. The prior C3 leading/actual transported quartic and prior C4 leading appear once, in the same original joint action.

These identities are the ordinary Taylor coefficients of the genuine half squared real curvature plus direct quartic chord correction, with the original path transport and same normalized group noise, as already independently checked in the native RAW coefficient regression. The old imported F definitions are missing; no reconstruction or retroactive native PASS. A new actual direct ordinary emitter (strict signed physical exp/face/cov leaf coefficients, actual bare lifted ell, same true centered group noise, complete actual prior bank, exact joint recursion) is separate. The original archive remains unchanged.
