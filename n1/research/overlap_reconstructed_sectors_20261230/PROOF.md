# From the ordered estimates to almost every coupling

The main interface is [`EveryClaim`](FaeInput.lean#L45). For a shorter
path through the formalization, follow [the final proof](FaeEnd.lean),
[the selection step](FaeRead.lean) and the [finite measurement theorem](MnuResult.lean).
The intermediate results below keep the hypotheses for each step separate.

## 1. What the construction still needs

1. Start with the two-sided rate and common geometry of a native
   [coupling family](../lattice_gap_statement_20261229/LatticeGap/Final.lean#L119-L149).
   Supply `Energy.Lattices`, a disk, formulas and `FamilyEstimates` with the
   stated positive parameters. The surviving interval is
   `[fam.lo + C₁, fam.hi]` with strictly positive length. A countable
   collection `Q n` of further constraints must each hold almost everywhere
   on that interval.
2. The continuation hypothesis in `EveryClaim` is uniform over admissible
   couplings and subsequences with `Energy.Choice` and `VacuumLower`. It
   supplies a programme after further thinning. The equality is between
   the two trajectories with their mass functions reset to zero.
   It must also supply the spacing identity and the twelve fields of
   [`LatticeEstimates`](KrnClaim.lean#L22-L37). They include the common
   renormalization and list, contact, filled cells, reflection positivity,
   many-field and mass comparisons, rotation of words after choice and
   flux, the flux formula, adjacent Ward identity, twisted pair and
   periodic estimate. In particular the rotation of words is an input.
3. For the recognized Euclidean data we still require [rotation on
   labels, derivatives and the free limit at each level](RawClaim.lean#L42-L49).
   [`joint`](KrnEnd.lean) constructs a family of mixtures from these
   inputs. The point data are unique on tuples of pairwise distinct
   points. There is no assertion of uniqueness on collision diagonals.
4. The [thirteen further hypotheses](SglClaim.lean#L23-L39) apply to the
   chosen mixtures with the supplied names and action. They are the
   periodic derivative, null and same-expansion tests, stress Ward
   identity, spin, square, half multiplet, action of charges, running
   witness, lattice charge, short-distance frame, nonclosure of the
   square and expansion bound. In particular the physical stress and
   short-distance estimates still have to be proved. This interface
   keeps `ChargesAct` as a named input. When using the native leaves,
   [`LatticeOpen.chargesAct`](../lattice_gap_open_20261230/LatticeOpen/Act.lean#L57)
   supplies it from the short-distance frame and the other indicated data.
5. After vacuum energy zero and dynamics have been established at every
   selection, one selection with one central resolution must pass the
   test in [`CellReports`](EvcClaim.lean) or [`Readouts`](FaeInput.lean).
   This last input is about the reconstructed mixture. An implementation
   still has to connect its central matrix elements to actual lattice
   data. Each test at fixed resolution is finite. The quantifiers over
   accuracy, dimension and arbitrarily fine resolutions are essential.

## 2. What is derived before the scalar test

* [`laws`](JctLaws.lean) derives `MixedVacuum.Seed`, grading, energy bounds,
  vacuum normalization and the equivalence of extremality, uniqueness
  of the invariant vacuum line, spacetime mixing and clustering from
  `Fields`, `Relativity` and `Locality`. With label spaces, [`model`](JctEnd.lean)
  gives a faithful compact central model, a standard Borel readout and
  the polynomial GNS construction. This does not identify the compact
  base pointwise with every alternative central resolution.
* For each native `Central T`, [`sectors`](PsgAverage.lean) constructs a
  single family with the native compact packet averages, locality,
  purity and separability almost everywhere. The [charged version](PsgCharge.lean)
  also transfers charges and stress. The uncharged branch uses neither.
  [`twins`](TwnEnd.lean) compares two choices of fibres over the same central
  resolution. A countable dense set of compact packets and equality of
  all event integrals give one common full-measure set. Continuity then
  gives equality on all Schwartz words. There is a unique unitary matching
  packets, the vacuum, motions, smooth vectors, fields and momenta, with
  the two charge actions intertwined when both satisfy `Charges`.
  Measurable selection of the unitaries is outside this result.
* The [first-moment estimate](SmrBound.lean) bounds the integral of the
  absolute packet pairing by the product of the two mixture norms.
  [Two-sided approximation](SmrLimit.lean) passes pairings to joint
  Schwartz tests, including nonfactorizing tests. [Event pairings](ClkEnd.lean)
  insert the central projection for any measurable event. The
  [tube result](TubEnd.lean) and [Euclidean readout](SelRead.lean)
  then yield [`pure_limit`](SelEnd.lean) from `LatticeFacts` and `FreeLimit`.
  The latter is an actual `IsLatticeLimit` with almost surely pure
  Wightman theories. It does not use the vacuum energy or a mass gap.
* [Assembly of closed leaves](ClsNative.lean) includes
  `Recon.totalFromCharge` and `Recon.linearDilation`. The
  [Ward step](SglWard.lean) uses parity, the stress hypothesis and the
  expansion bound for the dilation action. The [ordered kernel](KrnEnd.lean),
  lattice translation, torus translation, small cluster and outer
  decay steps use the native reconstruction proofs.
  [`construct`](SglEnd.lean) obtains `Derived` for the chosen mixtures.
  This route avoids taking `FieldEquations` or `SectorFreeLimit` as input.
  [`family_test`](FamFinal.lean) retains the earlier alternative using both.
* [`charge_pair`](SupEnd.lean) gives uniqueness under the stated
  variation and injectivity hypotheses. [`pair_lower`](QntLower.lean)
  keeps a positive lower bound on the real part of the calibrated
  two-insertion value. The complex multipliers and the two smear masses
  remain in the formula. The same value works for all eligible
  `RingAt` expansions. [`series`](ResSeries.lean) transfers the countable
  collection of dimensions and the distinguished expansion on one
  full-measure set. [`sampled`](FamEnd.lean) gives an alternative stress
  test using the separate native stress reading work.

## 3. A finite test for scalar fields

Fix `T` and a native `Central T` with a family satisfying `Fibres`.
The equivalence [`reports`](MnuResult.lean#L23) requires `LabelSpaces T`
and `Fields T`. The test itself mentions only the mixture and its central
projections.

Choose a countable family of compact samples `j = (h,X,Y)`.
Write `v_X` and `v_Y` for the two packet vectors. A sample on an event
`D` reads the following linear functional of `(V,c)`, defined in
[`eventValue`](RowClaim.lean#L27-L29).

~~~text
⟨v_X, R(D) field(V,h) v_Y⟩ − c (∫ h) ⟨v_X, R(D) v_Y⟩
~~~

At dimension level `n` choose a basis of `T.dim n × ℂ`, including
the nuisance scalar, and a basis of `T.dim n`. For one output
coordinate of the label let `z_a` be its value on input basis vector
`b_a`. There is no requirement to recover the scalar coordinate.

* Choose precision `τ = 1/(k+1)` and failure budget `ε > 0`. Supply a
  finite list of linear combinations of the samples. Their coefficients
  are fixed before choosing a resolution.
* At arbitrarily late levels `q` of one generating sequence of finite
  partitions, an atom `D` passes if some combination works simultaneously
  for every `a`. Its complex reading on `b_a` must lie within
  `μ(D) τ` of `μ(D) z_a`. Different atoms can use different combinations
  from the list. The sum of the masses of rejected atoms must be
  strictly below `ε`. [The formula](MnuReport.lean) has no division.
  [Zero-mass atoms](MnuScale.lean) contribute zero to the failure sum.
* The condition is imposed at every level, output coordinate, precision
  and positive failure budget. It is equivalent to almost surely having
  no nonzero label whose field is a scalar, including zero as a scalar.

For the proof, the [event table](RowClaim.lean) identifies sample rows
on one full-measure set using a countable basis. Compact tests and the
adjoint relations extend the conclusion to the full smooth domain.
Finite-dimensional duality gives [exact interpolation](DtrDual.lean)
of the label coordinates. There are two useful ways to eliminate unknown
densities. [`observable`](DtrEnd.lean) uses countably many measurable
windows and estimates on all their subevents. [`grids`](CptwEnd.lean)
uses martingale convergence of cell averages. The latter also gives the
finite tests. In the forward direction, a countable dense choice of
coefficients gives strict local approximations. Finite truncation
controls the missing mass. In the reverse direction, failure at twice
the tolerance in the limit forces eventual failure of every combination
in a fixed finite list. [The measure bound](MnuLower.lean) makes this
limit exception null. Letting `k` increase recovers exact separation.
A list that changes unrestrictedly with `q` would invalidate this argument.

[`programme_readings`](FaeRead.lean) relates these reports to
[`StrongLimit`](ResClaim.lean) on the very same selection and resolution.
The witness carries the renormalization, integral readout and almost
sure conclusions together.

## 4. Why one family suffices

[`misses_bound`](FaeTail.lean) controls the set on which a chosen
sequence eventually misses every deficit at most `A`. Multiplying its
measure by `exp(θ A)` gives at most the common exponential-moment bound.
This follows by taking the increasing union of the events of permanent
failure starting at each index. Consequently almost every coupling
admits infinitely many bounded-deficit periods for some finite bound.

[`choice_almost_everywhere`](FaeChoice.lean) first extracts a common
sequence with energy tending to zero almost everywhere. It takes the
bounded-deficit subsequence separately at each such coupling, with
the same cutoffs and the same periods for all conditions there. The
strict slack of one unit in the deficit yields the required vacuum
lower bound. The argument uses the setting and limit estimates of
[`one_coupling`](../lattice_gap_dag_20261229/LatticeDag/OneCoupling.lean)
and [`choice_of_leaves`](../lattice_gap_dag_20261229/LatticeDag/Energy.lean).

Mass reset alone would lose the residual masses. [`fillMass`](FaeFill.lean)
extends the actual mass array by zero outside the image of the two
strictly increasing maps. For each period and each power of the bare
coupling, a sufficiently late retained cutoff comes from a sufficiently
late original index. This proves the full decay requirement.
[`transport`](FaeRestore.lean) therefore commutes the choice of masses
with thinning, while preserving the selected trajectory exactly.
[`extend_family`](FaeFamily.lean) uses the unchanged spacing, side and
inverse coupling to retain the two-sided rate. The native
`CouplingFamily` and `FinalAE` require no measurable selection of
the mass array, cutoffs, periods or vacuum families.

## 5. Attribution

The native [statement](../lattice_gap_statement_20261229/LatticeGap/Final.lean),
[DAG](../lattice_gap_dag_20261229/LatticeDag/Root.lean),
[reconstruction leaves](../reconstruction_leaves_20261230/Recon/Proof/Built.lean)
and the sector machinery used here are upstream work by Hope7Happiness
and Claude Opus 5.6 on [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
The stress readings and sampling work by Guo Shaoyang and OpenAI GPT-6.3
Astra (Codex) is a separate contribution. The [pinned module list](upstream.tsv)
gives the exact sources used in this proof. The present work adds the
sector and measurement arguments, the coupling-interval argument and
the composition on these definitions.

Li Botao and OpenAI Codex GPT-6 independently derive conditional
`FinalAE`, `FinalMassless` and `FinalNonfree` with an interacting sector
in [#2057](../mass_gap_u19_physical_sector_20261230/Root.lean#L69).
Here the new ingredients include finite tests on a common central
resolution, identification across two choices of fibres and extension
of the residual masses off the selected grid. The hypotheses and the
regulator conclusions of the two proofs differ.
