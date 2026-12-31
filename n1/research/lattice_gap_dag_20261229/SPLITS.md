# Smaller leaves below the mixed ones

18 leaves of `CORE.md` and `WANTED.md` contain an estimate **and** routine work. Here 16 of them, and 6 other leaves of the same groups, are derived from 24 smaller ones. Two more, `WardBesideHalf` and `OuterDecayHalf`, give the Ward identities of the supercurrents: they replace `EuclideanWardO`, `ConservedBeside`, and `VariationDescends`, a claim that once stood in a condition (see below).
The theorem is `final_of_small` (`LatticeDag/Split/Root.lean`): `Final`, with standard axioms, from the smaller leaves and the leaves that did not change. **None of the smaller leaves is proved here.** Lean proofs of `LatticeTranslation`, `ChargesFromLabels` and `RegularKernel` exist and follow in their own PRs.

- The old texts stay as they are and stay frozen. Whoever proves an old leaf directly may still do so.
- `ReflectionPositiveO` is mixed and is not split.
- Counted for `final_of_small`: 79 leaves (one of them, `ReflectedIntegral`, only serves the choice `Renorm`). 37 need physics, 1 is mixed, 41 are routine. Before: 78, with 26, 18 and 34. The number of leaves that need physics does not fall. What falls is what each of them asks.

## Which old leaf follows from what

| old leaves, now theorems | smaller leaves |
|---|---|
| `SeparatedWordsO`, `PointFunctions`, `Translations`, `Rotations`, `ReflectionPositivity` | `WordRotationO`, `RotationsOnLabels`, `OrderedKernel`, `LatticeTranslation`; with the bounds of group 1 of `CORE.md` |
| `PeriodicBound`, `PeriodicLimits`, `PeriodicLocal` | `PeriodicEstimate`, `PeriodicDerivative`, `TorusTranslation` |
| `ChargeScale`, `LabelAlgebra`, `ChargeSpin`, `ChargeAction`, `ChiralLabels`, `CurrentVariations`, `Reflection` | `StressWard`, `CurrentSpinHalf`, `RSquareHalf` (not needed for `Final` since #2414 (`ChargeSquare.final_of_massless_seven`); the definition and the older roots stay), `HalfMultiplet`, `ChargesAct`, `ChargesFromLabels`, `TotalFromCharge` |
| `PowerDecay`, `LogLower` | `ExpansionBound`, `StressWard`, `SmallCluster`, `RunningWitness`, `LinearDilation` |
| `FluxFormula` | `FluxFormulaHalf` |
| `SpinTable`, `InfinitesimalExact` | `ShortDistanceFrame`, `FreeFacts` (and `SquareNotClosed`, unchanged) |
| `EuclideanExpansion` | `ExpansionBound`, `RegularKernel` |
| `NeutralExact` | `LatticeCharge`, `ScalarStep` |
| `WardBeside`, `ConservedBeside`, `VariationDescends` | `WardBesideHalf` |
| `OuterDecay` | `OuterDecayHalf` |
| `EuclideanWardO` | `WardBesideHalf`, `OuterDecayHalf` |

## The 18 that need physics

OA is `n1/research/overlap_adjoint_20261205/`, MG is `n1/research/mass_gap_20261227/`. Quotations are in the docstrings.

| leaf | in words | place |
|---|---|---|
| `WordRotationO` | rotating all fields of a word changes nothing in the limit | OA Schedule symmetry, Theorem 2 (b) |
| `RotationsOnLabels` | the rotation by 2π is the parity of the lattice, and the time reflection exchanges the two factors of `Spin(4)`; up to fields that are 0 | the same theorem and §9 (b) |
| `OrderedKernel` | at ordered times a word is a smooth function of the points | OA Schedule operators, proof of Lemma 2 (b) |
| `PeriodicEstimate` | on the small torus separated words are bounded, uniformly in the period of the large one | MG Periodic functional §3 |
| `PeriodicDerivative` | there the label `∂V` is the derivative of the field | MG Periodic functional §1; OA Schedule symmetry §1 |
| `StressWard` | the flux of the stress tensor around a field is its derivative | OA Schedule symmetry, Theorem 1 (2), first line |
| `CurrentSpinHalf` | the supercurrent rotates as a vector-spinor | OA Supercharge algebra, Theorem 5 |
| `RSquareHalf` | `Q²` is zero on the axial current | Theorem 1 (15); not needed for `Final` since #2414 (`ChargeSquare.final_of_massless_seven`); the definition and the older roots stay |
| `HalfMultiplet` | the variations of `φ`, `R`, `J` by one chirality, with two numbers `a`, `r` | Theorems 2 (17), (18) and 4 |
| `ChargesAct` | some field has a variation that is not zero | OA Supercharge action, Theorem 4 |
| `FluxFormulaHalf` | on one large lattice the flux of the reflected supercurrent around the supercurrent is `κ` times the energy density | Vacuum energy, Lemma 4; `overlap_flux_fixed_period_dec30.md` |
| `SmallCluster` | two close bilinears beside the stress tensor are smaller than the free size by a power | Proposition 1 (27) |
| `RunningWitness` | `⟨φ φ̄⟩` at distance `r` is a constant times `r²/(log r)²` | OA Running witness, Theorem 2 (19) |
| `ShortDistanceFrame` | at short distance the fields, rotations and charges converge to those of free fields, with rates | OA Schedule symmetry, Theorem 3; Chiral ring relation (5), Lemma 3 |
| `ExpansionBound` | two close fields are a number plus one field, up to a positive power of the distance; the parts of that field have the size of the note | OA Schedule expansion, Theorem 1 (2); operators, Theorem 2 (5) |
| `LatticeCharge` | at mass 0 a word and the word turned by the charge modulo four have the same limit | OA Charge equivariance, Theorem; Axial anomaly, l. 74 |
| `WardBesideHalf` | the flux of a supercurrent `J` around one field, beside other fields, is the variation of the field plus a number; also if the vacuum energy is not zero. The same for `J̄` is proved, by the reflection of the time axis | OA Schedule symmetry, Theorem 1 (2), l. 92-105 |
| `OuterDecayHalf` | at zero vacuum energy these numbers are 0: the flux of `J` around one field alone is small for a suitable cutoff function. A statement about two fields. The same for `J̄` is proved | OA Schedule symmetry, Theorem 2 (a), l. 109-114 |

## The 7 routine ones

| leaf | what has to be done |
|---|---|
| `LatticeTranslation` | finite lattice; follows in five lines from `LatticeMove.corr_translate` of `lattice_moves_20261230`, on `main` |
| `TorusTranslation` | the same on the small torus: a change of variables in a finite integral |
| `ChargesFromLabels` | operators from variations of labels. Closed statement about one theory. **Proved by us, PR follows; text frozen** |
| `TotalFromCharge` | at zero vacuum energy the variation of a whole product of fields by `Q` has vacuum value zero: the charge on the vacuum is `O(n)` for a profile of radius `n`, the mean of `n³` spacelike translates of the product is `O(n^(-3/2))`. Closed statement about one theory. It replaces `TotalVariationHalf`, which asked this of all limit functionals of the lattice words. A proof is in work (#1686) |
| `LinearDilation` | if the stress tensor has trace zero, the flux of its dilation current around an even field of dimension at most three is again a field, linear in the first one; from the expansion of the two fields (`ExpansionBound`). Closed statement about one theory. It replaces `DilationFluxHalf`, a leaf that needed physics: dimension 3 up to a nilpotent part is not needed, because a flow with a fixed matrix never gives `1/(log r)²` (`Flow.no_log`). A proof is in work (#1686) |
| `RegularKernel` | make a coefficient continuous and covariant by a mean over `SU(2) × SU(2)`. Closed. **Proved by us, PR follows; text frozen** |
| `FreeFacts` | finite linear algebra in the free model `freeM` (`Split/Ring/FreeModel.lean`) |
| `ScalarStep` | the closed scalars of the free model up to dimension six, then a limit of subspaces |

`freeM` is one fixed Lean object: the free gluons and gluinos of `SU(2)`, their invariant polynomials, rotations and free supercharges. A second reader compared it with the notes by exact computations: jets, both signs of the contractions,
the propagator, the order in the shell and the numbers of fields agree. The reader found one defect, now repaired: the cutoffs were not known to be radial. One difference is intended: `Low N` has the fields of both parities, as `Theory.dim N`.

## The lattices of the notes are fixed

`final_of_lattices` (`Split/Root.lean`) is `final_of_small` for the lattices that the notes use (OA Occupied trajectory §1): periods `3^i`, spacings `1 / (32 · 3^j · 3^(l N))`, where
`L = 3^l`; and the first spacing `a₀` of the estimates is one of the numbers `1 / (32 · 3^r)`. `j` and `l` are free, because the notes take them large. Then (`Split/Lattice.lean`)

- `Grid` is a theorem (`ExplicitLattice.grid`), also after periods and cutoffs were dropped (`ExplicitLattice.sub`);
- the clauses `side` and `size` of `TwoBoxes` are theorems (`Lattices.twoBoxes`), with `k = l K`;
- the third clause is the leaf `CouplingShift`: the bare coupling of the box `(i + l K, N)` at `δ` is that of `(i, N + K)` at some `δ'` with `δ - C₁ ≤ δ' ≤ δ`.

The bare coupling is not given by a formula. In the notes it solves a condition in each box, and `CouplingRate` and `CouplingShift` are estimates for that solution.
No leaf excludes these lattices: the other leaves speak about periods and spacings only in premises, or for all large periods.

## The partition functions on the disk are formulas

`Disk` has the continuations `F`, `FP` as data. `final_of_lattices` asks what they are in the notes (`Formulas`, `Split/Partition.lean`): `F(δ) = e^{-W(δ)} Z_A(b(δ))` and the same for P, where `Z_A`, `Z_P` are the
lattice integrals at a complex bare coupling and `W` is the scalar `u₀`, holomorphic on the disk (OA First boxes §1, after (1): "The densities, scalars and integrals in (1) are holomorphic in the displacement on the disk").
Then `PartitionSize` follows from

- `PartitionHolomorphic`, **routine and closed**: both integrals are entire functions of the bare coupling, on every finite lattice;
- `PartitionBound`, physics: `‖F‖, ‖FP‖ ≤ e^(M L⁴)` on the disk, with one `M` for all periods and cutoffs;
- `CouplingRate`, unchanged: it contains that the bare coupling is holomorphic.

**Count for `final_of_lattices`:** 80 leaves. 38 need physics (`CouplingShift` for `TwoBoxes`, `PartitionBound` for `PartitionSize`), 1 is mixed, 41 are routine (`Grid` is proved, `PartitionHolomorphic` is new).

## The limit theories are constructed

`final_of_core` has the limit theories `P.limit` as data, with three conditions about them: `Chosen` (they are the reconstructed ones), `Named` (their currents and charges are the named lattice fields), and
`AdjointIsReflection`. `final_of_small` has none of these. It makes the theories in the proof (`exists_limits`):

1. `SmallLattice`: conditions on the list of names, the renormalization, and leaves about words. No limit theory occurs. They give the functions `G` of the words.
2. `AfterWords.points`: leaves about `G`. With them the reconstruction gives a theory for every selection, and the names and numbers in it are chosen.
3. `AfterWords.limit`: leaves about the limit theories. They are asked for every choice that has `Chosen`, `Named` and `Supplied`, so a prover may use these three.

`G` is asked for in this form: every `G` that represents the words **and is smooth** at different points. Without "smooth" the demand would be false, because integrals do not see single points (`not_derivatives`); with it `G` is unique there (`points_unique`), and it is enough to prove the leaves for one `G` (`Split/Agree.lean`, `after_iff`).

The reconstruction uses the closed leaves `WordSpace`, `PoincareAction`, `RealTimeFields`, `CovariantCyclic`, `TubeContinuation`, `Swap`. All six are proved on `main` (#1978).

## The conditions on the choice that remain

`Choice` (couplings and periods), `Renorm` (renormalizations), and `ListConditions n` for the list of names:

| condition | in words |
|---|---|
| `PlusName`, `OddNames` | `φ` is the plus bilinear; the currents are odd |
| `NameDims` | the dimensions of the named fields |
| `MirrorList` | the time reflection exchanges `φ` with `φ̄`, `J` with `J̄` and `δ` with `δ̄`; it keeps `R` and `Θ`, up to the sign of the axis |

**Proved**: every list with the first three can be made to satisfy the fourth (`listConditions_mirrored`), and there is a list that is not zero (`listConditions_exists`). That one has `δ = 0` and only shows that the conditions do not contradict each other; the list of the notes is covered by the first theorem.

`Named` contained a claim about the limit: a variation of a field that is 0 is 0. The notes prove it. It is the proposition `VariationDescends`, necessary (`descends_of_named`) and not trivial (`descends_false`), and it follows from the leaf `WardBesideHalf` (`descends_of_half`).

## Do the smaller leaves say what the notes say?

Two readers (Gemini) compared them with the notes; the main points were checked again by the author. The words are those of `CONSISTENCY.md`. No leaf was refuted for the data of the notes.

A third reader (upstream's Claude) compared the 18 leaves that need physics with the notes, at `cc877d97b`, by reading and without compiling: each of them says what the notes mean, no objection (#1686, comments 8217323839 and 8217345793).
Its three remarks are in the table, marked "upstream". It compared texts and did not check the proofs in the notes again. `WardBeside` and `OuterDecay` are newer; a separate agent of ours compared them with the note and tried to break them, without success. `WardBesideHalf` and `OuterDecayHalf` are their first halves, word for word.

| leaf | verdict | difference |
|---|---|---|
| `PeriodicEstimate` | DIFFERENT | for the plain fields, where the note has the self-ordered ones; #1910, Theorem 2 (P) bounds the difference, uniformly in the test functions |
| `TorusTranslation` | SAME | for the plain fields; no estimate |
| `WordRotationO` | LEAN STRONGER | every selection, not one thinned sequence, and the cutoff from which it holds may depend on the period; the action is lifted from fields to labels, there as a polynomial action of `SL(2) × SL(2)`. Asked only if the vacuum energy is 0. Upstream: "every selection" needs a trajectory thinned as for `WardBesideHalf` |
| `RotationsOnLabels` | DIFFERENT | every selection, but only the rotation by 2π and the first factor of `Spin(4)`; checked by hand for a free gluino: side, sign and complex conjugate are right |
| `OrderedKernel` | DIFFERENT | smooth, where the note has real analytic; every selection; for the plain fields `P.R`. Asked only if the vacuum energy is 0 |
| `PeriodicDerivative` | DIFFERENT | in the notes a field is a tuple of derivatives, so the derivative of a field and the derivative of its test function are the same by definition; here they are two labels. Plain fields, every selection |
| `LatticeTranslation` | DIFFERENT | all lattice translations, where the note has multiples of `a₀`. This is right: the exact mean is subtracted, and it is invariant |
| `StressWard` | DIFFERENT | every limit functional of every selection; but only at zero vacuum energy, which the note does not need here |
| `CurrentSpinHalf` | DIFFERENT | more: every selection, and the action of the complex group on labels, where the note has the flux of the rotation current. Less: only for `J` (the mirror for `J̄` is proved), and only if the vacuum energy is 0 |
| `RSquareHalf` | DIFFERENT | every selection; but only the field `R` and `Q_0² = 0` (the rest follows by rotation and reflection), and only if the vacuum energy is 0; not needed for `Final` since #2414 (`ChargeSquare.final_of_massless_seven`); the definition and the older roots stay |
| `HalfMultiplet` | DIFFERENT | every selection, and the rotations of `φ` and `R` under the complex group (Lemma 2 (13), Theorem 5 (38); Schedule symmetry, Theorem 2 (b)); but one chirality, `a ≠ 0` and `r ≠ 0` are not asked, and only if the vacuum energy is 0. Upstream: the sign `ς = ±1` of the note is fixed to `+1`; a numerical test shows that this is right for our `tm` and `lc` |
| `ChargesAct` | LEAN WEAKER | some variation of some label is not zero, where the note has the algebra with `a ≠ 0`; `a > 0` is proved from it. Asked only if the vacuum energy is 0, but for every selection |
| `SmallCluster` | DIFFERENT | some positive power, where the note has `14/5 - ε`; every test function away from 0; every selection; products of two test functions. Asked only if the vacuum energy is 0. It uses that `T.dim 6` has only fields of dimension 3, which `Chosen` gives in the root |
| `RunningWitness` | DIFFERENT | every selection; but only products of two test functions at ordered times, at `z = 0`, and only if the vacuum energy is 0; a constant `≠ 0`, where the note has one `> 0`: the names fix `φ` and `φ̄` only up to a complex factor |
| `ShortDistanceFrame` | DIFFERENT | every selection, where the note passes to a further subsequence: this needs a trajectory thinned until the matrices of the short distance comparison converge; both parities in one space. It leaves out the undotted charges, the size of `c`, the lower components in (5) and the sectors of spin, weight and charge in Lemma 3; the bounds (5) may have constants; `S` has a parity; one fixed pair of radial cutoffs. It asks that the frame is one map for all dimensions (`Frame.step`), as in the notes. Upstream: `Frame.Shell` speaks about the whole sequence, Lemma 3 about a subsequence; it follows, by a step that the note does not write (docstring of `Frame.Shell`) |
| `ExpansionBound` | DIFFERENT | every selection; but only two fields, at the center 0, with some positive power `δ` of the distance, for `δ = ϖ + 1 - σ̄ - ε'`. The coefficients have the size of the note, `r^(w+\|β\|-σ̄-ε')`: a functional that vanishes on `dim N` sees only the parts with `w + \|β\| ≥ (N+1)/2`, so its bound is `r^((N-1-q)/2+δ)` (`SharpRemainder`, with `r ≤ 1`). A first version asked only for some power; the first follows from the new one (`remainder_of_sharp`, because there is no field below dimension 3), and `RegularKernel` still uses it. Asked only if the vacuum energy is 0 |
| `LatticeCharge` | LEAN WEAKER | at mass 0, as in the note (a first version had the mass and was no statement of the notes). The note has exact invariance at each cutoff; here the difference only goes to 0, for separated words. The charges of `φ` and `J̄` are those of Axial anomaly (6) |
| `WardBesideHalf` | DIFFERENT | the note has `J` and `J̄`, here only `J` is asked, the rest is a theorem; one `δ` on labels for all selections, where the note has `Q_α` on classes for one pair of sequences: this needs a trajectory thinned until all words converge. The number `c` may depend on the selection, the field and its test function, not on the cutoff function or the other fields, as in the note |
| `OuterDecayHalf` | LEAN WEAKER | only `J`, as above; one cutoff function for each `ε`, where the note has zero flux for every one; `c = 0` follows since `c` does not depend on it |
| `FluxFormulaHalf` | LEAN WEAKER | the labels of `J̄` are the reflections of those of `J`, with the sign of the axis; the note says this of its fields ("`n.Jb` is the reflection of `n.J`"). Otherwise `FluxFormula`, word for word: only that the flux tends to `κ_i e_i t^μ ∫ g` for some bounded `κ_i`, where the note has `κ_i = -a_i` |
| `ChargesFromLabels` | DIFFERENT | an abstract theory at real time in place of the reconstructed one with its Euclidean words (OA Schedule operators, Theorem 4 (a)). A reader's proof on paper covers every theory with the premises |
| `TotalFromCharge` | DIFFERENT | OA Schedule symmetry, Theorem 2 (a), (3) says it for the limits of the lattice words; here it is a statement about products of fields at real time in any theory whose localized charge varies the fields and whose vacuum energy is zero. Only for `Q`, the half for `Q̄` is proved from it |
| `LinearDilation` | DIFFERENT | OA Supercharge algebra, Lemma 3 (24) computes the flux for bilinears and finds `Δ = 3 + n`, `n² = 0`; here `Δ` is only some linear map, for every even field of dimension at most three, in any theory with the expansion of `u` and `Θ` and the Ward identity of `Θ` |
| `RegularKernel` | DIFFERENT | not in the notes as a statement; elementary mean over a compact group |
| `FreeFacts` | DIFFERENT | without the charge, which the notes use, so both parities are in one space; the kernels were computed exactly (also by the second reader, to dimension 12) and it holds. Dimension `≤ 1` where the note has `= 1`; from the brackets only the weight, not all rotations |
| `ScalarStep` | DIFFERENT | without the charge, so a multiple of `φ` is added to the variation; for any theory with the stated premises; the primitive `Y` has spin 1/2. A proof is sketched in its docstring |
