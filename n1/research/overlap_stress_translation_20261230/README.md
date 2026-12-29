# Translating every field with the localized stress tensor

Task #305, adjoint overlap. This supplies the argument flagged in
[the source of the stress clause](../gap_of_theory_20261227/GoT/Defs.lean#L546-L553)
and [the statement review](../gap_of_theory_20261227/NOTES.md#L66-L68).
The conclusion is exactly `SYM.stress_charge`, including the radius, sign and test class.
It relates the single-field Ward action in F06 to the translation and normalization
steps of E14 and F10. It makes no change to an assessment.

## Statement and inputs

`LocalStress.stress_from_one : LocalStress.PlateauClaim` takes [15 original
hypotheses](StressClaim.lean) and [one local Ward witness](OneClaim.lean) per
positive $\rho,\tau,r$ with $2\rho+\tau<r$ and smooth compact real time
profile $\eta$ of integral one supported in $[-\tau,\tau]$.
The witness $g$ is a compact spacetime test, vanishes for $|t|>\tau$ and
equals $\eta(t)$ on the spatial ball of radius $r$. Its two chiral currents
must act on **every single label** smeared inside the diamond by the two
variations. This is an existence assumption with the field label quantified
after the witness. It does not follow from an identity restricted to
the multiplet.

In the notation of [Operators, Theorem 4(b), (8)–(9)](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md#L126-L151),
one can use the same smooth spatial cutoff $\chi_0$ rescaled at each $r$
and $g(t,x)=\eta(t)\chi_0(x/r)$, as in [Norm charges (1)](../overlap_adjoint_20261205/overlap_norm_charges_dec26.md#L53-L60).
The test has compact support, vanishes outside the time slab and takes the
required values because $\chi_0=1$ on the unit ball. The identification of
these physical fields and equations with the Lean input remains external.

The conclusion holds for **every** original `ChargeProfile` at this radius,
including products with signed spatial tails. On `T.U.smooth` it gives
$$
 [\,\Phi(P^0_\nu,f),\Phi(V,h)\,]=[\,P_\nu,\Phi(V,h)\,],
 \qquad P^0_0=-\Theta_{00},\quad P^0_j=i\Theta_{0j}\quad (j=1,2,3).
$$
Here $P^0_\nu$ denotes the density label `momentumDensity ν`. The right
side uses the actual four generators in the representation, with $P_0=H$.
The result is an equality of endomorphisms of the common smooth domain.

## Proof map

| Source or issue | Lean step |
| --- | --- |
| Central spin element, field covariance, variation and charge adjoint | [CentralSpin](CentralSpin.lean), [TurnCharge](TurnCharge.lean), [AxialParity](AxialParity.lean) and [CurrentOdd](CurrentOdd.lean) derive parity of both currents. The argument keeps the anomaly terms in both variations of $R$. |
| Locality is supplied only for an even first label | [EvenVariation](EvenVariation.lean) commutes an even field through the variation of a second field. Apply this to $R$, $\phi$ and $\bar\phi$ and invert the two-spinor components in [GradedCurrent](GradedCurrent.lean). This proves the two current locality rules for arbitrary second labels. |
| A fixed cutoff in Operators versus arbitrary real spatial profiles in the conclusion | [Exterior](Exterior.lean), [OuterChange](OuterChange.lean) and [Plateau](Plateau.lean) put the support of $f-g$ at $|t|\le\tau$, $|x|\ge r$, where the two rules transfer the action. [SpatialDistance](SpatialDistance.lean) supplies the strict separation. |
| `ChargeProfile` as stated has bare real factors | [RegularFactors](RegularFactors.lean) and [SupplyFactors](SupplyFactors.lean) restrict the Schwartz product to the spatial origin and to a time where $\eta$ is nonzero. [CompactTest](CompactTest.lean) and [BothActions](BothActions.lean) handle the original diamond and radii, including $h=0$. |
| Graded Jacobi in [Stress (9)](../overlap_adjoint_20261205/overlap_stress_generators_dec26.md#L175-L185) | [JacobiError](JacobiError.lean) and [TradeCharge](TradeCharge.lean) test the localized error on $V$, its parity transform and the opposite variation. [StressChannels](StressChannels.lean) identifies each mixed bracket with the action of the same global anticommutator. |
| Improvements and the generator normalization | [CurrentSum](CurrentSum.lean) adds the two variations so that the $\mathcal C^1$ terms cancel. [SpatialDer](SpatialDer.lean), [ProfileMargin](ProfileMargin.lean) and [CurlBoundary](CurlBoundary.lean) remove $\mathcal C^3$ by antisymmetry and even locality on spatial derivatives of the test. [VariationDensity](VariationDensity.lean) and [StressConclusion](StressConclusion.lean) invert the Pauli coefficients and cancel $-2a$ using $a>0$. |
| Matching the original input of the conditional gap theorem | [StressRest](StressRest.lean) partitions the other hypotheses. Under `OneWard`, [same_interface](Plateau.lean) proves `SYM T ↔ Seed T ∧ Rest T`. The forward implication reads the original fields. The reverse implication supplies the missing stress clause. |

The proof uses the original theory definitions by Hope7Happiness and Claude
Opus 5.6. The central action follows the method in
[Labels](../gap_of_theory_20261227/GoT/Lib/Labels.lean) and the parity calculation
is related to [AxialReal](../gap_of_theory_20261227/GoT/Proof/AxialReal.lean).
The implementation here uses the smaller input list throughout the derivation.

`Seed` comprises `field_injective`, `field_der`, `field_lor`,
`local_even`, `a_pos`, `charge_star`, `charge_mixed`, `charge_lor`,
`variation`, `φ_scalar`, `R_vector`, `δR`, `δbR`, `δbJ` and `δJb`.
The other 43 clauses remain necessary inputs to this assembly of `SYM`.
In particular this does not construct a sector, a vacuum, the short-distance
expansion, the chiral ring or a nonzero condensate. It does not identify a
limit of stress operators in vector norm or prove a mass gap for the lattice model.

## Verification

With Lean 4.19.0 and the libraries of
[the formal project](../mass_gap_formal_20261227/lake-manifest.json) available, run

~~~sh
python3 -I -B -W error translate.py --sources-only
python3 -I -B -W error translate.py --jobs 8
~~~

The source check pins the imported files, the two local statement files
and the upstream [verifier](../gap_of_theory_20261227/verify.py). It compares
the 15 + 43 field declarations and the conclusion with all 59 original
clauses after removing documentation and folding whitespace. The full check
builds the proof with `--trust=0` and adapts the [replay client](../gap_of_theory_20261227/Replay.lean)
in memory. It recompiles the three statement modules apart, checks byte
equality, the exact type of the terminal theorem, the origin and kind of
[each declaration](declarations.tsv) and replays the joint dependency closure
in a fresh kernel. Repeat `--library` for explicit library roots.
`--replay-only STAGE` runs the second part against supplied sources and
objects, keeping the separate statement build.

The release build used the pinned Lean compiler on a clean tree of
26 modules, then verified the source, object and import hashes and added
six modules. Replay checked the combined 32 modules, 7,976 including
libraries, and 35,178 constants. All three independent statement objects
matched. A separate traversal agreed with the axiom reports of all 88
source declarations (73 theorems, 13 definitions and two structures).
Only `propext`, `Classical.choice` and `Quot.sound` occurred. The closed
dependency set of `stress_from_one` contains 215 project names from 30
modules, all 15 seed projections and no `GoT.SYM`. The two occurrences
of the generated equation `GoT.Theory.par.eq_1` match in type, body and
dependencies.
Client SHA-256 `a37b7439f23a1a8f02608bbc012d594dcd54c79a4e8a50a03faa59d41bfded93`.
