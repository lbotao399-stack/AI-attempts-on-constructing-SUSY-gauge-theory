# Sector Gram limits, injectivity and both parities

This package formalizes the rank argument in [Schedule and sectors, Theorem 5 and §6](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#6-proof-of-theorem-5). It is conditional on specific free-theory, ultraviolet and sector inputs. It does not construct the underlying theory or disintegration.

## Main interfaces

| Result | Statement | Content |
|---|---|---|
| [SectorRank.thermal5](RkBundle.lean) | [HeatTheorem5](RkThermalClaim.lean) | All degrees, both parities, one conull set, from central tests and heat data |
| [SectorRank.theorem5](RkEnd.lean) | [Theorem5](RkClaims.lean) | Same conclusion from scalar moment bounds |
| [SectorRank.estimate14](RkResultsProof.lean) | [Estimate14](RkResults.lean) | Projected second moment, heat majorant and scalar inputs |
| [SectorRank.vanishing_error](RkResultsProof.lean) | [VanishingError](RkResults.lean) | Convergence of the mean squared error |
| [SectorRank.common_limit](RkEnd.lean) | [CommonLimit](RkClaims.lean) | A strictly increasing common subsequence for any countable family of scalar entries |
| [SectorRank.finite_tests](RkResultsProof.lean) | [FiniteTests](RkResults.lean) | A finite subfamily detects exactly the free joint kernel |
| [SectorRank.stable_rank](RkResultsProof.lean) | [StableRank](RkResults.lean) | Eventual lower bound on rank and upper bound on nullity, including singular limits |

A degree ranges over any countable type. A Boolean indexes the two parities. The Hilbert spaces can depend on the sector and parity. For each degree and parity the quotient is presented by a surjective complex-linear map π from a finite-dimensional space V. The theorem concludes injectivity of the sector field map on this quotient. Its codomain can be any complex vector space of fields. The proof also produces independent families of every finite size in each parity space.

## Proof

[Central tests](RkCentral.lean) identify the scalar coefficient with the adjoint of the central isometry applied to the two-field vector. This follows from equality of integrals on all measurable sets. The resulting squared norm is the second moment. [Heat invariance](RkHeat.lean) gives the bound in (14). The heat operator fixes the embedded vacuum subspace and is symmetric. Its projection onto that subspace is unchanged. No operator-norm bound on the heat operator is needed. [RkFour](RkFour.lean) connects this estimate to the two successive limits.

[The variance calculation](RkVariance.lean) expands the squared complex error around the free mean. It first selects a sufficiently large free time and then a sufficiently large scale index at that time. [The diagonal argument](RkDiagonal.lean) exhausts a countable family by finite sets, makes their summed errors small in L¹, passes to convergence in measure and extracts an almost-everywhere convergent subsequence. The [common-limit theorem](RkL2.lean) applies the argument to all requested entries at once.

[Finite selection](RkFinite.lean) minimizes kernel dimension among finite sets of tests. Adding any further test preserves the minimizing kernel. [Gram convergence](RkLimits.lean) gives simultaneous convergence on the full coefficient space. Openness of linear independence on a basis of the limiting range gives the [rank bound](RkRank.lean). No full-rank assumption enters. The [kernel comparison](RkInject.lean) identifies the null spaces of π after the scale-dependent change of variables, of the corresponding sector field, and of the sector Gram map. Only the first has an externally specified dimension. [RkField](RkField.lean) needs a conull sharp-time implication separately at each scale and each test. It takes the common conull set only after finite selection. [RkParity](RkParity.lean) uses Gram columns to transfer independence in each finite size. Countable intersections give the single conull set for all degrees and both parities. The proof permits different subsequences for different blocks.

## Inputs still needed for the application

1. Supply the sector probability measure, Hilbert spaces, field maps and the isometric realization of the central L² space. Verify the [indicator integral identities](RkHeatClaim.lean) for every relevant entry and scale, including measurability and integrability. Supply the symmetric heat operators fixing this vacuum subspace.
2. For each entry supply the normalized two-field vector, convergence of its vacuum matrix element to the free two-point value, convergence of each fixed-time heat norm squared from the four-point UV theorem, and the free large-time limit to the squared modulus of that value. The reflected fields and centering corrections must be included when verifying those inputs. The formal proof derives the entrywise second-moment estimate, concentration and subsequence.
3. Identify the free test family on the open half ball. Verify that its joint kernel is the free null space and has the same dimension as the kernel of π. This is where free-field separation and the field-equation dimension comparison enter. Supply the scale-dependent linear equivalences and the sharp-time vanishing implication for each test.
4. Supply independent free test vectors of every finite size in both parities, with the same heat comparisons for their Gram entries. Independence of any sector family and infinite dimensionality of the sectors are conclusions.

## Verification

The five statement modules are [RkData](RkData.lean), [RkClaims](RkClaims.lean), [RkHeatClaim](RkHeatClaim.lean), [RkThermalClaim](RkThermalClaim.lean) and [RkResults](RkResults.lean) in that order. They import only Mathlib and earlier statement modules. The combined entry [RkBundle](RkBundle.lean) imports the prior DmLaw closure. See the [declaration table](declarations.tsv) and [combined verification](README.md#verification).
