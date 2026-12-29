# U05 | Two-interval selection and the common plateau

The original volume recursion needs the negative energy on the full interval. The signed trace uses the inner interval. This packet keeps both measures, proves uniform convergence and an explicit summable selection, and supplies the previously assumed energy limit to Sprint 40 on the same displacement and every qualifying refinement.

* [Proof and exact physical inputs](PROOF.md)
* [Analytic counterexample to the two direct substitutions](COUNTEREXAMPLE.md)
* [Source identities and line references](SOURCES.tsv)
* [Full-interval extension under the analytic hypotheses](../Full/README.md)

## Lean entry points

Import `XuGap.Sprint80Application` for the full result. Names in this table are relative to `XuGap.Sprint80.Boxes`. The selection through `Sprint80Selection` does not depend on Sprint 40.

| File | Main use |
|---|---|
| [Sprint80Boxes](../XuGap/Sprint80Boxes.lean) | The two restricted measures, the actual negative integral supremum and its convergence from the moment, growth and varying-data compactness inputs. |
| [Sprint80LogRatio](../XuGap/Sprint80LogRatio.lean) | `Source.positive` and `Source.primitive` across a finite exceptional set. |
| [Sprint80Intervals](../XuGap/Sprint80Intervals.lean) | `Source.recursion`, `innerTrace`, `abs_le_cost`, `uniform`. The shift and the signed trace retain different endpoints. |
| [Sprint80Summable](../XuGap/Sprint80Summable.lean) | `Source.budget` makes the three errors smaller than 2⁻ⁿ on one deterministic subsequence. `pointSeries` and `deficit` use that same subsequence. |
| [Sprint80Selection](../XuGap/Sprint80Selection.lean) | `Source.forConstruction` allows additional null sets depending on the chosen subsequence. `Selected.flux` proves convergence of the original m to zero. `Selected.identify` proves energy invariance from the common derivative. |
| [Sprint80Cutoff](../XuGap/Sprint80Cutoff.lean) | `Cutoff.shifted` takes the moving-argument limit of the two same-lattice quotients, including the finite exceptional preimage. |
| [Sprint80WardTrace](../XuGap/Sprint80WardTrace.lean) | `Inputs.source` combines the cutoff result with the periodic complement, the localization limit, spin independence and the stress trace to derive the ratio equation. |
| [Sprint80Plateau](../XuGap/Sprint80Plateau.lean) | `Inputs.selectedPlateau` handles every qualifying refinement. `Plateau.solve` calls the actual `XuGap.Sprint40.selectedPlateau`. |
| [Sprint80Application](../XuGap/Sprint80Application.lean) | `Source.unitBound` proves Gap Application (1) starting at n = 1. `Inputs.one` extracts a displacement. `Inputs.application` returns probes and absolute flux summability given their common realization. |

**Scope.** The remaining physical inputs include the common normalized regulated P/A data and their analytic limits, the initial lower bounds, deficit moment and growth bounds, moving-data compactness and sign, the fixed-box current and stress identities, and a common realization of the hatted probes with their profile limits and two collar readings. In particular the numerical coupling, spacing, normalization, ratio function and trace factor must be identified through the physical refinements. The result concerns almost every displacement after the deterministic choice. It gives no zero-energy theorem at a prescribed coupling, common-domain charge construction or mass gap. No upstream source or score was changed.
