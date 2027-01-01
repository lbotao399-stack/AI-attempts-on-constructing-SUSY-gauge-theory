# A separated strength field against the original supersymmetry response

This packet proves an estimate at finite cutoff for the difference between a centered insertion and the original lattice response, with one strength field on the **left**. It uses the same gauge field, cutoff, opposite seam, coupling and massless vacuum throughout. There is no selection of a state or sequence. The [proof guide](PROOF.md) records the signs and hypotheses.

## Main statements

* [Raw.lean](TargetWardResponse/Raw.lean) multiplies `Paper.response` by the specified spectator in its original order. `raw_vanishes` applies the lattice variation identity for distinct sites. [Defect.lean](TargetWardResponse/Defect.lean) identifies the change of the **density** under centering.
* [Reading.lean](TargetWardResponse/Reading.lean) proves the signed formula `signed` and integrability. [Uniform.lean](TargetWardResponse/Uniform.lean) gives `all_cutoffs` for every real $\beta$ and `IsCutoff`. It bounds both the integrated absolute **change of density** and the norm of the expectation of the centered insertion. The cancellation used in the second bound takes place after integration.
* [OneMass.lean](TargetWardResponse/OneMass.lean) replaces the first two mass coefficients in this estimate by **one** positive-mass reading at unchanged bare parameters. Both estimates apply also when the first coefficient is nonzero. [Array.lean](TargetWardResponse/Array.lean) gives a different, four-reading bound using the index guard `OnSupport` and a recovering row for the fitted bilinear block of the same `OneArray`. It keeps the volume and inverse eighth power of the spacing.
* [Panel.lean](TargetWardResponse/Panel.lean) and [Final.lean](TargetWardResponse/Final.lean) handle finite sums with varying support, complex coefficients and growing cardinality. The limit needs a polynomial bound on the full weighted cost and a separation radius tending to infinity.
* [TwoSided.lean](TargetWardResponse/TwoSided.lean) supplies `column_error` alongside [the row estimate](../target_overlap_row_20270101). Both use the same radius and constants for every `Regular` field. The vanishing statement for the polynomial approximation applies if either endpoint is far from either endpoint of the stored link.

## Scope

The gauge part of this response uses the **forward** link at the variation site. The centered expression is defined explicitly in the packet. The calculation does not identify it with a fitted breaking operator. No estimate here controls the absolute integral of the full response, the coincident case or a word with additional spectators. There is no uniform bound on the mass reading or on the four fitted correlations in this result. Such an input would need a proof at the original cutoffs independent of selection, energy limits and the resulting field theory. Step 25 and the construction inputs remain open.

[Joint import](CheckWardResponse.lean) · [Reproduction](RECEIPT.md) · [Source pins](upstream.tsv) · [Axiom report](axioms.json)
