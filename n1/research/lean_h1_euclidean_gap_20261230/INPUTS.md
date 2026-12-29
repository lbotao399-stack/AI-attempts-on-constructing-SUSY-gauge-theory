# Input correspondence for the extended H1 theorem

Each row is a requirement of the [original typed statement](../mass_gap_formal_20261227/XuGap/ContinuumGap.lean#L37).
The [new client](SectorDecay.lean#L47) supplies these inputs to that theorem unchanged.
The numbers below refer to the pinned [continuum source](../mass_gap_formal_20261227/CONTINUUM.md).
They indicate where to check the assumptions, without asserting that the lattice supplies them.

| Arguments | Continuum source | Physical input to realize |
| --- | --- | --- |
| Implicit sector, Hilbert space, joint spectrum, multiplet chart and spin data | [50–138](../mass_gap_formal_20261227/CONTINUUM.md#L50) | A common positive-energy spectral calculus, normalized invariant line, graded smooth domain, point forms, covariant action, locality, charge identities, cyclicity and spin/parity representation in one sector. |
| D, a | [137–166](../mass_gap_formal_20261227/CONTINUUM.md#L137) | Tensor action and its Ward identities in the chosen basis. |
| k, kt, names, N | [76–103](../mass_gap_formal_20261227/CONTINUUM.md#L76) | Reality and full test access in the chart, exhaustion of the field labels and an ambient net for these fields. |
| hM, ht | [106–124](../mass_gap_formal_20261227/CONTINUUM.md#L106) | One field adjoint and its action on the stress labels. |
| hk, ha, norm | [109–128](../mass_gap_formal_20261227/CONTINUUM.md#L109) | Nonzero real hook coefficient, the exact stress variation identity and the translation normalization on the same sector. |
| E₀, T₀ | [250–267](../mass_gap_formal_20261227/CONTINUUM.md#L250) | Smoothed exterior tests and separated tests for the same point and site data. |
| L, spaces | [267–298](../mass_gap_formal_20261227/CONTINUUM.md#L267) | Exterior rotations and the test-space estimates along their tensor orbit. |
| full, cov | [190–249](../mass_gap_formal_20261227/CONTINUUM.md#L190) | A window containing the special tensor and scalar and the Euclidean row identities for one expansion. |
| X | [168–191](../mass_gap_formal_20261227/CONTINUUM.md#L168) | Wilson identity for the same extended table and finite part, including the unit field, the ring primitive and $v^2\ne0$ for this scalar's one-point value. |
| err | [184–249](../mass_gap_formal_20261227/CONTINUUM.md#L184) | Collision remainder estimates for that expansion and its selected pole tests. |
| surface | [300–316](../mass_gap_formal_20261227/CONTINUUM.md#L300) | Weighted spacelike remainders with one threshold over all finite cuts for each required word and fixed direction. |

The zero-energy projection is defined without assuming a rank. The
identification with the vacuum line uses the full sector statement.
The reverse spectral test consumes a strict **operator norm** estimate.
Neither a list of finite-cut inequalities with unrelated thresholds nor
strong convergence along separate vectors suffices.
