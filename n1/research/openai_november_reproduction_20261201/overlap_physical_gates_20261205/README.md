# Adjoint overlap: physical proof gates

Scope: original cutoff, true compact measure and adjoint overlap Majorana source conventions. Accepted baseline: map 1.6.0, adjoint overlap 36.8. This draft supplies component proofs, counterexamples and a positive comparator; it does not modify a rubric or assessment.

- **B08.5.** [Exact mass source response](OVERLAP_B085_LOCAL_CONTACT_MASS_SPURION.md) uses an invertible onsite contact restoration and the physical Pfaffian, including zero-mode cofactor terms. It distinguishes the connected-1PI slope from a complete local Wilsonian mass. [Positive-width local estimates](OVERLAP_B085_POSITIVE_WIDTH_HIGH_SHELL.md) prove a (c/b) gap and exponential Schur decay on near-flat completions with the original contact. Neither the nonlocal stripped action nor a mere good-cell fraction supplies the ambient source-matching estimate.

- **B02.** [Exact reflected saddle](OVERLAP_EXACT_REFLECTED_BACKGROUND_SADDLE_SIGN_RP.md) and the [positive-half Gram auxiliary](OVERLAP_AMBIENT_POSITIVE_HALF_GRAM_AUXILIARY.md) give a normalized reflection-positive comparator on the original compact gauge weight, with a modified fermion cross action. The [weighted interior Mercer obstruction](OVERLAP_TRUE_WEIGHTED_INTERIOR_ONE_HOLE_MERCER_OBSTRUCTION.md) retains the true Wilson/collar weight and gives a negative conditional matrix even with an even gauge-invariant source. It identifies what the auxiliary must replace. Physical comparison of normalized fixed-degree source forms remains open.

- **C14 / nonzero odd propagation.** [Dynamic open-arc test](OVERLAP_DYNAMIC_COLLAR_OPEN_ARC_ODD_SUPPRESSION.md) makes clear why full-circle holonomy is insufficient: fixed protected source links and limiting monodromy do not control transport on the open arc. [Matched retained top compression](ADJOINT_OVERLAP_TRUE_TOP_COMPRESSION_PF_SOURCE_UPPER.md) bounds original retained Pfaffian minors pointwise without inverse-norm loss and identifies the exact compressed spectral cost for the reverse partition comparison. The compressed Pfaffian in this note is in a matched orthonormal exterior basis, not a different finite-contact Gaussian partition.

Independent technical review: exact local axial source identities do not supply complete locality and a physical low-branch/source identification. The finite-degree normalized auxiliary error and the signed vacuum-to-top partition lower bound remain unmet. Do not count these components as closed gates.

## Exact replays

Run the three companion Node scripts from this directory. On replay: six cutoff dimensions with certified sign and binomial tail, 30,145 modular source/branch assertions without skips, and 6,480 exact exterior/gauge Gram identities. These checks certify their stated local algebra, not an ambient cutoff limit.
