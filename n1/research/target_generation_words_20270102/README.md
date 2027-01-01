# Generating separated words from the primary fields

This Lean 4.32 packet supplies the passage from the one-sided approximation in [Schedule generation, Theorem 1](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md#1-statement) to the two-sided scalar conclusion [Approximated](../target_reconstruction_20261230/TargetReconstruction/Statements/MomentumFromLower.lean). It is part of the construction of `Paper.SuperYangMills`.

## Which measurements suffice?

Let $A_k$ be the labels of the primary fields of twice-dimension $k$. In this note “primary” means the chosen generating labels before adding derivatives. It makes no assertion of conformal symmetry. Fix a subspace $M$ containing the $A_k$ for $k<10$. Consider a single projected, selected array as in [Readings](../target_bare_differences_20270102/TargetBareDifferences/Readings.lean).

* [schedule](TargetGenerationWords/Generation.lean) takes the large-dimension reflection estimate on positive-time words. In the spectator slots one need only test primary labels. It suffices that the jets span all labels up to errors whose disjoint word readings vanish. A jet means any finite sequence of the four smeared derivative actions.
* [cutoff_iff](TargetGenerationWords/ErrorRows.lean) gives an equivalent inequality on the original normalized cutoff readings. There is one matrix for the whole error against each spectator. No factorization or uniform bound on the individual approximation coefficients enters the proof.
* [on_selected](TargetGenerationWords/Root.lean) combines this with the fitted bare differences. The spanning check only involves the bare insertions. Its conclusion has exactly the type of the `approximated` field in `Readings`. The lift used in the matrix tests is arbitrary and can differ from the lift defining the derivative actions.
* [lower_to_all](TargetGenerationWords/Generation.lean) shows where the separate lower-field momentum hypothesis enters. Only at this point do the existing momentum and null-field results apply.

The estimate used here is the part of formula (1) that suffices for scalar generation. We do not formalize a fixed relation between the approximation scale and the coefficients in that formula. The interacting estimates for the actual fields, the identification of the primary family, its spanning property and the remaining inputs of the selected array must still be supplied. This packet neither constructs $M$ from the 30 lower fields nor proves Hilbert density from these 30 fields. It uses no later spectral or mass-gap result.

[Proof and source audit](PROOF.md) · [Verification](RECEIPT.md) · [Joint import](CheckGenerationWords.lean) · [Declarations](declarations.tsv) · [Axiom reports](axioms.json)

Guo Shaoyang (@guoshaoyang-pku), with OpenAI GPT-6.3 Astra. [Construction claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8292020280) under #1639 and #305. No score change.
