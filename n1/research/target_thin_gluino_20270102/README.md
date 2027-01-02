# The gluino equation at the original cutoff

A corrected gluino equation has different contact terms in two measurements. If the stencil and the other fields share the auxiliary Grassmann integral, the remaining contact contains the overlap kernel. If the stencil has already been integrated against the auxiliary field and the spectator uses the original gluino, the contact is a derivative at a single site. The latter vanishes exactly for separated measurements, including insertions in the middle of a word.

This packet proves both rules in Lean 4.32.0 and uses the second to supply a zero deletion cost in the [field equation row estimate](../target_thin_rows_20270102/README.md) for the indicated emissions. The [argument](PROOF.md) gives the formulas, the metric conventions and the remaining hypotheses. The [joint import](CheckThinGluino.lean) loads the four entry modules.

| Entry | What can be used | Main input still needed |
|---|---|---|
| [Rate](TargetThinGluino/Rate.lean), `joint_price` | A bound on a jointly integrated contact with exponential rate $\frac12\log(512/511)$ in lattice units | A sum of absolute density integrals in units of the same vacuum |
| [Array](TargetThinGluino/Array.lean), `all_cutoffs` | One support radius for a fixed spectator word, followed by exact deletion on all grids meeting the clearance condition | The local span of the seed, the actual bare realization, the support and separation conditions |
| [Reference](TargetThinGluino/Reference.lean), `null_reference` | A sufficient test for the original `NullReference` on every selected cutoff limit | The target minus its bare reference belongs pointwise to the local equation space on the Wilson support at a shrinking physical radius |
| [Price](TargetThinGluino/Price.lean), `priced` | The zero deletion entry of the cost record and its use in the original tower | Registration of the emissions, their support and regularity, both lower readings and the scale data |

The finite Grassmann argument allows kernels of the numerical Dirac matrix. No topological sector is dropped. All integrals retain the common lattice field, order of factors and original vacuum. The conclusions concern the displayed gluino equation. They leave the gauge equation, the other field equations, the construction of the actual fitted columns and the interacting estimates open. In particular this does not supply a witness of `OneInputs`.

[Verification and reproduction](RECEIPT.md) · [Declarations](declarations.tsv) · [Source inventory](upstream.tsv) · [Axiom report](axioms.json)

**Attribution.** Guo Shaoyang (@guoshaoyang-pku). Proof construction and verification by OpenAI GPT-6.3 Astra, with Gemini Neon research cross-checks on public sources. Coordination under [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8303499736) and #305. Research material only. No score change.
