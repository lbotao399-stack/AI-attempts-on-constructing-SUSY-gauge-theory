# Reusing the 2026 gauge-theory constructions for adjoint supersymmetry

**Primary-source check: 24 November 2026.** The repository comparison includes upstream revision `a0807675f124c27be485c4fbb7f84976ba4956c5`. This is an interface audit, not a replay of the external Lean development or an independent proof of the repository's new estimates. It supplements [the earlier source audit](ym_inheritance.md).

Much of the foundational construction should be imported. The announced external work includes fermions, and the published finite-cutoff results already cover the adjoint representation. The remaining question is which **released theorem** identifies the project's particular massless gauge–gluino measure and source hierarchy with a constructed continuum theory, followed by supersymmetric Ward control.

## 1. Announced scope and currently released theorem scope

| Primary material | What it says | What can presently be imported |
|---|---|---|
| [OpenAI, 26 October](https://openai.com/index/building-scientific-understanding-with-academic-communities/) | Announces four-dimensional interacting gauge theories with fermions, including QCD and a unified completion of the Standard Model; pure YM is a subproblem. | Evidence of the broader claimed scope. The announcement does not expose the matter theorem's full hypotheses. |
| [Craig, 15 November](https://openai.com/index/step-toward-defining-the-standard-model/), final section | States that the YM existence work enabled a continuum construction of the simplest unified gauge–fermion theory using overlap fermions. | Further primary corroboration of the broad claim; not an explicit adjoint-Majorana specialization theorem. |
| [Yang–Mills group's current overview](https://github.com/yang-mills-group/.github/blob/main/profile/README.md) | Lists YM, QCD and chiralSU5 as categories, and says the latter two links will be supplied when their materials are released. | The group's publicly listed technical package currently supplies pure YM. This is direct release-status evidence, not an inference from unsuccessful searches. |
| [Group's YM assessment and repository](https://github.com/yang-mills-group/YM) | Assesses the 28 October submission as a Wightman construction from four-dimensional Wilson theory for every simple compact gauge group, without uniqueness of the infinite-volume limit or a mass-gap theorem. The 4 November and 15 November submissions remain listed as work in progress. | The assessed pure-YM theorem and its published components, at their stated scope. |

Thus it would be inaccurate either to describe the external claim as only pure gauge, or to treat an unreleased matter theorem as an already instantiated adjoint-Majorana theorem.

## 2. Published ingredients that already apply

### The regulated adjoint measure

[Craig, Proposition 11.1](https://arxiv.org/html/2610.09093v1#S11.SS1) extends Theorem 4.1 to fixed representations of $SU(N_{\rm c})$ satisfying cubic anomaly cancellation and even multiplicities of half-integer isospins under the specified $SU(2)$ subgroup. The $SU(2)$ adjoint has isospin one; there are no half-integer summands and its cubic anomaly vanishes. The theorem therefore directly supplies a smooth, gauge-invariant, exponentially local **overlap** measure for this field content, with the stated admissibility bound and a constant phase per component. Its reconstruction also covers zero-mode sectors. Appendix A supplies local interpolation and derivative estimates. These general existence arguments need not be reconstructed in this project.

[Witten, §§2.2–2.3](https://arxiv.org/html/2611.05051v1#S2.SS2) supplies the background continuum-fermion amplitude, its anomaly criterion, component phases and zero-mode-saturated insertions. The real adjoint is anomaly-free; the project's positive orientation and zero component angles specify its chosen prescription. This is the external input directly used by [fermion_refinement.md](fermion_refinement.md). Gauge integration and uniform continuum estimates remain additional tasks.

The two prescriptions are distinct regulators. Craig's overlap theorem does not identify its measure with this repository's interpolated continuum determinant and Schur block. [Liu, arXiv:2611.16544, Theorems 1 and 6](https://arxiv.org/html/2611.16544v1), gives a relevant comparison for one $SU(5)$ generation on a fixed flat torus, prescribed smooth backgrounds with a uniform Dirac gap, and a specified local gauge counterterm. Those hypotheses do not cover the massless fluctuating adjoint measure, including its kernel strata. Its useful contribution is a demonstrated comparison method and an explicit statement of the conditions that such a transfer must control.

### What the released pure-YM interface accepts

The following are properties of the actual released declarations, not proposed restrictions on all possible future matter constructions. Original-source links are pinned to commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

| Declaration | Interface | Consequence for reuse |
|---|---|---|
| [`Construction.lean`, `constructed`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/Construction.lean) | Inputs include a gauge group, its simplicity, and a positive blocking penalty; the theorem constructs one Wilson family and common continuum objects. | Generality in the gauge group is not generality in matter representation, fermion multiplicity or gauge action. |
| [`ChallengeSpec.lean`, `WilsonRegularity`, `JointExistence`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/ChallengeSpec.lean) | The coupling divided by the logarithm of inverse mesh tends to a positive constant, uniformly in volume. Insertions are continuous, gauge invariant and supported on a fixed finite lattice stencil for each label. Infinite volume is extracted along refinements of requested sequences. | Exponentially local reconstructed insertions require a justified extension or a controlled finite-stencil approximation. The theorem is not a statement about every chosen bare trajectory. |
| [Committee `AcceptanceSpec.lean`, `LatticeAndScale`](https://github.com/yang-mills-group/YM/blob/main/submissions/openai-20261028/checks/AcceptanceSpec.lean) | Identifies the finite probability law with the independently specified Wilson product-Haar law. | Admissibility, the reconstructed gauge action and a dynamical Majorana weight change the input law; replacing it requires an extension or universality comparison. |
| [`ChallengeSpec.lean`, `Hierarchy.Reconstructed`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/ChallengeSpec.lean); [`PublicTheory.lean`, `LocalCommutativity`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/PublicTheory.lean) | Ordinary permutation symmetry of separated correlations and ordinary spacelike commutativity. | These interfaces describe bosonic observables. A gluino supercurrent is gauge invariant and fermionic: its hierarchy needs graded exchange/locality, or an equivalent fermionic source construction. A bosonic observable subtheory alone does not provide it. |

The committee's accepted operator content is built from invariant curvature polynomials and Maxwell-shell labels. Its translation Ward identity is not a supersymmetry Ward identity. Its separate bridge to an earlier OS formalization is stated for the selected centered trace field; this narrower bridge must not be mistaken for a separate verification of arbitrary fermionic sources. These distinctions are explicit in [`OperatorContent`, `TranslationWard`, `PhaseAndOS`](https://github.com/yang-mills-group/YM/blob/main/submissions/openai-20261028/checks/AcceptanceSpec.lean).

## 3. The precise matter-transfer interface to obtain

To replace the remaining general existence work with an external theorem, check these inputs and outputs in the released matter package when available:

1. **Field content:** $SU(2)$ with one adjoint Weyl, equivalently one Majorana gluino, with the chosen spin structure and topological phases. A result for a specified number of Dirac quarks in the fundamental representation cannot be specialized by merely halving its determinant exponent.
2. **Regulator:** the accepted gauge action, admissibility restriction, interpolated connection and fermion prescription; otherwise a quantitative comparison of their renormalized source integrals. Agreement of a free kernel or a smooth-background determinant is insufficient to identify full probability laws.
3. **Mass and zero modes:** a massless theory or a uniform mass-removal theorem, including the zero-mode-saturated numerators that may remain nonzero where the source-free weight vanishes.
4. **Sources and limits:** convergence and reconstruction for the required gauge-invariant bosonic and fermionic composite insertions, with their statistics, normalization, local contact subtractions, and the order of ultraviolet and volume limits specified.
5. **Renormalized trajectory:** the gluino's effect on the gauge coupling and the allowed mass/operator counterterms. The project's [one-loop computation](joint_one_loop.md) changes the gauge coefficient from $22/3$ to $6$ in its existing normalization. This is a necessary perturbative distinction, not a nonperturbative transfer theorem.

If these conditions hold, most of the generic constructive analysis can be inherited. The additional SUSY assertion is then the vanishing, in the resulting **normalized renormalized quantum correlations**, of the supercurrent Ward defect with its source variations and contact terms. An anomaly-free gauge measure supplies gauge invariance; it does not supply this identity. A finite classical Ward identity or a small unnormalized residual also does not supply the required quantum limit.

### The existing SUSY-restoration theorem also matters

This is pure $\mathcal N=1$ SYM: the only dynamical fields are the gauge field and one adjoint Majorana gluino. There is no additional scalar or independent scalar/Yukawa tuning problem. [Suzuki, arXiv:1202.2598, §§4–6](https://arxiv.org/abs/1202.2598), proves to all orders of renormalized perturbation theory that the chiral limit implies the supersymmetric limit, and excludes the potentially dangerous three-fermion breaking operator using the generalized BRS consistency condition. These arguments are already inherited in [the supercurrent-channel analysis](supercurrent_channels.md). They should not be repeated as a new discovery.

Their remaining nonperturbative interface is precise: the renormalized Ward insertion must admit the required local operator expansion, equations of motion must yield the prescribed contact terms, and the symmetry assumptions must survive the limit. The original based-plaquette regulator has a separately identified proper-rotation defect. The existence of some gauge–fermion continuum correlations does not itself prove these composite-operator and symmetry hypotheses. If an imported matter construction supplies them, the remaining SUSY proof can be much shorter than a new gauge-theory existence proof.

## 4. What the newer repository results contribute

The current quantum work must not be described as only a constant-mode calculation. The latest upstream notes treat all fundamental link variables with an exactly massless adjoint weight.

| Repository result | Reusable contribution to the transfer problem | Remaining distinction |
|---|---|---|
| [Massless partition bound](massless_partition_bound.md) | A positive lower bound for the full partition function and a size-uniform bound on mean gauge energy. | These control the actual nonconstant finite-cutoff probability, not yet its full continuum correlation hierarchy. |
| [Fermion refinement](fermion_refinement.md) | Uniform removal of the auxiliary heat cutoff in the gapped fermion factor, plus exact physical-source/block identities. | Auxiliary refinement holds the physical gauge spacing fixed. |
| [Gluino source mass endpoint](gluino_source_mass_endpoint.md) | Comparison of arbitrary fixed finite lists of smeared gluino insertions at positive and zero mass, including all sectors and saturated kernels, with an explicit mass trajectory. | The comparison is made at each cutoff; the note separately leaves convergence as the physical spacing changes. |
| [Gauge-spacing comparison](gauge_spacing.md) | Exact conditional Haar formulas and concrete support/density mismatches under coarse-link projection. | A bounded multiplicative reweighting of the original coarse massless density fails near its vacuum. A theorem requiring that hypothesis cannot be imported without changing the comparison. |
| [Supercurrent contact subtraction](supercurrent_contact_subtraction.md), [kernel tails](gluino_kernel_tails.md) | Local subtraction for a specified high-spectral supercurrent pairing, and signed low-mode information with exact tail control. | The specified pairing has an infinite sixth absolute moment at each sufficiently fine cutoff; stronger blanket inverse-moment assumptions cannot be imposed as a shortcut. The remaining signed low-spectrum limit needs its own estimate. |
| [Massless scalar inverse and spin curvature](local_color_direction.md#5-the-massless-scalar-inverse-and-the-endpoint-of-the-spin-curvature-operator) | The mean scalar inverse in torus units is bounded by $C_K/\sqrt{\log N}$; a polar decomposition gives a mean-square error for discarding the stated spin-curvature spectral range. | Four eigenvalues approach the singular endpoint. The physical Ward curvature rows have growing norms, so the estimate for bounded test rows does not establish their normalized Ward limit. |
| [Full weak-coupling integral](weak_coupling_measure.md) | At each fixed $N$, all links and flat holonomies are integrated, the leading massless partition coefficient is explicit, and the leading signed Ward contribution cancels in the stated flat charts. | The constants can depend on $N$; this fixed-size limit is not the physical logarithmic sequence $g^2=K/\log N$. |

These estimates are model-specific work at the boundary between an external construction and the SUSY observable. Their necessity should be checked against the actual matter theorem once released; they should not be advertised as a substitute for, or an independent repetition of, the entire YM existence proof.

## 5. Work allocation

Import the established local interpolation, anomaly-free regulated measure and background source prescriptions. Reuse the public RG, compactness and reconstruction components wherever their hypotheses match. Concentrate new analysis on a **matter/regulator transfer with the needed source hierarchy**, and then on **renormalized supersymmetry Ward errors**. If a released adjoint matter theorem supplies the former, the latter becomes the principal new obligation. The present public sources do not yet justify collapsing both obligations into the latter alone.
