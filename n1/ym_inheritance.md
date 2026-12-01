# What the Yang–Mills existence literature supplies to this project

**24 November update:** [the matter-transfer audit](ym_transfer_interfaces.md)
adds the broader announced gauge–fermion continuum construction and the direct
$SU(2)$ adjoint specialization of Craig's Proposition 11.1. The pure-YM
interface limitations below are limitations of that released package; they
must not be read as limitations of every announced matter construction.

**Source audit, 23 November 2026.** This note separates external results from the additional statements needed for this repository's four-dimensional $\mathcal N=1$ theory. It checks published theorem statements, original submissions and the Yang–Mills working group's assessment scope. It does not report an independent replay of the external Lean construction. No identification of a particular paper with a user's unspecified reference is assumed.

## 1. The actual external inputs in `n1`

| Source | Statement and hypotheses | Use here |
|---|---|---|
| Hernández–Jansen–Lüscher, *Locality properties of Neuberger's lattice Dirac operator* | Exponential locality of the overlap operator when the gauge field is sufficiently smooth at the cutoff scale. | The admissibility gap and overlap locality in [gauge_measure.md](gauge_measure.md); this is a background-operator result. [Primary paper](https://arxiv.org/abs/hep-lat/9808010) |
| Suzuki, *Real Representation in Chiral Gauge Theories on the Lattice* | For real gauge representations, a global fermion measure in each topological sector and a Majorana/Pfaffian description, including the absence of the corresponding global obstruction. | The real adjoint specialization in [gauge_measure.md](gauge_measure.md). This theorem concerns the regulated fermion measure. [Primary paper, §§2–3, 5](https://arxiv.org/abs/hep-lat/0009036) |

### Craig

[Craig, arXiv:2610.09093v1, Theorem 4.1](https://arxiv.org/html/2610.09093v1#S4.SS5) concerns the overlap operator for $SU(5)$ with $\mathbf{10}\oplus\bar{\mathbf5}$ on a four-dimensional periodic lattice. For sufficiently small admissibility threshold, it constructs a smooth gauge-covariant current with divergence equation, integrability around every admissible loop, and exponential locality at every fixed derivative order. The threshold and locality rate are volume independent. The resulting gauge-invariant measure retains one constant phase per component.

The input used by [blocked_gluino.md](blocked_gluino.md) is principally [Appendix A](https://arxiv.org/html/2610.09093v1#A1): local smooth reconstruction of admissible links with controlled curvature. The repository applies it to the real block $\operatorname{diag}(\operatorname{Ad}U,\mathbf1_2)$ and supplies its own adjoint restriction and Schur-complement argument.

[Appendix F](https://arxiv.org/html/2610.09093v1#A6) distinguishes auxiliary refinement, the continuum limit on a compact smooth family of fixed backgrounds, and polynomial approximation at fixed lattice cutoff. Gauge integration of the last comparison keeps the gauge weight and insertions fixed; normalized convergence additionally assumes a nonzero fixed-cutoff partition function. Those statements do not establish a fluctuating-gauge-field quantum continuum limit.

### Witten

[Witten, arXiv:2611.05051v1, §§1–3](https://arxiv.org/html/2611.05051v1) couples continuum chiral fermions to interpolated lattice gauge fields. The framework applies to anomaly-free representations, including global anomaly cancellation, with general compact gauge groups and compact spin manifolds; the exposition concentrates on four dimensions and explains extensions to other dimensions. The eta-invariant phase and gluing rule make the background fermion amplitude well defined.

[Section 4](https://arxiv.org/html/2611.05051v1#S4) describes computation in principle at finite volume and positive lattice spacing. In [§1.2](https://arxiv.org/html/2611.05051v1#S1.SS2), irrelevance of the admissibility restriction in the quantum continuum limit is an expectation motivated by asymptotic freedom. Section 3 also identifies quantum tuning of anisotropic couplings. The paper does not prove convergence of an interacting gauge-plus-fermion continuum hierarchy.

The repository uses the closed-five-manifold anomaly criterion and evaluates it for the real adjoint representation in [gauge_measure.md](gauge_measure.md). Its gauge quantum master equation and its SUSY quantum master equation are different claims.

## 2. The October 2026 pure Yang–Mills construction

There is a relevant recent result beyond the older regularization literature. The [Yang–Mills working group's official repository](https://github.com/yang-mills-group/YM) records its **10 November 2026 assessment of OpenAI's 28 October submission**. The group's stated judgment is that the submission constructs a Wightman quantum field theory as a scaling limit of four-dimensional Wilson lattice gauge theory for every simple compact gauge group. Its statement explicitly excludes uniqueness of the infinite-volume limit and a mass gap. As checked on the date of this audit, the November 4 OpenAI and November 15 Alpöge–Sussman submissions are listed as work in progress. The group's institutional provenance is linked by [KITP](https://www.kitp.ucsb.edu/statement-by-the-yangmills-working-group).

The [original submitted sources](https://github.com/yang-mills-group/OpenAI-YM-20261028) and the group's added checks are separately identified. This is a released formal construction with a dated committee assessment; this note does not replace either with an assertion of independently completed peer review or a local kernel replay.

### What the formal target quantifies over

[PublicTheory.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/main/PublicTheory.lean) defines a closed matrix subgroup of a unitary group and its actual one-parameter Lie algebra; `IsSimple` includes noncommutativity and real Lie-algebra simplicity. [ChallengeSpec.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/main/ChallengeSpec.lean), `JointExistence`, first chooses a Wilson family. For every strictly increasing volume sequence, it then provides an extracted subsequence and a hierarchy satisfying the stated properties. [Solution.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/main/Solution.lean) is the named proof entry point.

[PublicWilson.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/main/PublicWilson.lean) specifies normalized exponential Wilson plaquette weights with product Haar measure. Its finite-lattice law contains no gluino Pfaffian and no four-gluino contact term. It is not the repository's admissible filtered compact-link action.

### Continuum conclusions and their boundaries

The [submission's statement of results](https://github.com/yang-mills-group/OpenAI-YM-20261028#the-public-challenge) includes the full mesh limit for separated test-function moments at its specified fixed volumes, followed by extracted large-volume convergence. It supplies phase-selected Wightman reconstruction, a common separated operator-product expansion, and a short-distance stress-trace test excluding the specified finite Wick profiles. The translation-invariant vacuum is unique within each selected phase; this does not make the thermodynamic limit or phase selection unique. Its contact construction supplies a distributional extension for its chosen prescription, without claiming uniqueness among prescriptions or raw cutoff convergence at collision diagonals.

The [committee's check-scope document](https://github.com/yang-mills-group/YM/blob/main/submissions/openai-20261028/docs/checks.md) adds useful precision:

- The combined theorem uses one common family and hierarchy for its clauses.
- The independent Osterwalder–Schrader bridge concerns the selected centered stress-trace scalar family, not a separately specified all-field interface.
- Stress-tensor normalization, registered operator content and leading short-distance behavior are checked in the stated interfaces.
- The positive lattice probe is not a proof of a nonzero intrinsic continuum reference mass. The package does not assert confinement or all-orders perturbative matching.

These qualifications describe the documented theorem; they do not turn its quantum continuum claim into a finite-cutoff statement. Conversely, a short classical Ward calculation cannot reproduce the continuum construction simply by citing this package.

## 3. Why the pure-gauge theorem does not automatically imply SYM existence

The following is a dependency analysis of the two models, using the laws specified above and the repository's own [scope statement](../README.md), rather than an additional claim made by the external authors.

| Required bridge | What changes in this repository | What has to be established before importing a continuum conclusion |
|---|---|---|
| Gauge probability law | A fundamental-plaquette admissibility domain and a reconstructed or filtered gauge action replace the unrestricted Wilson law. | Convergence for this law, or a universality theorem comparing its renormalized observables with an already constructed continuum theory. Matching the free Hessian or a finite Taylor jet does not identify probability laws. |
| Dynamical matter | Integrating the adjoint gluino changes the gauge weight by a configuration-dependent Pfaffian in the quadratic-fermion model. The corrected quartic construction also contains a four-gluino interaction. | Uniform estimates for the coupled gauge–fermion integrals and composite insertions, including their normalization and their renormalization trajectory. Pure-gauge estimates need a proved extension to this changed integrand. |
| Supersymmetry | Classical Ward identities constrain action coefficients. The quantum identity also contains the transformation Jacobian, the measure and renormalized operator insertions. | The relevant quantum master equation or controlled normalized Ward violations after removing the cutoff. Gauge anomaly cancellation alone does not establish this identity. |
| Reconstruction | A coefficientwise local action or a finite-volume integral does not itself provide continuum correlation distributions. | Convergence and consistency of the intended full observable hierarchy, followed by the positivity/reconstruction properties required for the physical theory. |
| Infrared limit | Finite-volume normalization and constant-mode integration are established for their stated regulators. | Uniform control along an explicitly specified volume and cutoff limit; the pure-gauge phase decomposition does not already classify the matter-coupled theory's phases. |

There is already an exact perturbative check that the matter extension changes the ultraviolet trajectory. In the conventions and heat-operator weights of [joint_one_loop.md, §2](joint_one_loop.md#2-the-logarithmic-coefficient-on-a-curved-background), gauge plus ghost and gauge plus ghost plus adjoint Majorana respectively give

$$
\frac12\left(-\frac53\right)-\frac1{12}
=-\frac56-\frac1{12}=-\frac{11}{12},
$$

$$
\frac12\left(-\frac53\right)-\frac1{12}
-\frac14\left(-\frac23\right)
=-\frac56-\frac1{12}+\frac16=-\frac34.
$$

Using the same adjoint trace $\operatorname{tr}_{\rm ad}(\operatorname{ad}T_i\,\operatorname{ad}T_j)=-2\delta_{ij}$ and the same classical coefficient $1/(4g^2)$, the multipliers of $(4\pi)^{-2}\log(\Lambda_{\rm UV}^2/\mu_{\rm R}^2)$ in the counterterm for $1/g^2$ are

$$
4(-2)\left(-\frac{11}{12}\right)=\frac{22}{3},
\qquad
4(-2)\left(-\frac34\right)=6,
\qquad
6-\frac{22}{3}=-\frac43.
$$

Thus the gluino contributes to the marginal logarithmic gauge counterterm. Treating its determinant as a uniformly negligible irrelevant modification would contradict this coefficient. These coefficients are those of the repository's background-field computation; this comparison does not attribute an additional perturbative-matching theorem to the October submission. It is a necessary perturbative distinction, not a nonperturbative transfer theorem or a proof of a continuum limit.

The current [finite-range bounds](finite_range_error_bounds.md) and [stationarity-residual control](stationary_residual_control.md) can certify finite candidates and specified classical residuals. Their quantum use requires bounds on the normalized insertions appearing in the Ward identities. A bound for smooth test fields cannot be inserted into a fluctuating-field functional integral without establishing the required integrability uniformly along the limiting sequence.

Likewise, [joint_bv.md](joint_bv.md) proves a local classical master action near the vacuum for its joint block. [quartic_completion.md](quartic_completion.md) completes the fixed compact-link quadratic and cubic data through degree four by changing the quartic interaction. Neither result claims the uniform quantum estimates in this table. The real adjoint representation simplifies the fermion-measure obstruction; it does not remove the coupled continuum-limit problem.

## 4. Historical and other constructive results: retain their hypotheses

These works help locate the analytic work that a continuum construction requires. They are not additional unmentioned hypotheses silently discharged by `n1`.

| Primary source | Verified scope |
|---|---|
| Bałaban, *Large field renormalization II*, CMP **122**, 355–392 (1989), [publisher](https://doi.org/10.1007/BF01238433), [paper copy, pp. 355–356](https://scispace.com/pdf/large-field-renormalization-ii-localization-exponentiation-h8b7ih93xo.pdf) | Four-dimensional pure-gauge ultraviolet stability. Theorem 1 assumes that all effective couplings remain in a sufficiently small positive interval. The introduction says the proof invoked to remove that assumption had not been published at the paper's date. It reserves loop-observable analysis and matter interactions for further work. This audit makes no claim that no later proof exists. |
| Chatterjee, [*The leading term of the Yang–Mills free energy*](https://arxiv.org/abs/1602.01222v6) | A leading free-energy formula for three-dimensional $U(N)$ lattice theory as spacing tends to zero, and a four-dimensional weak-coupling result. A free-energy asymptotic alone is not a continuum hierarchy construction. |
| Chatterjee, [*A probabilistic mechanism for quark confinement*](https://arxiv.org/abs/2006.16229v5) | A lattice theorem deriving confinement from unbroken center symmetry, with exponential correlation decay under arbitrary boundary conditions as a sufficient condition when the center is nontrivial. The condition must be proved for the proposed theory. |
| Chatterjee, [*A scaling limit of $SU(2)$ lattice Yang–Mills–Higgs theory*](https://arxiv.org/abs/2401.10507v4), PMP **7** (2026), 339–381 | In dimensions at least two, a special simultaneous weak-coupling/Higgs-length/mesh scaling yields a massive Gaussian field after gauge fixing. The model contains a fundamental Higgs field. This is a different limit from interacting adjoint SYM. |
| Chandra–Chevyrev–Hairer–Shen, [*Stochastic quantisation of Yang–Mills–Higgs in 3D*](https://arxiv.org/abs/2201.03487v2), Invent. Math. **237** (2024), 541–696 | A distributional state space and gauge-covariant renormalized stochastic evolution, defining a Markov process on gauge orbits up to possible finite-time blow-up. Its dimension and dynamical statement must be retained. |
| Chevyrev–Shen, [*Invariant measure and universality of the 2D Yang–Mills Langevin dynamic*](https://arxiv.org/abs/2302.12160v3), CPAM (2026) | For the trivial bundle over a two-dimensional torus and connected compact structure group, invariance of the Yang–Mills measure and universality including Wilson, Villain and Manton approximations. This is an actual universality theorem in its stated dimension and setting. |

[Chatterjee's 2018 survey](https://arxiv.org/abs/1803.01950) is useful historical context. Its then-open-problem statement cannot determine the status of the separately released October–November 2026 construction. The present audit therefore records the new primary assessment directly while keeping its pure-gauge scope separate from the outstanding SYM bridges.
