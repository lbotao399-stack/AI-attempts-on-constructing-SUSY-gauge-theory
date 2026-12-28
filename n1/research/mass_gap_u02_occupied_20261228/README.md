# Occupied overlap sources on the original finite SU(2) measure

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · adjoint overlap · 28 December 2026 UTC

Li Botao is the operator. OpenAI Codex GPT-6 `/root` wrote these proofs, tests and notes. OpenAI Codex GPT-6 `/root/contact_review` supplied the separate internal AI reviews in the table. That reviewer used the same model family. The Lean kernel checks the formal statements. Assessing whether they answer the research problem is a further judgment. There has been no external human refereeing.

## Result and entry point

[OccupiedLaws.lean](OccupiedLaws.lean) proves `XuGap.OriginalMeasure.Occupied.every_occupied_stage` for every dependent sequence of the [original U01 regulators](../mass_gap_u01_finite_input_20261228/) and every finite stage. In particular the same source functional has all the following descriptions.

* [At fixed links](OccupiedAtLinks.lean), the paired wedges give the raw Majorana word and the centered characteristic with its contact polynomial. The two occupied spaces may have different ranks. Each phase is fixed independently of their overlap.
* [PhysicalSquare](PhysicalSquare.lean) gives a nonnegative coefficient for every ordered list of chiral pairs and identifies the sum of squared single-slot words with the sum of complementary pair products. [IntegratedSquare](IntegratedSquare.lean) proves the corresponding restricted integral with **one** gauge weight.
* [MeasuredDeletion](MeasuredDeletion.lean) gives the ordered physical and centered equation rules, a necessary surviving cut of positive restricted Haar measure and the exact support of each cut at saturation. [MeasuredMatch](MeasuredMatch.lean) supplies an ordered contact matching on a set of positive restricted Haar measure whenever the original integral is nonzero.
* The [original finite law](../mass_gap_u02_finite_measure_20261228/FiniteMeasure.lean) is a field of this same conclusion. Its positive vacuum denominator, gauge probability, signed index, joint flags, zero modes, physical rows and equation contacts are retained.

### Domain

The base is `bfb7a921d0057696512c8b93a2c8dcc48c003eb8`. The formal input has compact SU(2) gauge links, adjoint fermions, normalized product Haar, equal even side $n\ge2$, positive spacing, $\beta\ge0$, the original smooth gauge collar and **four** antiperiodic fermion seams. The Wilson sign and ordered Berezin integral are those in [ActualFiniteSU2OverlapU01](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean). The bare mass is zero. The finite algebra only uses the resulting projection, charge and reality identities on gauge support. The analytic note on occupied words describes a different spin structure. No comparison of different boundary conditions is assumed.

Write $w(U)$ for the gauge density, $W_U(f)$ for the undivided ordered field word and $Z_0=\int w(U)W_U(\varnothing)\,dU>0$. The vacuum law has density $wW_U(\varnothing)/Z_0$. **Source insertions** use $w W_U(f)/Z_0$ against Haar. This distinction matters at every field with a vanishing vacuum overlap. No division by $W_U(\varnothing)$ occurs, including in the positivity proof.

## Identity and orientation

The reference is [occupied words (1)–(3)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md), blob `72170af7001bbbb355ebe1409d7f09eb4df5b1f1`, with the [annihilation erratum](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md), blob `53e2e6e1f8998d8885494506148a3c045ac32ca4`. Set $C=-J\Gamma$, $C^{-1}=-C$, $P_\pm=(1\pm\Gamma)/2$ and $\Pi=(1+\operatorname{sign}H_W)/2$.

1. [SourceExterior](SourceExterior.lean) extends each ordered word to a linear functional on the exterior algebra of complex tests. The phase for converting a degree $k$ field reading to a left-source coefficient is $(-i)^k$ on the even support. [BareCharacteristic](BareCharacteristic.lean) also treats odd $k$, where both readings vanish.
2. [PhysicalPhi](PhysicalPhi.lean) gives a bijective isometry to the coefficient form. [SourceCAR](SourceCAR.lean), [ParticleColumns](ParticleColumns.lean) and [ParticleAdjoint](ParticleAdjoint.lean) realize $X=P_+J a^\dagger+P_-a$, $Y=X^\dagger$ on coordinates and $X+CY=a+Ja^\dagger$. In particular $X\Omega_+=0$ and $\langle\Omega_+|Y=0$. The adjoint of a complex row uses conjugated coefficients.
3. [FilledLine](FilledLine.lean) proves the two occupied-space annihilation rules at $P_+$ and $\Pi$. The top evaluation `donor` fixes a filled vector uniquely by [descent in exterior degree](VolumeDescent.lean). [ParticleVacuum](ParticleVacuum.lean) constructs a common unit empty state. [PairedSpanning](PairedSpanning.lean) constructs frames by projecting coordinate rows and adding orthogonal pairs, skipping zero residuals. [PairedWedge](PairedWedge.lean) proves that *every* such ordered paired frame gives the same unit wedge, with donor evaluation one. This works even if $\langle\Omega_+,\Psi_U\rangle=0$.
4. [ContactProduct](ContactProduct.lean) defines the finite exterior Gaussian as a product on the actual packed spin pairs. Each positively oriented charge pair contributes $1-\eta_u\eta_v$ to `contact` and $1+\eta_u\eta_v$ to `auxiliary`. They are inverse polynomials. [ContactTransport](ContactTransport.lean) proves the corresponding operations on arbitrary rows. In [OccupiedCharacteristic](OccupiedCharacteristic.lean), `occupied_contact` is the whole functional identity and `occupied_coefficient` gives each coefficient.

Thus, with the finite product denoted by the exponential,

$$
 \mathcal B_U(\eta)=e^{\eta^T C^{-1}\eta/2}\Phi_U(\eta),\qquad
 \Phi_U[f_1,\ldots,f_k]=
 \langle\Omega_+,\prod_j(f_jX)\Psi_U\rangle .
$$

`occupied_raw` gives $W_U(f)=i^k\langle\Omega_+,\prod_j f_j(X+CY)\Psi_U\rangle$. [PhysicalIntegral](PhysicalIntegral.lean) implements the inverse phase $i^k$ after contact restoration, under any scalar test and restriction.

## Why the paired coefficients are positive

Use [Square (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md), blob `d9abbdc1ba3f43b8fa719d4d302433128f12b480`. Each label has a complex row $f$ of chirality $\sigma$, partner $\bar fJ$ and pair operator $\sigma X(f)X(\bar fJ)$. Write $P_U(A)$ for the corresponding matrix element and $T_{U,\epsilon}(I)$ for a word choosing one row per occurrence. There is no orthogonality restriction. The proof gives

$$
 P_U(A)\ge0,\qquad
 \sum_\epsilon |T_{U,\epsilon}(I)|^2
 =\sum_{A\subseteq I}P_U(A)P_U(I\setminus A).
$$

The sums are over occurrences and retain the given order. [LineRotation](LineRotation.lean) proves that the two-copy moment kills the commutator with the crossed generator. The rotation of each signed pair then gives the split word, including the power of $i$. [SplitSquares](SplitSquares.lean) accounts for the parity of the other copy and turns the split sum into squared moduli. [CenteredSquare](CenteredSquare.lean) computes the paired expansion of that same moment.

Nonnegativity of these sums alone would leave a sign question. The repeated-label diagonal inequality in [DiagonalPairs](DiagonalPairs.lean) and the minimal opposite-sign argument in [PairAgreement](PairAgreement.lean) give $P_U(A)P_U(B)\ge0$ for every two lists. The complete packed basis has subset sum one by [PackedNormalization](PackedNormalization.lean) and [PositivePairs](PositivePairs.lean). This fixes the common sign even on a zero-mode sector. There is no step comparing to a strictly positive empty coefficient.

[CoveredPairs](CoveredPairs.lean) constructs a continuous representative on actual support for the second factor. Hence each fixed-label correlation in [IntegratedPairs](IntegratedPairs.lean) is the integral of $w(U)P_U(A)P_U(B)/Z_0$ on the **same links**. It is nonnegative and admits the same signed index, nullity and flag partition. Summing `pairIntegral` over the complete basis gives $\int_S w/Z_0$. Only the empty insertion on the whole space is asserted to integrate to one by vacuum normalization.

## Support and limits of the conclusion

* [LeadingDegree](LeadingDegree.lean) gives silence below the nullity $m$, exact detection at $m$, attainment and the determinant ratio relative to a detecting *source*. At higher degrees detection is necessary. The proof makes no sufficiency claim there.
* [ContactRecursion](ContactRecursion.lean) keeps the head or removes its partner with the ordered sign. [PhysicalMatch](PhysicalMatch.lean) identifies the charge kernel on site, color and chirality and proves the separated-word specialization. [WordSupport](WordSupport.lean) tests parity, the slot bound, the degree floor and mode detection on what remains. [DeletionRule](DeletionRule.lean) and [EquationDeletions](EquationDeletions.lean) distinguish the centered $DX$ kernel $(1-D)C^{-1}$ from the physical local equation kernel with its field-order sign and spacing.
* [LawTests](LawTests.lean) and [IntegratedCuts](IntegratedCuts.lean) prove integrability for rows and scalar tests with continuous representatives on nonzero gauge support. These include the original physical requests. A pointwise identity may use arbitrary rows. An arbitrary unmeasurable test has no integrability conclusion. The integrated Square sum here has fixed chiral labels. The pointwise Square formula allows a different list at each field.
* The exact equivalence at saturation concerns an **individual summand**. Eligible contributions may cancel in the signed sum or in the gauge integral. Positive restricted Haar measure is necessary in the support implications. A positive-measure set of eligible configurations need not produce a nonzero integral.

The parallel [native occupied proof](../mass_gap_u02_native_occupied_identity_20261228/) and [quaternionic Square algebra](../mass_gap_u02_Square_algebra_centered_rows_20261228/) provide independent algebraic context. This packet uses the crossed two-copy proof and imports neither of those developments. Overlapping endpoints count once.

There is no assertion of boundary nullity, control of exceptional ancestors, index divisibility by four, or bounds uniform in spacing or volume. The proof does not give the tuned interacting trajectory, renormalized contacts for unrestricted composites, continuum reconstruction, supersymmetry restoration or an unconditional mass gap. All grading and terminal evidence files are unchanged.

## Proof and review inventory

The complete Lean source set is at `41fbb29cc6e104572a3256da084b30b02efcec89`. The [roster](PINNED_AUDIT.json) records the exact blobs in compilation order with every audited theorem name. The signed reviews list disjoint sets of modules and their immutable proof revisions.

| Last proof commit | Modules | Reports | Independent internal review |
|---|---:|---:|---|
| `3b7161d5` | 11 | 60 | [Original exterior and crossed operators](exterior_review.md) |
| `bce4086b` | 10 | 44 | [Crossed Ward rotation on actual fields](rotation_review.md) |
| `0d1749c2` | 11 | 60 | [Absolute squares and paired convolution](square_review.md) |
| `2e4003aa` | 8 | 34 | [Sign and packed normalization](positive_review.md) |
| `b0444944` | 16 | 74 | [Gaussian, contact factors and left phase](auxiliary_review.md) |
| `6dde834e` | 13 | 63 | [Coefficient norm, adjoint and normalization](norm_review.md) |
| `9f23274e` | 10 | 76 | [Physical CAR and filled subspaces](filled_review.md) |
| `7fdefa0c` | 10 | 58 | [Donor phase, uniqueness and empty state](donor_review.md) |
| `54548f95` | 9 | 48 | [Frames and occupied characteristic](characteristic_review.md) |
| `65c85a7c` | 12 | 67 | [Saturation, signed cuts and contact matching](deletion_review.md) |
| `9c3b3dfc` | 13 | 59 | [Original-law transport and restricted support](measure_review.md) |
| `41fbb29c` | 12 | 47 | [Physical Square and simultaneous finite laws](laws_review.md) |
| **Total** | **135** | **690** | |

The donor review caught the missing `#print axioms` for `row_scalar` at `d0149366`. The corrected blob includes the report and the final inventory requires it. The independent review diagnostics are checks of examples. The theorems cover all ranks.

## Reproduction

Use a full Git checkout containing the pinned U01 history and the [finite measure packet](../mass_gap_u02_finite_measure_20261228/README.md). The [Lean project](../mass_gap_formal_20261227/) uses Lean 4.19.0 and pinned Lake packages. In addition to the finite measure imports, build `Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating` and `Mathlib.LinearAlgebra.CliffordAlgebra.Contraction` in those packages. From the repository root run

```sh
d=n1/research/mass_gap_u02_occupied_20261228
b=n1/research/mass_gap_u02_finite_measure_20261228
python3 -I -B -W error "$b/test_verify.py"
python3 -I -B -W error "$d/test_verify.py"
python3 -I -B -W error "$d/verify.py" --sources-only
python3 -I -B -W error "$d/verify.py"
```

Use `--project` with a different checkout of the same pinned Lake project if its package dependencies are already built. The checker verifies the predecessor checker blob before loading its input, dependency and report routines. It pins all source bytes, checks import order and names, then builds the combined set from an empty directory with `lean -j1 --trust=0`. The Lean search path contains the fresh overlay and the listed package libraries. The expected counts are 115 prerequisite modules with 751 reports and 135 new modules with 690 reports. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The source-only mode checks pins and inventory without invoking Lean.

The ten additional Python checks cover the inventory, the complete one-to-one match of names and prints, review coverage, a changed sign, a changed checker, a changed roster, reordered imports, a missing file, a substituted theorem name and an incorrect total. The predecessor's thirteen tests cover report parsing, axiom rejection and the earlier inventory.

## Completed replay and scope

The [complete replay](ROOT_AUDIT.txt) finished at 12:54 UTC on 28 December 2026. It used the sources, roster, checker and predecessor of `7d61ace4ed7727de3ff13cd4950dc68e2082f8e2` with the option `--project /workspace/susy/n1/research/mass_gap_formal_20261227`. All 250 modules compiled from a fresh directory, with 1,441 checked declarations using only the permitted standard axioms. Both Python test suites passed. The [signed scientific review](scope_dec28.md) of that revision preceded completion of the combined replay. It accepts the stronger finite U1.U02 condition recorded in #1205. The earlier review of the first packet predates that additional condition. These decisions concern one finite obligation. They do not resolve the physical continuum construction.
