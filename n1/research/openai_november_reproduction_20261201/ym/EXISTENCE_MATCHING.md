# November Wilson YM: portable existence and Matching interface

**Exact originals:** [October](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464), [November](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317). The group received the October construction on Oct 27; the archive carries Oct 28. Separate the [human-approved October assessment](https://github.com/yang-mills-group/YM/blob/main/docs/assessment-1.pdf) and [November formal checks and review](https://github.com/yang-mills-group/submissions/blob/923ac56b962c3981c9068f0b47ef47eb6ae3e9d7/reviews/openai-20261104/README.md).

## Existence theorem and native proof

October ChallengeSpec.lean JointExistence: one Wilson family C per gauge group, WilsonRegularity, then for each strict volume request p a strict subsequence and a single hierarchy supporting smeared convergence, reconstruction, OPE and nontrivial trace law. November Existence.lean (blob 021fb2cd40c8f045fd6eff053f0f7b3a738e22ba) refines the interface without asserting unique infinite volume:

1. Fix one Wilson.Construction with microscopic family and one selector, and the Maxwell reference.
2. Supply WilsonTrajectory and choose WilsonData (lattice inserts) and PeriodPointTable **before every request**. FixedPointReturns is a property of this common table.
3. For every strict volume schedule p, the selected run.refine p returns one hierarchy with smeared and separated pointwise convergence (uniform on separated compact sets), reconstruction, field-space tables, vacuum sectors and adjoint/phase laws, OPE and coefficient laws, sharp finite-tree power-law fusion, stress Ward laws, nonfree trace and all-radii Maxwell UV limit.

The Existence Solution.lean (e3e69fed34e47cd3221d4a44ede46ad4c5051625) actually takes fundedRun -> constructionRun -> fromFunded -> nativeReturns, then selects FinalWilsonData before schedules. At each request, broad.refine supplies the hierarchy and analytic receipts. Core.of_receipts feeds OPE and trace; FixedFields.sampledEstimates -> AllRadii.extendFrame -> AllRadii.maxwellLimit gives UV on the same hierarchy. Those are proved analytic services the port would have to replace, not assumptions granted by renaming the record.

## The distinct Matching route and same-run inclusion

PerturbativeMatching.lean (18db3e23694d465fb3ee4384469426feedf1bb5b) fixes one independent perturbative reference plus common microscopic WilsonData and kernels before schedules. In addition to trajectory and fixed-period returns it requires AdmissibleLattice and SmoothMeshLimit. NativeLattice.lean (50f8b3d422fe64d597a53b8e9d4141bbea02a720) requires a genuine native Family.Makes, including the original graded raw coordinate widths and in-order lattice tokens, not a data-dependent relabeling.

Matching Solution.lean points to publishedRun and matchedRun. WilsonProof/Construction.lean (ee1c2c1b5e60e2e752805ec9bc0d0c00a89f5ed1) uses publicPick on each strict request, then physicalHierarchy, localLaws, scalingOnPick and calibratedFrame. It obtains correlations from graphEstimates/correlationInFrame and OPE from WilsonFlashScoredOrdinaryEstimates.estimates with AppointedFlashNumerator.allJets, plus an explicit equality of the two elected OPE tables. They use the same calibration and measurement rather than independent fits. Correlations has separated, smeared and stress branches. OPE has distinct quantifiers for finite output cutoff and perturbative order and tests the complete cutoff output through bounded linear functionals.

**MatchedRun.realizes** projects this very matching witness, with the same family and every selected volume refinement, to continuum existence. No identity with the separately constructed Existence comparator witness is asserted or needed. The matching estimates are asymptotic for every fixed finite perturbation order, not convergence of the formal series. Neither comparator asserts a mass gap, contact-term matching, or a unique limit.

The group's November evidence reports both supplied comparator passes with standard axioms, and its separate October A1–A8 port. These recorded macOS development runs are not a fresh Linux/Landrun or optional second-kernel run. Physical identification with conventional all-order YM still calls for human review of the reference graph/flow, subtraction and operator definitions. Reports that the finite ghost equality remains open are stale: the [November 13 independent finite ghost benchmark passed Lean and Comparator](https://github.com/yang-mills-group/submissions/blob/923ac56b962c3981c9068f0b47ef47eb6ae3e9d7/reviews/openai-20261104/docs/matching/ghost-finite-check.md).

## Independent finite ghost-loop core replay

With D=4−2ε, positive p², and the submitted overall ghost loop minus sign, Feynman parameterize the conventional numerator k_i(k+p)_j. The shift leaves l_i l_j−x(1−x)p_i p_j plus odd terms. Set Δ=x(1−x)p². The Schwinger Gaussian integral gives δ_ij Γ(ε−1)Δ^(1−ε)/2 for the l_i l_j term and Γ(ε)Δ^(−ε) for the scalar denominator, with the common (4π)^(−D/2) factor. This is first valid at fixed x in (0,1) and 0<D<2 for both, then continued meromorphically. Gamma recursion converts the closed-loop minus to the common positive displayed coefficients. In the MS-bar measure, after suppressing the common C_A δ^ab/(16π²), the answer is
\[
 e^{\gamma\varepsilon}\Gamma(\varepsilon)(\bar\mu^2/p^2)^\varepsilon
 \left[\int_0^1 (x(1-x))^{1-\varepsilon}\,dx\right]
 \left[\delta_{ij}p^2/(2(1-\varepsilon))+p_i p_j\right].
\]
The parameter integral is \(1/6+5\varepsilon/18+O(\varepsilon^2)\) because the log moment is \(-5/18\); \(e^{\gamma\varepsilon}\Gamma(\varepsilon)=1/\varepsilon+O(\varepsilon)\). The pure-pole coefficients are \(1/12,1/6\), multiplying respectively \(\delta_{ij}p^2,p_i p_j\); their finite constants beside the common logarithm are \(8/3,5/3\). Keeping the regulator-dependent \(1/(1-\varepsilon)\) is indispensable: dropping it loses one unit in the first finite constant. The exact script checks all moments and coefficients. This is an independent conventional calculation, distinct from the group's stronger Lean result identifying the **actual submitted** Outlook finite reader with the formula.

## Portable B08/Wilson–Majorana seam

Use one native Wilson–Majorana microscopic family with full physical transfer, compact Gauss projection, actual Pfaffian and original ordered insertions. Before any volume schedule, prove trajectory with actual mass/coupling tuning and common fixed-period returns. Build renormalized insertion labels and separated compact estimates in that one family, then select cofinal refinements and attach reconstruction, physical field tables and SUSY Ward laws on a common hierarchy. The Ward pass must use the actual normalized defect and current margin; an independent perturbative reference may be attached later but cannot replace these. Pure funding/transport and source-dictionary theorems are not automatic on the signed Majorana law. In particular, importing pure YM geometric measure estimates without the necessary signed analogue would bypass the current B08 obstruction. This is an interface, not a rubric increment.

Local boundary: selected endpoints and analytic-route declarations read at source pins; exact finite ghost replay performed. The workspace had no lean/lake/elan, direct codeload timed out, and its mapping limit is 65530 versus the 262144 stock recommendation. No local Lean/Comparator pass is claimed.
