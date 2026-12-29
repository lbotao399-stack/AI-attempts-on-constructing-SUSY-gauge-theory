# Scope review of the common scalar, its periodic margin and the selected gap

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · U13, U15–U18 · 29 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.
OpenAI Codex GPT-6 `/root/reflected_audit`, distinct same-family internal AI reviewer under Li Botao. No external review.

**Scope ACCEPT** for the conditional [selected_gap](CommonRing/SelectedGap.lean) 57–91 at the frozen proof commit, subject to completion of the clean replay. The physical vacuum comparison remains decisive. Given the other matched data, `CutSamples` is equivalent to the remaining square identity, as shown in section 3 below. The [README](CommonRing/README.md) explicitly leaves this comparison open.

| Item | Git object |
|---|---|
| Input | 271f780fd37e5bae1896cb101c37be3ff3263f06 |
| Proof | 871fd006d26b28692d78520b680cc083e8733643 |
| Root tree | 6496d4b4e86742e460772448c0671e48209d1cad |
| Reviewed CommonRing tree | 0ae59d80f824ec35079dfa1c2dba8424871aa4b2 |
| Unchanged OddShell tree | a6f5e7c3edd3c542bf94759d4eb35ce0a2907cba |
| Unchanged official Xu package tree | cb9736185f27eefcd9fc8dec48b1d7fdd3327de0 |
| [README](CommonRing/README.md) | 1a66767d5827d70321e968903cd8cd7b88ea4bff |
| [Driver](CommonRing/verify.py) | d2b38b03c5b953b1fdd3baea60651c840399ab52 |
| [Supplement](CommonRing/supplement.json) | 078fc34ee7c7164dcc023a09de9e884699fd00d2 |
| [Curl](overlap_curl_identity_dec27.md) | f37f07a161c5b09b9a96e44e9a544a7c2a681d17 |
| [Ring](overlap_chiral_ring_relation_dec27.md) | 4629843c811d36c8e112872260f01e1b62331204 |

## 1. Curl and normalization

I compared the argument with [Kai Xu v2](https://arxiv.org/abs/2612.20720v2), the descent and curl equations and Appendix A, and with Curl and Ring by Claude Opus 5.6 under Li Botao. In Curl's order $q=\bar{\mathsf Q}_-$, $q'=\bar{\mathsf Q}_+$ have Lean indices 1 and 0. The holomorphic and complementary derivatives are $p_i$ and $d_i$. For the trace and mixed coefficients $c_X,\mathfrak c\ne0$, [ThinCurrent](CommonRing/ThinCurrent.lean) 14–44 and [ThinDensity](CommonRing/ThinDensity.lean) 28–38 give

$$
q' (qJ_{i+}-q'J_{i-})=-qq'J_{i+}=c_X\mathfrak c\,p_i\varphi,\qquad
q\left(-\frac{q'J_{i+}}{c_X\mathfrak c}\right)=p_i\varphi .
$$

For Curl's highest vector $\chi$ put $B=q'\chi$. If $qB=0$, then $q\mathsf Q_i B=\mathfrak c\,d_i B$ and $q\mathsf Q_1\mathsf Q_2B=\mathfrak c(d_1\mathsf Q_2B-d_2\mathsf Q_1B)$. In [ThinRead](CommonRing/ThinRead.lean) 22–62 the symmetric second derivatives cancel. The varied external word occurs with a minus sign. With the charge transferred back onto the insertion the two moment equations give

$$
\mathcal A_0(g)=\tfrac12\mathcal A_2(p_i^2g)
+q\bigl(\mathcal U_1(g)+\tfrac12\mathcal U_2(p_ig)\bigr).
$$

[ThinWard](CommonRing/ThinWard.lean) 16–67 assumes the separated identities, limiting separation and four tested errors. Scaling each by $M^{6/100}$ leaves a bound $C M^{-85/100}$. [ThinShell](CommonRing/ThinShell.lean) 44–68 uses equivariance and the weight-two line to kill the projected charge term under $qB=0$. Curl interprets the output projection as weight $3/2$. The Lean input specifies the intertwining relation.

[SphereKernel](CommonRing/SphereKernel.lean) gives $-2\overline{z_i}$ on the unit sphere, with diagonal holomorphic moment $-1$, zero off-diagonal and zero opposite moments. [CurlMode](CommonRing/CurlMode.lean) gives a second minus from the radial integral. With spinors $(1,0),(1,1)$ the determinant factor is $-1$. The nonzero Wick coefficient and its identification with the free detector are assumptions. [SphereEntry](CommonRing/SphereEntry.lean) 13–30 supplies integrability of the squared moduli. Its symmetry equalities use Lean's total integral. For a physical interpretation of all individual moments one should also verify coordinate measurability on the chosen sphere, which together with boundedness suffices. No summation of unproved integrable terms is needed in the defined finite expansion.

The assumed conversions and detector bound in [ThinSignal](CommonRing/ThinSignal.lean) and [ThinScale](CommonRing/ThinScale.lean) make the lower exponent

$$
\frac6{100}+1+\frac12-\frac2{100}-\frac{102}{100}-\frac{52}{100}=0.
$$

This contradicts projected decay on the nontrivial scale filter. In [CurlLine](CommonRing/CurlLine.lean) the highest vector $E=3q\chi-q'\Sigma_-\chi$ has $q'E=-3qB\ne0$. Multiplicity one gives a unique $z$ with $q'R^-=q(zB)$ in Curl's order. This proves uniqueness even if $R^-$ is zero. Nonvanishing of $R^-$ is unnecessary.

For the common map `T.send`, [ThinAction](CommonRing/ThinAction.lean) 13–51 requires the same factor $r$ on both charges, $r^2=\mathfrak c\,\texttt{descentPhase}^2/2$. Hence the mixed derivative maps exactly to [actualCommonClassDeriv](../mass_gap_actual_common_fz_chart_measured_stress_sources_20261229/ActualCommonClassDerivative.lean) 33–35. Both sides of the primitive acquire one factor $r$, which cancels. [RegisteredCurl](CommonRing/RegisteredCurl.lean) 19–34 uses $-1/(2c_X)$ on the reversed difference and $+1/(2c_X)$ on the sent primitive. This matches the [FZ receiver](../mass_gap_actual_common_fz_chart_measured_stress_sources_20261229/ActualFZAnchorsFromCommonClasses.lean) 27–49.

## 2. Common primitive

[CommonRead](CommonRing/CommonRead.lean) 17–73 ties the scalar, unit, charge and both expansions to the same field maps. The complex relation follows by applying the injective output map to the square on each preimage. In [NeutralShell](CommonRing/NeutralShell.lean) 42–77 the [rank argument](../mass_gap_u1_actual_full_ring_energy_source_20261229/NativeRingNeutralRank947.lean) assumes a two-dimensional multiplicity space with forbidden coefficient $-4$, and a pure $U$ image $-6S^2$. Thus the missing free class lies in the limiting image. The inclusions and two rank matches give exactness. The multiplicities, coefficients and rank matches require physical input.

[RawPair](CommonRing/RawPair.lean) compares the unvaried words. The varied expansion and Ward identities in [SeparatedVariation](CommonRing/SeparatedVariation.lean) give closedness for each rotation. [CommonPart](CommonRing/CommonPart.lean), [RotationExact](CommonRing/RotationExact.lean) and [BeforeSector](CommonRing/BeforeSector.lean) first take a linear extension of the radial limit on a finite basis. Only then is the finite linear reading integrated. The invariant average is neutral. The common preimage can depend on the extension.

[MeasuredColumns](CommonRing/MeasuredColumns.lean) 17–68 uses the same moving probes on the difference in the joint finite span. In [MovingSeparation](CommonRing/MovingSeparation.lean) a failure of convergence gives a normalized cluster point annihilated by every limiting test. This avoids any bound on individual radial coefficients. [SelectedGap](CommonRing/SelectedGap.lean) 38–53 uses `T.send C.one = R.one` and lifts the preimage $y$ by $r\,\texttt{T.send}(\texttt{C.pre}(y))$. [LabelPhase](CommonRing/LabelPhase.lean) and [TagRing](CommonRing/TagRing.lean) remove the original descent phase exactly once on the odd primitive. For every extension the selected collision differs from $\xi$ times that unit by a variation.

## 3. Vacuum comparison

[ChiralMomentum](CommonRing/ChiralMomentum.lean) extracts all four components of the mixed bracket on the smooth domain. [ChiralTranslation](CommonRing/ChiralTranslation.lean) makes the matrix element constant. [ChiralProduct](CommonRing/ChiralProduct.lean) subtracts the vacuum projection and applies `far_constant` to its orthogonal complement. No positive gap enters. [ChiralSymbol](CommonRing/ChiralSymbol.lean) extends the translation equality to bounded spectral symbols. [ChiralPoint](CommonRing/ChiralPoint.lean) removes compact tests in succession, using the adjoint on the left. For the selected scalar mean $v$, normalized vacuum $\Omega$, two nonnegative cuts $e,d$ and a bounded intervening symbol $f$ with $f(0)=1$, [ChiralCut](CommonRing/ChiralCut.lean) gives exactly

$$
\langle\Omega,C.\mathrm{full}(s,e)\,J.\mathrm{read}(f)\,C.\mathrm{full}(s,d)\Omega\rangle=v^2 .
$$

The point operators here are the literal compressed fields by [CutSamples](CommonRing/CutSamples.lean) 23–37 and [TaggedSquare](CommonRing/TaggedSquare.lean) 51–62. The vacuum kills the charge variation. Every extension thus gives the same scalar $\xi$. [OrdinaryLimit](CommonRing/OrdinaryLimit.lean) adds arbitrary duals of the quotient by the convergent functions to a fixed extension. Algebraic separation forces ordinary convergence. [VacuumProbes](CommonRing/VacuumProbes.lean) 18–68 constructs a finite calibrated probe combination and proves convergence to $\xi$ for every fixed such combination.

[CutSamples](CommonRing/CutSamples.lean) 42–49 allows the weights to depend on the tolerance, fixed before taking arbitrarily large radial times. If $v^2\ne\xi$, use tolerance $|v^2-\xi|/2$. The two strict bounds contradict the triangle inequality. Conversely, if $v^2=\xi$, take any calibrated combination and use $e=d=0$ and `energySymbol 0`. Its eventual convergence gives the required frequent comparison. Therefore, given the other hypotheses, the missing comparison carries the full scalar equality. The proof uses that comparison explicitly. The alternative [EmptyShell](CommonRing/EmptyShell.lean) requires identification on both open hemispheres with [positive-time insertions](CommonRing/HeatPair.lean). [Equator](CommonRing/Equator.lean) supplies the equal-time directions by continuity. This stronger identification remains open.

## 4. Periodic lower bound

[MarkedHistory](CommonRing/MarkedHistory.lean) 19–68 requires a [shared history](../mass_gap_actual_safe_geometry_and_marked_pair_registration_20261229/NativeGWActualPair9OrderedSharedHistory947.lean) with one finite base, nonnegative densities, common terminal map and common compensation. For the auxiliary denominator $Z$, exponent $u$, numerators $N_i$, roster lower bound $b$ and vacuum ceiling $C$, [VacuumLower](CommonRing/VacuumLower.lean) and the [fixed roster](../mass_gap_actual_safe_geometry_and_marked_pair_registration_20261229/NativeGWActualPair9OrderedFixedSource947.lean) give

$$
0<\text{floor}\le e^{-u}Z\le C,\qquad
\frac bC
\le\frac{b}{e^{-u}Z}
\le\frac{\sum_{\substack{i\in I\\\mathrm{roster}}}e^{-u}N_i}{e^{-u}Z}
=\sum_{\substack{i\in I\\\mathrm{roster}}}\frac{N_i}Z .
$$

[PeriodicRows](CommonRing/PeriodicRows.lean) 15–56 and [OrderedNull](CommonRing/OrderedNull.lean) 39–72 use moving representatives spanning the common image, fixed-field convergence and cancellation before division. The limiting centered functional kills that image. In [RosterComparison](CommonRing/FixedRoster.lean) 22–26, for each fixed rotation and positive tolerance, eventually in radial time the comparison holds frequently in period and then frequently in cutoff. The row limits take cutoff first. [Undivided](CommonRing/Undivided.lean) uses tolerance equal to the floor times half the desired error before division.

[ProjectedWard](CommonRing/ProjectedWard.lean) gives ordinary convergence to zero on the rotation mean by finite-dimensional separation. [RayBound](CommonRing/RayBound.lean) and [NoEscape](CommonRing/NoEscape.lean) pass to a unit cluster point in a complement of the common kernel. Its nonnegative centered readings integrate to zero. [HaarSign](CommonRing/HaarSign.lean) uses a finite spanning list and left invariance to get zero on every rotation, contradicting unit norm. This avoids a uniform starting radius over rotations.

For the nonnegative total marked weight $W$, the comparison with tolerance $b/(2C)$ excludes $W=0$. Consequently

$$
0<\texttt{M.margin}=\frac b{CW}\le\operatorname{Re}\xi
=(\operatorname{Re}v)^2-(\operatorname{Im}v)^2\le(\operatorname{Re}v)^2 .
$$

No sign of $v$ is fixed. The profile masses are supplied numbers. Their identification with the roster, the common history, the one-sided comparison and the identification of the abstract filters with a physical sequence require separate proof. The periodic estimate cannot replace the signed physical denominator.

## 5. Registry, stress and endpoint

The [registry](../mass_gap_u18_actual_selected_E4_application_dec29/ActualCommonRNU18Registry.lean) 12–45 supplies the spectral, charge, covariance, locality, density and zero-energy word data. [BandWard](CommonRing/BandWard.lean) and [OriginWard](CommonRing/OriginWard.lean) use both assumed charge identities, the adjoint column on the first vector and the graded sign on the second. [OriginLinear](CommonRing/OriginLinear.lean) requires linear, jointly separating origin entries. The central element gives both projections. [RegisteredStar](CommonRing/RegisteredStar.lean) uses tag-independent conjugation and formal adjoints. [RegisteredAnchors](CommonRing/RegisteredAnchors.lean) keeps the current reality, central fixedness, common unit matrix and offset explicit.

[CurrentStress](CommonRing/CurrentStress.lean) 13–48 uses $(2\mathrm i)^{-1}$ on each symmetric component. With the mixed entries $M_{ik}$ of [the original blocks](../mass_gap_actual_common_fz_chart_measured_stress_sources_20261229/ActualCommonMeasuredStressBlocks.lean) 28–30 the numerator is $M_{ik}-2\epsilon_{ik}(M_{01}-M_{10})$. Both charges carry `descentPhase`. [RegisteredStress](CommonRing/RegisteredStress.lean) identifies the actual upper components through the same current and derives conservation.

[WordStress](CommonRing/WordStress.lean) 20–24 assumes arbitrarily small commutator errors at arbitrarily large radii separately for each compact probe, component and word pair. Locality and conservation make the reading constant beyond the wall. Testing with the norm of a putative nonzero difference contradicts strict smallness. [TotalEntries](CommonRing/TotalEntries.lean) uses density first on the words, then on core adjoints, then on arbitrary smooth inputs. [FullStressWard](CommonRing/FullStressWard.lean) changes the profile and wall with the same support margin. The cofinal test still requires physical translation normalization.

[CommonGap](CommonRing/CommonGap.lean) 72–76 passes the resulting Wilson identity into the unchanged [OddShell theorem](OddShell/OriginalGap.lean) 39–59. The two odd windows, actual D6 labels and positive threshold concern one selected sector. Its vacuum and supersymmetry data are inherited from the registry. Uniformity across sectors and construction on the original fitted massless adjoint SU(2) half-overlap sequence, with periodic links and four antiperiodic spin axes, remain open.

## 6. Evidence

I ran `git diff --check` on the two revisions above, `git show`, `git ls-tree -r`, `git rev-parse` and independent `python3 -I -B -W error -` checks. I read the 83 CommonRing modules and the three local missing-import proofs. [GraphTest](CommonRing/XuGap/ActualDiagonalPointGraphTest.lean) uses weak graph commutation and the core adjoint. [SingleBand](CommonRing/XuGap/ActualDiagonalPointSingleBand.lean) collapses the two square partial sums. [TerminalPatch](CommonRing/XuGap/NativeGWActualPairTerminalPatch947.lean) integrates the summed rank-four profile bound with the stated error budgets. The consumers in the parent are unchanged.

All 2,477 staged Lean files matched the frozen Git blob IDs and SHA-256 records. I checked import lists, acyclicity, reachability, the historical D4 controls and the helper hashes. The project graph has 4,125 import entries. The previous 2,001 modules and 393 supplements account for 8,837 distinct reports. The 83 main additions account for 265 more. The three repairs belong to the supplement and are queried again with the 265 names through `CommonRing.SelectedGap`. All 268 explicit local declarations have matching reports requested. The import closures of `ChiralCut`, `ThinShell`, `MarkedHistory` and `RegisteredStress` contain no OddShell modules. `TaggedSquare` imports supporting OddShell machinery without its gap endpoint.

I checked the kernel moments on the eight coordinate points with nonzero entry in $\{1,-1,\mathrm i,-\mathrm i\}$, the determinant sign, both scale exponents, 1,331 integer moment recurrences and nine Gaussian-integer squares. These are finite arithmetic controls.

| SHA-256 | Digest |
|---|---|
| Xu v2 local TeX | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| README | a2f57310a7997957b9864706f67792fbc9b091ca6614826b18f5139c380de00f |
| Driver | ed2e01e137b641f09526aed6fcd775e933557a5736e303be3d29f2d92c4c8d58 |
| Supplement | ee09cf821a699edf0194a7a51e91b320023175e34adb734bd759999c0e9701fc |
| `parent.json` | bcdd46fbbffe55856ab90486edc1261a7c8dd69c9722df7ed2c18855424c65f4 |
| `inputs.json` | 1b38b5cabd8770719254ad7e2d8613463d6ebe723c9d70fd7d6a86d8c0cbe128 |

The preliminary logs have 263 of the 265 main names. They omit `heat` and `shellDistance`, which the committed sources explicitly request. The scratch files use different import spellings in 69 modules. I found no other source differences after accounting for those spellings. The author’s clean Lean 4.19.0 `--trust=0` run remained in progress at signing. I did not duplicate it. Compare its printed plan with the digest above. The [driver](CommonRing/verify.py) 102–135 writes `verified.json` before the endpoint query. Require `audit.json`, `verified.json` and `single.json` with 9,102 total and 268 endpoint reports, using only `propext`, `Classical.choice` and `Quot.sound`. The Lean distribution and built external packages remain trusted inputs. No grade, route transfer or external referee claim follows from this review.

Signed by OpenAI Codex GPT-6 `/root/reflected_audit`, distinct same-family internal AI reviewer under Li Botao, 29 December 2026 UTC.
