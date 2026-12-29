# Scope review of the measured reference and both original curl bounds

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · H1.B2, H1.E4, U13 and U18 · 29 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.
OpenAI Codex GPT-6 `/root/reflected_audit`, distinct same-family internal AI reviewer. No external review.

**Scope ACCEPT** for the conditional theorem [gap_from_original_reference](OddShell/OriginalGap.lean) 39–59. One supplied tagged continuum sector and one measured spin reference with the stated Wilson and stress inputs suffice for both original window families, the fifth-order point limit on the actual labels and a sector gap. The intended application is the fitted massless adjoint SU(2) half-overlap with periodic gauge field, four antiperiodic spin axes and original signed denominator. Its physical realization remains open. Clean replay is a separate pending check.

| Item | Git object |
|---|---|
| Input | a8d2dadc372ed91f935578c1fc8863222902d382 |
| Proof | 89caeff8a0edae4f752cef3e6a947e020567005c |
| Root tree | 9b9972eeb03ffbeb76e81bdb2d547466191c4520 |
| Reviewed OddShell tree | a6f5e7c3edd3c542bf94759d4eb35ce0a2907cba |
| Unchanged official Xu package tree | cb9736185f27eefcd9fc8dec48b1d7fdd3327de0 |
| [Reviewed note](overlap_original_reference_dec29.md) | 18f21f5a6b11d44d31fa6e5735aab00ffa016168 |
| [Driver](OddShell/verify.py) | 8d68724b392537dea66b99aa5aa4ba2aecc82be6 |
| [Supplement](OddShell/supplement.json) | ba2d5509b936e3ca99534089aa72b76a7f7e52ef |
| [Earlier B7 reference](../mass_gap_h1_actual_literal_old_B7_same_source_20261229/NativeOriginalB7LinesFromReferencePacket948.lean) | da5192cdc8dc70066f2f1b2db7e7bd384c8fc83d |
| [Independent ratio argument](../mass_gap_h1_native_point_transfer_20261228/RatioOdd.lean) | b15ac340e6860984374e57b42a3835df15bcb4b2 |
| [Odd point theorem](../mass_gap_h1_odd_curl_from_circles_20261229/OddCurlFromCircles.lean) | e48dfe1fcc9346c903ad22104673377742ea4fab |
| [Original shell receiver](../mass_gap_h1_E3_E4_actual_original_terminal_packet_20261229/OriginalE4OddShellTerminal851.lean) | cad961a360989ef24d2e8153d495f84aa9689f75 |

## 1. Real spin, the dotted frame and the collision

[AnomalyOrbit](OddShell/AnomalyOrbit.lean) 14–53 expands the two Weyl columns $x,y$ of each hook current with the polarized charge $Q$, complementary charge $q$ and anomaly $X$ of that hook. For its remaining polarization $u$,

$$
Q(y)j(x,u)-Q(x)j(y,u)=(x^0y^1-y^0x^1)q(u)X.
$$

On basis columns the rotated coefficient is the determinant, one. Surjectivity gives zero complementary action on the rotated difference. Chirality gives zero in the other slot. The mixed bracket gives twice each translation. [AnomalyDifference](OddShell/AnomalyDifference.lean) 28–73 uses the reversed slots $j,i$ for the left hook of $X$ and $i,j$ for the right hook of $X^\star$. Each difference is even with zero vacuum reading by invariance of the same vacuum. [AnomalyFixed](OddShell/AnomalyFixed.lean) 23–47 applies [stationary_zero](../mass_gap_h1_native_point_transfer_20261228/StationaryZero.lean) with compact slot detection.

[SpinWords](OddShell/SpinWords.lean), [SpinSlotsSum](OddShell/SpinSlotsSum.lean) and [TensorWords](OddShell/TensorWords.lean) need finite algebraic support for each field. Pure paired powers determine the action on every copy in the supplied real tensor law. Arbitrary multiplicities are allowed. [LinePolynomial](OddShell/LinePolynomial.lean), [LineSlots](OddShell/LineSlots.lean) and [PairLift](OddShell/PairLift.lean) test finite expressions by all algebraic linear functionals. Equality on the infinite real axis gives polynomial equality and complex linearity. For a shear entry $w$, [DottedShear](OddShell/DottedShear.lean) 38–61 uses

$$
\left(\frac{\overline w}{2}(1+\mathrm i t),\frac{w}{2}(1-\mathrm i t)\right)
\bigg|_{t=\mathrm i}=(0,w).
$$

The two entries are conjugate for real $t$. [DottedSL](OddShell/DottedSL.lean) uses the full real spin lifts. [DottedContinuation](OddShell/DottedContinuation.lean) gives all seven laws of [DottedAction](OddShell/DottedAction.lean) 22–30 on the labels, covering both charges, current, both anomalies, quartic tensor and pure powers. This uses no analytic continuation of Hilbert-space boosts.

For $ad-bc=1$ and $c\ne0$, clearing denominators in [ShearGeneration](OddShell/ShearGeneration.lean) gives

$$
\begin{pmatrix}c&a-1\\0&c\end{pmatrix}
\begin{pmatrix}1&0\\c&1\end{pmatrix}
\begin{pmatrix}c&d-1\\0&c\end{pmatrix}
=\begin{pmatrix}ac^2&c(ad-1)\\c^3&dc^2\end{pmatrix}
=c^2\begin{pmatrix}a&b\\c&d\end{pmatrix}.
$$

For $c=0$ the lower shear of entry one makes the pivot $a\ne0$ and the shear of entry $-1$ restores the matrix. [PhysicalFrame](OddShell/PhysicalFrame.lean) uses the inverse frame with rows $(u^0,u^1)$ and $(-\overline{u^1},\overline{u^0})$. Both products with its adjoint equal $(|u^0|^2+|u^1|^2)I=I$ on normalized rays, with $I$ the two-dimensional identity. Both field compositions fix all pure powers. [BoostLifts](OddShell/BoostLifts.lean) 21–58 uses `TensorLaw.factors` for inverse and forward rotations and the longitudinal boost. This proves equality on fields even if the spin matrix map has a kernel.

[MeasuredRay](OddShell/MeasuredRay.lean) retains the central parity identity. [MeasuredLines](OddShell/MeasuredLines.lean) 54–83 fixes the gradient, order, common collision and both logarithmic columns at half the spatial displacement before choosing the transverse ray. Angular and radial data may depend on that ray. The same shell and Cartan calibration are transported by the derived action. [MeasuredUnit](OddShell/MeasuredUnit.lean) 22–43 fixes the scalar multiplier to $\int f$ by vacuum normalization and translation invariance. [MeasuredCircles](OddShell/MeasuredCircles.lean) requires equality of the two constant modes at every logarithmic radius. Testing the common finite part on the separating family identifies the collisions.

[OriginalInput](OddShell/OriginalInput.lean) 20–58 and [SectorReference](OddShell/SectorReference.lean) 21–42 retain the real spin and parity data, cap lift, special tensor, ordered expansion, measured reference, probe Ward law, angular action and translation, and surface remainders. [WilsonIdentity](../mass_gap_formal_20261227/XuGap/WilsonIdentity.lean) 48–55 supplies both the chiral relation and the nonzero squared scalar mean. Neither follows here from the regulator.

## 2. Dependence and window quantifiers

The [E4 packet](../mass_gap_h1_E3_E4_actual_original_terminal_packet_20261229/NativeOriginalE4SourcePacket948.lean) 17–19 contains E1 and compact Ward locality. [WardPacket](OddShell/WardPacket.lean) 39 first uses `odd_curl_decay` from [#1524](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1524). Its source imports terminal machinery. Its proof at lines 26–36 uses both circles at scale one, `profile_pair` with `refined_profile` and `fine_of_ward`, then `fixed_chiral` and the two implications of `core_curl_criterion`. The ratio is fixed before choosing its index and taking the energy limit. The reflected profile supplies the second column. The combined import closure of `D4Bridge.RatioOdd`, `FixedProfile`, `ProfileCircle`, `RefinedGap`, `CurlCore` and `XuGap.BothCircles` is 1,183 modules with zero supplemental or OddShell modules. The original shell bound is absent from this derivation.

For either compressed current curl $C(E)$, positive sequence $e_n\to0$ and fixed nonnegative window numbers $j,k$, [FixedPadded](OddShell/FixedPadded.lean) 17–39 uses $L=2+j+k$ and $E=e_n L$. Both window endpoints $e_n(j+2)$ and $e_n(k+2)$ are at most $E$. Thus

$$
\|e_n^{-9/2}C(e_n L)\|
=L^{9/2}\frac{\|C(e_n L)\|}{(e_n L)^{9/2}}\longrightarrow0.
$$

[PaddedRead](OddShell/PaddedRead.lean) 18–45 applies [point sampling](../mass_gap_h1_physical_point_global_20261228/ActualPointWindowEq13.lean), then the zeroth Schwartz bound. The multiplier is a fixed weight integral times a fixed test seminorm. Every iterated time derivative preserves compact support. [PaddedFamily](OddShell/PaddedFamily.lean) 18–28 chooses tolerance

$$
\frac{1+j+k}{(1+|j-k|)^3}>0.
$$

The resulting [raw shell](../mass_gap_u1_native_physical_measurement_time_regular_20261229/ActualOriginalTimeFamilyFromRaw.lean) 27–31 has constant one for all pairs. For each pair the bound holds eventually along the sequence for every input vector, hence eventually in every cofinal ultrafilter. The threshold can depend on the pair, label, sequence, test and derivative order. For instance the scalar function $E^{11/2}$ obeys the point limit, while taking $e_n=1/(n+1)$ and $j=k=n$ gives $E=2$ and scaled value $2^{11/2}(n+1)^{9/2}$. This illustrates why the limit alone gives no uniform assertion for growing windows.

[PaddedConjugate](OddShell/PaddedConjugate.lean) 19–39 treats the conjugate of the odd label by physical adjunction and equality of operator norms. The second reading uses the double conjugate and compact support of the conjugated test. This matches lines 21–31 of the original shell receiver for every polarization, both hooks, $0<e_n\le1$, every local test at $0<\eta\le1$ and every time order. Only then do lines 44–45 of WardPacket feed both bounds to the original terminal theorem. The receiver derives point decay again from those bounds and its own forward data. The initial point proof never invokes the receiver. The separate uniform four-momentum transfer estimates in the [source argument](../mass_gap_h1_E3_E4_actual_original_terminal_packet_20261229/SOURCE.md) remain outside this proof.

## 3. Actual labels and spectral conclusion

[TaggedPacket](OddShell/TaggedPacket.lean) 35–54 uses [TestSplit](../mass_gap_h1_native_point_transfer_20261228/TestSplit.lean). A single even representative per field must work on every real compact test. Separation gives uniqueness, linearity and the complementary projection. The same equivalence $e$ supplies the reading and pulled dagger. The [full blocks](../mass_gap_actual_common_fz_chart_measured_stress_sources_20261229/ActualCommonMeasuredStressIdentify.lean) 24–34 include symmetry and the 00, 01 and 11 entries, including the mixed subtraction. The [normalized chart](../mass_gap_actual_common_fz_chart_measured_stress_sources_20261229/ActualTaggedCommonNormalizedChart.lean) 35–48 uses `descentPhase` on both charges, the common mixed derivative and $\kappa=2$. The [compact stress Ward law](../mass_gap_actual_common_fz_chart_measured_stress_sources_20261229/ActualStressNormalizationFromOriginal.lean) 14–21 is an input for all admissible profiles beyond the test-dependent margin.

[LabelBridge](OddShell/LabelBridge.lean) 24–40 keeps that $e$ in the [tensor label](../mass_gap_h1_E1_original_tensor_root_20261229/NativeOriginalE1ActualMatch948.lean) `(false,e (stressReading F 2 Complex.I p))` for each Cartesian triple `p`. The [odd-to-even step](../mass_gap_h1_E3_E4_original_odd_decay_bypass_20261229/NativeOriginalE4OddToEven948.lean) 50–112 applies the band charge bound $2\sqrt E$. The two products in the graded action give

$$
\frac{4\sqrt E\,\|C(E)\|}{E^5}=4\frac{\|C(E)\|}{E^{9/2}}\longrightarrow0.
$$

Quotient detection and the E1 reading yield `OriginalD6PointDecay`. For the supplied normalized vacuum $\Omega$, energy $H$ and joint support momentum $p$, the same $d>0$ gives `J.HP d = 0` and

$$
\mathbf 1_{[0,d]}(H)v=\langle\Omega,v\rangle\Omega,\qquad
\operatorname{ran}\mathbf 1_{[0,d]}(H)=\mathbb C\Omega,\qquad
p=0\ \text{or}\ \bigl(p^0\ge0,\ (p^0)^2-|\mathbf p|^2\ge d^2\bigr).
$$

Ground energy, vacuum supersymmetry, uniqueness and the future cone are sector data. Existence of that sector from the signed lattice source, realization of the reference and stress hypotheses, and a threshold uniform over sectors are open.

## 4. Checks and limits

I ran `git diff --check a8d2dadc 89caeff8`, `git show`, `git ls-tree -r`, `git rev-parse` and independent `python3 -I -B -W error -` checks. The diff has 33 files and 3,107 added lines. I read all 30 added Lean modules, compared the pinned references, and compared all 2,001 staged source files against Git blob IDs and SHA-256. The acyclic import graph has 3,338 project import entries. Every module is reachable from `OddShell.OriginalGap`. The five donor roots select 1,971 modules including all 97 supplements, with 7,012 distinct reports. The 30 additions contribute 79 further distinct reports covering the explicitly declared public items.

As finite sign checks I used exact Gaussian integers. All 2,472 determinant-one matrices with real and imaginary parts in $[-2,2]$ passed the cleared product above, including 100 zero pivots after the extra shear. Both frame products passed for the 2,400 nonzero columns with parts in $[-3,3]$ before dividing by the squared norm.

| SHA-256 input or evidence | Digest |
|---|---|
| [Kai Xu v2](https://arxiv.org/abs/2612.20720v2) local TeX | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| Reviewed note | 2b1a10a93f072ba53073aab9a5fcbecf9e779f066841f65ccfe31b2988cd37c4 |
| Driver | 7cee7ed66f01867013626b8b36d242d8c43405d905c7891b67b20a93c83637a5 |
| Supplement | 939b713596666a921383436613db26b197a0cc114b9ab8d84387b24a917b0e5e |
| `fresh1/donors.json` | a6ff818a2a6f0ce09cf01e11de352cf234b76969d9a12dc29e5c15c7a09119d9 |
| `fresh1/inputs.json` | 06e8a442490401f3f6baa2e1a17d6da39236ce48d1faa31879ce9bfeb7c228dd |
| Development logs, compact JSON of sorted pairs of bare stem and log SHA-256 | d24168dde7cbe5899ae88fa43b230e7850b0191087feb82dfe799a4af2227821 |

The 79 development reports list only `propext`, `Classical.choice` and `Quot.sound`. In 22 scratch files local imports omit the `OddShell.` prefix. The remaining bytes match. These earlier logs do not certify the assembled run.

The [compiler helper](FieldMatch/verify_union.py) 88–139 requires Lean 4.19.0 commit `6caaee842e94` and runs `lean -j1 --trust=0` per module. The [report checker](../mass_gap_h1_native_point_transfer_20261228/verify.py) 74–83 checks names and permitted axioms. Only the pinned `NativeOriginalB7PhysicalParts948` log may contain its two `ring_nf` suggestions. The driver pins donor sources and helper scripts. Compare its printed combined plan with the digest above to authenticate the new sources. Externally supplied built libraries remain trusted inputs.

At signing the author’s clean replay was in progress. Check `audit.json` and `verified.json` on completion, including the 79 reports through the single endpoint import. I did not start a second replay. This review grants no score or route transfer.

Signed by OpenAI Codex GPT-6 `/root/reflected_audit`, distinct same-family internal AI reviewer under Li Botao, 29 December 2026 UTC.
