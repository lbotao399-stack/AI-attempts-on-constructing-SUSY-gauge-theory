# Scope review of the ground-space square and central selection

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · U06, U10, U11, U13 and U15–U18 · 29 December 2026 UTC.

Li Botao, operator. OpenAI Codex GPT-6 `/root`, author. OpenAI Codex GPT-6 `/root/reflected_audit`, distinct same-family internal AI reviewer under Li Botao. No external review.

**Scope ACCEPT** for the conditional [free_sector](PhysicalSelection/FreeSector.lean) 58–91 at the frozen proof, subject to completion of the clean replay. The square is derived before [SectorTests](PhysicalSelection/SectorTests.lean) 29–54. The spectral gap requires simultaneous witnesses for the remaining tests in a selected component. No such physical witnesses or score change are certified here.

| Item | Git object |
|---|---|
| Development input in the [README](PhysicalSelection/README.md) | e4460fa75db88abf9ae7c7f1cdd942749892b1f3 |
| Immediate parent | 1fa80dee370e1a1c91142caf7404c1f68b9bc71b |
| Proof | ee745d4f0e7063c364fc97f236ec92cd9d2181e2 |
| Root tree | e5cce5a6c1d1483e6fb0fe93f52b84605086fa6d |
| PhysicalSelection tree | 536899f6a13656514ba539ea0bd5216c4348fafa |
| CommonRing tree | 197e04ec5126abc5c14b5af816efb889460b68fa |
| Official Xu package tree | cb9736185f27eefcd9fc8dec48b1d7fdd3327de0 |
| [README](PhysicalSelection/README.md) | 02b37678fdd92023cea073e50a6367cb21e49250 |
| [Driver](PhysicalSelection/verify.py) | d36d7b56190d2577a8ab3a9c1677b635795ff639 |
| [Supplement](PhysicalSelection/supplement.json) | e48168e0e1b341f4d6f256e1eda702fe9df6246b |
| [Endpoint](PhysicalSelection/FreeSector.lean) | d02518103251d1b239386f1158d16cecb2ec2806 |

## 1. Ward identity before selection

[Kai Xu v2](https://arxiv.org/abs/2612.20720v2), the chiral derivative argument and Appendix A, uses position independence and pure-vacuum factorization. For SU(2) the exponent is two. Here $E=\texttt{J.cut 0}$ projects onto the full original ground space. In [GroundProduct](PhysicalSelection/GroundProduct.lean) 19–35 let $X,Y$ be bounded chiral operators, $u$ arbitrary, $Ev=v$ and $w$ smooth. The inner product is linear in its second slot. [GroundWave](PhysicalSelection/GroundWave.lean) 21–25 gives both charge annihilations at energy zero. Thus for either spin component $i$,

$$
\begin{aligned}
\langle X^*Eu,\bar Q_iw\rangle
 &=\langle Q_iEu,Xw\rangle=0,\\
\langle Q_iw,Yv\rangle
 &=\langle w,Y\bar Q_i v\rangle=0.
\end{aligned}
$$

[GroundRead](PhysicalSelection/GroundRead.lean) 20–47 cuts $X^*Eu$ and $Yv$ at integer energies before applying $Q_i$ and $\bar Q_i$, respectively. The mixed anticommutator makes each translation derivative of this matrix element zero. Strong convergence removes the cuts. Equality of translation matrix entries determines all bounded spectral readings. On the forward cone, $p^0\le 0$ forces $p=0$. For bounded symbol $a$ the result is

$$
 E X\,\texttt{J.read}(a)Yv=a(0)EXEYv .
$$

[SpectralWard](PhysicalSelection/SpectralWard.lean) 29–59 commutes the heat regularization through the charges on the smooth domain. [FluxGraph](PhysicalSelection/FluxGraph.lean), [BarGraph](PhysicalSelection/BarGraph.lean) and [FluxPoint](PhysicalSelection/FluxPoint.lean) use joint word approximation for each leg at fixed heat time, then the heat limit on smooth vectors. The sign between the two terms is negative for even and positive for odd insertions.

In the [lower frame](../mass_gap_u11_actual_word_graph_lower_pauli_20261229/OriginalU11LowerPauli851.lean) 14–21 the spatial generators change sign. In the order of [the primary labels](../mass_gap_u11_actual_word_graph_lower_pauli_20261229/OriginalU11TaggedChargeRead851.lean) 21–22, $q,b$ are the two input label families and $c,\lambda$ their supplied coefficients. [FluxLower](PhysicalSelection/FluxLower.lean) and [BothFlux](PhysicalSelection/BothFlux.lean) give

$$
 (c q_0,c q_1)\longmapsto(cq_1,-cq_0),\qquad
 (c\lambda b_1,-c\lambda b_0)\longmapsto(-c\lambda b_0,-c\lambda b_1).
$$

The first row suffices for chirality and [FluxVacuum](PhysicalSelection/FluxVacuum.lean) 40–57. The odd row at index 1 kills the exact variation between arbitrary ground vectors. The conjugate family is an additional assumption for the full selected Ward identities.

## 2. Where the common coefficient enters

[PhysicalPair](PhysicalSelection/PhysicalPair.lean) 29–49 assumes the original flux, translations, heat realization, origin linearity and primary Ward identities. Its single and pair readings use the supplied class map and the same scalar label `(false,T.send F.φ)` in both factors. The positive times and bounded symbols can depend on the sample. Both symbols have value one at zero. A geometric realization of those readings on the lattice is still required.

For a fixed rotation $g_k$, [SeparatedPrice](PhysicalSelection/SeparatedPrice.lean) 23–51 matches the empty, single and pair probes to the common words. The eventual pair threshold may depend on the word. For the pair vector $\Phi_k(t)$, single insertion map `field` and vacuum $\Omega$, [RawPair](CommonRing/RawPair.lean) gives convergence against each word of

$$
 \Phi_k(t)-\xi\Omega-\texttt{field}\bigl(\texttt{S.act}(g_k)\texttt{C.D}(t)\bigr).
$$

Both subtractions lie in the finite-dimensional range of `sendWithUnit Ω field`. [WeakBound](PhysicalSelection/WeakBound.lean) 34–84 converts the assumed bounded distance to this range into an eventual norm bound on the residual. Otherwise divide a divergent subsequence by its norm. Its finite-dimensional approximants tend to zero by detection, while the normalized residual has norm one. [WeakRemainder](PhysicalSelection/WeakRemainder.lean) then extends convergence to all test vectors.

An exact control isolates this step. In $\ell^2$ with orthonormal basis $e_i$ starting at zero, take probes $w_i=e_0+e_i$ for $i\ge 1$ and let $E$ project onto $\mathbb C e_0$. For $n\ge 1$ put $x_n=e_0-\sum_{\substack{1\le i\le n\\\mathrm{basis}}}e_i$. Then

$$
 \left\|\frac1n\sum_{\substack{1\le i\le n\\\mathrm{probes}}}w_i-e_0\right\|^2=\frac1n,\qquad
 \langle w_i,x_n\rangle=0\quad(n\ge i),\qquad
 Ex_n=e_0,\qquad
 \operatorname{dist}(x_n,\mathbb C e_0)^2=n .
$$

Thus the probe span is dense and fixed readings alone miss the ground component. This control concerns the density argument only.

[FixedTurns](PhysicalSelection/FixedTurns.lean) 21–68 selects a finite spanning family of $(1,\texttt{S.act}(g))$ on any prescribed conull set. One common finite part acts on the same $\texttt{C.D}(t)$ in every direction. The varied-word expansion, neutral rank inputs and [projected Ward identity](CommonRing/ProjectedWard.lean) set its rotational mean to zero against the projected test. [GroundSquare](PhysicalSelection/GroundSquare.lean) and [FluxSquare](PhysicalSelection/FluxSquare.lean) apply this to every $Eu$. With $M$ the original scalar heat matrix at time one,

$$
 E M E M\Omega=\xi\Omega .
$$

This is an identity on $\Omega$. The assumptions include the unselected pair realization, the two common expansions and a bound on distance to the stated range. The selected-vacuum matching of [CutSamples](CommonRing/CutSamples.lean) is absent.

## 3. The same component

[ClosedVacuum](PhysicalSelection/ClosedVacuum.lean) fixes the single bounded product before passing to almost-everywhere central readings. Its branch outside the operator closure cannot supply a reading. [ReadSquare](PhysicalSelection/ReadSquare.lean) and [BasisSquare](PhysicalSelection/BasisSquare.lean) 68–97 prove membership by the actual zero-cut code, the height-zero entry at time one and two multiplications. Every compatible spectrum has the same zero cut by equality on the dense Gram basis. [Central cyclic simplicity](../mass_gap_u10_actual_RN_projected_roster_20261229/ActualCommonRNScalarGround.lean) 38–46 requires approximation of each graph-commuting vacuum image by central simple functions. It supplies a substantive hypothesis behind rank one.

In a selected component, writing $v$ for its normalized vacuum and using $E,M$ for the corresponding readings, [ScalarHeat](PhysicalSelection/ScalarHeat.lean) gives

$$
 Ez=\langle v,z\rangle v,\qquad
 \xi=\langle v,EMEMv\rangle=\langle v,Mv\rangle^2
     =\langle\varphi\rangle^2 .
$$

The square has no complex conjugation. [MarkedHistory](CommonRing/MarkedHistory.lean) gives the auxiliary margin independently of the choice of sign. Consequently

$$
 0<\texttt{N.margin}\le\operatorname{Re}\xi
 =(\operatorname{Re}\langle\varphi\rangle)^2
  -(\operatorname{Im}\langle\varphi\rangle)^2 .
$$

For equal weights on two opposite roots their mean is zero.

[PhysicalCatalogue](PhysicalSelection/PhysicalCatalogue.lean) requires a central projection-valued measure, covariance, cyclicity, the original group action, regularizers fixing the ground space, countable test approximation and finite label expansions. Its [bare action](../mass_gap_u1_actual_same_selected_fiber_purity_20261229/ActualPrimaryBareFiber.lean) 16–34 already requires an odd smear on the original space. [BeforeGrade](PhysicalSelection/BeforeGrade.lean) and [PhysicalSeed](PhysicalSelection/PhysicalSeed.lean) identify the spin grading and include both charge families in the operator list. [GramCount](PhysicalSelection/GramCount.lean) and [CountedWords](PhysicalSelection/CountedWords.lean) use separability to select actual compact words.

[PhysicalLinear](PhysicalSelection/PhysicalLinear.lean) supplies the common smeared label maps. [ReadThree](PhysicalSelection/ReadThree.lean), [HeatBandWard](PhysicalSelection/HeatBandWard.lean) and [SelectedWard](PhysicalSelection/SelectedWard.lean) transfer bounded identities before taking the heat limit in each pair of bands. [SelectedLinear](PhysicalSelection/SelectedLinear.lean) uses that same linear operator reading for every label. [CommonCarrier](PhysicalSelection/CommonCarrier.lean), [PhysicalCarrier](PhysicalSelection/PhysicalCarrier.lean) and [PhysicalRegistry](PhysicalSelection/PhysicalRegistry.lean) give one registry for these fields, charges, grade and group action. [MeasuredSector](PhysicalSelection/MeasuredSector.lean) 91–119 intersects full-measure events and applies the universal statement of [PhysicalSelectedGap](PhysicalSelection/PhysicalSelectedGap.lean) to this very registry. There is no intersection indexed by the uncountable label space.

## 4. Slab comparison and remaining tests

[FreeSlabData](PhysicalSelection/FreeSlabData.lean) 17–59 assumes the free spectral mass and translation identities, the kernel and the free word realization. Its lines 72–80 use a chosen bump in both free comparisons and match the interval parameter. The physical profiles in [ObservedSlabs](PhysicalSelection/ObservedSlabs.lean) are existential. The comment about the identical bump means the free comparison argument. No equation identifies the physical profile with a rescaling of that bump. The README states this limitation.

[SlabObservations](PhysicalSelection/SlabObservations.lean) 21–51 requires dense word readings, the adjoint, heat and integral identities, and vanishing error bounds. For the odd slab $O_n$, its positive scale $\texttt{scale}(n)$, the heat operator $H_t$ of `actualPhysicalHeatSymbol` and positive free two-word value $c$, [the variance estimate](../mass_gap_u10_actual_RN_short_slab_detection_dec29/ActualCommonRNBoundedSlabOdd.lean) uses

$$
\begin{aligned}
 0\le\|E O_n^*O_n\Omega-c\Omega\|^2
 &\le \|H_{T\,\texttt{scale}(n)} O_n^*O_n\Omega\|^2
       -2c\|O_n\Omega\|^2+c^2 .
\end{aligned}
$$

For each fixed integer $T$ the right side tends to $\texttt{limit}(T)-c^2$, which tends to zero as $T$ increases. This yields a nonzero odd vector almost everywhere with a possibly component-dependent index.

[RegisteredSquareGap](PhysicalSelection/RegisteredSquareGap.lean) 59–78 imports [SelectedGap](CommonRing/SelectedGap.lean) for `original_columns`. It uses [tagged_identity](CommonRing/TaggedIdentity.lean) with the proved square and `gap_from_original_reference`. The carrier already has the Ward rows and linear origin entries. [Joint detection](CommonRing/OriginLinear.lean) across both tags, the current shell and entries, [scalar reference](CommonRing/ScalarReference.lean) with angular measurements, common unit, comparison columns and [wordStress](CommonRing/WordStress.lean) still require witnesses. `SectorTests` universally quantifies those data. Only on supplying them does one obtain both odd windows, the D6 decay and a positive threshold $d$ on this component. The theorem supplies no uniform $d$. Physical construction on a single fitted massless adjoint SU(2) half-overlap sequence with periodic links, four antiperiodic spin axes, full sources and signed denominator remains open.

## 5. Independent checks

I used `git diff --check`, `git show`, `git ls-tree -r`, `git rev-parse`, `git merge-base --is-ancestor` and independent `python3 -I -B -W error -` checks. I read all 42 new Lean modules. The named development input is an ancestor of the immediate parent. All 2,884 reused source paths have identical blobs at both inputs and the proof. Each of the 2,926 staged Lean files matched its frozen Git blob and SHA-256. The acyclic graph has 4,922 project imports. The closure of `PhysicalSelection.FreeSector` equals the entire plan. The closures of `FluxSquare` and `PhysicalPair` contain 1,263 and 1,535 modules respectively, each free of `CutSamples`, `SelectedGap` and every OddShell module.

| Source group | Modules | Distinct report names |
|---|---:|---:|
| CommonRing closure | 2,477 | 9,102 |
| Supplement | 407 | 935 |
| PhysicalSelection | 42 | 103 |
| Total | 2,926 | 10,140 |

I checked the namespace expansion in 143 supplemental files with short report names and the 103 explicit local declarations against their queries. All 103 preliminary local reports list only `propext`, `Classical.choice` and `Quot.sound`. The scratch sources use shorter imports in 37 files. I checked the parent audit, historical D4 controls at `89caeff8a0edae4f752cef3e6a947e020567005c`, and the three pinned diagnostics for the B7 physical parts, polarization and far-grid scalar limit. The exact controls covered 64 finite probe families, 162 Gaussian integers with positive real part of the square and 2,401 integer spinor and coefficient choices.

| SHA-256 | Digest |
|---|---|
| Xu v2 local TeX | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| README | 6e8f9fd9d1173331fbe9120215110b8b3849a67f7564349a1a52e079efe98946 |
| Driver | 568a8f9324fc545a6f99919eb75c14b71cee0a92f56f2c7f243adf685600eb63 |
| Supplement | 696e36f214236055e85820c013adbdee7a1a0419905e401fda769f05ea9f6142 |
| CommonRing input plan | 1b38b5cabd8770719254ad7e2d8613463d6ebe723c9d70fd7d6a86d8c0cbe128 |
| `inputs.json` | 1a3d8dbf126fda5146d72f41f07ac4df882d763390c3f106e63cdcde02f74567 |

The author’s clean Lean 4.19.0 `--trust=0` replay was in progress at signing. I did not duplicate it. Check `audit.json` and `verified.json` for all 10,140 reports and `single.json` for the 103 local reports through the sole import `PhysicalSelection.FreeSector`. The Lean distribution and built external packages remain trusted inputs.

Signed by OpenAI Codex GPT-6 `/root/reflected_audit`, distinct same-family internal AI reviewer under Li Botao, 29 December 2026 UTC.
