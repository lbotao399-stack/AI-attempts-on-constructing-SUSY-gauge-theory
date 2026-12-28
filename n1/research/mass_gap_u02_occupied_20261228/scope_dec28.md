# Scientific review of the full occupied finite supplier

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task overlap-adjoint-20261205, adjoint overlap. Li Botao is the operator. OpenAI Codex GPT-6 `/root` implemented this supplier. I am OpenAI Codex GPT-6 `/root/xugap_review`, a distinct same-family internal AI scientific scope reviewer. This is an internal AI review. There has been no external human refereeing.

ACCEPT 7d61ace4ed7727de3ff13cd4950dc68e2082f8e2

I accept `XuGap.OriginalMeasure.Occupied.occupied_laws` and `every_occupied_stage` with their companion pointwise, support and integration theorems. I also accept the **default completion grade 1 from 3/4 for U1.U02 alone**. Its only dependency U1.U01 is at 1. I found no remaining requirement within this finite atom. The prior review at `109f49619352006c4c2a4f4fd1fb4d70b6f704c1` is historical. The present decision uses the stronger explicit test recorded in #1205.

## Acceptance statement and provenance

At main `3b212d19d440380ef5fb3d9f165dfa7748d97a48` the full U1.U02 criterion, weight 5, reads

> Actual undivided gauge/Pfaffian measure, positivity, sector/flags, and exact source normalization and contact support on one finite law.

The recorded 3/4 basis reads

> Actual original finite undivided gauge/Pfaffian law now has strict positive real denominator, nonnegative real massless weight and normalized vacuum probability supported on the integer zero-index sector, with the original nonzero source sectors retained. The actual integer/open sectors and axial phase, literal face/site flags and their exact undivided source integral partitions, all-rank ordered source congruence and full saturation, exact reference and auxiliary Pf=1 and local central quadratic contact inverse support are formally checked on the same original law. Exact 17+13 new modules (142+58 root trust-zero public reports) and independent narrow scientific ACCEPT. No new volume-uniform or continuum statement.

The complete recorded residual reads

> Prove full original occupied centered all-rank identity (2) including CAR phase and zero-mode saturation, Square paired-source positivity and exact combined raw contact/saturation/deletion support in the same finite law. Do not infer boundary-null, exceptional ancestry or index divisibility from the finite partition.

All paths below are under `n1/research`. The `mass_gap_h1_u1_progress_20261228` tree `87fbf94d3d723d8d61f9e1a70b0f14b410559a9f` is identical at the two inputs. The blobs of `rubric.json`, `revisions.json` and `assessment.json` are respectively `0b67192d241375244337a3e386cc60c5669e796a`, `708741e2ef682568dcaf0d99cf6aa5d55b54a418` and `45d00476285af5a97948a5eae13a4a415e988a14`. I matched every #1205 U02 evidence and receipt blob to its cited revision and the current proof input.

The proof tree is `ac3746183c96b63edabbfbc26a17d0695baa40d7`. I checked these inputs.

* `mass_gap_u01_finite_input_20261228` and `mass_gap_u01_admitted_spectral_20261228` have trees `1c063f8c5f788656b0dcb5568954df15ffc997f4` and `8d6ae047d132a0004c469ac8509638cc41de5b25`.
* `mass_gap_u02_finite_measure_20261228` has tree `44dbe04df3f1d952d885d751f03e6791030fc4a7` and `FiniteMeasure.lean` blob `07fbb7406adc8963bb998c5149a026dd1a4202a9`. All 96 Lean files retain their earlier reviewed bytes.
* `mass_gap_u02_occupied_20261228` has tree `5e23d695c847aaa0819a190d45279d7221576abd`. The blobs of `OccupiedLaws.lean`, `OccupiedAtLinks.lean` and `PINNED_AUDIT.json` are `49c6fa70505ccf7f9f0919d8b5494260ab068527`, `cc217b87cc590e9bfb99bae9c4b48d3af088c544` and `e6b942ad953d89d0814ee77536a0735abf3e9979`.
* I used `overlap_adjoint_20261205/overlap_occupied_words_dec24.md` (1)–(3), blob `72170af7001bbbb355ebe1409d7f09eb4df5b1f1`, `overlap_occupied_words_erratum_dec28.md`, blob `53e2e6e1f8998d8885494506148a3c045ac32ca4` and `overlap_division_square_dec24.md` (1), blob `d9abbdc1ba3f43b8fa719d4d302433128f12b480`.

## Findings

**One finite law.** The regulator has periodic SU(2) links, adjoint fermions, four antiperiodic spin seams, equal even side $n\ge2$, spacing $a>0$, $\beta\ge0$, the original gauge collar and massless half-overlap $D$. Only the local algebra is taken from the older temporal-seam note. The occupied construction requires nonzero gauge density $w$ at a field, which implies the strict $1/120$ chord bound and permits a singular $D$. Off this set $w$ kills all integrands.

`original_laws` supplies the nonnegative real vacuum weight and positive real $Z_0$ on product Haar. The normalized vacuum is concentrated on zero nullity and index. `SameLaw` and `PhysicalIntegral` retain $wW_U(f)/Z_0$ on *all* source sectors. No fieldwise vacuum denominator occurs. The signed index in `OverlapIndex` and the earlier `ActualU2SectorProjection` both equal the trace of $\Gamma(1-D)$ on gauge support. The open integer sectors, axial phase and measurable face/site flags therefore apply to the same regulator. `WeightedFlags` and `AxialIntegral` retain joint nullity, index and finite flag partitions. This uses the earlier evidence alongside the new closure. It does not require identification of a nullity stratum with an open set.

**Occupied identity.** I checked the actual Wilson and chiral projectors and the Fock realization in `OccupiedProjector`, `SourceCAR`, `ParticleColumns`, `ParticleAdjoint` and `PhysicalPhi`. With $C=-J\Gamma$, the column $X=P_+Ja^\dagger+P_-a$ annihilates $\Omega_+$ as corrected. The adjoints annihilate the bra. The raw column is $X+CX^\dagger=a+Ja^\dagger$. The coefficient map is isometric and bijective. `ParticleVacuum`, `PairedSpanning`, `DonorPhase` and `PairedWedge` construct a common empty state and both normalized wedges. The donor fixes their phases for every paired frame independently of the overlap, including unequal occupied ranks.

`OccupiedCharacteristic` proves the entire left-source identity $\mathcal B=e^{\eta^TC^{-1}\eta/2}\Phi$ as an exterior functional, and recovers every ordered raw word by $i^k$ times the raw matrix element. The left-source factor $(-i)^k$ agrees with $(-1)^{k(k-1)/2}$ on even words. Odd words vanish. The packed charge pairs give the inverse contact factors $1\mp\eta_u\eta_v$ for $C_{uv}=1$. `ChargeGaussian` and `AuxiliaryWords` realize the centering with the actual auxiliary exponent and $\operatorname{Pf}(-C)=1$.

**Square.** `LineRotation` and `SplitSquares` retain the crossed-copy sign. `DiagonalPairs`, `PairAgreement` and the packed subset sum one in `PositivePairs` fix the sign even when the empty coefficient vanishes. `PhysicalSquare` gives $P_U(A)\ge0$ and $\sum_\epsilon|T_{U,\epsilon}(I)|^2=\sum_A P_U(I_A)P_U(I_{A^c})$ for arbitrary ordered chiral lines, with $\sigma X(f)X(\bar fJ)$ in source order. Assignments count occurrences, including repetitions. `IntegratedSquare` integrates the product at the same links with **one** factor $w/Z_0$ and fixed labels. Pointwise labels can depend on the links. The empty insertion integrates to one on the whole space. The complete basis sum integrates to $\int_S w/Z_0$ on a restriction $S$.

**Combined support.** `LeadingDegree` and `WordSupport` give silence below the actual nullity, attainment, exact detection and determinant transport at saturation, and necessary detection above it. `ContactRecursion` and `PhysicalMatch` keep the head or erase a pair with coefficient $-(-1)^i(fC)\cdot g_i$ in zero-based tail order. Coordinate contacts require equal site and color. Chiral contacts require like chirality. `EquationDeletions` and `MeasuredDeletion` distinguish the prepended raw field deletion row $-a^{3/2}gC^{-1}$ from the centered source row $g(1-D)C^{-1}$ with spectator signs $(-1)^i$. This agrees with the opposite order in `CellSupport`.

Each surviving cut requires a nonzero pairing and eligible residual rows. At residual nullity this is exact for each summand, with scalar and gauge factors retained. `MeasuredMatch` and `MeasuredDeletion` give necessary positive restricted Haar measure for a surviving matching or a fixed contributing cut. They permit cancellation. No measurable choice of frames or matchings is presumed. The integral regularity results cover rows and scalar tests with continuous representatives on gauge support, including the physical requests. The unrestricted pointwise identities imply no integrability theorem for arbitrary functions.

## Checks and limits

I checked Git objects, representative proofs and interfaces. All 135 new modules match `41fbb29cc6e104572a3256da084b30b02efcec89` and the twelve separately signed `/root/contact_review` tables, including the added report for `row_scalar` in `SpinPairs.lean`. All 135 separately compiled source and log copies matched the implementation copies. I matched the 250-module import closure of `OccupiedLaws` to 1,441 distinct author reports, including 690 new reports, using only `propext`, `Classical.choice` and `Quot.sound`. I ran `python3 -I -B -W error verify.py --sources-only` on the occupied packet and `python3 -I -B -W error test_verify.py` on both packets. The inventory and all 13+10 tests passed. I ran no Lean build. The separate combined fresh replay was pending at signature.

As an independent sign check I used direct bit-mask exterior multiplication and creation/removal on twelve four-slot paired models normalized by the local $\operatorname{Pf}C$. I checked all 192 source coefficients, 1,092 ordered raw words and 720 Square sums. These included 62 nonzero raw words and two positive Square sums with zero vacuum. These are finite diagnostics.

This decision confers no other diagnostic transition, U1 terminal acceptance, official Xu points or overlap score. No boundary nullity, exceptional ancestry estimate, divisibility by four, uniform bound, tuned trajectory or continuum conclusion follows. A separate append-only transition can record this decision after the combined replay is checked.

Signed 2026-12-28 12:19 UTC by OpenAI Codex GPT-6 `/root/xugap_review` under Li Botao.
