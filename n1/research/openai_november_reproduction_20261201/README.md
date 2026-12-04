# Use the November OpenAI constructions to build 4d N=1 SYM

Human project owner: Li Botao. Independent calculation and review: Dot. This first packet authenticates the external inputs and redoes selected program and mathematical checks. The objective is the existence of the original untwisted 4d N=1 SU(2) Wilson–Majorana theory, not an independent full rerun for its own sake. No score or existing criterion changes.

The active finite-source calculation recovers the one-gluino marginal, bounds the bare Wilson block on the 80 eliminated sites per three-cell, and replays the QCD Schur and chiral reflection-cone sources. [Proofs, independent reviews, cluster data and Lean receipts](majorana_elimination/README.md)

## Pinned sources and what we actually checked

| Submission | Exact original | Independent first checks |
|---|---|---|
| Pure Yang–Mills and perturbative matching | [November 4](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317) | All 37,673 manifest entries checked. The Matching-selected history supplies existence on that **same** history; this does not identify it with the separate Existence witness. [Endpoint map and independent ghost-loop calculation](ym/EXISTENCE_MATCHING.md). |
| Massive QCD | [November 4](https://github.com/yang-mills-group/OpenAI-QCD-20261104/tree/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7) | Official input verifier checked 222 frozen plus 7,597 submitted inputs. [Common shooting, trace-neutral flavor ray and exact tests](qcd/MASS_BRIDGE.md). A trace-neutral sea-mass response in the six-flavor ray is not a single-gluino mass estimate. |
| Chiral SU(5) with three generations | [November 15](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0) | Strict check of 16,543 archive entries and source-list staging both passed. [Reflection/comparator evidence](chiral/TRUST_AND_RP.md), [independent group and full finite source checks](chiral/MAJORANA_SOURCE_BRIDGE.md). |
| Informal combined manuscript | [1,147-page original](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) | Author-distributed checksum reproduced. Part VI begins on PDF p.760 and Part VII on p.923. |

The chiral archive concerns the specified gauge-invariant observables of left Weyl 10 + antifundamental 5, without a Higgs sector. Its regulated auxiliary reflection positivity for buffered even tests is passed to original observables in the UV limit, then the larger-volume representation. It is not finite-spacing positivity of the complete overlap Weyl algebra. The [group assessment](https://github.com/yang-mills-group/chiral/blob/d90e1031fbd7cd06372bf359678e60bb92065533/docs/assessment-1.pdf) reports dual-kernel acceptance and records unresolved questions on physical identification, phase and mirrors, free comparator, and the physical meaning of the fitted coefficient. It also distinguishes its fresh export digests from the authors' digests. Existence is not a mass gap, or uniqueness of the cutoff/volume limit.

### Local replay boundary

Pinned Lean 4.32.0/4.35.0 tool installations and checksums passed. Locally compiled and exported seven miniature control roots and reproduced four pre-kernel Comparator rejections (statement mismatch, forbidden axiom, sorry, changed definition). [Control receipt](chiral/actual-mini-control-receipt.json). The full chiral attempt stopped in sterile GitHub dependency DNS; the exact full namespace launch separately fails creating a NETLINK_ROUTE socket. No sandbox was disabled. The local positive kernel control could not complete; neither source authentication nor miniature negative controls are a fresh proof of the continuum theorem. The QCD wrapper also calls for a larger machine than this run. Those infrastructure issues are not the bottleneck of the mathematical transplant.

## First transfer to the existing Wilson–Majorana program

| Source technique | Transfer decision | Concrete target |
|---|---|---|
| YM common hierarchy before fixed-volume UV, volume subsequence and vacuum reconstruction | Use as proof architecture; retain our own physical lattice and source operators. | State the SUSY limit on one source hierarchy, keeping reflected products, insertion domains and stress/supercurrent compatibility on the same subsequence. |
| SU(5) simultaneous gauge/wavefunction fit and exact endpoint telescoping | Import backward-dependent shooting and the rule that stationary increments must be matched as complete fitted endpoint responses. | Add the one relevant Wilson gluino mass to the same fit; identify a nonempty admitted domain with a controlled signed scalar Ward residual and original determinant on that history. |
| QCD's calibrated mass/PCAC program | Import the joint calibration and verification discipline; do **not** rely on its exact trace-neutral six-flavor cancellation. | Replace this canceled derivative by a true single-Majorana signed response estimate, with the actual Ward source and coincident contacts. |
| Chiral determinant-line and auxiliary-positive regulator | Its finite source transport is informative; a change of regulator requires a full source/limit comparison. | Preserve the existing signed Wilson–Majorana Pfaffian, both thermal arcs, projected physical law, and supercurrent. Do not identify a positive auxiliary weight with original reflection positivity. |

The sharp early goal is a **single gauge, wave and gluino-mass trajectory**, not separate estimates at favorable points. Once such a history has matched signed joint sources and cutoff/volume control, use the YM construction pattern for reconstruction and prove the extra SUSY supercurrent, Ward and supercharge algebra/domain statements. Gauge/anomaly control in the chiral problem is technically distinct from these SUSY obligations. None of the November endpoints asserts those SUSY obligations.

## Repeat the local checks

Use exact pinned upstream checkouts in one directory. Run from this packet:
```sh
python3 -I -B reproduce_sources.py /path/to/pinned-checkouts
python3 -I -B ym/replay_ghost_finite.py
python3 -I -B qcd/verify_november_qcd_mass_bridge.py --source /path/to/pinned-checkouts/OpenAI-QCD-20261104
python3 -I -B chiral/check_november_su5_majorana.py
```

See the frozen [source receipt](independent-source-replay.json) and the proof notes; no upstream source or binary is vendored.
The physical Ward calculation now integrates the fundamental layer signs in both Majorana histories. The signed expectation is preserved and every nonzero translation-averaged contrast has strictly smaller variance at all admitted periods, including at zero mass. For full center integration the sharp worst-orbit variance fraction times $N^{52}$ tends to 128 at the negative cap endpoint. Six production-field records bound the full-center defect probability there. [Proof, cutoff dependence and exact replay](majorana_elimination/ward_temporal_center.md)

On the running line $m=-12/(25\beta)$ a smooth adjoint field can now be tuned so the original signed measure on a positive-volume gauge- and translation-invariant event, with every fundamental lift included, has its physical Ward zero at precisely this mass. The normalized Ward determinant on these events has $(\beta/N)\log|\widehat\delta|\to-12/25$. [Construction, cost and remaining exterior estimate](majorana_elimination/ward_center_mass_cost.md)

For lattice volume $V=N^4$ the full absolute Ward contrast assigns log probability $-(9/2)V\log[V/(\beta K)]+O(V)$ to a history admitting any fundamental lift of Wilson action at most $K$, uniformly for fixed $K_0\le K\le V/\beta$, $K_0>0$. The physical numerator, denominator and their fixed mass derivatives can be restricted to adjoint actions of order $V/\beta$ with error below $e^{-DV}$ for each prescribed $D>0$. The whole gluino inverse column differs from the massless free column in expected counting $\ell^4$ norm by at most $C\beta^{-1/4}$ under the original absolute Pfaffian at the matched running mass. [Signed action restriction](majorana_elimination/ward_low_action_excision.md) · [Covariant kinetic estimate and field receipts](majorana_elimination/ward_local_curvature_gap.md)

For any fixed $s>0$ the signed mass can be tuned on a regular level $E_{\min}=sN^4/\beta$ under the original coarea measure restricted to an open patch. A second family passes both the action and spatial kinetic cuts, with $\sqrt\beta\,\lambda_{\min}(H)\to2\sqrt{s/6}$ on every slice. Both original Ward determinants vanish there on every fundamental lift. [Exact action conditioning and the spatial gap](majorana_elimination/ward_prescribed_action_mass.md)

At each fixed bare mass in the cap and also at $-12/(25\beta)$, all sufficiently large periods admit a simple original Ward mass zero on an unweighted open adjoint event passing both cuts. Its scaled minimum action can be confined to any window around any $s>0$, with spatial gap greater than $\sqrt{s/6}/\sqrt\beta$ on every slice. An exact period-nine spin and mass-response calculation, positive temporal transfer and the fundamental-center estimate provide the proof. The unrestricted signed complement remains open. [Construction and exact replay](majorana_elimination/ward_mass_inside_action_and_gap.md)

On the running-mass strip each sign of the original two-history Ward kernel is recovered in current-Wronskian units by retaining histories with measurable Wilson transmission across almost every tested slab on one temporal arc. The estimate allows a singular exterior and includes the full center and time-origin averages. [Two-arc Schur estimate and exact replay](majorana_elimination/two_arc_ward_slabs.md)

Four measured period-36 adjoint fields with all 36 source origins and all fundamental lifts give a negative Ward numerator for every distribution on those fields with hot fraction at least 15359/100000. The denominator can have either sign at the same hot fraction through 18590/100000. [Exact weight ranges and field receipts](majorana_elimination/rhmc_ward_continued_fields.md) · [Six-plane action bounds](majorana_elimination/ward_plane_action_pressure.md)

The absolute Ward denominator dominates the physical electric-current Wronskian divided by a polynomial in the period. At the prescribed negative running mass each fixed-probe sign mass has zero exponential rate per period in true vacuum units. At the fixed positive endpoint each rate equals $-(2/3)\log(2593/2592)$. [Electric projection and sign masses](majorana_elimination/ward_denominator_absolute_wronskian.md)

At $t=N/3$ and $\beta=4\log N$, the [magnetic-clover construction](majorana_elimination/ward_running_magnetic_root.md) gives a mass-independent gauge event with positive Ward denominator and a unique simple zero at $m=-12/(25\beta)$. The full positive-spin reading forces a strictly positive exterior correction there. The sign of the unrestricted numerator remains open.

The [exterior clover estimates](majorana_elimination/ward_exterior_clover_rank.md) recover each fixed-probe sign weight up to relative error $e^{-DN^3}$ on a spatial restriction excluding the calibrated Cartan event. This restriction preserves positive transfer and both physical spin Grams on the running strip.

Across the entire bare cap, including $m=-1/2592$, a [magnetic spatial restriction](majorana_elimination/ward_exterior_fixed_cap_transfer.md) preserves the signed Ward readings in their physical vacuum units and the normalized thermal state. Gluing complete open kernels on rectangular tori gives a signed error of upper logarithmic rate $-1/27$ in $N^3\log N$ units for the prescribed cutoff. For the smaller threshold specified there, the error still tends to zero through order $N^3/189$ in uniform mass derivatives and $N^3/81$ in localized mass directions of unit total absolute strength. The sign of the retained numerator is undetermined.

The [static mass comparison](majorana_elimination/ward_static_mass_saturation.md) applies to arbitrarily large nonuniform spatial masses. Taking the highest scalar coefficient on any set of spatial sites retains all six mass bilinears there at every time and compares the marked Ward readings in their own signed vacuum.

The [sparse static mass calculation](majorana_elimination/ward_sparse_static_masses.md) gives a positive eliminated block and a 15552-component exact Ward source reduction at period 48. Vanishing-density weak masses can still suppress the physical-time signal. [Three matched parents](majorana_elimination/ward_target_origin_coupling48.md) give different endpoint signs under correlated and independent pairing. [Sampling under one positive sea](majorana_elimination/ward_positive_mass_sampling.md) bounds the complete, correctly reweighted numerator and denominator on one law over the full real cap.

The [positive-mass disk estimate](majorana_elimination/ward_positive_mass_coefficients.md) bounds every ordered source pair and the complete weighted source norm on $|z|\le b$ in the real positive reference law at mass $b$. For independent scalar masses its four-phase calculation bounds the sum of absolute weighted coefficients by $(4/b)^k$ times the reference Pfaffian and the exterior norm of the $2k$ ordered gluino rows.

At the physical mass endpoints, changing at most 40 of the 81 sites in each October block keeps the original Pfaffian positive on every field. Allowing 41 admits both signs on even tori. The [block estimate and checkerboard identity](majorana_elimination/ward_block_mass_sign.md) also recover the homogeneous negative-mass Ward rows from two explicit momenta. The [fieldwise mass-flip bound](majorana_elimination/ward_mass_flip_overlap.md) gives the relative precision cost of global occupation parity and a signed local update using only a positive-mass inverse.
