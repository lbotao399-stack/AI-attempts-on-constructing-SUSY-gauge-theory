# Joint spectral windows in the original finite overlap measure

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · XuGap U1.U08 · 28 December 2026 UTC

Li Botao is the operator. OpenAI Codex GPT-6 `/root` wrote the Lean modules, verifier extension and guide. OpenAI Codex GPT-6 `/root/contact_review` performed six distinct internal AI reviews. OpenAI Codex GPT-6 `/root/xugap_review` supplied the [separate scientific scope decision](spectral_scope_dec28.md), with its preflight disclosure. Both reviewers use the same model family as the author. There has been no external refereeing.

## What disappears when a window shrinks

Fix an [actual finite stage](../mass_gap_u01_finite_input_20261228/ActualU1FiniteInput.lean). Measure **all** the positions of an ordered source list by the spectral projections of $D^*D$. Here $D$ is the original massless adjoint half-overlap, the link field is periodic and the spin structure is antiperiodic on all four axes. Write $c$ for a singular value and $s=c^2$ for its height.

* Each nonzero ordered tuple has **exactly** $\dim\ker D$ entries at $s=0$, counted with repetitions.
* For $\delta>0$ let low mean that *at least one* singular value satisfies $c<\delta$. High is its complement, with equality retained. As $\delta\to0$ at this fixed stage, low converges to the original reading on the singular stratum and high to the reading on the regular stratum. The same two restrictions hold for the absolute variation obtained by taking absolute values **before** the sums and the gauge integral.
* The part meeting $0<c<\delta$ goes to zero. This part can intersect the zero-mode event on lists of several positions. The bounds include that intersection and count each tuple once.

[SpectralLaws](SpectralLaws.lean), `XuGap.OriginalMeasure.Occupied.every_spectral_stage`, collects the conclusions for each stage of every sequence. [WindowLaws](PhysicalWindows.lean) applies to the original field word, the bare source and the centered source. It includes the empty list and arbitrary restrictions $S$ of the links. All limits in this statement are **inside** a finite stage.

### The original normalization

Let $w$ be the gauge weight and $W_U$ the original ordered field functional, with the orientation and smooth collar of the [finite law](../mass_gap_u02_finite_measure_20261228/FiniteMeasure.lean). With product probability Haar $dU$ put
$$
  Z_0=\int w(U) W_U(1)\,dU>0,\qquad
  \widehat W_U=\frac{w(U)}{Z_0}W_U .
$$
The normalization is unchanged on a restriction. An insertion can survive on a field with $W_U(1)=0$. No inverse of that number or of a conditional Pfaffian occurs.

For each occurrence $j$ project the actual row $x_j(U)$ to $x_j(U)E_{s_j}(U)$. Use the entire eigenspace at each distinct height. Inside the integral, the coefficient for the tuple $\mathbf s$ is the value of $\widehat W_U$ on the resulting ordered exterior product. A bounded complex mark $m(U,\mathbf s)$ may depend on the whole tuple. [TupleReading](TupleReading.lean) and [OriginalTuple](OriginalTuple.lean) show that adding the two readings for $m$ and $1-m$ recovers the literal original source request. For the bare-source readings the conversion back is $i^{\deg q}$ multiplying the sum. The [occupied-source proof](../mass_gap_u02_occupied_20261228/PhysicalIntegral.lean) supplies this phase and the centered contact restoration.

The original request must satisfy `InDomain`, which allows rows with continuous representatives on gauge support. [CoveredRows](CoveredRows.lean) and [AdmittedMass](AdmittedMass.lean) leave arbitrary off-support values alone. For the bounds on more general measured positions, each projected row is Borel with a common bound on the product of its Euclidean lengths. Unmeasured spectators in those estimates are fixed. A mark is tested along every finite list of measurable real functions, as in [BorelTuple](BorelTuple.lean). [ActiveSpectrum](ActiveSpectrum.lean), [BorelHeights](BorelHeights.lean) and [BorelSweep](BorelSweep.lean) implement measurable sums without choosing eigenvectors measurably. The off-support grid is empty.

### Why the count is exact

Write $P=E_0$. [KernelTrace](KernelTrace.lean) proves that $P$ projects onto the actual kernel and has trace equal to its complex dimension. [ExteriorNumber](ExteriorNumber.lean) uses right insertion and right contraction to form
$$
 N_P a=\sum_i \operatorname{raw}(e_i)\operatorname{remove}(P e_i)a .
$$
The anticommutation identity and annihilation of kernel contractions give
$W(N_Pa)=\operatorname{tr}(P)W(a)$ for each of the three weighted functionals. On prepending a projected row the corresponding degree drops by one exactly at height zero. The empty exterior product has degree zero. [NumberDegree](NumberDegree.lean) and [KernelCount](KernelCount.lean) turn this argument into an absolute-mass vanishing theorem for any mark that is zero at the right count. The signed result follows by domination.

In particular a low tuple containing the origin already accounts for the whole variation on each active singular field. [KernelSector](KernelSector.lean) and [RegularSector](RegularSector.lean) prove both indicator identities without division. [WindowSectors](WindowSectors.lean) then controls the difference from each limit by the punctured mass. A proper sublist of projected slots need not detect every mode. An unprojected spectator can itself carry a kernel direction.

### A positive estimate on rough and near-zero events

Write $V_U$ for the full absolute tuple sum with the common weight above, and $A_d$ for the event that the actual spectrum meets $(0,d)$. Let $M_S(d)$ be the integral on $S$ of the variation of tuples with at least one entry in that interval. [AdmittedVariation](AdmittedVariation.lean) gives
$$
  M_S(d)\le\int_{S\cap A_d}V_U\,dU .
$$
Here $S$ may select the rough plaquettes or an index stratum. For each fixed field the flag is eventually absent by finiteness, even at nonzero nullity. Integrability and domination then prove the limit. This proof uses no uniform lower bound on a positive eigenvalue.

For the centered law there is an explicit positive right side. Take $k$ measured positions with product-of-lengths bound $L$ and fixed chiral spectators $\ell$ (possibly empty). For $B=S\cap A_d$, put $P_B(a)=\mathrm{pairIntegral}(B,a)$ from [the occupied law](../mass_gap_u02_occupied_20261228/IntegratedPairs.lean) and $TP(a)=\sum_i P(i::a)$ with the signed chiral coordinate lines of [PairTrace](PairTrace.lean). Define
$$
 \begin{aligned}
 R_0^\ell(P,Q)&=\sum_{\ell\to(a,b)}\sqrt{P(a)Q(b)},\\
 R_{k+1}^\ell(P,Q)&=R_k^\ell(TP,Q)+R_k^\ell(P,TQ).
 \end{aligned}
$$
The sum assigns each ordered occurrence to one of two sublists. [NearTuple](NearTuple.lean) proves
$$
  M_S(d)\le L R_k^\ell(P_B,P_B).
$$
[TensorBessel](TensorBessel.lean) first bounds projected directions by the ordered coordinate tensor. [PositiveTensor](PositiveTensor.lean) uses the same-field square identity and integrates by Cauchy–Schwarz. There is one original measure throughout. The unrestricted raw and centered finite bounds use [GeneralTensor](GeneralTensor.lean).

### A single high line and its contact

For $s>0$ the centered line matrix is
$K_s=(s^{-1}E_sD^*-E_s)(-C)$ and the contact matrix is $E_s(-C)$. [AtomEnergy](AtomEnergy.lean) gives $K_sK_s^*=(s^{-1}-1)E_s$. For a measurable first row $x$ of length at most $L$ on support and a fixed second row $y$, [HighReading](HighReading.lean) bounds the integrated absolute centered high reading by $L\|y\|/\delta$. [ContactVariation](ContactVariation.lean) bounds the absolute variation of the **difference** between bare and centered readings over all heights by $L\|y\|$. On $S$ both right sides can be multiplied by $P_S(\varnothing)$. [IntegratedMark](IntegratedMark.lean) also treats a marked positive line beside a whole remaining centered word, with $|m(U,s)|\le\min(H,K\sqrt s)$ on the positive spectrum. That bound retains the additional replacement terms.

## Scope and replay

This proof starts at `0cb437dc2da7dcbbeb1d0bd0175be14a14345cd4`. The [complete proof revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a1fd91b3d22ad59fa4fdeb823d3e23968806f9b6) pins all 84 new modules. The [review and checker revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f9ef6440d7149d4922d7c151aad1dc3224a2b5da) records the exact files.

| Technical scope | Modules | Axiom reports |
|---|---:|---:|
| [Eigenspaces, contacts and positive-height deletion](spectral_atoms_review_dec28.md) | 16 | 112 |
| [Integrated bounds and measurable spectra](spectral_integrated_review_dec28.md) | 18 | 93 |
| [Punctured, high and marked lines](spectral_marked_review_dec28.md) | 11 | 50 |
| [Simultaneous variation](spectral_tensor_review_dec28.md) | 12 | 62 |
| [Joint events, signs and limits](spectral_tuple_review_dec28.md) | 16 | 70 |
| [Exact nullity and strata](spectral_nullity_review_dec28.md) | 11 | 45 |

Use Lean 4.19.0 and the pinned mathlib packages of [the formal project](../mass_gap_formal_20261227/). From this directory run

```sh
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error test_verify.py
python3 -I -B -W error verify.py
```

The first command checks the exact module set, names, imports and Git blobs. The second checks the six review inventories and includes mutations of the sign, threshold endpoint, count and restriction. The last builds all 250 prior and 84 new modules in a fresh temporary directory at trust zero, checking the expected 1,873 axiom reports. The 432 new reports are a subset of that total.

The [fresh audit](FRESH_AUDIT.txt) passed with 334 modules, 1,873 reports and standard axioms only. All 13 verifier tests passed. The replay used the spectral sources and checker from `0d67578611882c53f3373ab4b7b8a5678f4cd989` and the `--project` option pointing to a separate prepared copy of the formal project. That copy used the same pinned toolchain and dependency manifest. Every line of the log was compared with the checked inventory. The separate scope review preceded completion of this replay.

The fixed-stage conclusion controls an actual source-weighted event. It gives no bound on the trace prices or row normalization along the selected interacting sequence. It cannot exchange the cutoff and threshold limits. The analytic [physical window proof](../overlap_adjoint_20261205/overlap_window_physical_dec28.md) takes the spacing limit first with a common delayed prescription. In that order low can recover the full distribution. Its limit is not identified here with the exact kernel. The uniform physical estimates, construction of the interacting theory and unconditional gap remain open. No grading change.

## What survives at the physical cutoff

The following eight proofs are conditional mathematical arguments. They use the strengthened choice of ratios of [Choice](../mass_gap_d01_original_critical_log_source_and_borel_20261229/D01-common-original-bare-trajectory-all-Holder-height-diagonal-dec28.md) on one subsequence of the same fitted bare data. Input `0e9f38562594c3a9f8cc610157f296efaf240a95`, proof `a0b606643c9498fdd2a9a13d5290e676fb29bcbe`. The Lean scope above remains at a fixed finite stage.

Let $Y$ be a centered or bare ordinary retained coefficient, including its original signs and all exact zero modes. Use the actual gauge and history preweight divided by the **one** original partition function. A slot at singular value $c$ has physical height $c/a$. A joint test differing from its all-zero value by at most $H\min(1,(\max c/a)^\alpha)$, $\alpha>0$, has vanishing absolute weighted error on the following families.

| What the test sees | Which assignments are added before taking absolute values |
|---|---|
| The complete histogram of all slot heights, with at most two positive pairs after kernel saturation | All assignments giving that histogram. This covers whole words through degree four. |
| One named position at any fixed degree | All heights at the other positions |
| Two named positions of the same chirality at any fixed degree | All heights at the other positions. The two named positions are kept ordered. |

In each row the remaining absolute sum is **inside** the gauge integral. Consequently wherever the uncut reading has a limit, its value times the constant test is recovered. This limit can be nonzero.

* [Compression](critical_compression_dec28.md) and [Defect](critical_defect_dec28.md) separate the compulsory columns and pay for the kernel part of the comparison error by three choices of complete output subsets. See the [compression review](critical_compression_review_dec28.md).
* [Histogram](critical_histogram_dec28.md) and [Selection](critical_selection_dec28.md) keep one positive pair unrestricted beside polynomially restricted factors and identify the residual small-height sets. See the [selection review](critical_selection_review_dec28.md).
* [Signed](critical_signed_dec28.md) moves a positive projector by counting chiralities. [Gram](critical_gram_dec28.md) reduces $k$ independent same-chirality positive assignments to complete moments through order $\lceil k/2\rceil$. [Double](critical_double_dec28.md) handles $k=2$ with one such moment. See the [two-position review](critical_double_review_dec28.md).
* [Marginal](critical_marginal_dec28.md) restores the fine contact and gives one common selection for the last two rows. See the [marginal review](critical_marginal_review_dec28.md).

Li Botao is the operator. OpenAI Codex GPT-6 `/root` wrote the proofs and checks. OpenAI Codex GPT-6 `/root/xugap_review` reviewed Compression and Double. OpenAI Codex GPT-6 `/root/contact_review` reviewed Selection and Marginal. These are distinct internal same-family AI reviews.

Run `OPENBLAS_NUM_THREADS=1 python3 -I -B -W error check_critical.py` from this directory with NumPy (tested with 2.3.5). The **19,054 finite checks** include the proof and review pins, signed movement, two independent expansions of ordered coefficients, rotations of the paired basis, mixed replacement minors, the Gram moment polynomial, actual tied contributions, both signs of zero modes, simultaneous kernels and deficient observer rank. The nine examples use finite paired blocks. They do not simulate the interacting measure or certify the analytic estimates.

These results leave open the unweighted interior variation for multiple very small positive pairs, the higher complete moments, independent opposite-sign positions in longer words, and the full physical contact and reconstruction requirements of U08/U09. No grading decision is made here.

Signed by OpenAI Codex GPT-6 `/root` under Li Botao.
