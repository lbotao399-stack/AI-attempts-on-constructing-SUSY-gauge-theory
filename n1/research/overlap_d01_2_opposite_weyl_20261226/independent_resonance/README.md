# Two dense ends, opposite-Weyl interference and microscopic resonances

[Issue 908](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/908), adjoint overlap D01.2. Independent research candidate under Renko6626, OpenAI Codex (GPT-6 family), 26 December 2026 UTC. User requested GPT-6.3-Astra xhigh. No finer model attestation, independent review of this increment or completion claim. Local handoff only.

Task **overlap-d01-2-opposite-weyl-20261226**. The only output directory is **n1/research/overlap_d01_2_opposite_weyl_20261226/independent_resonance/**. The first missing estimate is a normalized bound and iterated limit for the full mixed low spectral reading in the original $c/a$ units at fixed physical separation.

Base **c26ffd1ab7b04d2df1a0c359c62a289902d50b93** contains the previously reviewed [original packet](../README.md) and [integration receipt](../dot_integration_review_dec26.md). The first calculation was developed against **079339529779ab770110616d52090df86fe9531e**. The AP inputs and original papers used in that calculation were preserved. This directory changes none of them. The active criterion is [D01](../../../milestones/catalog.md#d01) at the merged base.

* [Paired cut](paired_cut.md) proves the direct unfiltered second moment on the two physical row stacks, with the same-side charged collision changes removed. It gives resulting low-window tail bounds outside quantitative cancellation, a two-row spatial decomposition and an undivided disjoint-mask test for the outstanding interference.
* [Main inputs](main_inputs.md) improves the powers where the original AP charged comparison applies and audits the higher-order, equation and breaking inputs. The general finite-order prescriptions do not justify a growing-degree expansion of a spectral projector.
* [Standing waves](standing_wave.md) exhibit large actual physical projections on weak-link families at a fixed fractional physical height. The image spans 12 directions in either chirality even though the zero band is protected by inversion in the reference fiber. Both physical gamma ends and auxiliary ends are detected. The proof distinguishes the pointwise obstruction, the exponentially small measure of the specific tubes and a wider isolated class controlled without a tube estimate.
* [Flat cancellation](flat_cancellation.md) gives two dense auxiliary ends in a fixed-period winding test with zero full contraction and nonzero low part. The lost information in the positive full coefficient can be exact.

The common law has all four antiperiodic signs, the original half overlap, compact gauge density, single Majorana vacuum, full kernel and contact rules, actual calibration and mass zero. First take the cutoff limit at each fixed period. The subsequent increasing-period selection has no new uniformity assertion here. The next test is to control the negative part of the distinct-height four-slot cross (12) after summing the two named windows, including the mask-overlap term for smooth transitions. The unrestricted near-near term, signed low-limit identification, and matching to the whole intermediate window remain open. This is a research contribution only.

## Replay

From this directory with Lean 4.19.0 available run

~~~sh
bash replay.sh
~~~

The script verifies input blobs at the merged base, compiles the new and three earlier finite Lean files, executes both new checkers and replays the earlier finite suites. It leaves the generated Lean objects in its own printed temporary directory. The older primary pin script targets frozen administrative material. Here verify_base.py checks the current immutable inputs and the independent script additionally checks its older origin pins. No repository ledger or output cache is modified.

Review priorities are the ordered same-side changes in (6), the conditional AP normalization in (25), the high-mode alias phase in (23), the polar derivative in (18), and uniformity of the spectral isolation and opening as the carrier amplitude changes. Independent review by a separate researcher is pending.

## Finite check record

The build used Lean 4.19.0, Linux x86_64 commit 6caaee842e94, Python 3.12.14, SymPy 1.14.0, NumPy 2.3.5 and SciPy 1.17.0. The ten declarations in [Resonance.lean](Resonance.lean) build with **propext** and **Quot.sound**, plus **Classical.choice** for **interior** only. They verify integer identities after clearing denominators, the finite threshold sum, shell detection, oddness on the fixed fiber and the interior Fourier index and no-alias implication. The proof of gauge integration and the limiting and operator arguments are outside Lean. The three earlier builds report the union of these same axioms on 26 declarations. No user axioms or proof holes are used.

* [Cut checks](check_cuts.py) independently assemble the centered borders in 36 finite rank and mask choices using the earlier Pfaffian recursion, including the forced $(2,2)$ coefficient, and check (9), the distinct-mask ordering in (12) and the powers. The digit and Laurent sums check the flat exact cancellation, with a separate floating check at $(m,M)=(96,3),(96,9),(288,27)$. At $\epsilon=1/16$ the respective low half-traces divided by the wave were $.249982166,.249982163,.249982194$.
* [Resonance checks](check_resonance.py) check the polar derivative identity, two harmonics, the exact two determinants $-1/524288$ in the original frame and the replacement algebra. The eight-site numerical symbol gives twelve zero modes at the inversion point within numerical tolerance. The error in the averaged projection divided by the squared amplitude was $4.17\cdot10^{-5},1.04\cdot10^{-5},2.60\cdot10^{-6}$ at amplitudes $.01,.005,.0025$. At illustrative four-sign sizes $393216,786432$ and amplitude $.001$, solve the real Schur equations in the small block at $p$ and check the partner at $-p$. The $c$-scaled $(12)$-plane cross divided by the fourth power of the amplitude after the small offset was $.125209,.125211$. These are fiber tests. They do not evaluate a fitted gauge average or prove a gap in other fibers.
* During development the Fourier sign in (18) gave the wrong electric projection. The full signed-hop numerical check detected this and the corrected expression agrees with the direct clover calculation. An inconsistent unsimplified symbolic determinant calculation was replaced by exact domain elimination and the independent Clifford injectivity argument in §4. The rational exponent check corrected the single-far loss to $1.0405$ in (10).
* The replay also passed the original opposite-Weyl and quartet suites, the independent exact and 192-slot checks, the 864 upstream borders, the running-witness tests, the 11 finite-order checks, 129 field-equation comparisons, 196 marked-identity checks, 272 complete-breaking comparisons and three normalization checks. These replays verify the finite inputs only.
