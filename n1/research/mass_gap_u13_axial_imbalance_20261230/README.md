# From a fixed probability at one test mass to the physical index bound

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · `overlap-adjoint-20261205` · D01.2, U1.U04/U08/U13 · operator Li Botao · AI author OpenAI Codex GPT-6 /root · 30 December 2026 UTC. Work started on `13027bfc440512927ac9bce7238d2fcc15064685`. The comparison to sources 64 and 65 uses [main at 34c8d15](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/34c8d15bb11f5c5d48b163cc8bfacfe922470d19).

Fix a physical period, the original equal-sided four-AP adjoint SU(2) lattice and the unchanged gauge sampler. Let $\nu$ be the **signed overlap index** in complex slot units. Write $\pi_m$ for the original normalized positive probability at the dimensionless mass $m$. The observable of interest is the uncentered second moment. It is the variance when reflection makes the mean zero.

## Main result

Use the [signed analytic estimates](binding.md) on the original unmarked mass polynomial. These are the higher scalar and compensated empty estimates of [source 64](../post100_actual_physical_source64_20261230/U13/U10-actual-primary-signed-two-mass-family-polydisk-and-quadratic-scalar-source-binding-dec30.md) under its stated primitives. **No size bound on any of the three quadratic coefficients is an input.**

Keep the positive physical sea $m=a_N\rho_N$, with $\beta_N\rho_N\to0$. Use one auxiliary positive mass $M=a_N\kappa/\beta_N$ with small **fixed** $\kappa>0$. Only the mass changes between the two integrals. Set $u=(m/M)^2$. Under the indicated estimates the following are equivalent, uniformly at this period for late cutoffs.

1. $\mathbb E_{\pi_m}\nu^2=O(u)$.
2. Some list $S_N$ of at most $J$ integers has $\pi_M(\nu\in S_N)\ge p$, with $J<\infty$ and $p>0$ fixed. Even the **locations** of the integers may change.
3. For $h=\log((1+\sqrt5)/2)$,
   $$\mathbb E_{\pi_m}[\nu^2 e^{h|\nu|/4}]=O(u),
   \qquad \mathbb E_{\pi_M}[\nu^2 e^{h|\nu|/4}]=O(1).$$

In particular, a fixed positive probability of agreement with **any bounded-range guess** at the probe suffices. A guess may use the same auxiliary history. There is no prescribed rate of disagreement, comparison with a zero-mass history, signed estimate on the guess, or weighted exceptional set in this sufficient condition. At the smaller physical mass, a mere positive probability or even convergence of the zero-index probability to one would be insufficient. A [finite polynomial example](diagnostics.md) distinguishes the scales.

The change of scale is important for the [fixed-record result of source 64](../post100_actual_physical_source64_20261230/U13/U10-actual-bounded-fixed-record-topology-recovery-Skellam-variance-receiver-dec30.md). That result obtains a rate from a rate at $m$. Here a **constant** success probability is used at $M$. The proof uses a finite positive trigonometric kernel and a cancellation involving four real mass pairs. It does not need a Skellam approximation, a derivative of an extracted log, chirality exchange symmetry, or divisibility by four.

## Proof guide

| Step | Content | Main Lean entries |
|---|---|---|
| [Original polynomial](original.md) | A skew Pfaffian with two independent complex masses, orientation through singular massless backgrounds, exact integral and massless support | [Tilt](WardImbalanceTilt.lean), [Complex](WardImbalanceComplex.lean), [Origin](WardImbalanceOrigin.lean) |
| [Finite inequalities](criterion.md) | Positive exponential tests, a finite Fourier witness, the golden ratio, two masses and the converse | [Window](WardImbalanceWindow.lean), [Tail](WardImbalanceTail.lean), [Return](WardImbalanceReturn.lean) |
| [Analytic input](binding.md) | Which bounds on the genuine signed polynomial give the hypotheses and how they scale | [Local](WardImbalanceLocal.lean), [Arc](WardImbalanceArc.lean), [Samples](WardImbalanceSamples.lean) |
| [Other sufficient conditions](applications.md) | Modulo eight, one-sided errors, a fixed success probability on a marked record, and overlap of two positive laws | [Coarse](WardImbalanceCoarse.lean), [Agreement](WardImbalanceAgreement.lean), [Tangent](WardImbalanceTangent.lean) |
| [Checks and limitations](diagnostics.md) | Exact contact signs, finite laws and original link computations | [Exact](check_exact.py), [Laws](check_laws.py), [Links](check_original.py) |
| [Replay](replay.md) | Pinned dependencies, trust-zero compilation and reports | [Verifier](verify.py), [Inventory](inputs.json) |

All Lean results are finite inequalities with explicit hypotheses. The asymptotic specialization, connection to the occupied source roster, marked-record extension and comparison of positive laws are written arguments. The passage from a bounded list to the physical estimate uses only the indicated one-sided estimates on finitely many evaluations. The converse uses additional evaluation points from the same disk.

## Remaining physical question

Prove that some bounded number of index values retains positive probability at $M$, or supply one of the other criteria on the actual interacting trajectory. The present work does not establish that probability. The analytic Local and Connected primitives of the signed source keep their own scope. The result concerns the global index term. It does not bound the balanced near-zero spectrum, construct the selected continuum sector or supply an unconditional mass-gap theorem. No grade is changed.
