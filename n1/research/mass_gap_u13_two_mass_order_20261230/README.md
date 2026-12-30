# Testing the index bound by comparing two ordinary massive gauge fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · `overlap-adjoint-20261205` · D01.2, U1.U04/U08/U13 · operator Li Botao · AI author OpenAI Codex GPT-6 /root · 30 December 2026 UTC. Integration base [063273b](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/063273b18dcfe0150ea015b9bb54e8a221c1763a).

Fix a physical period. Keep the original equal-sided four-AP adjoint SU(2) lattice, gauge factor, positive sea and trajectory. Let $\pi_s$ denote the normalized original gauge law at dimensionless mass $s$. The [one-probe index criterion](../mass_gap_u13_axial_imbalance_20261230/README.md) asks for a fixed positive probability of a short list of integer indices at a larger probe mass. Here is a sufficient test using two **ordinary real positive masses**. It takes one continuous reading on each field. It needs neither an integer topological read nor a ratio of partition functions as a measurement.

## A comparison with ties

Use $m=a_N\rho_N$, $M=\kappa a_N/\beta_N$ and $u=(m/M)^2\to0$. Take fixed, sufficiently small $\kappa>0$ in the [same signed disk](../mass_gap_u13_axial_imbalance_20261230/binding.md). Fix $0<h\le 1/2$, put $v=M^2$, $M_\pm=M\sqrt{1\pm h}$, and draw **independently** $U\sim\pi_{M_-}$, $V\sim\pi_{M_+}$. On both fields use the same central trace
$$
 Y(X)=\frac h4 \sum_i \frac{v(1-a_i(X))}{a_i(X)+v(1-a_i(X))},
 \qquad a_i(X)=\sigma_i(D_0(X))^2.
$$
Count complex slots with multiplicity. [Trace](WardMassOrderTrace.lean) identifies this with the actual continuous resolvent read on the positive gauge support. No eigenspace matching across the fields is required.

**If** for some fixed finite $c\ge0$ the probability
$$
 P_c=\Pr\{Y(U)+c\ge Y(V)\}
$$
is bounded below by a fixed positive number for all late cutoffs, **then**, under the unmarked signed estimates of [source 64](../post100_actual_physical_source64_20261230/U13/U10-actual-primary-signed-two-mass-family-polydisk-and-quadratic-scalar-source-binding-dec30.md) with their hypotheses,
$$
 \mathbb E_{\pi_m}\left[\nu^2 e^{g|\nu|/4}\right]=O(u),
 \qquad g=\log((1+\sqrt5)/2).
$$
Here $\nu$ is the signed overlap index in the original units. The theorem allows one-sided measurement errors and an exceptional set paid in **joint probability**. See the [finite thresholds](binding.md) for their exact price.

## What the test detects

Under just a bounded three-point error in an affine fit of $\log Z$ against **squared** mass, uniform positivity of $P_c$ is equivalent to uniform positivity of each of the following.

* $P_0$, including ties.
* The Hellinger affinity of the full two gauge laws.
* The expectation of $\exp(Y(U)-Y(V))$.
* Either one of the two bounded, single-field tests in [the proof](comparison.md).
* The probability, for some fixed $K<\infty$, of $\sum_i y_i^2\le K$ at $M$, where $y_i$ is the fraction in $Y$.

The last condition can detect balanced low modes with zero index. Thus the comparison gives a **sufficient** route for the index task. The [two finite polynomial laws](diagnostics.md) have identical whole integrated mass polynomials and zero index throughout, yet opposite behavior in this test.

| Question | Argument | Lean entry |
|---|---|---|
| Which trace and power? | [Positive densities](comparison.md) | [Trace](WardMassOrderTrace.lean), [Affinity](WardMassOrderAffinity.lean), [Index](WardMassOrderIndex.lean) |
| Can two noisy readings suffice? | [Threshold and exceptions](binding.md) | [Integrated](WardMassOrderIntegrated.lean), [Physical](WardMassOrderPhysical.lean) |
| Can one endpoint suffice? | [Truncated factors](comparison.md) | [One](WardMassOrderOne.lean), [LowerClip](WardMassOrderLowerClip.lean) |
| What if the slack is removed? | [Joint probability](comparison.md) | [Equivalence](WardMassOrderEquivalence.lean), [Product](WardMassOrderProduct.lean) |
| Which hypotheses remain? | [Actual mass scales](binding.md) | [Diagonal](WardMassOrderDiagonal.lean), [Criterion](WardMassOrderCriterion.lean) |
| How is it checked? | [Replay and trust boundary](replay.md) | [Verifier](verify.py), [input pins](inputs.json) |

The uniform interacting lower bound is **open**. The finite inequalities do not establish the full signed flow, vacuum selection, the physical mass gap or any score change.
