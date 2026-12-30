# Uniform soft determinant pressure from one physical mass response

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · Task overlap-adjoint-20261205 · U1.U04/U08/U13 · even all-AP adjoint SU(2) overlap · original measure. Human operator Li Botao. AI author OpenAI Codex GPT-6 /root. Finite input `1776054202219dd3a510b56df618bd9046c7707b` and the [ordinary determinant proof](../mass_gap_u04_actual_ward_gram_20261230/README.md) at `2476233047e956928bff0bae7ad141cf84db8288`. Research only.

The useful threshold for the positive determinant majorant is a small fixed multiple of $a/\beta_N$. At that radius the extensive quadratic part of the ordinary positive-mass free energy can be large. We cancel it **exactly**, including its finite-cutoff coefficient. The remaining test uses ordinary probabilities and their first derivatives at a single positive mass. It includes every lattice slot, zero modes and endpoint modes.

## Finite result

Let $h_i$ be the squared singular values of the massive overlap matrix, $N$ the number of complex slots, $g$ the original gauge weight and $dU$ the link law. Set

$$
P_p(b)=\int g\prod_{i=1}^N(h_i^p+b^{2p})^{1/(4p)}\,dU,\qquad Z_m=P_p(0).
$$

Take $0\le m\le1$, $Z_m>0$, $0<v<1$, $s^2=m^2+v(1-m^2)$. Under the ordinary, normalized, positive mass-$s$ law $\pi_s$, form

$$
Y=\tfrac14\sum_i\frac{v(1-h_i)}{h_i+v(1-h_i)},\qquad
B=\log(Z_s/Z_m)-\mathbb E_sY,\qquad
D=\mathbb E_s\exp(\mathbb E_sY-Y).
$$

The [main comparison](WardResolventControl.lean) and [radius formulas](WardResolventRadius.lean) give

$$
\frac{P_2(\sqrt{v/(2e)})}{Z_m}
\le e^{Nv^2/(8e^2)}\, e^B D,\qquad
e^B D\le\frac{P_2(\sqrt v)}{Z_m}.
$$

The radii differ by a fixed factor. The first scalar cost is bounded at fixed physical volume and $v=c^2 a^2/\beta_N^2$. The [mass derivative identity](WardResolventCancel.lean) computes $B$ from a value and a derivative after subtracting **any** multiple of squared mass. With bounded compensated data, uniform pressure at some fixed positive radius factor is equivalent to bounding this one lower exponential moment at some fixed positive factor. No assertion of equality at one and the same radius is needed.

The [finite score test](WardResolventFinite.lean) replaces $D$ by a sum of at most $N+1$ event terms, within a factor $e^{1/(1-v)}$. Each non-null term uses a probability and the slope of its log under a variation of ordinary mass. A [recursive alternative](history.md) bounds the same moment through conditional responses, with only a linear cost for a positive exceptional part. The [word conclusion](WardResolventWords.lean) applies at **the original mass** to continuous ordered linear rows under the stated cost bound.

## Reading and verification

- [Comparison for all positive integers $p$](comparison.md) uses powers of one positive resolvent. It has a sharp lower constant at a zero slot.
- [Physical mass and scalar cancellation](physical.md) accounts for the unit slots and the precise analytical input from the original mass disk.
- [Event derivatives, conditional bounds and the finite sum](history.md) specifies the information still needed on the original law.
- [Examples and obstructions](checks.md) includes an exact hidden-binomial test and computations on actual finite gauge backgrounds.
- [Replay](replay.md) inventories the proofs, named axiom reports and test commands. The Lean namespace is `XuGap.WardResolvent`.

**Open step.** The selected interacting law still needs a uniform estimate on $D$ or on the equivalent finite sum. The scalar cancellation alone cannot give one. No continuum bound, general composite source estimate, new grade, unconditional mass gap or change of regulator is claimed.
