# Local rotation from real first derivatives and scalar tests

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap, D12. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), Lean proof and CPU checks. The source input was `8f2da8a87e6e7abdb20ae21726e281299b7b9b3a` plus the invariant lift, Lorentz corner and local Euclidean germ proofs.

This supplies the local holomorphic rotation in the preceding argument from real tests. It addresses the use of [Symmetry, Theorem 4(b)](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md#L159-L167) in [Sectors, Theorem 1](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L160-L205). The family, changes of center, full-turn parity and local rotation identities must still be established on the physical hierarchy.

Write $U(s)$ for the third-axis boost of rapidity $s$. In a chart at each angle let $G(x)$ represent a rotation by $x$ about the origin. At $x=0$ it gives the starting word, and its values for small $x$ agree with the turned words after recentering. Each chart can have its own radius.

* [Strong version](LoFirstClaim.lean). At every $x$ inside the chart the derivative is $G'(x)=q$ and the derivative of $s\mapsto U(-s)G(x)$ at zero is $i q$. Then $W(z)=U(-\operatorname{Im}z)G(\operatorname{Re}z)$ is holomorphic inside the disc. The [three error terms](LoIncrement.lean) are a real remainder, a boost remainder, and a mixed term controlled by strong continuity on $q$. [The proof](LoDifferential.lean) needs no operator-norm continuity and no derivative of $q$.
* [Scalar version](LoWeakClaim.lean). The chart is a continuous real path, with no derivative of $G$ assumed in Hilbert norm. A dense family of test vectors $v$ has boost derivative $w$ at zero. For every rapidity $y$ and every $x$ inside the chart the scalar derivative is
  $$
  \frac{d}{dx}\langle U(y)v,G(x)\rangle
    =-i\langle U(y)w,G(x)\rangle.
  $$
  The test family may depend on the chart. Only the scalar test formula and change of center are used inside the radius. Values of the continuous path outside the radius can be supplied by extending a smaller chart constantly at both ends.

For the scalar version, [integrating](LoSliding.lean) over $[x,x+b]$ identifies the derivative of a boosted integral by testing against that dense family. [The fundamental theorem](LoPrimitive.lean) upgrades this to a strong derivative because the candidate derivative is a continuous boost orbit. The resulting [moving integrals](LoWindow.lean) satisfy the strong version. After division by $b$, strong continuity gives [uniform convergence](LoAverage.lean) on the smaller disc as $b\downarrow0$. [The limit is holomorphic](LoFirstEnd.lean). The original maximum principle thus gives Lorentz invariance without assuming any complex continuation for the moving word.

Under the additional field hypotheses Seed and Lorentz covariance this implies Poincaré commutation of the weak commutant. The argument is independent of uniqueness of the vacuum, the charge relations and a mass gap.

The 12 modules contain 27 theorems and 11 definitions. Their entry is `LoFirstEnd`, with separate statements `LoFirstClaim` and `LoWeakClaim`. The checks use Lean 4.19.0, `-j1 --trust=0`, and the previous checked objects.
