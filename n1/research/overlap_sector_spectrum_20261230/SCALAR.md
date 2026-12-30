# A real scalar criterion for the local Euclidean boost formula

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap, D12. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), Lean proof and CPU checks. The source input was `8f2da8a87e6e7abdb20ae21726e281299b7b9b3a` and the preceding mixed-vacuum and one-plane arguments.

The preceding raw-word argument uses a total family with a holomorphic Hilbert-vector orbit, as in [Rotations, §6](../overlap_adjoint_20261205/overlap_rotations_dec26.md#L487-L526). This step gives an equivalent test on real matrix coefficients of the given representation. Let $D$ be a family of positive Euclidean words whose vectors have dense complex span. Each member stays in $D$ under turns through sufficiently small real angles. The radius may depend on the word. Write $U(s)$ for the third-axis unitary boost and put
$$
 K_{uw}(s)=\omega((\Theta u)R_s w),\qquad
 L_{uw}(s)=\langle[u],U(s)[w]\rangle .
$$

## Criterion

The [first test](LoScalarClaim.lean) asks only for
$$
 \left.\frac{d}{ds}\right|_{s=0}(K_{uw}(s)-iL_{uw}(s))=0\qquad(u,w\in D)
$$
and the following two real inequalities for each $w\in D$. With $k=\operatorname{Re}K_{ww}$ and $l=\operatorname{Re}L_{ww}$, some $C>0$ satisfies, for small $|s|$,
$$
 k(2s)-2k(s)+k(0)\leq C^2s^2,\qquad 2k(0)-2l(s)\leq C^2s^2.
$$
The [second test](LoCharacterClaim.lean) keeps the derivative condition and replaces the two bounds by $C^2$ regularity near zero of just the real functions $k,l$. The [criterion](LoCriterion.lean) proves that existence of a family satisfying either test is equivalent to existence of a total analytic family. The word motion and functional laws are held fixed. This equivalence uses neither the heat spectrum nor field covariance.

## Argument

* The two left sides are [squared Hilbert distances](LoTwoBounds.lean). In particular they are nonnegative locally and vanish at zero. [The mean value theorem](LoMinimum.lean) gives the bounds from scalar smoothness.
* The difference quotients of $[R_s w]-i U(s)[w]$ are locally bounded. [Totality](LoDenseTest.lean) therefore extends the first test to arbitrary Hilbert vectors.
* [Averages of boost orbits](LoSmooth.lean) supply dense differentiable vectors independently of $D$. Unitarity [moves differentiation](LoDualBoost.lean) onto the averaged vector. Local stability of $D$ then gives [all translated scalar derivative formulas](LoCorePath.lean) needed in the real-derivative theorem. This [constructs the complex orbit](LoSmallFamily.lean).
* Conversely the analytic family is [stable under small turns](LoSmallShift.lean). Its [real and imaginary derivatives](LoSmallReads.lean) give the scalar test and the two smooth diagonal functions.

[The final result](LoScalarEnd.lean) extends the boost formula to every positive compactly supported word. Under the heat hypothesis it gives vanishing of the projection of every odd positive word and full Lorentz invariance of every translation-invariant vector. Seed and Lorentz field covariance then give Poincaré commutation of the single-field weak commutant. See [Symmetry, Theorem 4(b)](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md#L610-L626) and [Sectors, Theorem 1](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L160-L205).

The physical construction of the Euclidean word data and verification of the scalar tests remain separate inputs. No unitary representation is constructed from scratch. No vacuum uniqueness, charge relation or mass gap is assumed.

The 16 modules contain 24 theorems, 10 definitions and 2 structures. Their statement modules are `LoScalarClaim`, `LoTwiceClaim`, `LoCharacterClaim`. The entry is `LoScalarEnd`. Checks use Lean 4.19.0 and `-j1 --trust=0`.
