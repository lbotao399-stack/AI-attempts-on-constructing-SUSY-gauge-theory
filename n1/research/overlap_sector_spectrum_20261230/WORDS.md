# One Euclidean rotation plane suffices for the mixed-vacuum argument

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap, D12. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), Lean proof and CPU checks. The source input was `8f2da8a87e6e7abdb20ae21726e281299b7b9b3a` with the preceding invariant-lift, Lorentz, Euclidean germ, real-derivative and reflection proofs.

## Input

The [word data](LoRawClaim.lean) describe homogeneous Euclidean words in one plane. A point $z$ records Euclidean time in its real part and the third spatial coordinate in its imaginary part. Rotations act by $e^{is}z$, reflection by $-\bar z$. Each word has bounded projected support. A positive word has all its support in $\operatorname{Re} z>0$. Only positive words are evaluated in the Hilbert space.

* `Motions` gives the support bounds, composition of shifts and turns, reflection of a turn, parity under shifts, and the full-turn sign.
* `Functional` identifies the Hilbert pairing with the two-word kernel after reflection. It requires simultaneous rotation invariance for disjoint projected supports and continuity at zero of the scalar $s\mapsto\omega((\Theta w)R_s w)$ for each positive $w$. Forward shifts act by the spatial translation and the Euclidean time operator.
* `Total` assumes a total family of positive words for which the local boost formula is already known, as in [Rotations, §6](../overlap_adjoint_20261205/overlap_rotations_dec26.md#L487-L526). Each has its own radius and a holomorphic Hilbert vector agreeing with the turned word on the real axis and the unitary boost at $-iy$. The complex span of this family is dense before projection.
* The odd-word and group conclusions also require `Heat` to identify the Euclidean operators with the positive-time multipliers of the translation spectrum. The previous existence and uniqueness result supplies those operators from the forward spectrum. The Euclidean shift formula has to use the same operators.

## Results

1. [Reflection symmetry](LoSeparate.lean) follows by rotating a separated pair. [Scalar continuity implies norm continuity](LoScalarNorm.lean) because $\|[R_s w]\|^2=\langle[w],[R_{2s}w]\rangle$ locally. A [short real chart](LoLocalChart.lean) is extended constantly beyond a smaller interval. Every [test word](LoSeedWords.lean) then satisfies the reflection identity against that curve.
2. [The local boost formula](LoOrigin.lean) holds for **every positive word with compact projected support**, extending the small family as in [Symmetry, Theorem 4(b)](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md#L610-L626). The proof needs only a positive distance from the reflecting plane and a bound on the support. It uses no spectral hypothesis on the heat operators.
3. [The full circle](LoCircle.lean) is constructed for every positive word $w$ by setting $F_a=T_cR_a w$, where $c$ exceeds the bound on the projected support. The entire circle lies at positive time. One has $F_{a+s}=T_d R_s F_a$ for $d=c-e^{is}c$, with $\operatorname{Re} d\geq 0$. Thus [changing the center](LoDisplacement.lean) needs only the original forward shifts. The full-turn sign follows from the word law.
4. [The final two results](LoRawEnd.lean) give zero projection for every positive odd word, and Lorentz invariance for **all** translation-invariant vectors. With Seed and Lorentz field covariance they also give Poincaré commutation of the entire single-field weak commutant. This treats [Sectors, Theorem 1 and the Poincaré part of Theorem 2(b)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L160-L205).

The physical construction of these word data and of the small analytic family remains open here. In particular the proof does not reconstruct the unitary representation from reflection positivity. It assumes the given representation of the theory and identifies its action on larger families. Vacuum uniqueness, a mass gap and the charge relations are absent.

There are 13 modules, 26 theorems, 9 definitions and 3 structures. The statement modules are `LoRawClaim` and `LoOriginClaim`. The entry is `LoRawEnd`. Checks use Lean 4.19.0 and `-j1 --trust=0`.
