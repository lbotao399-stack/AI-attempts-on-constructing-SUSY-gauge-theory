# Euclidean reflection transfers a local boost formula from test words

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap, D12. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), Lean proof and CPU checks. The source input was `8f2da8a87e6e7abdb20ae21726e281299b7b9b3a` and the preceding invariant-lift, Lorentz and real-derivative arguments.

This covers the transfer from the smaller family of words in [Symmetry, Theorem 4(b)](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md#L610-L626), assuming the small-family version of the boost formula from [Rotations, §6](../overlap_adjoint_20261205/overlap_rotations_dec26.md#L487-L526). It supplies the input to [Sectors, Theorem 1](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L160-L205).

The [statement](LoReflectClaim.lean) uses a real path $G(t)$ of raw word vectors and a total set of analytic test vectors $v$. Each $v$ has its own holomorphic orbit $V$ for small displacements, satisfying
$$
 V(-iy)=U(y)v, \qquad
 \langle G(t),V(s)\rangle=\langle G(t+s),v\rangle.
$$
Here $U(y)$ is the third-axis boost of rapidity $y$. The second equality is Euclidean reflection symmetry. It is required for real $s$ in the test radius and $t,t+s$ in the chart. The total test set may depend on the chart.

1. [Finite linear combinations](LoTestSpan.lean) preserve both requirements. For sufficiently small $s,x$ the same symmetry twice gives $\langle G(t+s),V(x)\rangle=\langle G(t),V(x+s)\rangle$. The [identity theorem](LoOffset.lean) extends this in $x$ to a disc.
2. Setting $x=-iy$ gives $\langle G(t+s),U(y)v\rangle=\langle G(t),U(y)V(s)\rangle$ for small $y$. Both scalar functions are [real analytic along the entire boost orbit](LoRealOrbit.lean), so this holds [for every rapidity](LoAllBoosts.lean).
3. [Differentiation in $s$](LoTurnDerivative.lean) now acts on the test vector on the right. This proves the scalar derivative formulas of `LorentzFirst.Pairings` without assuming any regularity of $G$. With continuity of $G$, the preceding moving-average proof then supplies the local holomorphic rotation of $G$ itself.
4. [The final result](LoReflectEnd.lean) uses the same change of center, full-turn sign, totality of the raw words and positive-energy heat operators as before. Every translation-invariant vector is Lorentz invariant. With Seed and Lorentz covariance the weak commutant commutes with the Poincaré representation.

The construction of the analytic tests and the reflection identity for the physical hierarchy remain inputs. No vacuum uniqueness, charge relation or mass gap is used. The entry is `LoReflectEnd`. The 9 modules contain 11 theorems and 6 definitions, checked with Lean 4.19.0 and `-j1 --trust=0`.
