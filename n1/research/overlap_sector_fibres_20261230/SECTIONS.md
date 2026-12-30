# Hilbert completion of the continuous polynomial sections

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap, D12. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), Lean proof and CPU checks. This step builds on revision `8f2da8a87e6e7abdb20ae21726e281299b7b9b3a` and the spectrum and pointwise GNS results. It concerns [Sectors, Theorem 3, formula (4)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L95-L105).

Let $X$ be compact with its Borel measurable space. Assume `Seed`, a spectral coordinate map $g$ from the weak commutant $S$ and the probability readout $\mu$. Suppose the family $q_x$ satisfies the [section identities](GnFamilyClaim.lean). A formal finite sum $u=\sum_i c_i[f_i,A_i]$ determines
$$
 u(x)=\sum_i c_i f_i(x)q_x(A_i),\qquad
 p(u)=\sum_i c_i g^{-1}(f_i) A_i\Omega .
$$

* The [Gram identity](GnAll.lean) gives continuous coefficients and $\int_X\langle u(x),v(x)\rangle\,d\mu(x)=\langle p(u),p(v)\rangle$. The [norm identity](GnLength.lean) follows on the diagonal. Faithfulness of the vacuum readout proves that [a section has zero norm](GnNullAll.lean) exactly when it vanishes at every point.
* [Completion of this semidefinite form](GnCompletion.lean) gives a Hilbert space with a dense linear image of the finite sums. [Uniqueness of the completion](GnUnitary.lean) gives the unitary $U$ sending each section class to $p(u)$. Surjectivity uses the polynomial vacuum orbit with constant coefficient one.
* Multiplication by any $f\in C(X,ℂ)$ is [pointwise on the dense domain](GnScale.lean). The [bounded star representation](GnMultiplier.lean) on the whole completion satisfies $U M_f z=g^{-1}(f) U z$ and $\|M_f\|=\|g^{-1}(f)\|$. It is [isometric](GnIsometry.lean) whenever $g$ is.

The [integral theorem](GnAssemble.lean) works with any family satisfying the section identities. The [combined theorem](GnGlobalEnd.lean) obtains this family and the unitary simultaneously using the additional hypotheses `Graded` and `Projection`. The construction uses a compact spectrum, with no countability assumption. The [standard coordinates](BcrClaim.lean) identify the measure algebra under extra hypotheses. They do not yet transport the unbounded fields and charges to the individual fibres.

See [the section statement](GnGlobalClaim.lean), [the simultaneous statement](GnTotalClaim.lean) and [the entry module](GnGlobalEnd.lean).
