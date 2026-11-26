# Independent AI review of the exact three-curvature word remainder

24 November 2026. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, source subagent /root/quartic.
Author reviewed: GPT-6 Astra Pro, compact subagent /root/compact.
This is an AI review, not external human refereeing.

Reviewed:
[three_curvature_word_remainder.md](../compact/three_curvature_word_remainder.md).
Accepted as a complete finite-word/per-common-graph identity.

The noncommutative expansion selects the first three nonidentity
positions and retains the complete later suffix. Its multiplicity is
exactly one for every original ordered monomial. After taking the full
SU(2) trace, the identity
\[
(1-w)-\tfrac12(1-w^2)=\tfrac12(1-w)^2
\]
gives the displayed quadratic subtraction, with the correct signs.
The diagonal radial folding costs \(1/4\) and each unordered radial
pair costs \(1/2\), hence the complete radial envelope is \(m^2/4\).
The triple remainder costs \(\binom m3\). The stated \(m^3\) bound
is valid.

The full graph Hessian cancellation uses every independent chord
tangent. Its numerical matrix is precisely the coefficient matrix of
the compact quadratic \(\operatorname{Tr}(s_es_f)\). It therefore
cancels that complete quadratic only when the same actual graph/tree
coordinates are used. The author correctly does not infer such a
regrouping across unrelated support graphs.

For the filling, \(W_{i-1}=P_iW_{p_i}^{\varepsilon_i}P_i^{-1}W_i\)
implies both product identities in (11), including the crucial
suffix identity. Thus the complete coefficient length is linear in
the boundary word length, despite a quadratic number of filling
plaquettes. The three-mark multiplicity
\(32\ell^3(v+1)^6\) and connected word length
\(32(v+\ell+1)\) dominate the explicit counted terms.
Every winding occurrence stays on the cover, and the argument
correctly excludes filling a word of nonzero cover displacement.

Two clarifications were requested and applied by the author:

1. The real trace formulas are continued by their full holomorphic
   trace combinations; no operation taking a real part acts on complex
   relative-link coordinates.
2. The exponential budget must be in \(v+\ell+1\). A budget only in
   \(\ell\) requires an actual bound \(v\le C\ell\) and the
   corresponding rescaled exponent. A large common graph cannot be
   absorbed silently.

The per-graph nonlinear identity and its complete coefficient/support
bound are accepted. The actual global quadratic regrouping, grouped
curvature mean, noncontractible terms and compact nonlinear induction
remain separate hypotheses. This review gives no C15 completion credit.
