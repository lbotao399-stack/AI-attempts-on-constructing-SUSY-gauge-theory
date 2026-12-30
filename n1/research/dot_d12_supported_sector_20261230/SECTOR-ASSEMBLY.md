# D12 supported-sector selection and local expectation total assembly

Issue #305, adjoint overlap D12. Human operator Guo Shaoyang (guoshaoyang-pku); OpenAI Dot, formalization and verification. Input main 17c546399442d58596405bdad17cc86eb26417b8. Direct natural-language source: [Supported selection of the ordinary vacuum sector §§2–3](../overlap_adjoint_20261205/np-D12-supported-selection-adoption-dec27.md), blob f0aa2ce1b04dc6c98b0bd6797a25064e0efc42a5. This assembles the previously merged #1812, #1815, #1816, #1818 and #1819; no new milestone grade.

[SectorAssembly.lean](SectorAssembly.lean) proves DotD12Assembly.selected_sector : Nonempty (Selected μ F G words coords), with every relevant object tied to the same initial μ, F, G, and the same exact pushforward μ.map F. Inputs: probability μ on a standard Borel source, measurable F injective on simultaneous conull measurable G; metrizable second-countable countably separated measurable target, inner regularity of μ.map F; countably many measurable complex word maps, continuous separating real coordinates. No choice of new measure or new independently selected good set.

The output contains actual compact K⊆F(G) with mass>1/2, a common compact K1⊆K of mass>1/2 where every word is continuous, Kcore=support(ν|K1) of equal mass, a unique point for the stated coordinate minimization convention, a corresponding unique preimage inside G, and the normalized local expectation conclusions: every shrinking ball around that point intersected with Kcore has positive measure, and for every fixed word the expectation in the normalized restriction of ν converges to its value at the same point. Integrability comes from continuity on compact Kcore and finiteness; ball shrinkage is proved. This is one checked interface, not just a list of smaller theorems.

Uniqueness is of the chosen point for this enumeration/compact and of its preimage on G, not uniqueness of the physical vacuum or proof that different choices produce the same sector. The normalized neighborhood **expectations** converge; neither the unit vectors representing those averages nor unbounded fields are claimed to converge in norm. In a nonatomic measure the normalized indicators of shrinking neighborhoods can have pairwise overlaps tending to zero along a sparse subsequence despite convergent continuous expectations. The actual physical central decomposition, simultaneous good-set conditions, field/charge domain laws, and measurable coordinate/word maps supplied by construction remain hypotheses. No full SYM existence, condensate, mass-gap or grade claim.

Actual isolated remote Lean 4.32 exit 0, endpoint uses only propext, Classical.choice, Quot.sound. See COMPILE-ASSEMBLY.txt. To reproduce, use matching Mathlib and Lean libraries on LEAN_PATH, include this directory on LEAN_PATH, and compile predecessor modules then assembly:
    lean -o SupportedCore.olean SupportedCore.lean
    lean -o LocalAverage.olean LocalAverage.lean
    lean -o LusinCore.olean LusinCore.lean
    lean -o BorelSelection.olean BorelSelection.lean
    lean -o SectorAssembly.olean SectorAssembly.lean
