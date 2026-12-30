# D12 normalized neighborhood averages in Lean 4.32

Issue #305, adjoint overlap D12. Human operator Guo Shaoyang; OpenAI Dot proof and verification. Input main eeb5eb2a11a63186653ff8aba42e607b481214e6. Builds on #1812, same supported-sector packet.

[Supported selection, §3](../overlap_adjoint_20261205/np-D12-supported-selection-adoption-dec27.md) (blob f0aa2ce1b04dc6c98b0bd6797a25064e0efc42a5) defines a sequence of normalized local central weights f_n=1_{N_n∩K'}/ν(N_n∩K') and vectors in the original representation. The continuity step for each fixed word implies its expectations converge to the selected field functional. We formalize the normalized measure half of that actual argument.

[LocalAverage.lean](LocalAverage.lean) establishes:
- localLaw_prob: normalized restriction to any positive-measure set of a finite measure is a probability measure;
- localLaw_ae: that law is concentrated on the measurable set;
- probability_error: norm of the integral minus a fixed scalar is bounded by the a.e. pointwise oscillation;
- local_average_tendsto: for any sequence of positive-measure measurable sets shrinking inside S to x, continuous-within S complex observable f and integrability against its normalized restrictions, the averages converge to f(x).

In the source S=K', s_n=N_n∩K', and positivity follows from DotD12.core_local_mass in #1812; shrinking follows from ball radii 1/n. The theorem keeps integrability explicit; along compact K' the actual energy bounds and continuity of each fixed word supply it. It neither assumes uniform convergence across increasing word length nor asserts central operator/vector extension or local field domain reconstruction. No complete SYM existence, mass gap or grade claim.

Remote actual Lean 4.32 compile exit 0, all four endpoint axiom sets only propext, Classical.choice, Quot.sound, no sorryAx. See COMPILE-AVERAGE.txt. Reproduce with matching Mathlib libraries:

    lean -o LocalAverage.olean LocalAverage.lean
