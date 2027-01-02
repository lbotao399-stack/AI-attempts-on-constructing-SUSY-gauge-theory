# From a single massive vacuum to all fixed centered orders

On the regular part of the **actual** finite lattice, write \(D\) for the overlap operator, \(C\) for the original charge matrix and \(D_t=D+t(1-D)\). Let \(G(A;P)\) denote the unnormalized Berezin integral with quadratic matrix \(A\) and the ordered product of the coordinate generators in the list \(P\). The theorem [native_word](TargetThinPressure/Native.lean) proves
\[
 t^{\lfloor |P|/2\rfloor}|G(CD;P)|\ \le\ |G(CD_t;\varnothing)|,\qquad 0<t\le 1 .
\]
The constant is one, including at a zero of the massless integral. Neither ambient dimension nor the number of Wick pairings enters it. This statement uses the original overlap and charge identities on each regular field.

[Proof and physical scope](PROOF.md) · [Joint import](CheckThinPressure.lean) · [Reproduction](RECEIPT.md) · [Sources](upstream.tsv) · [Declarations](declarations.tsv) · [Axioms](axioms.json)

## Consequence for the actual array

Use the original Wilson density and opposite seam. Let \(R(t)=Z_t/Z_0\) at the **same** lattice size, coupling and cutoff. With the normalization and order of [centerAt](../target_thin_polynomials_20270102/TargetThinPolynomials/Contact.lean), every centered word \(w\) of length at most \(q\) satisfies
\[
 \operatorname{centeredPrice}(w)\ \le\
 (1+t^{-1})^{\lfloor q/2\rfloor} R(t)\,|\operatorname{vacuum}|.
\]
The left side integrates the absolute density. Both partition functions use the same charge orientation. See [Density](TargetThinPressure/Density.lean), [Ratio](TargetThinPressure/Ratio.lean) and [Center](TargetThinPressure/Center.lean).

At a fixed period, put \(N=K(m,n)\to\infty\). It suffices to find **one** sequence \(0<t_n\le1\) with \(1/t_n\) and \(R(t_n)\) of subexponential growth in \(N\). The [witness](TargetThinPressure/OneMass.lean) is independent of the list and its order. [Selected](TargetThinPressure/Selected.lean) accepts the small mass from the original sharp comparison on the original geometric grid under the indicated scalar bound.

* [compare_word](TargetThinPressure/Whole.lean) gives the exponential comparison for every fixed separated word at every sufficiently large fixed projection radius. Every exponent strictly below \(\mathrm{rate}\,\delta/(2p(m))\) is allowed.
* [same_array](TargetThinPressure/Whole.lean) gives both directions of boundedness and cutoff convergence on the given array and the same subsequence.

These two results also require the bare realization and local span, slow fitted scalar observations, slow entries of the physical mixing matrix, positive periods and diverging lattice sizes. The scalar pressure estimate and those physical suppliers are separate inputs. The package does not construct the full array, prove a sharp comparison across the source hierarchy or change the construction score.

Research contribution by Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra. Gemini Neon assisted with research cross-checks on public sources.
