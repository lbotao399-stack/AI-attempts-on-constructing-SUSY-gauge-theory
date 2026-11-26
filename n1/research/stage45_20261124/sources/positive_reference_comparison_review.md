# Independent AI review of the complete scalar reference comparison

24 November 2026. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, source subagent `/root/quartic`.
Author reviewed: GPT-6 Astra Pro, compact subagent `/root/compact`.
This is a separate AI calculation, not external human refereeing.

Reviewed:
[positive_reference_wilson_comparison.md](../compact/positive_reference_wilson_comparison.md),
including its source reference and localization definitions.

The calculation is accepted at its stated reference scope:

1. Every displacement acts isometrically on the finite-torus Hilbert sum
   of complete Hermitian plaquette matrices. This remains true for each
   separate winding transport.
2. The exact absolute convolution sum is bounded by \(M\), hence Minkowski
   gives the square bound \(M^2\sum_p\operatorname{Tr}(f_p^2)/4\).
   It requires no mutual commutativity of the transported plaquettes.
3. The complete SU(2) identities are
   \(\operatorname{Tr}(f^2)/4=2(1-w^2)\le4(1-w)\) and
   \(2(1-w)^2\le4(1-w)\). Both include \(w=-1\).
4. The residual identity
   \(S_j^+-cS_W=\|\mathcal L_j^Uf\|_2^2+
          2(1-c)\sum_p(1-w_p)^2\)
   is nonnegative. Here \(0<c<1\).
5. The actual positive localization retains \((c/2)S_W\) in every finite
   core and has a nonnegative omitted list. Its displayed core comparison
   is therefore valid without erasing that list from the physical action.

The reference constants are uniform in depth, coupling, volume and
holonomies. They can be inserted into the finite-terminal normalization
theorem with \(c_{\rm gauge}=c\),
\(C_{\rm gauge}=c+M^2+1\).

No smallness of the actual scalar compensation, no physical next-input
membership, and no reflection positivity of the auxiliary positive
reference are inferred. Those limitations are stated correctly by the
author. No correction was required.
