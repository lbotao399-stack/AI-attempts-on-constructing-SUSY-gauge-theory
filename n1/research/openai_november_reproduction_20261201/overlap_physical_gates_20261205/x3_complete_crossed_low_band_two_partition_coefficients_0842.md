# X3: two positive chiral partition coefficients control the complete crossed low-band term

This extends the [mixed chiral derivative](x3_chiral_cross_spurion_and_exact_neutral_residue_0812.md) to the degree-six opposite-chirality epsilon source. It retains the original Wilson gauge law, massless AP Pfaffian, fields, times, and Grassmann ordering. The sufficient inequalities on the two partition coefficients below are not established in the full ensemble.

## Exact positive coefficient structure, including singular fields

Keep P_x, P_y, F=F_s, T=F(aP_x+bP_y)F and D_T from the preceding note. For a regular configuration let A=P_x F(D⁻¹−I)F P_y. Its two chiral spaces are quaternionic: charge conjugation followed by complex conjugation, after fixed phase conventions, squares to −1 and preserves each chiral space. The anti-Hermitian overlap covariance is compatible with these real structures up to a fixed unit phase, so the nonzero singular values occur in doubly repeated pairs. Equivalently the square A†A has even multiplicities, as can also be checked by squaring the full chiral charge-skew block. Write ζ_j for one copy of each double frequency. The determinant lemma and the positive Pfaffian branch therefore give
  p(D_T)=p₀ Π_j(1+ab ζ_j²)
on regular configurations.

On singular configurations let q_+,q_- count exact kernel coordinates of the indicated chiralities, and Q their combined projection, R=I−Q. If Q T Q is deficient for one, and hence every, a,b>0, the original kernel contains a vector in ker T and the insertion is identically zero. Otherwise the exact zero-mode Schur elimination (with D approached from a positive scalar physical mass) gives
  p(D_T)=Ω a^(q_+/2)b^(q_-/2) sqrt(det_R[I+B_red T^sharp]),
where Ω is the positive reduced Pfaffian times the two local zero-mode volumes and B_red=D_red⁻¹−I. In detail put E_x=Q_+ F P_x, E_y=Q_- F P_y. These are the original local row-to-kernel maps and F is the identity on Q. The projection in each row space onto its null subspace is
  L_x=I−E_x†(E_x E_x†)^−1 E_x,    L_y=I−E_y†(E_y E_y†)^−1 E_y
with the identity for an empty kernel. The Schur complement is exactly a M_x M_x†+b M_y M_y† on R, with M_x=R F P_x L_x and M_y=R F P_y L_y. The separate positive factors a and b cancel from the respective Schur projections; the orthogonal chiral blocks never mix in T. A second rectangular determinant identity puts its off-diagonal reduced block in the two row spaces as A^sharp=M_x† B_red M_y, and thus
  p(D_T)=Ω a^(q_+/2)b^(q_-/2) Π_j(1+ab (ζ_j^sharp)²).
The compatible charge/chiral projections preserve the double multiplicity. This identity is first proved for positive a,b and extends to the Taylor coefficients at zero by analyticity. It also proves each displayed coefficient nonnegative, not just its value along a=b.

Define L_i(s)=Z₀⁻¹ [a^i b^i] ∫p(D_T) dμ_gauge, i=1,2. Regular contributions are E₀ e_i(ζ²), where e_i is the degree-i elementary symmetric polynomial. Any nonzero-index configuration has q_+≠q_- and contributes zero to both diagonal coefficients. For the neutral mixed four-mode type (2,2), L_1 includes Ω/Z₀ and L_2 includes Ω e₁((ζ^sharp)²)/Z₀ under the bare gauge integral. A neutral (4,4) may contribute additionally and nonnegatively to L_2, but never to the original six-row source.

## Complete omitted term for the original cubic

The exact regular crossed matrix expands into a rounded-soft block plus the remaining hard block; there are no onsite contractions. The one-soft term on the same gauge history is bounded by C sqrt(L_1 · [1+log(1/s)+η/s⁴]) using Cauchy–Schwarz and the actual native hard fourth moment, η=β⁻¹+N⁻⁴. The two-soft term is bounded by C L_1/s: the norm of the second exterior power of A is its two largest complex singular values multiplied, namely ζ₁², and the remaining hard contraction is bounded by C/s. The three-soft term on each field has modulus at most C ζ₁²ζ₂ ≤ C sqrt(e₁ e₂), with zero interpreted in deficient rank. Cauchy–Schwarz then bounds its original sea integral by C sqrt(L_1 L_2).

The original six-row singular term vanishes unless the configuration is neutral (2,2). Kernel saturation forces the two local row arguments of its remaining crossed pair into L_x and L_y. This follows by exterior antisymmetrization: adding any vector in Ran E_x† or Ran E_y† to those respective surviving rows gives zero after taking the two kernel evaluation directions already used. Thus its residual soft norm is at most ||A^sharp||; the two zero-mode volumes are exactly bounded by those in Ω. Its gauge integral is at most C sqrt(L_1 L_2), by Cauchy–Schwarz with weights Ω and Ω e₁((ζ^sharp)²). Its residual hard term is bounded by C L_1/s, since the bounded multiplier extends continuously through exact zero. No sign or probabilistic independence is assumed in these bounds.

Hence the total error when omitting the entire rounded low band, including every exact singular contribution, is bounded in original normalized units by
  C [ sqrt(L_1(1+log(1/s)+η/s⁴)) + L_1/s + sqrt(L_1 L_2) ].
This is an error estimate relative to the same hard-only comparison, not by itself a lower bound. At s=β^-b, 0<b≤1/3, L_1=o(s) and bounded L_2 suffice for the error to vanish at fixed support. To use it at a growing physical separation with a free benchmark R^-9, the displayed error must be o(R^-9); fixed-support small-o claims cannot replace this requirement. The two measured coefficients involve only balanced cross-chiral marks and are distinct from a one-parameter onsite insertion excess.
