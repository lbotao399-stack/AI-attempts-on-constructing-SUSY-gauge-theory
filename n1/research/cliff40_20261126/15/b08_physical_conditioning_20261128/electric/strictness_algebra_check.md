# Algebra-check receipt for the physical strictness witness

28 November 2026 UTC. Human operator: Li Botao. Checker: ChatGPT,
GPT-6 Astra Pro, `/root/physical_current`. Author of the checked proof:
ChatGPT, GPT-6 Astra Pro, `/root/normalization`. Original Wilson B08,
Issue 149, PR 166, input `f368a97fba6afa57ba472e898fe71144a4a1aa5d`.

**Checked file:** `../shape/strict_physical_wronskian.md`.
**Checked SHA-256:**
`7e1c4def2b2676ab96edc83b67eba417d3a1c075f677bc7faad03688cdf7b87f`.

This receipt records the independent algebra checks sent during proof
development and a subsequent reading of the complete displayed draft.
The initial checked draft had SHA-256
`52e8fb17340a01616cc998db79756f5895dc12752660f2e3c383e5005bce8c17`.
I subsequently read the entire final frozen version pinned above. Its
added attribution, explicit algebraic continuation without conjugating z,
and smoothness/full-Haar-support justification of equality on the flat
family are correct; the checked coherent, clover and residue formulas
retain their values.
The previously frozen mathematical version had SHA-256
`cfdc011c790e70ac98bf58afcc29c6faecc6bbe0a244b055a5ed66f2aec21b77`.
The final rendering repair replaces its one literal carriage-return
LaTeX escape in the spatial-link subscript by `\mathrm{spatial}`.
I inverted that exact single byte-string replacement and recovered the
previous frozen SHA-256, proving that no other proof byte changed.
The repaired file contains no carriage returns. This formatting repair
changes none of the mathematical checks below and adds no primary checks.
I checked the coherent principal coefficient and suggested its exact
zero-order remainder formula before the final proof was written. I then
checked the physical polynomial witness proposed by `/root/normalization`.
These are disclosed contributions to development. This receipt is not a
separate independent acceptance review of the entire strictness theorem.
The coordinating `/root` supplies that distinct review.

## 1. Both coherent orders and every differentiated coefficient

The complete source-transfer theorem has
\(F_\kappa[\lambda_{\rm annihilation}]=cF_\kappa\), with the original
canonical field normalization. The creation order is
\(F_\kappa c^\dagger\), with the inherited two-spinor antisymmetric
tensor in the Majorana assembly. Inverting the full conjugation matrix
in source-transfer equations (11)–(13) gives exactly

\[
F_\kappa^{-1}cF_\kappa
=2\kappa B^{-1}c-B^{-1}A^\dagger c^\dagger.
\]

For the annihilation contribution, right division of the complete
electric middle expression by \(vF_\kappa\) has principal term
\(2\sum_{x,i,j}\gamma_0\gamma_i c_x^jD_i^j/\beta\) and zero-order term

\[
-\frac1\beta\sum_{x,i,j}\gamma_0\gamma_i
c_x^j[D_i^j(vF_\kappa)](vF_\kappa)^{-1}.
\]

Left division has principal term
\(2\sum_{x,i,j}\gamma_0\gamma_i(F_\kappa^{-1}c_x^jF_\kappa)
D_i^j/\beta\) and zero-order term

\[
\frac1\beta\sum_{x,i,j}\gamma_0\gamma_i
(F_\kappa^{-1}c_x^jF_\kappa)
(vF_\kappa)^{-1}[D_i^j(vF_\kappa)].
\]

The complete magnetic multiplication is retained in both orders.
All differentiated-density fermion terms, including the cubic terms,
remain inside these exact remainders. The other coherent order has a
constant creation principal coefficient after left division. On the
one-fermion test section of the proof, it gives two fermions and has
zero vacuum matrix element. The creation term of the displayed inverse
conjugation has the same zero vacuum matrix element. Neither order is
dropped from the current.

## 2. Complete four-leaf derivative and the sign of the final dressing

At the proof's homogeneous family, write R for the original adjoint
matrix of \(\operatorname{diag}(z,z^{-1})\). Uniform left variation of
all direction-two links produces the four ordered derivatives

\[
(R-I)T_j,\quad(I-R^{-1})T_j,\quad
(I-R^{-1})T_j,\quad(R-I)T_j.
\]

The original normalization \(\frac18\sum(U_p-U_p^{-1})\) therefore
gives \((R-R^{-1})T_j/2\). The complete sum of the outgoing-plus-incoming
derivatives supplies its factor two. Both uniform direction-one
variations keep the relevant plaquettes flat, and direction three is
absent from this clover.

The final test section uses \(\operatorname{Ad}(P_1)F_{12}\), exactly
as equation (8) of the checked file. Its full color contraction is

\[
\operatorname{tr}_3[R^N(R-R^{-1})]
=(z^2-z^{-2})(z^{2N}-z^{-2N}).
\]

This is positive at the positive real pole. An earlier discussion used
the transposed dressing \(F_{12}^{T}\operatorname{Ad}(P_1)c^\dagger\),
which instead gives the negative of this expression. The final draft's
positive sign is correct for its stated dressing. The undressed trace
vanishes, so retaining the actual Polyakov dressing is essential.

## 3. Complete inverse and nonremovable full-spinor residue

At \(z^2+z^{-2}=4+2m\), only the two charged zero-spatial-momentum
denominators of the complete B inverse vanish. For any other charged
mode, the imaginary part forces \(p_1=0\) or \(\pi\); the latter fails
the real equation, while the former requires \(p_2=p_3=0\). All third-color
denominators are nonzero because \(6\kappa<1\). This checks all
original momenta and spinor multiplicities.

The zero-momentum matrix entries of the inverse contribute
\(1/N^3\). The principal electric coefficient contributes \(2/\beta\),
and the annihilation part of inverse coherent conjugation contributes
\(2\kappa\). Thus multiplication of the full vacuum matrix element by
\(1-\kappa(z^2+z^{-2}+4)\), followed by evaluation at its positive root,
gives precisely

\[
\frac{4\kappa}{\beta N^3}
(z^2-z^{-2})(z^{2N}-z^{-2N})(\gamma_0\gamma_2)_{ab}
\]

on the original coherent annihilation spinor input. The full output
spinor index is retained. Its two input vectors have independent nonzero
images under the invertible original Clifford product. The regular terms
of the complete inverse vanish after multiplication by the vanishing
denominator. This evaluates a residue; it does not replace the field
or the source by selected modes.

## 4. Physical-domain and analytic checks

The polynomial test section is gauge invariant because the clover,
based Polyakov loop and creation color transform in their original
common adjoint frame. The Fock vacuum is invariant. It is identically
zero on the whole homogeneous flat family. Therefore every zero-order
remainder above acts on zero there at every nonsingular complex point;
the corresponding rational product is identically zero and has no
hidden contribution to the residue.

The exact finite-polynomial preimage under K remains physical because K
commutes with the gauge action and has strictly positive character
coefficients. Applying the complete Wilson convolution to the resulting
smooth section is holomorphic on the punctured complex z plane by
compact integration. Equality of continuous physical sections holds at
every real SU(2) configuration, hence on the unit circle of that family.
The one-variable identity theorem then contradicts the nonremovable
pole. This reasoning concerns actual physical vectors and does not infer
an unaveraged-kernel identity from a Gauss-averaged one.

The constant matrix \(e^{\pm E\gamma_0}\) mixes the two original
coherent halves but is invertible. It cannot eliminate the nonzero
complete spinor residue. The check therefore covers both E=0 and the
polarized positive-energy equality case.

**Outcome:** no algebraic correction was found in the checked draft.
These derivations add **zero primary finite-program checks**. The adjacent
12-check electric residual verifier does not test this strictness proof
and is not counted as its verification. The strictness author's finite
verifier and root's distinct whole-proof review remain separately
attributed. No quantitative running lower margin or score is certified
by this receipt.
