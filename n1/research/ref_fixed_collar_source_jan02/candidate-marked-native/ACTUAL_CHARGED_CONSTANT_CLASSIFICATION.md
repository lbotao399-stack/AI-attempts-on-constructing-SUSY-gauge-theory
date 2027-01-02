# Exact one-dimensional charged constant for the actual adjoint

Source-level refinement of the measured mass projection, using the
independent cutoff #3125 Charge.colour_pair and actual native shape
action. No full fit or score.

At p=0, the native cooked equal-tag blocks live in the two upper
spin modes (true) and two lower modes (false), tensor the three
adjoint colors. Each block is an antisymmetric matrix. The actual
global gauge action is congruence, not conjugacy of a mixed matrix.
The fixed native symmetric color pairing J_c obeys g J_c g^T=J_c.
Equivalently multiply by J_c^{-1} on the right, obtaining a color
endomorphism commuting with the actual adjoint action. The cutoff
supplement #3125 Charge.colour_pair establishes in the exact native
basis that B^T J_c = -B^dagger, B=Index.Section.basis', hence
B^T J_c B=-I and also B^dagger J_c bar(B)=-I. This is the specific
sign of the user's native Pauli bridge, not a choice of pair phase.

In the real Pauli basis, using global SU(2) rotations
g=exp(i pi sigma_a/2) (adjoint pi rotations), the three color
diagonal matrices are (1,-1,-1),(-1,1,-1),(-1,-1,1). A 3×3
complex matrix commuting with all of them is diagonal: any pair of
distinct axes receives opposite signs under at least one rotation.
Rotations g=exp(i pi sigma_a/4) give signed quarter-turns exchanging
two axes; commutation equates their diagonal entries. Hence the
color endomorphism is scalar. Undoing B, each spin-spin block of
the original congruence-invariant kernel is a scalar times J_c,
with the fixed pairing sign, including entries for which both
spin labels agree. The full skew symmetry and J_c^T=J_c force
the remaining 2×2 spin matrix skew, so it is a scalar multiple
of the native J_2. Thus each independently cooked constant has
the form h_T Q0 J or h_F P0^T J, with complex h_T,h_F. 

The true identity-shape pure charge symmetry is original
Scroll.Chalk.cloneSX with spinJ and anti-linear coefficient
conjugation; the native second factor thread for false simply
conjugates that spin matrix, which is real. J is fixed by
congruence. At p=0 it preserves each projector, so these two
constant scalars are real. 

The actual improper mirror has det odd, changes chirality and
swaps both equal tags via Scree.spice(invFilm U), and contributes
the square of ±i, i.e. −1, on both equal-tag pairs. The exact
Prism.drawn samePair_shape identity gives the coefficient
congruence combined with complex conjugation (charge xor det).
Because the two scalars already real, it maps h_T to −h_F
and h_F to −h_T. Thus there is exactly one real h0 with
    A_T(0)=h0 Q0 J,
    A_F(0)=−h0 P0^T J.
The corresponding unit template has measured test 1 by the
exact rank/trace argument in ACTUAL_MEASURED_MASS_TRACE_RECEIVER.
No extra scalar, mixed wave, color, or independent pseudoscalar
constant in this physical same-type projected zero-symbol
survives these actual full symmetries. This does not classify
unprojected redundant tensor matrices.

Combining with the direct differentiating A=LAR first-jet
lemma, the exact zero-read remainder has zero constant and every
first jet. The active finite q measured test remains canonical,
not replaced by h0; the explicit O(q²) leakage is retained.
All of this requires actual full signed translation and gauge
covariance of the selected even short bank, with its same owner
set. The earlier native sameSilver and samePair_shape candidates
address the exact pure translation and all-shape source pieces;
strict replay still pending.
