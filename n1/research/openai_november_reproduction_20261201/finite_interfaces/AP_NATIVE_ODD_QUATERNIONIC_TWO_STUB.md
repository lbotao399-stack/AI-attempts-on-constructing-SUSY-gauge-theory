# Exact native AP local-cubic color cancellation on quaternionic histories

Use the identical Wilson–Majorana AP and original cubic sources/half factors of AP_NATIVE_ODD_UNEQUAL_MARKED_BUFFERS. Suppose all active links of an admissible fixed history lie in a common conjugate of \(Q_8=\{\pm1,\pm i,\pm j,\pm k\}\subset SU(2)\); flat links are unchanged. They need not commute as fundamental links. For instance two different nearby spatial links can take \(i\) and \(j\), with the same choices on the reversed slots of an internally palindromic cluster. Its fundamentally nontrivial commutator is \(iji^{-1}j^{-1}=-1\). Such histories can be genuinely curved, with plaquette traces different from the identity; nothing changes the Wilson scalar or its orientation.

## Spin-independent color symmetry, including the AP contact

The adjoint actions of \(i,j,k\) are the diagonal sign flips with entries \(+1,-1,-1\) in a common color basis. Each active link commutes in the adjoint with this global \(D_2\) group, so the full native one-body Wilson operator commutes with this group's three distinct color characters. Temporal seam signs, the Majorana charge matrix, and the original free mark half factors act trivially on color. This remains true of all individual transfer factors, their product, the equal-clock CAR contact, and the full native AP resolvent when defined. Thus in either original cubic all within-mark pairs vanish individually in each nonzero epsilon monomial: their colors are different. Both vectors \(a,b\) in the two-stub one-cross sector of AP_NATIVE_ODD_UNEQUAL_MARKED_BUFFERS vanish, and the *actual unmodified* cubic pairing is exactly its three-cross determinant sum. This yields the bound
\[
 |r_U/r_0-1|\le C(h_s^{-2}+h_t^{-2})
\]
under the original cluster spacing. Both buffers can now grow arbitrarily slowly; sufficiently large fixed buffers even suffice for a strict nonzero lower margin on these histories. There is no assumption that each individual color covariance equals its flat value.

Fundamental noncommutation alone is therefore not a valid diagnostic of obstruction. The family is adjoint-commuting, and the equality does not extend by symmetry to a general fundamental palindrome with noncommuting adjoints. No claim on its ambient Wilson measure, the actual critical trajectory, or the score is made.

## Perturbations breaking the three color characters

For the same admissible slot supports take two histories \(U_*\) and \(U\); \(U_*\) is an admissible quaternionic reference with the above color symmetry, \(U\) an admissible history, and the maximum change of each active link in adjoint norm is \(\epsilon\). Both may be arbitrary-strength palindromes. Each collapsed transfer difference has a uniformly bounded rank factorization as used in AP_NATIVE_AP_RESOLVENT_PACKED_DIPOLES. In the telescoped difference, extract the factor \(\epsilon\) from each one-link change, keeping uniform coordinate \(\ell^1\) norms for rows and columns on its two sides; inverse factors can be telescoped by the stated resolvent identity for the native spatial \(b^{-1}\) factors. The sum of the finite components still has bounded rank per clock. In cut notation the difference factors as \(\epsilon V_\Delta W_\Delta Q_0\), where \(Q_0\) is the original free backward-shift factor from that AP construction. Fixed staggered placements only shift distances by bounded amounts.

Let \(G_U,G_*\) be the full exact AP inverses. The covariance difference follows from
\[
 G_U-G_*=\epsilon G_U V_\Delta W_\Delta Q_0G_*
\]
(up to the shared convention for the sign of the shift perturbation). Each marked row of \(G_U V_\Delta\) is \(O(h_x^{-5/2})\) in the interface Hilbert norm: expand \(G_U\) around the flat \(G\) by its genuine block resolvent. The free marked attachment into either type of interface has this bound by squared packing; the internal \(W_UQ_0 G V_\Delta\) has uniformly bounded Hilbert norm by bounded diagonal and summable off-diagonal block norms. The same argument on the right bounds \(W_\Delta Q_0 G_*\) at the mark by \(C h_x^{-5/2}\). Thus each actual nonzero same-mark entry satisfies \(O(\epsilon h_x^{-5})\); paired free contact is exactly unchanged. The ordinary cross-pair estimates from the unequal-buffer proof are unchanged. The inherited full cubic sources therefore obey
\[
 |r_U/r_0-1| \le C\left(h_s^{-2}+h_t^{-2}+
          \frac{\epsilon^2 N^6}{(h_sh_t)^5}\right).
\]
In particular the one-cross term needs color-symmetry breaking at both ends. A truly noncommuting-adjoint family is obtained by rotating the \(i\)-axis slightly towards the \(j\)-axis while preserving the rest of the palindromic order; its two half turns now have nonorthogonal and unequal axes. This is a transverse quantitative result, not a universal cancellation at order one breaking.

## Modular native covariance check

The companion runs a genuine AP Wilson one-body kernel on a small anisotropic torus \(4\times3\times1\times1\) with four spin and three color entries, AP temporal seam, and two consecutive slices carrying the same two spatial replacements (palindrome). It computes the exact finite-field inverses at the quaternionic history and at rational tilted \(i\)-axis deformations of opposite signs. In the quaternionic fixture all cross-color equal-time blocks at both mark clocks are zero. In the genuinely noncommuting-adjoint fixture, 64 tested equal-time cross-color entries of the coordinate Dirac Green function are nonzero; the two opposite tilt inverses obey the exact color-conjugation signs. Those 64 entries diagnose failure of color-diagonal symmetry, not a nonzero projection on the original specific canonical cubic: the checker does not implement that native half-split spin projection. The proof of exact vanishing on the symmetry locus is independent of this toy geometry and includes those half factors and the opposite cubic adjoint.
