# E07: exact symmetry fold of the native coherent Bloch sectors

This is a structural reduction of the computational burden, not a sign estimate for the complete conditional. The two source pins and exact reference stencil are those in [the native zero-twist certificate](../e07_native_zero_twist_certified/README.md), commit 451a818d7b2add203d85df3f282091809199fa54. Nothing is changed in the physical mass, AP seam, or one-link insertion.

The primitive spatial cell is (12,3,3), so on the (36,36,36) spatial torus the twist grid has 3×12×12=432 points. The marked j-link endpoints are x=(0,1,0,0), y=(0,1,1,0) in the (t,a,j,b) cell ordering. It is essential to preserve the probe angle, rather than simply assume two opposite twists are identical.

1. Reflection b→−b fixes both marked endpoints and the coherent field; the fixed spin intertwiner is iγ5γ_b. It sends (k_a,k_j,k_b)→(k_a,k_j,−k_b) within the positive charge sector.
2. Reflection j→1−j swaps the marked endpoints, with no Bloch boundary phase there. Global Weyl conjugation inverts the Cartan direction and compensates the link orientation reversal, so the probe angle remains the same. This geometric map exchanges charges and flips k_j. The charge reality intertwiner with J=γ_aγ_b in the pinned basis maps back to the positive charge and complex-conjugates the Bloch twist, giving (−k_a,k_j,−k_b). Compose with (1) to flip only k_a.

The resulting grid has 2×12×7=168 representatives. There is no asserted k_j fold. Reconstruction must act on the 8×8 endpoint inverse block before averaging the full 432 contributions: conjugate by the endpoint spin action, swap endpoints where appropriate, and include complex conjugation for the antiunitary action. Only then contract with the pinned U,V ports to form the rank-four H. The determinant of the resulting full H is nonlinear; averaging per-sector determinant ratios would be wrong. Periodic copies of the marked link are used only to check the symmetry of the formal stencil. The actual single-link perturbation remains localized and uses the inverse block sum; it is not replaced by a periodic perturbation.

    python3 -I -B packet/verify.py COHERENT.md current_and_ward.md ../e07_native_zero_twist_certified/packet/verify.py

The checker pins the exact bytes of all three inputs and replays both transformations on 15,552 directed primitive-cell bonds each, with independent formal exponents for the coherent background and arbitrary probe angle. It includes the AP seam, exact Clifford signs, and wrapped positions. No sector inversion is run here; the zero-twist solve from the previous receipt remains the only solved representative. There is no complete harmonic sign, conditional cancellation, or thermal claim.
