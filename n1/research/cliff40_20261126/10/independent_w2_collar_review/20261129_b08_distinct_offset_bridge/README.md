# Native distinct-offset midpoint bridge
Pins: October YM b379615f559643d30b49fb2e05e1efb83d755fc8
YM/RG/Block.lean connector, prediction, likelihood; YM/RG/Patch.lean roll
weight, via, usesMin, score, axialCost, eligible, frame, predictorMass;
YM/Gauge/MatrixGroup.lean chord_price/chord_triangle. Prior native two-edge
artifact proves that distinct observed outputs give their two adjoint noise
factors λ² and retain the same midpoint site tag.

Fix U and all endpoint frame tags within the two BOND fallback predictors.
The ordered product contains H_b(x)^(-1) H_b(y); replace this only by the
actual fine Wilson path W_b(x→y), using fixed coordinate-order monotone
moves inside the midpoint patch. Set D=H_b(x) W_b(x→y) H_b(y)^(-1).
Outside unitaries cancel from the adjoint norm, and the error is at most
2 chord(D): for SU(2) class angle θ the adjoint norm is 2|sin θ| and the
source fundamental chord is 2|sin(θ/2)|. Identical fixed AP signs in
actual and bridged terms do not change the comparison.

If the midpoint SITE frame is on its separate AXIAL fallback branch,
its positive-mass tag is eligible. Let d_h be the term of its native
axialCost for each unoriented internal fine edge. By product telescoping
and inversion-invariant chord, chord(D)≤Σ_path d_h.

At L=3, native offsets x,y have independent coordinates each of mass
q_J(k)=3^(-J)[z^k](z^(-1)+1+z)^J. Let F_J(k)=Σ_{v≤k}q_J(v).
For a unit edge moving in direction i between k,k+1 at transverse u,
the exact probability of traversal either way is
p_h=2 F_J(k)(1−F_J(k))∏_{j≠i}q_J(u_j).
Proof: moving endpoints straddle k, earlier axes already take y_j and
later axes still take x_j; all six transverse and two moving variables
are independent. q_J is symmetric unimodal by induction under convolution
with symmetric (-1,0,1). The maximum p_h is
q_J(0)^3(1−q_J(0)^2)/2, attained at k=-1 or 0 and all transverse u=0.
Only edges within [-J,J]^4 contribute. For nonnegative costs alone the
linear bound by max p_h is sharp; no physical field saturation claimed.

Consequently the RAW distinct portion error is at most
2λ²∑_h p_h d_h ≤ λ² q_J(0)^3(1−q_J(0)^2)
× axial_factor × (2R+1) × facesum, by actual eligibility.
The diagonal contributes zero to both errors. The trivial bound is
2λ²(1−Σw²), so take the minimum. A separately conditional-on-distinct
bound would divide by the exact distinct mass. Keep both real bond
branch indicators and the same midpoint tag when averaging over tags.
At J=4 the numerical prefactor is exactly 42525800/3486784401.

If midpoint SITE uses the minimum branch, do not apply axial eligibility.
Its selected score is ≤ frame_cut²/2, by using any centered axial frame
from the source usesMin predicate as a competitor (all pairs and orders).
Cauchy–Schwarz and the change of density from uniform pair × order to
w×w × point mass on this order give the weaker bound
E_w chord(D) ≤ frame_cut × |Points| × sqrt(|Order|) × q_J(0)^4,
capped by 2, not necessarily small. This follows since density supremum
is |Points|² |Order| q_J(0)^8 and score averages chord²/2.

This is an exact local bridge and weighted error, not independent-edge
factorization or a uniform simplification of the full collar. All larger
patch dependencies in branch predicates, frame eligibility and selected
frames may remain. No Ward sign, actual branch mass, or new acceptance.
Replay: python3 -I -B packet/verify.py.
