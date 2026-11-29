# E07 G1: native vacuum entry from a 24-coordinate one-link update

We use the literal original coherent Fock formulas for one N6 spatial slice: a=2κ=1/4, M=a B^-1, A_s=M^-1+P† M^T P and F00=det B sqrt(det M det A_s). Source pins: native full Gauss neighborhood note SHA256 270d29899a807c90be554f5ee3ce647dcc8183e7480ecdd19bf976ee16139662; original three-body trial note SHA256 eec01ee9c0187add1751e7a10eeafec9500ea9477a22f4686fc0ed9fbbcfec4e and its momentum-block native sanity formulas. Data are constructed arithmetic lattice links only.

Define the doubled one-slice matrix
`K = [[B, a P†], [−a P, B^T]]`.
By Schur determinant and M=a B^-1, det K = det(B)^2 det(I+M P† M^T P) = F00². The accretive Hermitian part is diag(B,B^T)≥aI, so ||K^-1||≤4 for every actual field in this real slice. The positive square root is the original Fock vacuum entry, not a chosen determinant sign.

At frozen exterior, varying one spatial edge perturbs only its two endpoint blocks (2 spins×3 colors each), and doubles these in K. With the 24-coordinate inclusion E, write K'=K_0+E Δ E*. The exact positive ratio is
`F00(U')/F00(U0) = sqrt(det(I_24+(E* K_0^-1 E) Δ))`.
All remaining interior modes enter through the fixed 24×24 Green block. This is a vacuum entry, not a claim that the full thermal receiver is low rank.

There is a volume-independent derivative control on this one link. With unit-speed fundamental SU(2) quaternion geodesic, ||R'||≤2 for the adjoint rotation. The single edge off-diagonal block gives ||dB||≤||dR||/8 and ||dP||≤||dR||/2 (the spin Pauli factor is unit norm). Thus ||dK||≤1/2 and rank(dK)≤24. The log-determinant derivative yields |d log F00|≤(1/2)·24·4·(1/2)=24. Unlike area-only caps, this bounds this specific native coefficient before exterior integration.

Numeric cross-check (not an outward interval): build the actual 216-site N6 spatial lattice, one nonidentity fundamental quaternion (3/5,0,0,4/5), and compare the full doubled slogdet with exact rank-24 update plus accretivity identities. The remainder of the thermal exterior sum, other Fock channels and E07 sign are not computed.
