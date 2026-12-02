# Centering the ordered dyadic filling, with winding retained

Fix the auxiliary bridge and an ordered plaquette filling (all transports to one root are kept). Write \(G_i\in SO(3)\) for the transported signed adjoint plaquette and \(H_i=H_{i-1}G_i\). For any adapted filtration,
\[
\mathbb E[3-\operatorname{tr}H_A]=-\sum_{i=1}^A\mathbb E\operatorname{tr}(H_{i-1}\mathbb E_{i-1}[G_i-I]).
\]
For \(u_i=\tfrac12\operatorname{tr}_{\rm fund}U_{p_i}\), conjugation and inversion leave the symmetric trace norm \(\|\operatorname{sym}(G_i-I)\|_*=4(1-u_i^2)\le8(1-u_i)\) unchanged. If the native uniform mean action is \(C/\beta\) and the bridge/filling geometry is sampled independently of the field, the symmetric term costs at most \(8CA/\beta\). The only remaining signed contribution is
\[
-\sum_i\mathbb E\operatorname{tr}\big(\operatorname{skew}H_{i-1}\,\mathbb E_{i-1}\operatorname{skew}G_i\big).
\]
If this is \(\le C'A/\beta\) for the actual ordered based increments, the dyadic mean area estimate yields \(O((1+s)\log(2+s)/\beta)\) rather than the quadratic-area bound. Unconditional gauge invariance or sign symmetry does not suffice: take \(A\) commuting increments with a common uniformly random sign angle \(\pm\theta\). Each unconditional skew mean vanishes while the deficit is \(2(1-\cos A\theta)\), of order \(A^2\theta^2\) at small \(A\theta\).

For winding \(w\) in the lifted lattice, straighten to a coordinate chord terminating at the start plus \(Nw\). Its projection is a product \(R_w\) of based whole-cycle holonomies. For \(D(H)=\|H-I\|_F^2/2\), unitarity gives \(D(H_A R_w)\le2D(H_A)+2D(R_w)\). The lifted final dyadic join has a rectangular area bounded by the product of the two half displacements, whose expectation is \(O(s)\) by Cauchy and the two bounded bridge-density bounds on half paths. The seam term cannot be removed: a flat constant Abelian connection with whole-cycle angle \(\phi\) has \(D(R_w)=2(1-\cos w_1\phi)\); at diffusion time comparable with \(N^2\), nonzero winding occurs with positive weight. The native skew covariance and seam term are still required.
