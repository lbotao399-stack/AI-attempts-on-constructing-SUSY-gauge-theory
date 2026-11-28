# G2: zero curvature does not identify the W4 and bare Wilson symbols
Pinned original [W4 covariant reference, equations (4), (17)–(19)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7149adc7/n1/research/cliff40_20261126/05/covariant_dirac_reference.md), blob c045b3de441d0ef35dae4a8c07339cdd7f517cb5. The massless bare Wilson terminal anchor used in the parent G2 receiver is a *different* quadratic.

Set every compact link to I, take a finite L^4 torus (L>=12), anti-periodic temporal boundary and periodic spatial boundary, W4 mass mu=0. At any nonzero AP Fourier mode the W4 inverse in (4) has form 1/2 I + A, where A is anti-Hermitian for real momenta (each alias summand is anti-Hermitian with a real weight). Therefore ||D_{0,z}||<=2, uniformly z in [1/2,2]. This bound is stronger here than the global strip bound 3, and needs no series truncation.

Choose p0=pi/L and spatial components nearest pi among periodic momenta; for odd L all cos are -cos(pi/L), while even L allows exactly pi. The real scalar part of the bare Wilson m symbol is at least 4+2 cos(pi/L)-|m|. On this mode its norm is at least its real scalar part. The triangle inequality implies
||D_W(m,I)-D_{0,z}(I)|| >= 2+2cos(pi/L)-|m| > 3.9
for |m|<=1/2592. The last strict inequality follows from cos x>=1-x²/2 and pi²<10. In particular the bound holds even at matched zero mass and z=1, with every plaquette curvature identically zero. A small max-curvature or common-link perturbation cannot furnish a full-operator approximation of W4 by this bare anchor.

What the same-kernel path estimate *does* control: define kappa2 as the maximum (over oriented planes) square root of the compact actual positive body expectation and uniform spatial-temporal average of ||Ad(V_plaq)-I||². For a displacement r, bubble-sort paths use at most sum_{mu<nu}|r_mu r_nu| elementary swaps. Site displacement is a permutation even without a translation invariant body law. Products outside a swap are unitary, so Minkowski in L2(body x uniform sites), then in normalized Hilbert–Schmidt over the matrix, gives the route-averaged versus fixed-route bound
(E||D_K^sym-D_K^ord||_{HS/(sqrt(12V))}²)^(1/2)
<= kappa2 sum_r (sum_{mu<nu}|r_mu r_nu|)||K(r)||
<= (3/8) kappa2 sum_r |r|_1²||K(r)||.
The AP seam factors agree around local squares and do not change this estimate. It does not bound change from one kernel to another, and the Fourier moment sum must be independently controlled for a practical bound.

This rules out one proof *method*, not small Pfaffian L1 mismatch under the actual integrated law. Remaining options are a positively oriented blocked reference matched to W4, or a direct integrated comparison separating the high-mode determinant/absolute normalization. Neither is supplied by this packet. No G2 credit.
