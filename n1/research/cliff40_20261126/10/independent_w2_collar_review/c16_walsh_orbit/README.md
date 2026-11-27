# C16: eight transformed transverse probes from one native frame/bond law

Use the original nonflat 16^4 stripe and actual 32,768 direction-0
stripe bonds, and only the already-proven half-period translations in
../c16_two_edge/proof.md. At a fixed time, choose one orbit e_g; spatial
half-period shifts form G=(Z/2)^3 and preserve actual edge orientation,
AP seam, stripe parity and original tag/source integration. The field
configuration, fixed external sources/terminals if any, and the native
integration boundary must all preserve this symmetry. The associated
body mass insertion is S_m=Tr(L^-1)/2.

Translation invariance says same-orbit Hessian block depends on g xor h.
Common-axis color rotations and pair swapping kill the transverse wedge
component within the orbit, so the mixed mass-transverse Hessian is
C_gh=a_(g xor h) times the identity on the two transverse directions.
No symmetry is asserted between distinct orbits. The eight real Walsh
characters chi_k(g)=(-1)^(k·g) give eigenvalues
lambda_k=sum_g chi_k(g)a_g, with inverse a_g=(1/8)sum_k chi_k(g)lambda_k.
A transverse direction at each edge of sign chi_k(g) and amplitude
1/sqrt(8) gives exactly the native directional response lambda_k.
k=0 is uniform within the orbit, all other probes reverse under at
least one half-period shift.

Let s_g be original scalar edge scores for a fixed unit transverse
generator and d_g their same-edge second contacts. Under the same
original normalized law (zero total linear score by the common-axis
symmetry) the response is
Cov(S_m,(sum_g d_g)/8+(sum_g chi_k(g)s_g)^2/8).
All eight probes share the contact. Given fine U AND all site frames,
the original bond partition factors by edge, so the conditional square
is sum_g Var(s_g|U,frames) + (sum_g chi_k(g)E[s_g|U,frames])^2.
Average this under the original frame posterior. Conditioning only on U
does not justify factorization. For each available draw, the eight
signed sums cost 12 Walsh butterflies, not eight new native histories.
This does not pay for generating the real draw or make a claim about the
sign of the mass-weighted response; signed eigenvalues are possible.

Executable exact synthetic checks: python3 -I -B check.py. A circulant
integer fixture verifies all 64 eigenvector relations, plus inversion.
An independent two-atom per edge fixture exhausts 256 bond outcomes and
matches all conditional square formulas. No original sample, full
covariance measurement or GPU.
