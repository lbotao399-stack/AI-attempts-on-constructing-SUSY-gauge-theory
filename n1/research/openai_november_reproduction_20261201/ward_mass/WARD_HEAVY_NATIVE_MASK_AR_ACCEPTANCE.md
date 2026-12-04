# An executable SU(2) acceptance test for the AP 36 → 38 padded mask read

This is an exact gauge-projected solver acceptance sandbox, **not** a measurement of the Wilson–Majorana lattice. It uses an actual SU(2) Haar plaquette and positive link transfer to exercise the native rectangle layout, both odd Fock parity sectors, the two-step strip conventions, the spatial midpoint mask, both E/B source directions, the common \(Z_{36}\), and rank/support handling. The finite arithmetic here can be used to catch transport/seam/normalization mistakes before running an expensive native block.

Use the square graph with four SU(2) links and the actual gauge projection at all four vertices. A gauge-invariant wave function is a class function of the plaquette holonomy; \(\chi_d\) form the normalized Haar character basis, \(d\ge1\). Use a positive SU(2) central Poisson kernel on each edge with multiplier \(p^{d-1}\), \(p=2^{-1/4}\). The gauge-projected kinetic transfer for the square is exactly \(2^{-(d-1)}\); characters carry the same irrep dimension on all four edges by local Gauss constraints. This is a reduced positive physical Hilbert space without a finite Peter–Weyl truncation of the model. Tensor with a single Fock parity doublet \(s=0,1\), transfer eigenvalues \(1,7/8\) respectively. The total transfer eigenvalues are \(\lambda_{d,s}=(7/8)^s2^{1-d}\), so \(L=\|T\|=1\) and
\[
 Z_N=\frac{1+(7/8)^N}{1-2^{-N}}.
\]
The physical ungraded trace is used at every circumference; inserting \((-1)^s\) would implement the auxiliary graded trace. Let \(M_E=(\chi_1+\chi_2)\sigma_x,\ M_B=(\chi_2+\chi_3)\sigma_x\) with complete odd two-step strips \(B_X=T M_X T\). The concrete spatial midpoint effect is
\[
 Q(U)=\frac{1-\tfrac12\operatorname{Tr}_{\bf2}U}{2}
      =\tfrac12-\tfrac14\chi_2(U),\qquad 0\preceq Q\preceq I.
\]
No synthetic pointwise positivity is inferred for its matrix elements: it is a positive Haar multiplier.

## Read operation and an exact execution

The center slices are \(2,14\) in both periods; the unmarked short arc is 10. At \(N_t=36\) the unmarked long arc has length 22 and anchored midpoint slice 26; read \(G\) with identity and direct-check \(J\) with \(Q\). At \(N_t=38\) it has length 24 and midpoint slice 27; jointly read \(B\) with identity and \(D\) with \(Q\), in both cases in original \(Z_{36}\) units. Concretely the raw trace for either long half-length \(a/2\) is
\[
  \operatorname{Tr}\left(T^{a/2} Q T^{a/2} B_X^\dagger T^{10}B_Y\right).
\]
The unmasked analogue is obtained by taking \(Q=I\); crossing exactly one odd strip swaps the parity index for the short arc. Put \(u,w,v\) for the character labels at the first split, the second split and the short arc. The summand in this basis is
\[
 \lambda_{u,s}^{a/2+1}\lambda_{w,s}^{a/2+1}\lambda_{v,1-s}^{12}
       Q_{uw} (M_X)_{wv}(M_Y)_{vu}.
\]
Character multiplications use \(\chi_j\chi_d=\sum_{e=|j-d|+1,\,\mathrm{step}\ 2}^{j+d-1}\chi_e\). For fixed \(u\) only \(|w-u|\le1, |v-u|\le3\) contribute. At \(u\ge6\) the allowed offsets and fusion coefficients are exactly invariant under \((u,w,v)\mapsto(u+1,w+1,v+1)\); total transfer powers are \(N_t=a+14\) and the weights scale by \(2^{-N_t}\). Thus every infinite trace is exact by summing \(1\le u\le5\) and the slice \(u=6\) times \(1/(1-2^{-N_t})\). This analytic tail avoids any finite Hilbert truncation or interpolation.

The executable uses 4,334 exact rational summand computations including transfer/fusion sanity work, the actual \(2\times2\) blocks, degree-wise geometric tail verification and Loewner comparisons. Example normalized values:
\[
\begin{array}{c|rrr}
 & EE&EB&BB\\\hline
G&.240083446599551&.00005861412270497&.00005862842930070\\
J&.120012416240169&.00001464995315410&.00002930705785966\\
B&.230649861876370&.00005630069309918&.00005631443754654\\
D&.115310853188036&.00002110975289487&.00002815378161277
\end{array}
\]
The components are not independent scalar tests: \(D_{EB}/B_{EB}\) and \(J_{EB}/G_{EB}\) are different. Certified exact output satisfies \(0\preceq J\preceq G\), \(0\preceq D\preceq B\preceq G\) and the one-padded Young certificate \(J\preceq2D+2(G-B)\). Direct baseline determinant-area loss is \(\det G-\det(G-J)\simeq1.05535653275884\,10^{-5}\). The same masked \(D_{EE}\) numerator with erroneous \((-1)^s\) seam is .0844982732457672 instead of .115310853188036, with the same original vacuum denominator. The physical partition ratio is \(Z_{38}/Z_{36}=.998100379374295\); dividing the padded marks by \(Z_{38}\) instead would produce a systematic false normalization.

## Native backend contract this exercise fixes

For actual spatial \(36^3\), use same \(\beta=4\log36,m\), full Wilson action and complete original Ward strips, AP wraps only on fermions, and the product at determined slice \(27\) of the physical \(38\)-period rectangle. Preserving original \(G\) with center slice 26 and the same mask geometry (specified selected spatial plaquettes) is essential. On each true rectangle, accumulate paired oriented source polynomials \(N_{XY}\), \(N^Q_{XY}=Q(U_{\mathrm{mid}})N_{XY}\) and original signed \(Z_M\) from **the same gauge samples and identical source solves**. The positive spatial effect is merely a gauge multiplier and does not create a new fermion solve. It is advantageous to accumulate \(N^{(I-Q)}_{XY}\) directly as well, so that \(D\) and \(B-D\) can be given independent outward interval checks even with cancellation. For an actual announced numerical certificate, control integration errors in these undivided signed samples, and use an outward positive \(Z_{36}\) interval and \(L\) interval before division. A positive measurement-level precision estimate cannot be justified by the exact sandbox. When \(L\) is not exact, use a conservative certified common \(\bar L\ge\|T\|\) and divide every padded quantity by **that same fixed** \(\bar L^2\); no arbitrary per-direction normalization. Relative comparison must retain the quantum contact-completed coherent strips and original Gauss projection. The favorable shortcut on the production grid is that \(B,D,B-D\) are read from one rectangular ensemble with common source work, not three independently sampled worlds. The masked ensemble must not be normalized by its masked vacuum.

This is a complete transfer-path and matrix/phase acceptance benchmark for a native implementation. It does not assert a physical \(Z_{38}/Z_{36}\), projected Ward mask measurement, unrestricted sign, or score increase.
