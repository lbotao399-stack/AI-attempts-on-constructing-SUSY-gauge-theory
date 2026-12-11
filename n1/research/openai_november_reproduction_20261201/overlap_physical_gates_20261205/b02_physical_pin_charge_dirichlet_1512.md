# B02/X3: conditional Dirichlet form of physical overlap mass pins

Exact identity for the symmetrically normalized positive mass source, not a B02 reflection-positivity or original Ward-source claim.

Use \(D^\dagger=\gamma_5D\gamma_5\), \(D^\dagger D=(D+D^\dagger)/2\), and the Majorana form \(C\) with \(D^tC=CD\). Set \(D_m=D+m(I-D)\), \(m>0\), \(G=(I-D)^{1/2}\) in the principal spectral convention. For orthogonal quaternionic rank-one projections \(P_i\) in the two chiralities \(\epsilon_i\in\{\pm1\}\), use the antisymmetric mass source \(C(D+GBG)\) with \(B=\sum_i t_iP_i\). At \(t_i=m\) it is exactly \(CD_m\). Chiral pin decomposition gives a multi-affine, nonnegative Pfaffian expansion at each gauge field: on the \(D=1\) space the source vanishes, while on the complementary Cayley space the sign-oriented Pfaffian is that of \(K+B_{\rm comp}\), with anti-Hermitian odd \(K=D(I-D)^{-1}\), times a positive constant. Saturating selected pins yields positive quaternionic Gram factors and a Pfaffian of an odd compression to unused chiral directions. This vanishes for unequal dimensions; for equal dimensions its orientation is nonnegative, from the nonnegative complex determinant of the quaternionic off-diagonal block. It follows that \(Q=\sum_i\epsilon_i n_i\) is the fixed quaternionic overlap index of that gauge field for the normalized monomial law. Here \(n_i\) indicates whether a pin is present. Exact zero modes are included.

With \(A=m(I-D)D_m^{-1}\), the exact conditional one-pin probability is \(p_i=\operatorname{Re}A_{ii}\). The low-rank Pfaffian lemma, differentiated with respect to logarithmic fugacities, gives for distinct \(i,j\)
\[
 \operatorname{Cov}(n_i,n_j\mid U)
 =-\operatorname{Re}(A_{ij}A_{ji})
 =-\epsilon_i\epsilon_j\lVert A_{ij}\rVert_{\mathbb H}^{2}.
\]
In detail, the relative determinant is the determinant of \(I+(Z-I)A\); log Pf is half its complex log determinant near \(Z=I\). Half the complex trace of a quaternionic matrix is the real quaternionic trace. Exact chiral adjointness gives \(A^\dagger=\gamma_5 A\gamma_5\). The scalar identity \(\Re A=A^\dagger A\) follows on the Cayley complement by writing \(A=m(K+m)^{-1}\); it also holds as \(A=0\) on \(D=1\) and \(A=I\) on \(D=0\). Hence \(p_i(1-p_i)=\sum_{j\ne i}\lVert A_{ij}\rVert_{\mathbb H}^{2}\). For any real profile \(f\), setting \(\eta_i=\epsilon_i n_i\) yields
\[
 \operatorname{Var}\!\left(\sum_i f_i\eta_i\mid U\right)
  =\sum_{i<j}\lVert A_{ij}\rVert_{\mathbb H}^{2}(f_i-f_j)^2 .
\]
Conversely, applying the identity to a constant profile gives zero conditional integrated charge fluctuation irrespective of the kernel. This verifies the covariance diagonal and signs by a second route. For nonconstant profiles the exact native annealed variance is the expectation of the displayed Dirichlet energy **plus**
\(\operatorname{Var}_{\mu_m}(\sum_i f_i\epsilon_i p_i(U))\). A small conditional Dirichlet energy alone cannot bound a full gauge-law response. For a lattice Fourier profile, its conditional part admits the elementary gradient upper bound obtained from \(|e^{ikx}-e^{iky}|\le |k|d(x,y)\); this needs an actual weighted second moment of \(A_{ij}\) to become a cutoff-uniform estimate.

One chirality marginalized has quaternionic determinant generating polynomial with kernel
\(K_+=P_+AP_+=P_+A^\dagger AP_+\), a positive contraction. On the index-zero sector nonnegative monomials have equal pin counts in both chiralities, so an empty \(+\) set means no pins at all. Globally,
\[
 \frac{Z(0)}{Z(m)}
 =\mathbb E_{\mu_m}\!\left[{\bf1}_{\{\mathrm{index}=0\}}\det_{\mathbb H}(I-K_+)\right].
\]
Here \(\det_{\mathbb H}\) on positive Hermitian matrices is the product of quaternionic eigenvalues. Positive native probability of \(\|K_+\|\le1-\delta\), \(\operatorname{tr}_{\mathbb H}K_+\le C\) in the index-zero sector is sufficient, since \(\log\det_{\mathbb H}(I-K_+)\ge C\log(\delta)/(1-\delta)\). The local identity identifies the exact mass source fluctuations and their annealed missing term; neither the required native event nor the literal reflected Ward-source identification is supplied.
