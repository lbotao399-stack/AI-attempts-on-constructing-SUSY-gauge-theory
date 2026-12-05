# Uniform direct overlap lift at arbitrary blocking depth on a scale-matched fixed gauge history

This is a fixed physical gauge history theorem for the exact first and later normalized factor-three fermionic kernels. It gives a genuine all-depth line missing from the original first C01 proof, but assumes fine curvature λ ≤ ε L^−2 at total scale L=3^s. It does not integrate dynamical gauges at intermediate steps or assert such a scale-matched fine curvature bound holds typically under the actual running lattice law. It is not C11/C15/C17 closure or a physical unsplit Dirac gap.

## 1. Exact normalized composition and actual hierarchical path

Let s≥1, L=3^s. Block gauge links at each step by the same actual three-edge ordered compact product, retaining one fixed original fine field throughout. Let Q_j be the true normalized 81-site averaging on that gauge block, and P_s=Q_s ... Q_1 acting on fine spinors. Its rows have weights L^−2 times the true hierarchical concatenated parallel transports, one per original fine site in an L^4 cell, supported on that cell. All charge matrices intertwine and P_s P_s^T=I. Exact AP seam and periodic gauges are retained. The hierarchical path from an L-cell root to a site is monotone in the four fine axes; it concatenates the true recursive ordered paths, not bare straight links.

Each normalized auxiliary Majorana kernel has precision 3C, mean Q_j lambda/sqrt(3). Composition is an exact finite Grassmann convolution: the independent centered covariances add after transporting by the same real charge intertwiners, because Q_j Q_j^T=I. Equivalently use the normalized exterior characteristic function of the Gaussian, for which multiplying the centered even quadratic exponentials adds their covariance with the same original left-tag sign. After s steps the exact kernel has mean L^−1/2 P_s lambda, centered skew covariance (1/3)Σ_{k=0}^{s−1}3^−k C^−1 = (1−L^−1) C^−1/2, hence precision p_s C with p_s=2/(1−L^−1). Its normalization (the inverse Pfaffian of that precision in the declared orientation) is exact; no intermediate auxiliary scalar omitted. With the original fine Majorana D_m, the direct dimension-reducing lift is
  B_s = D_m + q_s P_s^T P_s,    q_s=p_s/L=2/(L−1).
All that is asserted is the order-of-integration identity on one fixed actual gauge background. Fine fermionic source tags are entirely kept.

## 2. Improved overlap stiffness with O(curvature) error

Use true Hermitian Euclidean gamma matrices, actual unitary adjoint covariant translations T_mu (including AP sign), L_mu=(2−T_mu−T_mu^*)/2, delta_mu=(T_mu−T_mu^*)/2, W=ΣL_mu, J=Σ gamma_mu delta_mu, A=W−I+J, H=chir A, S=(A^*A)^1/2. D=(I+AS^−1)/2 is the actual overlap and is normal with Re D=D^*D. Every commutator of two distinct direction T_mu^{±},T_nu^{±} is bounded in operator norm by C λ, where λ is upper adjoint plaquette defect. The seam multiplies both paths by the same sign and does not alter their exact relative plaquette. Therefore [L_mu,L_nu], [L_mu,delta_nu], and [delta_mu,delta_nu] are O(λ) and same-direction pairs commute. Using −delta_mu²=2L_mu−L_mu²,
  S² = I+Σ_{mu<nu}(L_mu L_nu+L_nu L_mu)+E,  ||E||≤C λ.
Each cross sum has a positive comparison: if K_mu=I−T_mu then L_mu=K_mu^*K_mu/2, and L_mu L_nu differs from K_mu^* L_nu K_mu/2 by K_mu^*[K_mu,L_nu]/2=O(λ); its adjoint has the same bound. Thus S²≥(1−C λ)I. This avoids a square-root loss from estimating arbitrary anticommutators of positive operators. Use the usual uniform ||S||≤M, and take λ sufficiently small for S≥1/2.

Since [A,A^*]=−2[W,J]=O(λ), [A,S²]=O(λ). The Sylvester formula for [A,S] (integrating e^−tS [A,S²] e^−tS) gives ||[A,S]||≤C λ, hence ||[D,S]||≤C λ. Taking real parts in A=(2D−I)S gives
  W = I−S+2 Re(DS).
Moreover Re(DS)=(Re D)S+[S,D^*]/2=D^* S D+O(λ), using Re D=D^*D and [D,S]=O(λ). Since I−S≤C λ I, one obtains
  ||∇_U ψ||²=2⟨ψ,Wψ⟩ ≤ C( ||Dψ||²+ λ ||ψ||² ).     (A)
This uses complete spin/color and actual Wilson donor, no physical inverse or expansion about an exactly flat global connection.

## 3. Large-cell axial comparison and true block average

Compare the actual hierarchical P_s transports to the single increasing-coordinate (axial forest) transport from each L-cell root. Both are monotone words of length ≤4(L−1), with the same endpoint, and can be matched by ≤C L² adjacent swaps. Each swap inserts precisely one nearby physical fine plaquette/conjugate and costs O(λ). Thus the transported row comparison on each L-cell is ≤C L² λ in operator norm (the common L^−2 normalized weight on L^4 sites is crucial). Summing orthogonal cell blocks yields ||P_s−P_axial||≤C L² λ. No gauge choice changes any physical mean.

For a true internal fine edge in the axial frame, comparing its two root paths needs at most C L swaps, because only that final edge's position is adjusted. Thus the transformed internal covariant gradient differs from an ordinary Neumann gradient by ≤C L λ in operator norm. In each cell the first nonzero eigenvalue of the ordinary four-direction Neumann graph Laplacian is 4 sin²(pi/(2L))≥4/L². Therefore on unit ψ with ||P_sψ||≤1/4, if L² λ≤ε and ε sufficiently small, ||P_axial ψ||≤1/2, so
  ||∇_U ψ|| ≥ (2/L) sqrt(1−||P_axial ψ||²)−C L λ ≥ 1/L.
This bound uses only internal edges, whose contribution is no larger than the complete original AP gradient. Combining with (A) and reducing ε gives ||Dψ||≥c_D/L in this case. Also ||D^*ψ||=||Dψ||. For m≥0, the same original massive overlap D_m=mI+(1−m)D satisfies Re D_m≥0 and
  ||D_m ψ||² = m² ||ψ||²+(1−m²)||Dψ||² ≥ ||Dψ||²,
since ||D||≤1. D_m is normal with the same adjoint norm.

## 4. Uniform physically rescaled lift and coarse equal-time locality

For unit ψ suppose ||B_s ψ||≤epsilon/L. By accretivity,
  q_s ||P_s ψ||² ≤ Re⟨ψ,B_sψ⟩ ≤ epsilon/L,
so ||P_s ψ||≤sqrt(epsilon/2) since q_s≥2/L. Also q_s≤3/L for L≥3. Then
  ||D_mψ|| ≤ (epsilon+3 sqrt(epsilon/2))/L.
For numerical epsilon>0 small against c_D this contradicts the previous actual averaged-small stiffness. The identical proof applies to B_s^*; its physical D_m^* norm agrees and Re form unchanged. Thus \(\|[L B_s]^{-1}\|\), \(\|[L B_s^*]^{-1}\|\) are uniformly bounded for arbitrary s under λ≤ε_0/L², even including physical overlap zero modes. This proves true singular bounds at scale L; merely using Re B_s would lose another L.

For bounded masses the actual overlap D_m has uniform exponential fine-range operator locality below the admitted gap; obtain it by sign resolvents and weighted conjugation, or use the established C02 locality. Conjugating L B_s by fine metric weight e^{t d(x,.)/L} changes it by at most C t in operator norm: D_m's local part has commutator O(t/L) by summable fine kernel, and q_s P_s^T P_s has range O(L) and uniformly bounded absolute row/column before q_s. The latter holds because each normalized site entry on a cell is L^−4 times a charge-preserving unitary. Thus exact resolvent inversion extends to a fixed nonzero exponent in the physical coarse length metric. Projecting to coarse cell roots through P_s gives uniform full coarse-endpoint matrix rows/columns for
  D_s = p_s [I−q_s P_s B_s^−1 P_s^T]
and its charge partner, with e^(-c * coarse distance) entries. Weighted P_s norms are uniform by orthogonal cells and range O(L). This does not claim a volume-independent l1 fine endpoint sum at coarse spacing; fine rows have an L^4 spatial counting burden and require separate scaling.

## 5. Exact massless inherited axial relation and limits

At m=0 a direct Schur identity gives \(\{D_s,\gamma_5\}=(1+1/L)D_s\gamma_5 D_s\), including singular original/coarse operators. Put R=q_s P_s B_s^-1 P_s^T and T=I−R. Fine relation is \(\{D,\gamma_5\}=2D\gamma_5 D\), and \(\{B_s,\gamma_5\}=2D\gamma_5D+2q_s P_s^T P_s\gamma_5\). Sandwich the exact inverse anticommutator by q_s P_s,(P_s)^T, use B_s^-1 D=I−q_s B_s^-1 P_s^T P_s and its right counterpart, obtaining
  {R,gamma_5}=2q_s T gamma_5 T+2 R gamma_5 R,
hence {T,gamma_5}=2(1+q_s)T gamma_5 T. With p_s this is (1+1/L). Charge and gamma-hermiticity inherited; exact zero-mode correspondence is the same Schur kernel map using the actual P_s and invertible B_s, and all original tags/saturations stay by the exact convolution. No pre-integration chiral law for the gauge-integrated interacting coarse action is asserted.

This all-depth *fixed-history* supplier uses a shrinking fine curvature ceiling tailored to the total long block. At prescribed weak coupling the original stochastic compact coarse history need not be in that sufficiently smooth subset, and the genuine conditional actions generate higher terms. Therefore this result neither solves stochastic scale retention nor supplies an all-depth analytic action class by itself. It is an independent conditional estimate preserving the actual normalization, not an indirect proof of the continuum or a frozen-background gap for physical massless D itself.
