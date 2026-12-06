# Multipoint scalar angular supplier on the original signed mass window

Task D06 (#300, PR #303), Wilson–Majorana. Input 741e0f848c3f35107e3a8bdfd036a8fabe852dc5; use the source and its identical domain in [harmonic_seam_transfer.md](harmonic_seam_transfer.md), including the November donor transfer scope. Human operator Renko6626; research by native ChatGPT Astra (astra_referee), independently reviewed by native Astra (counterexample), with root proof integration and exact verification. No Codex was used for this continuation.

## Statement

Fix physical side L, a=L/N, the original isotropic Wilson–Majorana AP-time law, and the narrow signed mass and logarithmic coupling window of (1) in the preceding note, including its all-16 spin partition comparison. Use any fixed k>=2 affine scalar mass marks O_i=c_i M_x+b_i, with homogeneous factors and complete repeated-site derivatives and all same-slice contacts, c_i,b_i at most polynomial in a^{-1}. Let B=product_i (6|c_i|/(1+m)+|b_i|). The claim is for this dictionary, not a general renormalized source family.

Use a smooth compact test F on k physical arguments supported in a lifted chart with all positions in B_R(0), 2R<L. Put n=k-1, r_j=x_{j+1}-x_1 and

    H(r_1,...,r_n)=integral F(u,u+r_1,...,u+r_n) du.

For Q in SO(4), define delta_Q H=H(Q^{-1}r)-H(r), with Q acting on all relative vectors simultaneously. Let P_H be the normalized average over the 192 orientation-preserving signed coordinate permutations. With D_s=sup_r integral |(-Delta_u)^s F(u,u+r_1,...,u+r_n)|du, E_s=sum_{j in Z^4, j!=0}|j|^{-2s}, integer s>2, V=(4R+a)^{4n}, and e_N=4 epsilon_N/(1-3 epsilon_N), one has

    |W_T(F^Q)-W_T(F) - a^{4n} sum_{r in (a Z^4)^n}
                      C_P4(r mod L) P_H(delta_Q H)(r)|
    <= V B [2 (a/(2 pi))^{2s} E_s D_s+e_N ||delta_Q H||_infty].     (M1)

Here C_P4 is the normalized original all-periodic joint scalar kernel, not an absolute-Pf measure; its nonzero denominator follows from the same seam theorem. If H=h(r)P(r) with h smooth compact and invariant under simultaneous SO(4) and P polynomial of total relative-vector degree at most three, the explicit term is zero for every Q. This gives a superalgebraically small arbitrary-rotation defect at fixed L, for this source/test subspace only. It includes genuinely nonradial separated multipoint tests, e.g. h supported where specified pair distances exceed a positive physical number, multiplied by a mixed traceless quadratic in two relative vectors.

## Marked trace proof

For repeated marks in a slice, use the complete site-mass polynomial before taking derivatives, not separately bounded products of one-site factors. The local source theorem at main 496b64b7c802cf87e13431a8b22630ea45a352a2, n1/research/shaoyang-verified-evidence-20261126/C14/local_mass_sources.md, equations (8),(13) gives bound on the coefficient at multiindex nu by product_y binom(6,nu_y)/(1+m)^{nu_y}. Differentiation multiplies by product of nu_y!, so the bound is at most (6/(1+m))^{sum nu_y}; coefficients vanish above six at a site. Expand the affine factors, collecting their marks by slice. The resulting product of joint marked-slice operator norms is bounded by B. The same proof applies with any normal and transverse spin signs since the positive spatial b block has the same lower bound. All operators preserve parity: there is no odd mark at an intermediate slice. The Schatten Holder trace estimate of equation (3) of harmonic_seam_transfer.md therefore uses one factor p in the restricted odd trace for any fixed roster and any set of slice gaps. This gives |C_T-C_P4|<=e_N B by switching only temporal spin, and |C_T|<=B by AP quantization. This step retains the signed normalization even where individual background Pfaffians vanish. The all-periodic spin character and isotropic action are invariant under proper signed permutations, as in that source, so C_P4(gr)=C_P4(r). No claim of positivity for the all-periodic normalized functional is needed.

At fixed r the original kernel is independent of u by translation. Poisson summation in u, applied once to the full test and once to its simultaneous rotation, gives error <= (a/(2 pi))^{2s} E_s D_s per relative point. The center Laplacian is for simultaneous translations of all positions, and D_s is invariant under simultaneous rotations. Both relative supports lie in (B_{2R})^n; their union has at most ((4R+a)/a)^{4n} lattice points using the enclosing cube. Thus the physical relative sum pays V. Replace C_T by C_P4 using the previous marked switch bound; then average the remaining sum by exact proper hypercubic invariance and reindex all lifted relative vectors simultaneously. This proves (M1), including coincidences. It is not a renormalization prescription for unbounded contact counterterms.

## Joint invariant tensors

For degree zero, the average is unaffected by Q. Odd degrees vanish since -I belongs to the proper group. In rank two, paired sign flips kill each unequal-axis entry; coordinate permutations equalize diagonal entries. Thus the projection is A -> (tr A)I/4, including mixed relative labels. This is SO(4)-invariant. Multiplication by h commutes with both averages and rotates trivially. Linearity proves the degree <=3 assertion. Simultaneously SO(4)-invariant h need not be a function of a single radius (Gram data or oriented determinants are permitted). Arbitrary relative-angle dependence is not covered.

At rank four put D_abcd=1 if all four indices agree and 0 otherwise, S1=delta_ab delta_cd, S2=delta_ac delta_bd, S3=delta_ad delta_bc and epsilon_abcd the oriented volume tensor. Even sign flips force multiplicities either all even or all odd. The all-even patterns are four equal or one of three distinct 2+2 pairings; permutations fix their value per pattern. The all-odd case has four distinct indices, and a compensated odd permutation changes the tensor's sign, hence the epsilon direction. These five independent patterns give exactly span(D,S1,S2,S3,epsilon). The SO(4)-fixed rank-four tensors are exactly span(S1,S2,S3,epsilon) by the standard invariant-tensor theorem for the vector representation (alternatively restrict the hypercubic classification further by an ordinary plane rotation of D). Set

    T = D - (S1+S2+S3)/6.

Using the Euclidean coordinate inner product, D^2=4, <D,S1+S2+S3>=12, ||S1+S2+S3||^2=72. Thus ||T||^2=2 and T is orthogonal to each S_i and epsilon; it is also fully symmetric and traceless. In the orthogonal average of (Q.A-A) all SO(4)-invariant components cancel, leaving precisely <Q.A-A,T>T/2. This follows because the finite-group average is the orthogonal projection and Q is orthogonal. In particular SO(4)-invariance of D is excluded by evaluating T(r,r,r,r) at e_1 and (e_1+e_2)/sqrt(2).

For a quartic h(r) sum_{i,j,k,l} A^{ijkl}(r_i,r_j,r_k,r_l), the remaining term in (M1) is therefore a finite linear combination of

    M_ijkl(h) = a^{4n} sum_r C_P4(r mod L) h(r) T(r_i,r_j,r_k,r_l).

The coefficient is <Q.A^{ijkl}-A^{ijkl},T>/2, with Q acting on covariant coefficients by pullback. T symmetry limits distinct moments to binom(n+3,4) relative-label multisets. For one relative vector T(r^4)=sum r_mu^4-|r|^4/2, the preceding pair result. Each M_ijkl is an actual signed residual; no uniform physical bound for these quartic moments follows from this classification.

## Scope

The source class and signed window above are restrictive and may have vanishing separated fermion signals at the desired physical normalization. The general interacting Ward tuning, general angular tests, source mixing and common D10 hierarchy are open. This is a bounded November D06 supplier, not a milestone closure, score change, or interacting continuum theorem.
