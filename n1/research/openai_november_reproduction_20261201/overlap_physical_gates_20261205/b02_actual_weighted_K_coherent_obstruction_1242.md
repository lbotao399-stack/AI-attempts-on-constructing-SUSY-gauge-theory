# B02: actual coherent layer perturbation obstructs uniform weighted contraction

The failure of a fixed-rank bound on the high anchor is not only an artifact of separately estimating its \(K\) factor. There are fully admitted configurations in the native smooth collar on which the **actual** product \(K W S_R W\) cannot be a uniform pointwise contraction. The construction uses literal normalized overlap, fundamental plaquettes, time AP, and no surrogate covariance. It does not rule out an estimate in the genuine Pfaffian measure outside a sufficiently small set. It proves no physical negative reflection square and no score change.

## Coherent spatial direction and local first derivative

Start with frozen spatial identity and a common far temporal \(H\), including \(H=I\). Pick a unit Cartan axis commuting with \(H\) and change all direction-one spatial links to the same \(\exp(t T)\) at each site of a specified collection of dynamic layers; keep other links fixed. Use a fixed sufficiently small nonzero real physical angle, with its convention chosen so the charged adjoint shift has phase \(\pm t\). Spatial plaquettes are identity. All changed temporal plaquettes have chord \(O(|t|)\), also if a nearest temporal link is the common holonomy since it commutes with the direction-one changes. Thus the complete spatially varying model admits this constant-in-space specialization in the strict original collar. The exact overlap preserves spatial momentum and both charged complex color lines. The signed spin line remains AP; in a charged line \(T_4^N=-\exp(i\theta)\), where \(\theta\) is the actual adjoint holonomy phase. No assumption of an untwisted spin boundary is made.

At zero spatial momentum on one charged line take \(A\) to be the binary layer mask. In this notation the unperturbed Wilson matrix is
\[
 X_0=-C_4+i\gamma_4\sin p_4=-C_4+\gamma_4 S_4,
 \quad C_4=(T_4+T_4^\dagger)/2,\quad S_4=(T_4-T_4^\dagger)/2.
\]
It is exactly unitary even through the actual temporal seam, and \(D_0=(I+X_0)/2\). Reversing the chosen charged line if needed, \(\dot X=i\gamma_1 A\). Differentiating \(D=(I+X(X^\dagger X)^{-1/2})/2\) at \(X_0^\dagger X_0=I\) gives
\[
 \dot D_0=\tfrac14(\dot X+X_0\dot X X_0)
 =\tfrac{i\gamma_1}{4}(A+X_0^\dagger A X_0)=:L.
\]
The second equality uses \(X_0\gamma_1=\gamma_1 X_0^\dagger\). On the two \(\gamma_4\) eigenspaces the last conjugation is just a one-step shift of the **nonnegative diagonal** binary function, and all spin-seam holonomy phases cancel there. In particular \(L\) is diagonal in time and on every selected output slice has least singular value at least \(1/4\). For \(P\) selecting these slices, \(P L=L P=P L P\) and \(\|P L P v\|\ge\|v\|/4\).

Use \(W(t_4)=\exp[-\operatorname{dist}(t_4,\mathrm{supp}\,A)/4]\), independent of space. For each spatial momentum \(k\) the exact weighted sign difference has
\[
 \left\|W^{-1}\big(D_t(k)-D_0(k)-tL\big)W^{-1}\right\|
 \le C\big(t^2+|t|\,|k|\big).                                      \tag{1}
\]
This is a localized norm bound uniform in volume, layer number and seam phase. For details, \(H_t=\gamma_5 X_t\) depends analytically on a complex Cartan angle \(t\), with backward shift depending on its inverse phase. The true \(H_0(k)\) has gap at least one. Conjugating by \(W\) or \(W^{-1}\) changes only temporal shifts; by the exponent’s Lipschitz bound and fixed two-direction stencil the norm cost is at most \(2(e^{1/4}-1)<1\). Therefore the two weighted imaginary-axis resolvents are uniformly bounded by \(C/(1+|y|)\) in a complex \(t\)-disk of fixed radius. The literal sign difference integral contains one local insertion \(H_t-H_0\), supported by \(P\) on both sides, between these two resolvents; it is absolutely integrable, with weighted norm at most \(C|t|\). Cauchy's bound on a smaller fixed disk gives weighted Taylor remainder \(Ct^2\). For the derivative at \(t=0\), the first differentiated insertion remains supported by \(P\). Its difference from \(k=0\) is \(O(|k|)\), and the difference of each weighted free resolvent is \(O(|k|)(1+|y|)^{-2}\) by the resolvent identity, since changing only spatial momentum is time diagonal. Inserting these differences proves (1). On the real slice the analytic object equals the native sign and polar operator.

## Simple exact obstruction for arbitrary layer placements at \(H=I\)

At \(k=0\), \(H=I\), the original \(D_0^{-1}\) is the AP sign-step matrix in time on each \(\gamma_4\) sector, \(\sum_{r=0}^{N-1}T_4^{\pm r}\). Its compression \(A_M=P D_0^{-1}P|_P\) to \(M\) ordered layers is exactly the signed coarse step matrix, whichever direction of the sign step is chosen. Applied to any vector supported on the layers, its time reading is constant in each gap between layers, equal up to a wrap unitary sign to a reading at the appropriate neighboring selected layer. The assignment is to the left endpoint for one sign step and right endpoint for the transpose. The weighted \(\ell^2\) mass of \(W\) in each such gap is bounded by \(2\sum_{j\ge0}e^{-j/2}\), independently of its length, so
\[
 \|W D_0^{-1}P u\|\le C\|A_M u\|.
\]
Using (1), the leading \(tP L P A_M\) then dominates the weighted remainder **relative to this same compressed input**. For sufficiently small fixed \(t\),
\[
 \|P(D_t-D_0)D_0^{-1}P u\|\ge c |t|\|A_M u\|.
\]
Consequently this actual product has singular values at least \(c|t|\,\csc(\pi(j+1/2)/M)\) in each charged spin copy, as follows by min–max, not by assuming its normality.

If \(S_R=R(RD_0R|_R)^{-1}R\) for an arbitrary orthogonal deletion of rank \(q\), \(D_0^{-1}-S_R\) has rank \(\le q\) since \(R(I-D_0 S_R)=0\). As \(W=I\) on \(P\), the projection of **actual** \(K G_R=W^{-1}(D_t-D_0) S_R W\) equals \(P(D_t-D_0)S_RP\). Thus its difference from the matrix just estimated has rank at most \(q\). To enforce \(\|K G_R\|\le 1\), at least \(c_t M\) near-coarse-zero slots must be removed (or the chosen high inverse did not exist in the first place). This is independent of layer spacings.

## Quartic obstruction on regular sparse layers and clustered variant

The following also holds if the existing selected pattern contains a subtrain of \(L_*\) ordered layers on an arc, with internal gaps between \(c_0d,C_0d\) for fixed \(c_0,C_0>0\), leaving all other original dynamic layers fixed at their reference links for this witness. Put the coherent perturbation only on the \(L_*-2\) interior layers and use its own anchor \(\widetilde W\) for (1). The actual product with any original anchor equal to one on the selected output/input projection has the identical compression \(P(D_t-D_0)S_RP\), so using this auxiliary estimate does not change that product.

Let \(k\ne0\), \(d|k|\in[\eta,2\eta]\), with fixed small \(\eta\). Use coarse Dirichlet trial value interpolation with the two exterior subtrain endpoints assigned zero, extended by zero in the remaining physical time arc. This is an energy comparison for the **original AP/twisted** time inverse, not a changed spin boundary. In a charged line the exact free symbol reads
\[
 D_0(k,\omega)^{-1}=I-i\big(\gamma_{\rm sp}\cdot\sin k+\gamma_4\sin\omega\big) B_k(\omega),\qquad B_k=(h+a)^{-1}>0.
\]
One has \(B_k\ge c(|k|^2+L_{\rm twist})^{-1}\) by the free symbol at small momentum and compactness elsewhere. Schur complement energy minimized over fine extensions, together with piecewise linear trial interpolation, yields \(P B_k P\ge c d[L^{\rm Dir}_{L_*-2}+(d|k|)^2]^{-1}\): the exact segment Dirichlet energy is \(|u_{i+1}-u_i|^2/d_i\) and mass is at most \(C d_i|k|^2(|u_i|^2+|u_{i+1}|^2)\). Spin-compress further to \(\gamma_{\rm sp}\cdot\sin k=+|\sin k|\), which kills \(\gamma_4\) exactly. On the span of the lowest \(\Omega_\eta(L_*)\) coarse Dirichlet modes the resulting \(I-i|\sin k|P B_kP\) has norm on each vector bounded below by \(c/\eta\) times its norm (the same is then true for the full projection \(P D_0(k)^{-1}P\)). The proof uses the positive expectation inequality on that subspace and \(\|B_k^\mathrm{comp}u\|\ge\langle u,B_k^\mathrm{comp}u\rangle/\|u\|\); it does not assume these are its eigenfunctions.

For controlling the remainder in (1), uniformly on this spatial annulus,
\[
 \|\widetilde W D_0(k)^{-1}P\|\le C/\eta.                            \tag{2}
\]
A direct verification subtracts, as an operator of uniformly bounded norm, the inverse’s discrepancy from the discrete massive Dirac reference
\[
 -\,2i\,\frac{\gamma_{\rm sp}\cdot\sin k+\gamma_4\sin\omega}
                 {\sum_{i=1}^3 4\sin^2(k_i/2)+4\sin^2(\omega/2)} .
\]
The discrepancy is bounded at the origin by the same free Clifford inverse expansion and bounded on its complement. The reference time kernel is a linear combination of the one-dimensional lattice massive Green function times \(O(|k|)\) plus its central derivative. On the line the massive Green function is \(e^{-\ell |n|}/(2\sinh\ell)\), \(\cosh\ell=1+\tfrac12\sum_i4\sin^2(k_i/2)\); so both terms are bounded by \(C e^{-c|k||n|}\). On the fine temporal circle one takes the image sum with the actual twist phases, and bounds its absolute values by the sum of these exponentials. The selected layer set on the lifted line is \(cd\)-separated including the cyclic end, because the two outermost labels were discarded. For all fine output times the absolute kernel sum over selected inputs is at most \(C(1+(|k|d)^{-1})\). For each selected input the absolute kernel sum over outputs weighted by \(\widetilde W\) has the same bound: \(\widetilde W(t)\le\sum_{s\in\mathrm{supp}\,P}e^{-\operatorname{dist}(t,s)/4}\), whose convolution with \(e^{-c|k||t-s'|}\) only changes fixed constants and can slightly reduce the exponential rate. Schur’s norm test proves (2). Its proof does not require spatial/temporal independence or a sign of any covariance.

On the selected low coarse time/spin subspace at each such \(k\), (1)–(2) and the exact lower bound of \(L\) on the selected layers give
\[
 \|P(D_t-D_0)D_0^{-1}P u\|
 \ge \left(\frac{c|t|}{\eta}-\frac{C(t^2+|t|\,|k|)}{\eta}\right)\|u\|.
\]
First choose fixed \(t\) small enough for the true collar and to absorb its quadratic error; then choose fixed \(\eta\ll |t|\) small enough that \(|k|\le 2\eta\) is harmless and the result exceeds \(2\|u\|\). There are \(\Omega_\eta((N/d)^3)\) spatial modes and \(\Omega_\eta(L_*)\) coarse time modes whenever \(L_*\) is large (since \(N/d\gtrsim L_*\)). Their spatial direct sum proves a lower singular-count bound \(c_t L_*(N/d)^3\) for the actual projected product.

The chosen nonzero spatial blocks are preserved by \(D_t,D_0\), and \(D_0\) is invertible on those blocks even when another block is at the original AP resonance. If \(\Pi\) projects onto those spatial blocks and \(F=(D_0|_\Pi)^{-1}\), then \(F-\Pi S_R\Pi=F\Pi(I-D_0S_R)\Pi\) on \(\Pi\), still rank at most \(q\). Multiplying by the unchanged projections and actual \(D_t-D_0\) preserves that rank bound. We conclude
\[
 \|K G_R\|\le1 \quad \Longrightarrow\quad q\ge c_t L_*(N/d)^3 .
\]
Uniformly spaced sparse layers with \(d=N/M\), \(L_*=M\), thus need \(\Omega_t(M^4)\) deletion even for the weighted product. A consecutive cluster \(d=1\) gives \(\Omega_t(MN^3)\). For the chosen witness the corresponding step uses a charged color line aligned with \(H\) and keeps its **actual** temporal phase all the way through. There is no suppression assumption about charged orientations or Pfaffian probabilities.

The obstruction is pointwise, for the sufficient *operator-norm contraction* used to open raw Schur blocks, not proof that a high Schur block is physically singular. The exact derivative is largely anti-Hermitian, so a better numerical-range estimate or analysis of a signed resolvent is not ruled out by large singular values of this product. More importantly, the coherent field’s contribution to the original Pfaffian thermal probability (and its neighbors) is not estimated here. No inference is made about failure of physical RP or of an annealed \(K\)-weighted comparison.
