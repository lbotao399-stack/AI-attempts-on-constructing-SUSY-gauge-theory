# C07: exact full compact first-hard-fiber quartic locality on flat coarse outputs

## Statement and scope

On the actual first factor-three hard product at a fixed flat coarse connection (arbitrary flat commuting holonomies), consider the entire compact gauge fiber with original smooth SU(2) collar and the positive source-free lifted Majorana Pfaffian. The exact conditional gauge measure is
\[
 d\nu=Z^{-1}\exp[-S_W/g^2]\prod_p w(U_p)\operatorname{Pf}(C_f L_U)\prod_e dH(U_e),\qquad
 g^2=4/\beta,\quad L_U=D_m(U)+Q_U^TQ_U .
\tag{1}
\]
The integrated \(e\)'s are all the actual independent free Haar coordinates (240 per cell); the based forest and solved edges at fixed hard products are exactly enforced. The AP seam and all adjoint color and spin variables are the original ones. Work on the stated bounded nonnegative real mass domain of C01–C04. There are \(g_0,\kappa,C>0\), independent of fine and coarse volume and flat torons, for which for \(0<g\le g_0\)
\[
 |\operatorname{Cov}_{\nu}((A_{xy})_{ab},(A_{zw})_{cd})|
 \le C g^2 e^{-\kappa[d(x,y)+d(z,w)+d(x,z)]},\qquad
 A=3C_c(1-Q L^{-1}Q^T).
\tag{2}
\]
Here covariance is bilinear, includes arbitrary spin/color entries, and all distances are on the periodic coarse torus (AP signs are retained in the matrices, not removed by norms). The resulting connected quartic has full rooted exponentially summable norm. This is not a theorem for curved coarse output, arbitrary source-reweighted gauge laws, a second physical block, or continuum/critical trajectories.

Inputs: C01’s true uniform overlap and lifted gaps on the admitted support; C02 locality; C03/C04 exact original determinant/source conventions; and the same-fiber **local exponential energy moments** from OVERLAP_C07_ACTUAL_LOCAL_PEIERLS_EXPONENTIAL_MOMENTS.md. The general positive exact replica swap identity is from the repository
`n1/research/stage40_followup_20261124/quartic/replica_swap_percolation.md`. We verify its representation and all smallness assumptions independently for the actual overlap collar; in particular no globally gapped donor \(H\) on inadmissible hybrid fields is assumed.

## 1. True endpoint resolvent locality without a path through gauge space

Set \(u_e=\log(U_e(U^0_e)^{-1})\), using the actual flat based reference and principal chart. Accepted pointwise forest-fill bounds ensure all admitted \(u_e\) are in a smaller fixed chart. Let \(d\) be periodic cell distance on fine locations and free links (different types in a cell can have distance zero). Volume growth is polynomial uniform. For any finite supports at \(x,f\), the actual donor resolvents \(R_U(t)=(H_U-it)^{-1}\) have weighted operator norm \(\le C(\gamma^2+t^2)^{-1/2}\) with some fixed exponent \(a>0\), where \(\gamma\) is the denominator gap of \(H_U\). Indeed a distance-weight conjugation moves \(H_U\) by a uniformly small amount because of finite range, and \(\|R_U(t)\|\le(\gamma^2+t^2)^{-1/2}\). The same weighted norm holds for \(G_U=L_U^{-1}\), uniformly, by C02, and for \((\zeta-L_U)^{-1}\) along a fixed rectangle \(\Gamma\) enclosing all numerical ranges of \(L_U\) in the open right half-plane. For the latter use \(\operatorname{Re}L_U\ge c_*I\) and \(\|L_U\|\le M\), so the numerical-range resolvent bound on \(\Gamma\) is uniform, then the usual small weighted-conjugation perturbation of \(L_U\). Choose \(a\) smaller if necessary for all these norms.

For any two actually admitted \(U,V\), decompose \(H_U-H_V=\sum_f h_f\), with \(h_f\) supported on a fixed local block about \(f\) and \(\|h_f\|\le C|u_f-v_f|\). Finite products from solving a retained edge are telescoped at the algebraic level; no operator inverse is applied to an intermediate field. The same finite-word decomposition holds for \(\Delta(Q^TQ)\). The genuine endpoint sign-resolvent formula gives the overlap contribution to \(L_U-L_V\) as a constant multiple of
\[
 \sum_f\int_{\mathbb R} R_U(t)h_fR_V(t)\,dt ,
\tag{3}
\]
with a harmless sign and unitary chirality matrix; the norm bound on products is integrable in \(t\). Multiplying this formula between either pair \(G_U,G_V\) or the pair of \(\Gamma\) resolvents preserves both exponential passages to a localized \(h_f\). Product column/row estimates with weight anchored at \(f\) then give, sitewise,
\[
 \begin{split}
 \|[G_U-G_V]_{xy}\| &\le C\sum_f e^{-a[d(x,f)+d(f,y)]}|u_f-v_f|,\\
 |j_x(U)-j_x(V)| &\le C\sum_f e^{-a d(x,f)}|u_f-v_f|,
 \qquad j_x(U)=\tfrac12\operatorname{Re}\operatorname{tr}_{s,c}[\log L_U]_{xx}.
 \end{split}
\tag{4}
\]
For the second formula apply the holomorphic functional calculus resolvent identity with the principal right-half-plane \(\log\) and use (3); \(\log\operatorname{Pf}(C_f L_U)=\sum_x j_x(U)\) follows from its actual positive sign, \(|\det C_f|=1\), and \(\operatorname{Re}\operatorname{Tr}\log L=\log|\det L|\). Constants absorb the local block dimensions and AP unitary factors. Including the finitely supported true \(Q\) factors in the first comparison yields
\[
 \big|(A_{xy}(U)-A_{xy}(V))_{ab}\big|
 \le C e^{-a'[d(x,y)]}\sum_f e^{-a'd(x,f)}|u_f-v_f|
\tag{5}
\]
for some \(a'>0\): the sum of the two passage distances in (4) is at least both \(d(x,y)\) and \(d(x,f)\); split the exponent and absorb the fixed Q ranges. Terms with \(Q_U-Q_V\) similarly put \(f\) within bounded distance of one endpoint and retain the passage between endpoints. No path between \(U,V\) is assumed.

## 2. Bounded exact local overlap atoms, including inadmissible hybrids

Work with the compact **closed admitted fiber**, closure of positive support; gaps hold there by continuity. Let \(B_n(x)\) be the radius-\(n\) ball of independent free coordinates. For a local tuple \(b\) on \(B_n(x)\) that extends to the closed admitted fiber define \(v_{x,n}(b)\) as follows:
- If every local log is at most a fixed small \(\delta_*>0\), use \(j_x\) of the exact configuration with these logs, zero logs elsewhere, and solved retained products as originally defined. This completion is strictly admitted because the reference is flat and every true face word has bounded length, so choose the threshold with all new angles \(<R_{\rm col}/4\).
- Otherwise use the minimum of \(j_x\) over all admitted completions. Compactness and continuity give a finite minimum; as a function of extendable tuples its sublevel sets are projections of compact sets, hence it is Borel. The first case is Borel separately.

Take \(v_{x,-1}=j_x(U^0)\). Define
\[
 F_{x,n}(u_{B_n})=
 \begin{cases}
 v_{x,n}(u_{B_n})-v_{x,n-1}(u_{B_{n-1}}),&\text{if extendable},\\
 0,&\text{otherwise}.
 \end{cases}
\tag{6}
\]
On valid input, both completions agree in \(B_{n-1}\), so (4) and polynomial volume growth imply \(|F_{x,n}|\le C e^{-c n}\) uniformly, including \(n=0\) by enlarging \(C\). The default value zero makes the same true on **every hybrid tuple**, without constructing a global inverse off the collar. On each actually admitted field the telescoping sum is exact: past the lattice diameter the value of \(v_{x,n}\) is \(j_x(U)\), and subsequent atoms vanish. On a local tuple whose logs are all small, both completions are the explicitly specified flat-outside configurations, and (4) also gives
\[
 |F_{x,n}|\le C\max_{e\in B_n}|u_e|
\tag{7}
\]
uniformly in \(n\), since the exponentially weighted row sum is bounded and each atom’s reference value is zero. Merely choosing a minimum over completions on all tuples would **not** automatically give (7); that is why the small-tuple prescription is separate. All atoms are real, no determinant phase is discarded, and their local variable supports are exact.

## 3. The exact product-Gaussian representation after finite-range whitening

Let \(B=S_W''(0)\) be the true Hessian in the free logs at the flat lift. It has a fixed finite interaction range \(r_0\), no linear term, and spectral bounds \(0<b_-\le B\le b_+<\infty\) uniformly. To see the lower bound, apply pointwise forest-fill coercivity to every sufficiently small straight \(u=\epsilon v\) (strictly admitted at small \(\epsilon\)) and divide by \(\epsilon^2\); upper follows from bounded face-word structure and incidence. Holonomy enters these faces only by fixed unitary/orthogonal rotations, so bounds do not require that torons be trivial.

Take the standard positive inverse-square-root polynomial
\[
 T_J=b_+^{-1/2}\sum_{j=0}^{J}\frac{\binom{2j}{j}}{4^j}(1-B/b_+)^j,
\]
of range \(Jr_0\), and make the **exact** invertible real change \(u=g T_J\phi\). For some fixed positive weighted exponent \(a_0\), \(T_J,T_J^{-1}\) have uniformly bounded block row and column sums for all large \(J\), and \(K_J=T_JBT_J-I\) has weighted row bound \(\le C e^{-c_0 J}\) after lowering \(c_0\). Proof: blocks of the \(j\)-th term vanish beyond \(jr_0\) and have norm \(\le(1-b_-/b_+)^j\); count polynomial sites with a smaller exponential weight. \(B^{1/2}=B B^{-1/2}\) has bounded weighted norm and the inverse \(T_J^{-1}\) follows by a weighted Neumann series about it. This is finite-volume uniform, including wrap-around distance. The complete residual \(K_J\) remains in the action.

Relative to a product of standard real three-dimensional Gaussians in each \(\phi_e\), the exact density contains precisely:
1. every pair/singleton factor of the residual quadratic \(\tfrac12\phi^T K_J\phi\);
2. original local Wilson Taylor remainder per true face, divided by \(g^2\), with no omitted coefficient;
3. every actual local Haar Jacobian and principal-chart support indicator on each free coordinate, including exact change-of-variable \(g^{3M}\det T_J\) as constant;
4. every actual \(w(U_p)/w(1)\), including its zero set, with unchanged true hard products;
5. every positive \(\exp(F_{x,n})\) from (6).
For arbitrary real tuples use formal compact link exponentiation in each finite word and zero principal Haar indicator outside its true chart. If a tuple fails the actual collar, some original \(w\) factor vanishes; the atom extension therefore cannot change the measure there. Conversely any tuple meeting the original hard constraints and not killed by the Haar indicators belongs to the actual compact law. This validates the globally defined exact factor representation needed by replica swaps. On all genuine fields (6) reproduces the complete lifted Pf.

By the Peierls estimate, for every set \(K\) of original free coordinates the thermal variables \(u/g\) obey \(\mathbb E e^{t\sum_K|u/g|^2}\le D^{|K|}\) with fixed \(D,t\). Uniform row and column sums of \(T_J^{-1}\), followed by weighted Cauchy–Schwarz and generalized Hölder on level sets, give
\[
 \mathbb E e^{t'\sum_{i\in I}|\phi_i|^2}\le D^{|I|}.
\tag{8}
\]
Explicitly, if both sums are \(\le A_0\), then
\(\sum_{i\in I}|\phi_i|^2\le A_0^2\sum_f\lambda_f |u_f/g|^2\),
where \(0\le\lambda_f\le1\) and \(\sum\lambda_f\le |I|\). Use layer cake and Hölder with \(t'=t/A_0^2\). This is an exact actual two-independent-replica input, not a conditional small probability at arbitrary exteriors.

## 4. Entire actual interaction satisfies the replica connectivity test

Call a \(\phi\)-site bad if its norm exceeds \(r\); in two independent genuine replicas the prescribed-set joint bad probability is at most \((2D e^{-t' r^2})^{|I|}\) by (8) and a union over which replica is bad. Fix a small \(\kappa_0>0\) below both matrix weighted exponent and atom decay after converting radii to support diameters. Each support lies in the \(Jr_0\) enlargement of its original finite physical support.

For the positive exact replica construction, the conditional open probability of a factor with logarithm bounded by \(v\) on all its local hybrids is \(\le4v\); otherwise its support is covered by the bounded ball about a bad site, including hard factors. Long Pf atoms \(n>n_0\) satisfy the global bound \(Ce^{-cn}\) even on incompatible hybrids; at one original root the contribution to the weighted hyperedge sum
\(\sum_{X\ni i}q_X(|X|-1)e^{\kappa_0\operatorname{diam} X}\)
is at most
\[
 C\sum_{n>n_0}(n+J+1)^8
       \exp[-c n+2\kappa_0(n+Jr_0+C)].
\tag{9}
\]
The two fourth-degree factors count possible centers and support size. Choose \(n_0=C_1(J+1)\) with fixed sufficiently large \(C_1\), so (9) is at most \(1/16\) for all sufficiently large \(J\). Short factors all have range bounded by \(R_*=C_2(J+1)\). A bad site covers a ball of that radius, so their weighted row contribution is bounded by
\[
 C(R_*+1)^8 e^{2\kappa_0 R_*} \,D e^{-t'r^2}.
\tag{10}
\]
Choose \(r^2=C_3(R_*+1)\) with fixed large \(C_3\), making (10) at most \(1/16\). On all-good hybrid support the residual quadratic pair log is bounded by \(C r^2\|(K_J)_{ij}\|\); use its weighted row norm, so taking \(J\) sufficiently large makes its contribution \(\le1/16\). There is no circular choice: for this sequence \(r^2=O(J)\), and the residual is exponentially small. Keep these fixed \(J,n_0,R_*,r\) as volume and \(\beta\) vary.

For the other short factors, on good support \(\|u\|_\infty\le C g r\) for all involved coordinates. For sufficiently small \(g\), every such face is strictly inside the true collar, Haar indicators are one, and those logs differ from the flat value by \(O(g r)\) (smoothness near identity). The exact Wilson remainders after division by \(g^2\) are \(O(g r^3)\) by bounded third derivatives of their fixed finite words. The short Pf logs are \(O(gr)\) by (7). Support cardinalities, counts per distinguished root, and diameters are now fixed; decreasing \(g_0>0\) makes their combined weighted hyperedge sum \(\le1/16\). This proves \(\mathcal S_{\kappa_0}\le1/4\) on the true routed compact law. None of steps (9),(10) assumes independent bad sites: independent uniforms generate open factors conditional on replicas; the domination for a prescribed simple hyperedge path uses the joint bad-subset inequality and independent uniforms only.

## 5. Full original source covariance and connected quartic

Use each real/imaginary part of (5) as a Lipschitz function on the closed admitted set with metric
\(\sum_e b_e |u_e-v_e|\), \(b_e=C e^{-a'(d(x,y)+d(x,e))}\). McShane’s inf extension on this metric defines a real function on all free real logs with the same coordinate Lipschitz bounds; combine real and imaginary parts, adjusting \(C\). The extension matches **every original admitted coefficient**, so it is only a representation for replica hybrids. Finite-range whitening (or its bounded weighted norm) gives coordinate oscillation under a single hybrid swap at \(i\) at most
\[
 C g e^{-a''[d(x,y)+d(x,i)]}|\phi_i-\psi_i|
\tag{11}
\]
with uniform \(a''>0\). Analogous rooted factor for the other physical coefficient.

The replica component-swap identity implies
\[
 |\operatorname{Cov}(f,h)|\le \tfrac12\sum_{ij}\mathbb E[
     d_i(f)d_j(h)\mathbf 1\{i\leftrightarrow j\}].
\]
For clarity, this follows by orienting unordered pairs of replica spins conditional on all open support labels, then flipping each connected component independently. The component sign parity expansion for \(f(\phi)-f(\psi)\) and \(h(\phi)-h(\psi)\) has only odd subsets. Cauchy–Schwarz at each component, then Parseval of the corresponding first difference, bounds by the displayed sum of component oscillations using (11). Simple hyperedge paths and the subcritical weighted row bound give
\(\mathbb P(i\leftrightarrow j)\le(1-\mathcal S_{\kappa_0})^{-1}e^{-\kappa_0 d(i,j)}\).
The uniform fourth moments from (8), Cauchy–Schwarz and two bounded exponential lattice convolutions prove (2). No imaginary part or spin/color direction was omitted.

The normalized coarse density at zero exterior Grassmann marks is the exact full polynomial \(\mathbb E_\nu e^{\frac12\chi^T A(U)\chi}\). For four ordered distinct indices its degree-four coefficient is
\[
 \mathbb E_\nu[A_{ij} A_{k\ell}-A_{ik}A_{j\ell}+A_{i\ell}A_{jk}].
\]
Repeated indices vanish by exterior algebra. Removing the exact averaged quadratic Gaussian leaves exactly the same three pairings with each product replaced by its bilinear covariance. This is the complete connected four-gluino coefficient, not a trace or one contraction. From (2), after choosing smaller \(\sigma>0\) and summing all endpoints including complete spin and color,
\[
 \sup_i \sum_{j,k,\ell} e^{\sigma\,\mathrm{MST}(i,j,k,\ell)}|\Gamma_{ijkl}|
 \le C g^2 .
\]
For each pairing one may take the tree joining the two pair spans and their anchors; periodic distance growth controls the sum uniformly. The remaining coarse Grassmann Gaussian and all mixed sources are still the exact C04 expressions; this computation does not substitute a physical coarse inverse, or claim (1) equals the original gauge marginal after integrating \(\chi\). If one performs that distinct exact integration, C04 gives the original microscopic full Pf including zeros. This establishes full compact C07 quartic locality on flat coarse output at sufficiently weak coupling; independent review should confirm whether this scope meets the literal repository gate. No curved-background result is asserted.
