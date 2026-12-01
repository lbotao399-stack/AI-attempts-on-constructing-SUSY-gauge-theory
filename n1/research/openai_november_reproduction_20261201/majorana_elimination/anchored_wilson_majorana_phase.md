# Recovering the original Pfaffian sign along the full physical mass interval

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14, [Issue 107][issue], input [04a0b5ac][input]. The [November QCD Grassmann shear][donor] integrates an invertible block in the presence of arbitrary sources. The [original-site Majorana version](sparse_wilson_majorana_endpoint.md) supplies such a block at fixed negative mass. Here the same active coordinates suffice at **every** mass from $+1/2592$ to $-1/2592$, with their original thermal boundary condition. At any field the endpoint sign can be read from a finite sequence of reduced unitary matrices. In particular the test requires no regularity or transversality of the physical zero crossings.

## One choice of sites for the entire mass interval

Keep $V=N^4$, $3\mid N$, $N\ge36$ and $\beta=4\log N$. Set $l=\max(1,\lfloor\beta^{1/10}\rfloor)$. Partition each periodic coordinate into intervals of lengths in $[l,2l]$, and mark one fixed vertex of each rectangular box. Write $P_{\rm box}$ for the site projection onto these vertices and $W=\operatorname{Re}D_0$ for the original covariant Wilson kinetic term. For an absolute $c_0\in(0,1/8]$,
$$
 W+P_{\rm box}\succeq c_0 l^{-4} I.                                      \tag{1}
$$
To see this, put $f(x)=\|v(x)\|$ on the sites. The ordinary squared differences of $f$ along internal bonds are bounded by the squared covariant differences of $v$ by the triangle inequality. The thermal seam has unit norm. For the ordinary unweighted graph Laplacian on a box with free ends and side lengths $n_i$, the normalized product cosine eigenfunctions have squared supremum at most $16/\prod_i n_i$. They are the products of the normalized one-dimensional functions $\cos(\pi k_i(j_i+1/2)/n_i)$, $0\le j_i,k_i<n_i$. The eigenvalue is $4\sum_{i\,\mathrm{axes}}\sin^2(\pi k_i/(2n_i))\ge |k|^2/l^2$. Grouping the nonconstant modes by $\max_i k_i=h\ge1$ gives at most $(h+1)^4-h^4\le15h^3$ at shell $h$. Thus the diagonal of the inverse on the mean-zero subspace is at most $16l^{-4}\sum_{h=1}^{2l}15h^3 l^2/h^2\le720$. Cauchy–Schwarz in this basis bounds $|f(x)-f(y)|^2$ by $2880$ times the sum of squared internal bond differences for any two sites in the box. Take $y$ its marked vertex and sum $f(x)^2\le2f(y)^2+2|f(x)-f(y)|^2$. Each box has at most $16l^4$ sites. Summing boxes and using the factor $1/2$ in the Wilson bond energy proves (1), for example with $c_0=1/200000$.

Take $d_0=c_0 l^{-4}/2$. Use the smooth site mask of the [fixed-mass estimate](sparse_wilson_majorana_endpoint.md), now with curvature argument
$$
 4\cdot10^6 L\sum_{p:\,\mathrm{dist}(x,p)\le3}(1-q_p^2),
 \qquad q_p=\operatorname{tr}_{\bf2}U_p/2 ,
$$
where $L$ bounds the number of faces in the designated neighborhood. This bounds $V(x)^2$ by the exact adjoint squared chord $4(1-q_p^2)$ and is at most the fundamental proxy used there. Put the mask equal to one at every marked box vertex. Let $J$ insert all components of every site with positive weight, multiplied by that weight, and $P=JJ^\dagger$. Thus $P_{\rm box}\preceq P\preceq I$ and $\|J\|\le1$. Both $J$ and $P$ are independent of mass. The corner-center plaquettes of the [two-flux field][flux] illustrate why the distinction between adjoint and fundamental curvature matters. For fixed negative mass its adjoint curvature tends uniformly to zero while its physical Pfaffian can be negative. A sign test based on a fixed-threshold adjoint mask at that single mass needs the bulk phase.

Let $H_m=\gamma_5D_m$ and $G=H_m-zI+iP$ for real $|z|\le d_0/4$. Uniformly throughout $|m|\le1/2592$,
$$
 \sigma_{\min}(G)\ge g,\qquad g=d_0/[4(10+V_{\max})].                   \tag{2}
$$
For a unit $v$ put $s=\|Gv\|$. The imaginary quadratic form gives $\langle P\rangle_v\le s$. Taking the real part after multiplication by $\gamma_5$ gives $\langle W\rangle_v\le -m+|z|+s$. For $m\ge-d_0$, (1) gives $2d_0\le d_0+|z|+2s$, hence $s\ge3d_0/8$. For $m=-d\le-d_0$, the preceding fixed-mass proof applies with this $d_0$ and $|z|\le d/2$, since marking additional vertices preserves its curvature inequality. This proves (2). Each inverse has exponential off-diagonal decay with rate $\log(1+g/32)$ by the same hopping estimate.

Let $S$ be the union of the two kinds of sites. With $Z_m$ the positive original signed partition and $H_r$ the product of the singular values clipped below at $r=\beta^{-1/20}$, counted once per Majorana pair, for every fixed $B>0$ there is $K_B$ such that for all sufficiently large admitted $N$, simultaneously for all $|m|\le1/2592$,
$$
 \frac{1}{Z_m}\int e^{-\beta E}H_r\,
    \mathbf1_{\{|S|>K_B V\beta^{-2/5}\}}\,dU
       \le e^{-B V\beta^{-1/5}} .                                      \tag{3}
$$
Here $E$ is the sum of the fundamental plaquette defects. The box vertices contribute at most $V/l^4$. For every additional active site some nearby fundamental defect exceeds $\rho=d_0^2/(128\cdot10^6 L^2)\ge c\beta^{-4/5}$. Each face serves at most a fixed $L'$ sites. The [tree singular-value comparison, (1)–(3)](endpoint_pfaffian_pressure.md), applied pointwise with tree side $\lfloor\beta^{1/4}\rfloor$, gives
$$
 \log H_r-\log P_m(I)\le CV\beta^{-1/5}+C\beta^{4/5}E ,
$$
where $P_m(I)>0$ is the flat normalized Pfaffian. Indeed the clipped logarithm is $1/r$-Lipschitz, its flat clipping error per site is $Cr^4$, and $l_{\rm tree}\sqrt{E/V}\le C\beta^{-1/4}(1+\beta E/V)$. Soften the pure stiffness to $b=\beta-C\beta^{4/5}\ge\beta/2$. The [pure mean-energy comparison](physical_spatial_resolvent.md) and the signed lower pressure cost together at most $\exp(CV\beta^{-1/5})$ relative to pure probability at $b$. At least half of the selected faces are incident to some common axis. The pure temporal exponential moment from the [fixed-endpoint proof](sparse_wilson_majorana_endpoint.md) then bounds the probability by $4\binom{3V}{h}(2^{3/2}e^{-b\rho/2})^h$ with $h=\lfloor (K_B V\beta^{-2/5}-V/l^4)/(2L')\rfloor$. Its entropy per face is $O(\log\beta)$ and its cost per face is at least $c\beta^{1/5}$. Increasing $K_B$ proves (3). The bound on the full mass of the other history is $\exp(CV\beta^{-1/5})Z_m$ by the same comparison. Thus (3) also controls fixed-degree ordered physical readings on both independent histories, after the powers $r^{-1}$ for their source pairs and their exterior Gram volumes. Spatial sums of polynomial size are absorbed in (3).

## The low real spectrum and its crossings

On the active coordinates define
$$
 U(m,z)=I-2iJ^\dagger G^{-1}J .
$$
For real $m,z$ the identities $G^{-1}-G^{-\dagger}=-2iG^{-\dagger}PG^{-1}=-2iG^{-1}PG^{-\dagger}$ give $U^\dagger U=I$, $U^\dagger J^\dagger G^{-1}=J^\dagger G^{-\dagger}$ and $\|G^{-1}J\|^2\le1/g$. Direct differentiation gives
$$
 iU^\dagger\partial_z U=2J^\dagger G^{-\dagger}G^{-1}J,\qquad
 iU^\dagger\partial_m U=-2J^\dagger G^{-\dagger}\gamma_5G^{-1}J.       \tag{4}
$$
The first form is strictly positive on nonempty active space since $J$ has full column rank. The second has norm at most $2/g$. At a $-1$ crossing the map $a\mapsto v=G^{-1}Ja$ sends $\ker(I+U)$ bijectively to $\ker(H_m-zI)$, with inverse $v\mapsto iJ^\dagger v$. In particular $\|v\|\ge\|a\|$. The clockwise eigenphase speeds in $z$ at the crossing lie in $[2,2/g]$. The physical crossing slopes in $m$, including degenerate first-order branches, are the eigenvalues of the compression of $\gamma_5$ to the physical eigenspace. This follows by taking the ratio of the two crossing forms in (4), with the sign from solving the zero-energy condition. The earlier [kinetic-space crossing gate][kinetic] uses a different projection. Here the entries of $U$ are formed on actual sites and (2) holds throughout the path.

Write $\operatorname{Tr}\operatorname{Arg}U$ for the sum of individual principal eigenphase angles, with complex multiplicity. With invertible endpoints $H_m-aI,H_m-bI$, $-d_0/4\le a<b\le d_0/4$, the number of eigenvalues of $H_m$ in $(a,b)$, in complex multiplicity, is
$$
 \frac{\operatorname{Tr}\operatorname{Arg}U(m,b)
       -\operatorname{Tr}\operatorname{Arg}U(m,a)
       +2\int_a^b\operatorname{Tr}(J^\dagger G^{-\dagger}G^{-1}J)\,dz}{2\pi}.
$$
The eigenphases descend continuously by (4). Each crossing of the cut at $-1$ adds $2\pi$ to the principal sum for each crossing eigenvector. The bijection above identifies precisely these multiplicities. The original skew matrix $C\gamma_5(H_m-zI)$ has even nullity, so division by two counts the physical pairs.

## The sign from active matrices at finitely many real masses

Use $z=0$, and write $p_m=\operatorname{Pf}(CD_m)/\operatorname{Pf}C$ and $p_*=\operatorname{Pf}(C\gamma_5G)/\operatorname{Pf}C$. The packet fixes the positive sign at $m_0=+1/2592$. For any nonsingular target endpoint $m_M$ in the cap, use a mesh on the straight interval from $m_0$ to $m_M$ with $|m_{j+1}-m_j|\le g/4$. Denote $U_j=U(m_j,0)$. Then the signed integer parity in the original orientation is
$$
 \operatorname{sgn}p_{m_M}=
 \exp\!\left(\frac i4\left[
 \operatorname{Tr}\operatorname{Arg}U_M-\operatorname{Tr}\operatorname{Arg}U_0
 -\sum_{j\,\mathrm{mass\ steps}}\operatorname{Tr}\operatorname{Arg}(U_j^\dagger U_{j+1})
 \right]\right).                                                        \tag{5}
$$
If $-1$ occurs in $U_M$, then $p_{m_M}=0$. The bordered formula from the [first reduction](sparse_wilson_majorana_endpoint.md) still computes the saturated readings there. Equation (5) uses $O(1+\beta^{2/5})$ regular mass evaluations. Only its endpoint principal angles need a cut at $-1$. The path may cross a singular physical mass at a mesh node or between two nodes.

To prove the phase and its orientation, keep the physical matrix fixed for the next algebraic calculation and vary the tilt from $G$ to $G-itP$, $0\le t\le1$. The square of the ratio of the two skew Pfaffians is $\det[(1-t)I+t(I+U)/2]$ by Sylvester's determinant identity. For $t<1$ every eigenvalue of this interpolant lies in the open right half-plane. The Pfaffian ratio begins at one, so it is exactly the exponential of half the trace of the principal logarithm of the interpolant. For invertible $H_m$, take $t=1$. For each principal angle $\theta\in(-\pi,\pi)$ the eigenvalue $(1+e^{i\theta})/2=e^{i\theta/2}\cos(\theta/2)$ has positive cosine. It follows that $p_m/|p_m|=(p_*/|p_*|)\exp(i\operatorname{Tr}\operatorname{Arg}U/4)$. Along the entire physical mass path $\det U=\det(G^\dagger)/\det G$ and $p_*^2$ is a constant times $\det G$. Thus the continuous phase change of $p_*$ equals $-1/4$ of the continuous determinant phase change of $U$. On any mesh segment (4) bounds $\|U_j^\dagger U(m,0)-I\|\le1/2$, so the relative principal matrix logarithm continues from zero on that segment. Its final imaginary trace gives the unwrapped increment in (5). This proves the formula including tangencies and multiple interior crossings. The bracket is an integer multiple of $4\pi$ by reality of the original Pfaffian and its positive initial orientation.

For an exact winding calculation take the closed matrix polygon with vertices $I,U_0,U_1,\ldots,U_M,I$ and linear interpolation between neighbors. Its determinant never vanishes. On the first and last edges the principal angles are strictly between $-\pi$ and $\pi$, so each scalar chord has continuous change of argument equal to the principal angle, with reversed sign on the last edge. The same holds in the relative coordinates of each intermediate edge by the mesh bound. Hence the winding of the determinant around zero is minus the bracket in (5) divided by $2\pi$. It is even, and its half gives the sign parity. At rational complex inputs the determinant on every edge is a complex polynomial with rational real and imaginary coefficients. Crossings of a transverse ray can therefore be counted by real-root isolation. The [exact replay](check_anchored_wilson_majorana_phase.py) evaluates this winding on two noncommuting reduced paths and three singular or diagonal controls. Eighty mass-step bounds use rational arithmetic. One physical endpoint has a zero and two coincident crossings preserve the sign in a separate control.

Distinct OpenAI Codex AI review by `scope_review` checked the Neumann estimate, uniform mass-path gap, pressures, mesh and phase orientation. `transfer_review` independently checked the reduced unitary identities and the original source orientation.

Equation (5) supplies a fieldwise sign at the negative B08 endpoint. It requires solves with the uniformly invertible full lattice matrix in (2) to build the active matrices. Equation (3) controls their size in the original integrated units. The negative sign of the two-history Ward numerator still requires the original gauge integrals.

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/04a0b5ac209d597e4e4b050b1c4bc4af9f37d419
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[donor]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[flux]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/mass_root/negative_flux_pfaffian.md
[kinetic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/64f7c8ebf2767b89a053b97d616b44dd196a212e/n1/research/shaoyang-verified-evidence-20261126/C14/c14_sharper_spectral_flow_gate.md
