# The actual gauge force and Bianchi terms of the separated Wilson current

Use the original clover, gauge force, antiperiodic gluino and Majorana measure in [the finite-source Ward identity, (1)–(9), (18)](../../../stage30_20261124/wilson/ward/current_and_ward.md). Take the [two-endpoint current](../mass_root/separated_point_split_ward_mass.md) with the minus-supercurrent convention in that source. All formulas below are in the fine units of these original Ward operators.

**The compact force identity.** Fix two distinct axes $\mu,\nu$. Write $\Phi(P)=(P-P^{-1})/2$ for one of the four oriented clover plaquettes based at $x$ in the $\mu,\nu$ plane. Let $A(x)$ be the mean of the two $\Phi(P)$ on the positive $\mu$ side, and $B(x)$ the mean of the two on the negative side. Both include both $\nu$ sides. With $T_\mu$ the original adjoint gauge shift on periodic curvatures,
$$
 B=T_\mu^{-1} A,\qquad F_{\mu\nu}=(A+B)/2,\qquad
 E_{\nu,\mu}=A-B .
$$
Here $E_{\nu,\mu}$ is exactly the $\mu,\nu$ plane contribution to the endpoint-averaged action derivative $E_\nu$ of (7) in the cited Ward identity. Moving the clover base to its neighboring $\mu$ endpoint cyclically permutes the plaquette factors. Either boundary path between the two corners gives the same conjugated $\Phi(P)$, since the two choices differ by the plaquette itself, which commutes with $\Phi(P)$. For the last equality use $T_a=-i\sigma_a/2$, $\Phi(P)=\Phi^a(P)T_a$, so $\operatorname{tr}(T_a P)=-\Phi^a(P)/2$. In $-2X_{e,a}\operatorname{tr}P$ the outgoing $\nu$ link on the rightmost side of the based positive-$\mu$ face is inverted and contributes $-\Phi^a$; the negative-$\mu$ face contributes $+\Phi^a$. The incoming $\nu$ link gives the two corresponding transported terms for the negative-$\nu$ side. Including the factor $-1/2$ in the actual $E_\nu$ gives $A-B$ as asserted. These are identities at arbitrary compact links.

For the covariant centered difference $\nabla_\mu^c=(T_\mu-T_\mu^{-1})/2$ they give exactly
$$
 \nabla_\mu^c F_{\mu\nu}
       =\frac14(T_\mu+2+T_\mu^{-1})E_{\nu,\mu},\qquad
 \sum_\mu\nabla_\mu^c F_{\mu\nu}-E_\nu
       =\frac14\sum_\mu(T_\mu-2+T_\mu^{-1})E_{\nu,\mu}.          \tag{1}
$$
Each sum labels the distinct contributing coordinate axes. The [ordered group-word replay](verify_clover_ward_force.py) differentiates the original plaquettes at both ends for all twelve ordered plane choices and checks the linearized cyclic sum for each of the four triples. The first identity is simply
$(T-T^{-1})(1+T^{-1})=(T+2+T^{-1})(1-T^{-1})$.
The backward divergence of the two-endpoint product is exactly the sum of $F\cdot\nabla^c_\mu\lambda$ and $(\nabla^c_\mu F)\cdot\lambda$. This follows by moving the color transport in its two backward-shifted terms through the invariant adjoint pairing. Thus the product defect of the central divergence of the **unsplit** current is absent for this original point-split current. Contracting the Clifford matrices gives, against every separated spectator, the decomposition
$$
 \nabla^b_\mu S_\mu=m\chi+\sum_p\Gamma_p F_p\cdot(W\lambda)
 +\gamma_\nu E_\nu\cdot\lambda
 +\frac14\gamma_\nu\sum_\mu(T_\mu-2+T_\mu^{-1})E_{\nu,\mu}\cdot\lambda
 -\sum_{\mu,i<j}\gamma_{[i}\gamma_j\gamma_{\mu]}
                    (\nabla^c_\mu F_{ij})\cdot\lambda .           \tag{2}
$$
The sum over $p$ runs over the six ordered planes, and the other coordinate sums include all four axes with the original Euclidean metric. $W$ is the Wilson Laplacian in (9) there. The omitted Dirac-equation insertion in (2) vanishes exactly by Berezin differentiation since the spectator is disjoint. Multiplication by $1/g$ gives the normalized currents considered below.

**The true force paired with the gluino.** For every real bare mass in a fixed compact subinterval of $m>-1$, the physical transfer exists. Let $\mathcal O$ be a remote source whose links avoid the two $\nu$ bonds at $x$. In the original signed thermal correlation there is the exact replacement
$$
 \frac1g\,E_\nu^a(x)\lambda^a(x)
 \ \longmapsto\
 \frac g4\lambda^a(x)\left[
 \lambda^TC\{X_{(x,\nu),a}D_W+
    (\operatorname{Ad}U_{x-\nu,\nu}^{-1})^{ab}
                   X_{(x-\nu,\nu),b}D_W\}\lambda\right].         \tag{3}
$$
The two repeated adjoint components in the original real color metric and any external Clifford factor retain their order. Indeed integration by parts in the corresponding Haar link gives
$\langle V X S_W/g^2\rangle=\langle XV-V X S_{\rm f}\rangle$ with $S_{\rm f}=\lambda^T C D_W\lambda/2$. Neither the Grassmann coordinate at $x$ nor $\mathcal O$ depends on that link. Differentiating the incoming adjoint transport in its contracted direction gives zero since $\operatorname{ad}(T_b)T_b=0$. This proves (3) including the sign. It uses the original compact integral and holds at singular Wilson matrices.

The cubic on the right, with the factor $g/4$ left outside, has a uniformly bounded physical single-slice transfer representative. For a spatial $\nu$ this is the ordinary same-slice ordered three-row map with a bounded link coefficient. For temporal $\nu$ the forward term of the quadratic hopping is a lower creation and an upper annihilation. In the pinned $\gamma_0=\operatorname{diag}(I,-I)$ basis, $CP_-$ pairs the lower-endpoint upper spinor with the upper-endpoint lower spinor, giving exactly the coherent overlap $\bar\psi_l\operatorname{Ad}U\psi_u$ up to the original sign. The reverse Majorana term is the transpose of this same pair with its Grassmann order restored. A link derivative inserts a single adjoint generator on this color line. In temporal gauge on the marked slab, move the exterior bare row through the electric convolution to $x$. A lower creation is on the right of its slice density and an upper annihilation is on the left. Thus the move commutes only with the color-independent electric convolution on bare Fock rows, and does not pass through another fermion. The two rows already at $x$ keep their joint coherent order, including the reordering signs. Restoring the true temporal transport restores the color frame of (3). The remaining cubic at $x$ is a bounded ordered product of three canonical rows conjugated by the two half-density factors, as in the [exact three-slice source map](signed_gluino_temporal_star.md). Their norms are bounded uniformly because $1+m\le B_m\le 7+m$. Gauss projection acts on the complete neutral insertion.

The same estimate for the spatial sum with fine profile $f$ is $C\|f\|_2$. Each summand is an odd operator with exponentially local canonical approximants about $x$. For example one can use the exact spatial factor $C$ in the [single-slice estimate](signed_electric_ward_opposite_halves.md), in which conjugating a bare row requires only the bounded functions $B_m^{\pm1/2}$ and a finite-range shear. The convergent binomial expansion gives an error $C e^{-cr}$ for an approximant supported in a ball of radius $r$. Products of the fixed number of rows have the same bound. Two disjoint odd approximants have vanishing mixed anticommutator. Summing the resulting exponentially decaying error bounds against $|f(x)f(y)|$ gives the claimed squared-norm bound by $C\|f\|_2^2$. All spatial coefficients are local commuting gauge multipliers. The actual center of every resulting cubic is the original gluino time.

In particular, with $g^2=K/\log N$ and any $m_N\to0$, the squared reflected norm of the source on the left of (3), smeared by $f$, is at most $C g^2\|f\|_2^2$ whenever its reflected support is disjoint in time. Apply (3) on each disjoint half, then use the bounded cubic transfer on both. Against any other single-slice source of transfer norm $L$ the original correlation is bounded by $C g\|f\|_2 L$, including at every fixed physical time fraction. Its $r$th time derivative has the further factor $r!/\min(t,N-t)^r$ at interior time gap $t$, using the holomorphic strip of the two resulting bounded slice sources. For separated integer gaps the original values are this strip function on those integers. In the microscopic signed window one may pair at fixed physical separation with any one of the three [full two-current Ward clusters](reflected_physical_ward_gram.md), at fixed spatial position: their reflected squares are uniformly bounded by the two short-gap endpoints and transfer convexity. Thermal spectral Cauchy–Schwarz supplies the same $O(g)$ bound, with a fixed adjustment of the empty gap for padding.

**Bianchi defect.** For any three distinct axes, the cyclic sum $\nabla^c_\mu F_{\nu\rho}+\nabla^c_\nu F_{\rho\mu}+\nabla^c_\rho F_{\mu\nu}$ has the deterministic norm bound
$$
       C\left(\sum_{P\ {\rm in\ a\ fixed\ box\ about}\ x}
                                  \|1-U_P\|\right)^2 .             \tag{4}
$$
To see the precise order, use face-centered Fourier coordinates for a linear link perturbation about the trivial field. The clover multiplies the linear plaquette curl in plane $\nu,\rho$ by $\cos(p_\nu/2)\cos(p_\rho/2)$. The additional $\sin p_\mu$ in the centered derivative produces the common factor $\prod_{j\in\{\mu,\nu,\rho\}}\cos(p_j/2)$ times $2\sin(p_\mu/2)$. The three cyclic terms left over are the ordinary linear lattice exterior derivative of the curl, exactly zero at all momenta. The derivative of a transporting link acts on the zero background clover and likewise vanishes. Fix a tree on a contractible box containing all support paths. Each remaining link there is a product of a bounded number of conjugated plaquettes and their inverses, so its chord in this gauge is bounded by the sum in (4) times a fixed constant. The analytic clover expression and its first derivative vanish at identity by the preceding computation. Its second derivative is bounded in a common neighborhood there. Taylor's theorem proves (4) for small total chord, and the boundedness of the clover proves it outside the neighborhood.

At $g^2=K/\log N$ and $-d_0/2\le m_N\le u_N\downarrow0$ the complete last term in (2), divided by $g$, has squared reflected norm $O(g^2)$ at every separated physical time gap for a fixed spatial position. At one fixed short gap this follows from (4) in each cluster, the [microscopic cofactor bound](joint_microscopic_gluino_curvature.md) on the good set, and the absolute plaquette chord moments $\mathbb E\|1-U_P\|^p\le C_p g^p$. On the exceptional set the product of the two divided Bianchi factors costs at most $C/g^2$ pointwise and its complementary minor has relative weight $O(\exp[-c_K(\log N)^2])$. The same upper bound holds at the other short-gap endpoint by applying the identical estimate to the adjoint clusters. Positive spectral log convexity yields the bound throughout the interior; Cauchy–Schwarz gives $O(g)$ against each full Ward cluster at fixed physical separation.

For the purely spatial triple $\{1,2,3\}$ and any real $m_N\to0$, there is a separate $o(1)\|f\|_2^2$ squared bound with arbitrary spatial smearing $f$, also at all physical gaps. This triple already lives on a single slice. There $\beta(1-q_P)$ is uniformly integrable and $1-q_P\to0$ in probability for each spatial face by the [spatial signed marginal and exact mean](magnetic_ward_tuning_root.md). Thus $\mathbb E[\beta(1-q_P)^2]\to0$ by truncation. The squared norm of a fundamental chord is $2(1-q_P)$. Equations (4) and $g^{-2}=\beta/4$ show the squared norm of the divided spatial Bianchi coefficient tends to zero in that marginal. The bounded single-particle conjugation for a linear canonical row, applied fiberwise to its full profile, bounds both thermal squares by the sum of $|f(x)|^2$ times these local squared coefficients.

Equation (1) isolates the residual of the plane-dependent force from the true equation-of-motion term (3). The Wilson-Laplacian insertion in (2), the weighted second force differences, and the endpoint sign of the fitted mass at fixed physical separation are not decided by these bounds.
