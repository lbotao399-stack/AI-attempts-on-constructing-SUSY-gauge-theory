# Magnetic propagation in the October forest mass interval

For fixed $K_0>0$ take $g_N^2=K_0/\log N$, $\beta=4/g_N^2$, spatial volume $V=N^3$, and $3\mid N$. For all sufficiently large admitted cutoffs on
$$
 \max(-1/2592,-3g_N^2/25)\le m\le1/2592
$$
there are constants $c>0$, $C<\infty$ uniform in $m,N$ such that the original separated, purely magnetic selfcorrelation obeys
$$
 \boxed{c_2^B(t)\ge \frac c\beta\exp[-C\min(t,N-t)].}                   \tag{1}
$$
Here the spectral word is $\sum_\alpha\|T^{t/2}O_\alpha T^{(N-t)/2}\|_2^2/(VZ_N)$ for all four ordered outputs, with the original physical partition. It agrees with the two-step magnetic mark at its separated times, including $N/3$.

## One-link kinetic moments from the original signed vacuum

The [October forest estimate](../forest_center_window.md) for the ordinary bare measure gives $Z_{\rm abs}/Z_N\le C$ on this interval. Here $Z_{\rm abs}$ uses the absolute Pfaffian with the same measure and scalar normalization. The [pressure and absolute-weight comparison](current_slice_concentration.md) gives $Z_{\rm abs}(\beta/2)/Z_{\rm abs}(\beta)\le e^{C N^4}$ at fixed $m$: the absolute Pfaffian upper, the signed lower relative to the pure gauge partition, and the two pure pressures at stiffness $\beta$ and $\beta/2$ cancel the $-(9/2)N^4\log\beta$ term. Thus under the normalized absolute vacuum the sum $E$ of all spacetime plaquette prices obeys $\mathbb E_{\rm abs}(\beta E/2)\le\log\mathbb E_{\rm abs}\exp(\beta E/2)\le CN^4$. Translational invariance on the periodic gauge lattice gives
$$
 \mathbb E_{\rm abs}(1-\operatorname{tr}_2 U_p/2)\le C/\beta              \tag{2}
$$
for each face. There are $N^4$ translates in each orientation, costs are nonnegative, and a fermion thermal seam can be translated by the corresponding change of Grassmann variables. Orientation exchange is unnecessary.

Let $C_e=-\sum_{j\ {\rm color\ generators}}X_{e,j}^2$ be the original Casimir at a spatial link; its eigenvalue on highest weight $n$ is $n(n+2)/4$. Its left and right gauge invariance ensures that it commutes with the physical projection. It also commutes with $K$, the Wilson product convolution. The kinetic vacuum is the trace density $T_{\rm kin}^N/Z_N$, where $T_{\rm kin}=K^{1/2}vF K^{1/2}$. Cyclic multiplication fuses the kinetic half factors adjacent to $C_e^k$ into $C_e^kK$. For fixed positive integer $k$, this is a bounded smoothing convolution, trace class on the compact gauge space at fixed cutoff. An initial finite-representation cutoff commutes with the kinetic powers and tends monotonically to the positive Casimir form under the vacuum trace. The differentiated one-link kernel series converges absolutely and uniformly, by the factorial Bessel tail. Consequently the exact trace is the original signed gauge integral with one temporal Wilson weight $W_\beta(q)=\exp[-\beta(1-\operatorname{tr}_2 q/2)]$ replaced by $C^k W_\beta(q)$. Restoring the temporal gauge links turns the relative spatial link $q$ into the corresponding spacetime plaquette up to conjugation. This uses the full physical projection and leaves the fermionic factors untouched.

For $x=\operatorname{tr}_2 q/2$, the radial Casimir is $C=-[(1-x^2)\partial_x^2-3x\partial_x]/4$. The highest power of $\beta$ in $W_\beta^{-1}C^kW_\beta$ is $(-1/4)^k\beta^{2k}(1-x^2)^k$; the remaining coefficients are bounded polynomials of $x$ in powers of $\beta$ at most $2k-1$. This follows by applying the displayed second-order operator successively. As $(1-x^2)^k\le 2(1-x)$, absolute domination by the forest law, followed by (2), gives the normalized kinetic expectations
$$
 0\le\langle C_e^k\rangle_{\rm kin}\le C_k\beta^{2k-1},
 \qquad
 \left\langle\left(\frac{n_e+4}{\beta}\right)^{2k}\right\rangle_{\rm kin}
 \le C'_k/\beta.                                                         \tag{3}
$$
The positiveness in the first inequality is that of the Casimir in the positive kinetic trace; the differentiated Wilson kernel itself changes sign.

## Two orientations of one leaf

Let $h$ be one real color component of the imaginary quaternion of a single original magnetic leaf, including its fixed original clover coefficient. Temporarily work on the full kinematic space in the output of a colored insertion and take the physical vacuum on its input. For the positive half orientation $R_+=K^{1/2}hK^{-1/2}$,
$$
 Z_N\langle R_+^\dagger R_+\rangle_{\rm kin}
 =\operatorname{Tr}\big[P_{\rm phys}M_gT^{N-1}M_g h^\dagger K h\big],
 \qquad M_g=(vF)^{1/2},\quad T=M_gKM_g.                                    \tag{4}
$$
The identity follows from $K^{-1/2}T_{\rm kin}^N K^{-1/2}=M_g T^{N-1}M_g$ as closed forms. Indeed $K^{-1/2}T_{\rm kin}^{1/2}$ has a bounded extension $M_gU^\dagger$, with $U$ the polar unitary of $K^{1/2}M_g$. Only one physical projection is needed. There is no projection between the two colored multiplications.

Sum (4) over the three color components to get the gauge-invariant signed insertion on the two adjacent spatial slices. It is the color dot product of the leaf vectors parallel-transported by the intervening temporal adjoint link. This can also be seen in temporal gauge by leaving that temporal step unprojected and placing the thermal holonomy on another step; reinstating time-dependent gauge transformations supplies the parallel transport. The magnitude is bounded by the product of the two leaf norms and then by half their squared-norm sum. Each such norm squared is at most a fixed multiple of $1-\operatorname{tr}_2 U_p/2$. Equations (2) and $Z_{\rm abs}/Z_N\le C$ give $\langle R_+^\dagger R_+\rangle_{\rm kin}\le C/\beta$ for each component, since every summand of the left-hand color sum is nonnegative.

For the reverse orientation $R_-=K^{-1/2}h K^{1/2}$ use the representation-block argument of [the spectral-window review](magnetic_spectral_window.md). On a joint input label with highest weights $n_e$, each transition changes each of the four distinct leaf links by at most one. Let $s$ be the sum of $(n_e+4)/\beta$ over the four leaf links. Each of the four square-root ratios or reciprocals lies between $(1+2s)^{-1/2}$ and $(1+2s)^{1/2}$ by the original Bessel recurrence. Writing $u$ for their product, one has
$$
 |u-u^{-1}|\le (1+2s)^2-(1+2s)^{-2}\le C s(1+s)^3 .
$$
Identical representation offsets have mutually orthogonal output blocks as the input labels vary; there are at most $3^4$ offsets and the block norms of the bounded leaf multiplier are uniformly bounded. Apply (3) with $k=1,4$, using $(a_1+\cdots+a_4)^p\le4^{p-1}\sum_j a_j^p$ for $p=2,8$. This proves
$$
 \langle (R_--R_+)^\dagger(R_--R_+)\rangle_{\rm kin}\le C/\beta,
 \qquad \langle R_-^\dagger R_-\rangle_{\rm kin}\le C/\beta.              \tag{5}
$$
The graph-closure argument in the same review applies by the finite moments (3). Since $h$ is real, $R_+^\dagger=R_-$ on the common finite-representation core. The same estimates control both orientations of the form adjoints. For the original complex spin combinations take their fixed finite linear combination of real color components.

## Local CAR sum and the separated window

In $M_g^{-1}O_\alpha M_g$, keep the two exact creator outputs, and use $hc/17$ for the two annihilator outputs, where $h$ now denotes their complete original magnetic coefficient rows. In the [pointwise Gaussian error estimate](magnetic_spectral_window.md) this comparison, conjugated back to $\widetilde O_\alpha$, has squared error at most $q^2\sum O_\alpha^\dagger O_\alpha$ with $q=\sqrt{1-2591/(2592\cdot17)}<1$. Decompose each half-conjugated comparison into the individual leaf coefficients just bounded, times individual canonical operators. Bare creators and annihilators commute with every kinetic factor and scalar gauge multiplier and have norm one. Thus both ordinary and adjoint squared norms of each term on the vacuum are bounded by $C/\beta$. Distinct terms with disjoint links and different canonical sites anticommute with each other's adjoints. Each term meets only a bounded number of other supports. Applying the CAR anticommutator upper bound and Cauchy–Schwarz on the remaining neighboring terms, as in the window review, bounds the complete squared sum by $CV/\beta$.

In physical transfer eigenvectors this estimate is
$$
 \frac1{Z_N}\sum_{\substack{\alpha,r,s\\\text{spin outputs and physical states}}}
 |(\widetilde O_\alpha)_{rs}|^2\lambda_s^N\frac{\lambda_s}{\lambda_r}
 \le C_1 V/\beta .                                                       \tag{6}
$$
The [vacuum equal-time estimate](magnetic_spectral_window.md) gives original squared weight $D_0\ge c_0V/\beta$. In the norm with weights $\lambda_s^N/Z_N$, the projection onto $\lambda_s/\lambda_r>R$ has squared comparison norm at most $C_1D_0/(c_0 R)$. Choose a fixed $R>\max(1,4C_1/[c_0(1-q)^2])$. The projected original norm is at most $(1+q)\sqrt{D_0}/2$ by the relative comparison error. Hence a fraction at least $1-(1+q)^2/4>0$ of the original weight has $\lambda_r/\lambda_s\ge 1/R$. The separated word adds the factor $(\lambda_r/\lambda_s)^t$. Its complete four-output adjoint symmetry permits replacing $t$ by $\min(t,N-t)$, proving (1) with $C=\log R$.

This result is for the ordinary bare Wilson–Majorana magnetic selfcorrelation throughout the stated forest interval. The full electric plus magnetic correlation includes interference and requires a separate lower estimate.

[Exact checks](check_magnetic_windows.py) cover the Gaussian comparison, the radial Casimir recurrence through the sixth power, and the four-link ratio inequality.
