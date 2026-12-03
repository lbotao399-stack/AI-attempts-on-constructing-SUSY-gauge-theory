# Separated absolute-moment obstructions after removing the constant spatial mode

The original finite Wilson–Majorana ensemble admits examples with **exactly zero sampled spatial mean** for which both obstructions in `separated_scalar_absolute_obstruction.md` hold. Fix $3\mid N$, $N\ge36$, $-1/2592\le m<0$ and $\beta>0$. Let $f_{ly}=ab(al)\varphi(ay)$, $g_{ly}=ac(al)\varphi(ay)$, with $b,c$ of disjoint temporal support and with nonzero sampled time integrals. Write

$$\Phi_j=N^{-2}\sum_{y_1,y_2}\varphi(ay_1,ay_2,aj).$$

Assume $\sum_j\Phi_j=0$ and some $\Phi_j\ne0$. Choose two adjacent $x_3$ planes outside the support of $\varphi$ and a third free plane $r$ outside its support. Compact physical bumps in a sufficiently large spatial torus meet this condition. For example the product of nonnegative compact bumps in $x_1,x_2$ and a nonzero compact odd function of $x_3$ has exactly zero sampled sum on reflection-symmetric grids and nonzero plane marginals. For any such tests, a regular gauge crossing gives a divergent first absolute moment of the fixed-background conditional log Hessian and a divergent second absolute moment of the complete globally centered numerator divided by $|p|$. Choosing another spatial coordinate as the normal of the planes gives the corresponding conditions on its marginals. The argument does not cover spatial tests whose marginals vanish in all three coordinate directions.

## Original AP temporal momentum and a periodic recurrence in space

Start at the same spatially homogeneous field used for isolation at the prescribed mass. Its links are $R_x(\theta),R_y(\theta),I$ in space and $R_z(\phi_0)$ in physical time, with $1-\cos\theta=-m$ and the high-angle choice of $\phi_0$ in the pinned proof. Exactly two charged thermal Fourier momenta can be singular there. Their fixed spin planes annihilate the skew spatial terms in the first two directions for every common $x,y$ angle. The rest of the full finite operator is invertible away from these four modes. [Original homogeneous isolation with the actual seam](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/negative_mass_zero_pair.md#L7-L32)

Use the fixed physical mode $p_t=-\phi_0$ in the charge $e_x-i e_y$; this mode obeys $e^{iNp_t}=-1$ exactly. Let all temporal links on the two adjacent distinguished **spatial** planes be $R_z(\phi_0+\eta)$ and $R_z(\phi_0-\eta)$, respectively. The other time links retain $R_z(\phi_0)$. The charged temporal transport on a plane with angular increment $\alpha$ is then $e^{i\alpha}$, giving the transverse block $(1-\cos\alpha)I+i\gamma_0\sin\alpha$. Every spatial-three link is still the identity. On the invariant two-spin space with zero momenta in spatial axes 1 and 2, choose the basis with $\gamma_3=\mathrm{diag}(1,-1)$ and $i\gamma_0=\bigl(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\bigr)$. This is possible since $\gamma_0,\gamma_3$ preserve the spin plane, anticommute, and square to one. The resulting $x_3$ recurrence is

$$[(u_j+1-\cos\alpha_j)I+i\gamma_0\sin\alpha_j]v_j
=P_-^{(3)}v_{j+1}+P_+^{(3)}v_{j-1},\qquad u_j=2+m-\cos\theta_j.$$

The spinor is **periodic in $x_3$**. The original AP condition was used solely in selecting the physical time momentum. The charge conjugate gives the second reducing block. Orthogonal complements remain reducing by $\gamma_5$ hermiticity, and the complementary finite matrix remains invertible for sufficiently small deformations by the original homogeneous isolation. No transfer-axis boundary condition has been changed.

At uniform $\theta_j$ this is exactly the real two-spin recurrence in the pinned crossing, now on $x_3$. Its pair of simple roots is obtained by retuning $\theta$ at fixed $m$ for any sufficiently small $\eta\ne0$. At a root, with $H=\det(I-M)$ and $z=\prod_{j\;\mathrm{free}}u_j$, $\partial_{\log z}H=-2\sigma q\ne0$. In the limit $\eta=0$ the unsplit two-spin charge has determinant $(\prod_j u_j-1)^2$.

## A compact scalar invisible to the homogeneous pressure derivative

Pick a free plane $j$ with $\Phi_j\ne0$ and the unused plane $r$. Change the equal spatial-1 and spatial-2 angles on $j,r$ so that $u_j=u e^v$, $u_r=u e^{-v}$. For small nonzero $v$ these are real link angles at every fixed negative mass. The reducing plane is independent of these common angles, the product $z$ is unchanged, the root remains simple by varying one free angle, and $v$ can be held fixed as $\eta\to0$. The perturbed configuration is invariant under translations in $x_1,x_2$ and physical time (with the original AP rephasing at the seam). Hence for a first mass derivative at this configuration the scalar test on a given $x_3$ plane can be replaced by the average of that test over those three directions:

$$\bar f_i=\frac aN\left(\sum_l b(al)\right)\Phi_i,\qquad
 \bar g_i=\frac aN\left(\sum_l c(al)\right)\Phi_i.$$

The coefficient of $\partial_{\log z}$ in its source derivative is $x\sum_i\bar f_i/u_i$, and similarly for $g$. Both are nonzero since

$$\sum_i\Phi_i/u_i=(e^{-v}-1)\Phi_j/u\ne0.$$

The first pole follows as in the companion note by taking $p$ as a regular gauge coordinate. For the globally centered numerator, take the same $v$ to the unsplit double zero. All left and right zero modes remain spatially constant in the first two directions and carry definite physical time frequencies. Multiplication by a scalar never mixes the two distinct charged colors. Thus replacing the scalar in its first-order map between left and right null spaces by its plane averages leaves the map unchanged. The leading quadratic oriented Pfaffian response is therefore determined by the plane-constant charge determinant $(\prod_j u_j-1)^2$, giving $p_{fg}\ne0$ at the unsplit field and $p_f=p_g=p=0$. The complete globally centered numerator stays nonzero at sufficiently small simple split zeros. Integration of the resulting poles gives the same local absolute-sea tails $L^{-1}$ and $L^{-2}$ on both Pfaffian signs. All fine masses, plaquette weights, clocks and physical source multipliers are those of the original signed regulator. These obstructions concern the integrability of two particular absolute estimates. The signed transfer spectral budget is still open.

Run `python3 -I -B check_spatial_crossing.py`. At $N_t=36$ and the physical AP momentum $-3\pi/4$, exact arithmetic verifies the full 12-spin-color transverse Wilson block against the claimed two-spin $x_3$ recurrence at two common spatial angles and all three temporal angular increments. A separate product-one example yields $\sum_i\Phi_i/u_i=-2/10001$ for an exactly mean-zero spatial source. The determinant, cofactors and root derivatives for the reduced recurrence are tested in `check_split_response.py`. The spatial projection checker SHA-256 is `328a1e6205ae83831b3f68bd7d993d3f274206848855ea403454b558f4e57f9a`.
