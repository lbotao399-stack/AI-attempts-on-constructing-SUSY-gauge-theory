# Exact Wilson–Dirac source envelope on a polynomial Gaussian path

This is a companion to the [thermal coefficient calculation](thermal_schur_mass.md) and the [compact Wick criterion](signed_schur.md). Use the same centered transverse Gaussian link field $A$, the actual exponentiated adjoint links, and the antiperiodic seam. All probabilities below are for the specified Gaussian link law.

## Claim

Use $\rho=N^{-5/6}$, $g=N^{-9/10}$, and $P=P_{\{|p|\le\rho\}}$ on the thermal free Fourier space, with all spin and color components retained. Write $Q=I-P$ and set the bare mass to $m=-\alpha g^2$, where $3G_0<\alpha<\alpha_*$ is fixed. In particular, $\alpha=0.60$ lies in this interval by the certified brackets in the coefficient calculation. Then with probability tending to one all of the following statements hold on the same background.

1. The Hermitian part $W(g)-\alpha g^2 I$ of the actual Wilson–Dirac matrix has a negative direction.
2. Its actual high block $D_H=Q D(g)Q$ and its exact low Schur complement $S(g)$ have strictly positive Hermitian parts. In fact the low Hermitian part is bounded below by $P W(0)P+c_\alpha g^2P$.
3. The original oriented Majorana Pfaffian is positive. The complete radius-two canonical source envelope equals this vacuum Pfaffian. In the Wick diagonal test the maximum over the original site, spin and color rows is bounded by $2G_0+o_{\mathbb P}(1)$, below $4$.

Here the Fourier split is fixed at the trivial background. The exact Schur splitting retains the Wilson off-diagonal blocks as well as the skew Dirac blocks. The chosen exponents give a polynomial path for the Gaussian reference. The proof also applies to $\rho=N^{-1/2-\epsilon}$ and $g=N^{-a}$ when $1/4<\epsilon<1/2$ and $1/2+\epsilon<a<\min(1,5\epsilon-1/2)$. These conditions ensure $g(\log N)^{3/2}/\rho\to0$, $d_N\rho\sqrt{\log N}/(Ng)\to0$, and $Ng\to\infty$. Physical C14 requires sign and source estimates in the interacting compact law at the tuned logarithmic scale.

## High inverse, including its Hermitian part

Let $T_{g,\mu}$ be the forward shift with the adjoint link $e^{g L_{A_\mu(x)}}$ and the thermal seam, where $L_a$ is cross product by $a$. Set $L=\max(1,\max_{\mu,x}|A_\mu(x)|)$. As in the coefficient proof, $L=O_{\mathbb P}(\sqrt{\log N})$. Below, the deterministic estimates apply whenever $gL/\rho$ is sufficiently small. Their constants are independent of $N,A,g$ and can depend on a fixed upper bound on $|\alpha|$.

Put $D_0=D(0)$, $\Delta=D(g)-D_0$, $G_0^Q=(Q D_0Q)^{-1}$, and $G=(Q D(g)Q)^{-1}$ on $Q$. The link expansion gives $\|\Delta\|\le CgL$ and
$$
 \|\Delta-gD_1\|\le C g^2 L^2 .
$$
The free symbol gives $\|G_0^Q\|\le C/\rho$ and $\|(T_{0,\mu}-I)QG_0^Q\|\le C$. Neumann inversion gives $\|G\|\le C/\rho$ and
$$
 G-G_0^Q=-G_0^Q\,Q\Delta Q\,G,\qquad
 \|G-G_0^Q\|\le CgL/\rho^2 .
 \tag{1}
$$
If $v\in Q$, the free Dirichlet norm satisfies $(\sum_\mu\|(T_{0,\mu}-I)v\|^2)^{1/2}\ge c\rho\|v\|$. The change of the covariant difference vector costs at most $CgL\|v\|$. Combining these estimates and subtracting the bare mass gives
$$
 H_H=\operatorname{Re}D_H\succeq (1-CgL/\rho)\,QW(0)Q .
 \tag{2}
$$
The term $\alpha g^2\|v\|^2$ is covered by the error in (2), since $g/\rho$ is small and $L\ge1$. In particular $H_H\succ0$.

The absolute Green norm in (1) costs $\rho^{-1}$, while the Hermitian part costs order one. To retain this distinction in the nonlinear remainder use
$$
 \operatorname{Re}G=G^*H_HG
 =\frac12\sum_\mu J_{g,\mu}^*J_{g,\mu}-\alpha g^2G^*G,
 \qquad J_{g,\mu}=(T_{g,\mu}-I)QG .
$$
The free bound above, the resolvent difference with $(T_{0,\mu}-I)Q$ on the left, and $\|T_{g,\mu}-T_{0,\mu}\|\le CgL$ give $\|J_{g,\mu}-J_{0,\mu}\|\le CgL/\rho$. Hence
$$
 \|\operatorname{Re}G-\operatorname{Re}G_0^Q\|\le CgL/\rho .
 \tag{3}
$$
In (3) the directly subtracted bare-mass term costs $Cg^2/\rho^2\le CgL/\rho$.

## Nonlinear low Schur remainder

Write $D(g)=W(g)-\alpha g^2+A_{\rm kin}(g)$, with $A_{\rm kin}$ skew-Hermitian. Let $B_w=PW(g)Q$ and $B_a=P A_{\rm kin}(g)Q$. Their free values vanish. Write $B_{w,1}=PW_1Q$ and $B_{a,1}=P A_1 Q$ for the first derivatives at $0$. Both Taylor remainders after their first derivatives have norm at most $Cg^2L^2$.

The coordinate divergence of the gauge field vanishes exactly:
$$
 \sum_\mu[A_\mu(x)-A_\mu(x-\hat\mu)]=0 .
$$
This follows by Fourier transformation, since at each momentum the divergence equals $i\hat q\cdot A(q)$ with the midpoint phases. In the explicit forward and backward formula for $W_1v$, insert and subtract $v(x)$ at each shifted endpoint. Its coefficients on the inserted value cancel by the displayed divergence. The remaining terms are the link Lie algebra matrices multiplying the forward and backward free differences of $v$. For $v\in P$, these differences have norm at most $C\rho\|v\|$. The seam is included in the free differences. Thus
$$
 \|B_{w,1}\|=\|QW_1P\|\le C\rho L,\qquad
 \|B_{a,1}\|\le CL,\qquad
 \|B_w\|\le C g\rho L,\qquad
 \|B_a\|\le CgL .
 \tag{4}
$$

For $G_H=\operatorname{Re}G$ and $G_A=(G-G^*)/2$, the exact Schur correction to the Hermitian part is
$$
 B_aG_HB_a^*-B_wG_HB_w^*+B_wG_AB_a^*-B_aG_AB_w^* .
$$
This follows by expanding the exact product $-(B_w+B_a)G(B_w^*-B_a^*)$. In the first two terms, replace the outside blocks by their first derivatives times $g$ and the middle block by $\operatorname{Re}G_0^Q$. The cost is at most $Cg^3 L^3/\rho$ by (3), (4) and the outside-block remainders. In a mixed term the change of the middle block costs $CgL/\rho^2$ by (1), multiplied by the $C g^2\rho L^2$ outside norms. Changing one outside block costs at most $Cg^2 L^2$, multiplied by $\|G_A\|\le C/\rho$ and the remaining bound $CgL$. These costs have the same $Cg^3L^3/\rho$ bound. The direct term $PW(g)P$ has third-order error $Cg^3 L^3$ by the link Taylor formula. Consequently, with $K_N$ from the [coefficient calculation](thermal_schur_mass.md),
$$
 \big\|\operatorname{Re}S(g)-PW(0)P-gPW_1P
              -g^2(K_N-\alpha P)\big\|\le Cg^3 L^3/\rho .
 \tag{5}
$$

In the thermal Fourier basis, each scalar spin-color entry of $PW_1P$ is linear in one Fourier mode $A(q)$ with coefficient bounded by $C\rho/\sqrt V$ after the transverse cancellation. At $q=0$ the gauge mode is absent. Otherwise $\|{\rm Cov}\,A(q)\|\le CN^2$, so the variance of each real or imaginary entry is bounded by $C\rho^2/N^2$. The Gaussian tail and a union bound over at most $d_N^2$ entries give
$$
 \|PW_1P\|=O_{\mathbb P}(d_N\rho\sqrt{\log N}/N) .
$$
For $\rho=N^{-5/6}$ one has $d_N=O(N^{2/3})$, so the last bound is $o_{\mathbb P}(g)$. The remainder in (5) is $o_{\mathbb P}(g^2)$, since $g(\log N)^{3/2}/\rho\to0$. Applying the coefficient concentration theorem gives
$$
 \operatorname{Re}S(g)\succeq PW(0)P+(\alpha_*-\alpha-o_{\mathbb P}(1))g^2 P .
 \tag{6}
$$

## Indefinite scalar form on the same fields

Test the scalar Wilson form on a normalized lowest thermal plane wave $v(x)=V^{-1/2}e^{i\pi x_4/N}n$ for a unit real color vector $n$. Write $R_\mu(x)=\exp(g L_{A_\mu(x)})$. The exact seam gives the same phase on every forward bond. Therefore
$$
 \langle v,W(g)v\rangle
 =1-\cos(\pi/N)+V^{-1}\sum_{\mu,x}
   \cos((\pi/N)\mathbf1_{\mu=4})[1-n^TR_\mu(x)n]
 \le 1-\cos(\pi/N)+g^2Y_N ,
$$
where $Y_N=(2V)^{-1}\sum_{\mu,x}|A_\mu(x)\times n|^2$. The inequality uses $1-\cos s\le s^2/2$. The independent color Gaussian covariances give $\mathbb E Y_N=3V^{-1}\sum_{q\ne0}\hat q^{-2}\to3G_0$ and $\operatorname{Var}Y_N\le C \log N/V$. These follow by the same four-dimensional Fourier sums as in the coefficient proof. Also $N^{-2}/g^2\to0$. For $\alpha>3G_0$ this test gives a genuinely negative direction for $W(g)-\alpha g^2$ with probability tending to one.

## Local Wick estimate in the original coordinates

The thermal Fourier set retained by $P$ is invariant under complex conjugation. Its projection has a real site basis and acts as the identity on spin, so $P,Q$ commute with the Wilson charge matrix $C$ and $\gamma_5$. For this splitting use $B=QD(g)P$, including both Hermitian and skew couplings. Charge transposition gives the exact determinant-one triangular congruence
$$
 CD(g)=
 \begin{pmatrix}I&0\\GB&I\end{pmatrix}^{\!T}
 \begin{pmatrix}C_PS(g)&0\\0&C_QD_H\end{pmatrix}
 \begin{pmatrix}I&0\\GB&I\end{pmatrix}.
$$
In particular this factorization holds even though $P$ is a Fourier projection of the free operator. Both blocks satisfy the $\gamma_5$ Hermiticity condition. On their accretive domains the straight lines to the identity have real, nonvanishing determinants, hence positive determinants. Their charge-normalized Pfaffians are continuous square roots of those determinants, positive at the identity, and the product has the physical positive-mass orientation.

Write $H_S=\operatorname{Re}S(g)$. For any original unit site, color and spin row $e=(e_P,e_Q)$, the skew contraction and source shear argument of the compact Wick criterion then gives the local cost
$$
 h(e)=e_QH_H^{-1}e_Q^\dagger+
 (e_P-e_Q GB)H_S^{-1}(e_P-e_Q GB)^\dagger .
$$
Equation (2) bounds the first term by $(1+o_{\mathbb P}(1))V^{-1}\sum_{r\in Q}W(r)^{-1}\le 2G_0+o_{\mathbb P}(1)$. The antiperiodic sum converges by the same small-ball integer-shell estimate as for the periodic sum. In particular, uniformly in $e$, $\|e_QG_0^Q\|\le C$ follows by taking the free Fourier sum of $1/(W(r)^2+\sum\sin^2r_\mu)$ outside the retained band.

There is a stronger sitewise bound on the low source shear than the global inverse norm. Write
$$
 e_Q G B=g e_Q G_0^Q Q D_1P+
 e_Q G_0^Q Q(D(g)-D_0-gD_1)P-e_Q G_0^Q Q\Delta Q\,G Q\Delta P .
$$
The last two terms have norms at most $Cg^2L^2(1+\rho^{-1})$ uniformly in the original row. The leading linear operator has, between an original site, spin and color row and a Fourier spin-color column $p\in P$, variance bounded by
$$
 \frac{C}{V^2}\sum_{\substack{q\ne0\\p+q\in Q}}\frac{1}{\hat q^2 W(p+q)}
 \le \frac{C(1+\log N)}{V}.
$$
Here the vertex and the output plane wave each contribute $V^{-1/2}$. The two covariance channels involving $q$ and $-q$ can be treated as real and imaginary parts of the linear Gaussian form. Cauchy–Schwarz bounds the two squared sums by $C V(1+\log N)$ each, the first on periodic momenta and the second on thermal momenta. A union bound over the original rows and retained columns shows that the maximum entry is $O_{\mathbb P}((1+\log N)/\sqrt V)$. Multiplying by $\sqrt{d_N}=O(\sqrt V\rho^2)$ to pass to the row norm gives
$$
 \max_e\|e_Q G B\|/g
 \le O_{\mathbb P}(\rho^2(1+\log N)+g L^2/\rho)=o_{\mathbb P}(1).
$$
Finally $\|e_P\|=O(\rho^2)=o(g)$ uniformly. The second term in $h(e)$ is $o_{\mathbb P}(1)$ by (6). Hence all canonical Wick diagonals are bounded by $2G_0+o_{\mathbb P}(1)$. The Gram bound yields $|p_I|\le p\prod_{e\in I}h(e)^{1/2}$ simultaneously at every degree. Thus the radius-two envelope is exactly $p$ on the stated high-probability event.

The theorem concerns the exact nonlinear Wilson links in an unweighted Gaussian reference. For the signed interacting source theorem, the relevant bad-event probabilities must be small under the actual positive canonical envelope law, along the tuned mass and coupling. No conclusion about those probabilities follows from Gaussian convergence in probability on this polynomial path.
