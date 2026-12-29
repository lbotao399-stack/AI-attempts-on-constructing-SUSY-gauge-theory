# Joint physical Gaussian comparison, including the complex phase

This text supplements the finite estimates in [the window estimate](../19/README.md). The last two sections give analytic refinements. Their constants and the complex extension are additional paper results. The Lean statements in [the window estimate](../19/README.md) use the original real bounds.

## Which coordinates agree

Freeze a complete selection and its external data. Work on one common lift with the square root of each channel weight multiplying both the linear part and the offset of its affine row. For each real component $i$ of the union of active reads use the full principal compression $D_{s,i}$ of
$D_s=\Pi L_s^T L_s\Pi+1-\Pi$ on its own patch, with $s=A,P$. Here $\Pi$ means the common active coordinate projection. Keep the original rows crossing the boundary. Include every color at true midpoint torus distance at most $r/20$ in coarse units, and register every potential argument even when its current coefficient vanishes. Put $j_s=\Pi L_s^Tf_s$ and extend $v_{s,i}=D_{s,i}^{-1}e_i$ by zero off the patch. November (10.15), (10.18) and (10.19) give

$$
 C_s(i,j)=\tfrac12(v_{s,i}(j)+v_{s,j}(i)),\qquad
 m_s(i)=-v_{s,i}^Tj_s .
$$

The transpose in the mean matters. If $V_s$ stacks the zero-extended columns for the full set, $-V_s^T j_s$ and $-(V_s+V_s^T)j_s/2$ can differ even on a single read. Here and below $C_s$ denotes the joint covariance parameter on the read union. If the row data vary with a frozen selection, apply the estimate separately there and retain the original outer integration. Making the row parameters depend on the free integration variable invalidates the normalization argument.

For a bound $K$ on the designated A inverse column and all P inverse column sums in absolute value, let $\epsilon_i,\delta_i,S_i$ bound the maximum absolute column sum of $D_{P,i}-D_{A,i}$ and the sup norms of $j_P-j_A,j_P$ on that patch. Multiplication of the resolvent difference
$D_{P,i}^{-1}(D_{P,i}-D_{A,i})D_{A,i}^{-1}$ by $e_i$ bounds the column error by $c_i=K^2\epsilon_i$ in $\ell^1$. Pair the column difference with $j_P$ and the A column with the source difference. By convexity of the square in the symmetrization and injectivity of the distinct component indices,

$$
 \|C_A-C_P\|_F^2\le c=\sum_i c_i^2,\qquad
 \|m_A-m_P\|^2\le m=\sum_i(S_i c_i+K\delta_i)^2 .
$$

Repeated queries use one component. Occurrence multiplicities remain in the signed map. Positive definiteness of the joint covariance still requires the spectral hypothesis. Numerical agreement of the compressions and sources determines the reference parameters alone. For example, $L=(1,0)^T$ and offsets $(0,0)^T,(0,1)^T$ give identical $D,j$ on the sole active variable, yet the affine squared norms differ by one. The constant factor $e^{-\beta/2}$ survives in the second integrand. This algebraic example explains the separate accepted-value hypothesis.

## The physical scale and the held density

Put $a=\operatorname{Re}\beta>0$, $y>0$. Spin Gaussian §2 uses $x=m_s+Z_s/\sqrt y$ with real reference covariance $yC_s/a$ for $Z_s$. Thus $x$ has covariance $C_s/a$. At one common physical argument $x$ the two innovations satisfy
$Z_A-Z_P=-\sqrt y(m_A-m_P)$. A physical mean change $\Delta$ has standardized size $\sqrt{a/y}\,\sqrt y\,\Delta=\sqrt a\,\Delta$ before whitening by $C_s^{-1/2}$. Under $y/2\le a\le 2y$ this is comparable in norm to $\sqrt y\,\Delta$. There is no extra $\sqrt y$ on input data already measured in innovation units. With $a=y$, $C=1$ and means $0,1/\sqrt y$, the second density is at most $e^{-1/2}$ times the first on $x\le0$. The resulting $L^1$ lower bound $(1-e^{-1/2})/2$ is independent of $y$.

Take a coordinate isometry $U$ inserting the $d$ free increments, a fixed physical array $s_0$, and $x=s_0+Uu$. Set $Q_s=C_s^{-1}$,

$$
 H_s=U^TQ_sU,\quad \mu_s=H_s^{-1}U^TQ_s(m_s-s_0),\quad
 r_s=s_0+U\mu_s-m_s,\quad h_s=r_s^TQ_s r_s .
$$

Since $U^TQ_s r_s=0$, the joint energy is $h_s+E_s(u)$ with $E_s(u)=(u-\mu_s)^TH_s(u-\mu_s)$. Write $Z'_s(a)=\int e^{-aE_s/2}\,du$ and $Z_s^{\rm full}(a)$ for the joint mass before holding. The restriction of the normalized real joint density is exactly

$$
 \underbrace{\frac{e^{-a h_s/2} Z'_s(a)}{Z_s^{\rm full}(a)}}_{\text{density of held coordinates}}
 \ \underbrace{\frac{e^{-a E_s(u)/2}}{Z'_s(a)}}_{\text{free density }p_{s,a}(u)} .
$$

The first factor must be restored when recombining slices. For the complex Gaussian use the same factorization with $\beta$ on the branch real on the positive axis. In particular the held phase $e^{-i\operatorname{Im}\beta\, h_s/2}$ remains. This identity concerns coordinate slices of the Gaussian. Neither the auxiliary kernel at a fixed slice nor the original held links of a hard predicate are identified by square completion. In particular $x$ is a relative Lie coordinate. If the two bases $\bar V_s$ differ, equal $x_e$ can give different $e^{x_e}\bar V_{s,e}$. One must intertwine the actual oriented link tests in their frames or charge their disagreements. Use a common kernel with Lebesgue free marginal at each slice, supplied directly or by a verified disintegration. An almost-everywhere statement in the joint variables alone gives no conclusion at an exceptional prescribed slice.

## A held bound from the two full covariances

Suppose $k^{-1}I\preceq C_s\preceq u_0 I$ with $k,u_0>0$. Write $\Delta=C_A-C_P$, $v=m_A-m_P$, $\delta=\mu_A-\mu_P$. For any $b>0$ let $p=p_{A,b},q=p_{P,b}$. Bounding the relative precision directly avoids a second inversion estimate.

$$
 \begin{aligned}
 J_b&=\int(p-q)\log(p/q)\le
 \Gamma_*=\tfrac12 k^2 c+
 \tfrac{bk}{2}\!\sum_{s=A,P}\big(\sqrt m+\sqrt c\,\|Q_s r_s\|\big)^2,\\
 |\log Z'_A(b)-\log Z'_P(b)|&\le\Lambda_*=\tfrac{k}{2}\sqrt{dc}.
 \end{aligned}
$$

If desired, $\|Q_s r_s\|^2\le k h_s$ and $h_s$ is at most the energy of any completion in that chart. With no held coordinates $\Gamma_*=k^2c/2+bkm$.

Indeed integrating the two quadratic log densities gives

$$
 2J_b=\|H_P^{-1/2}(H_P-H_A)H_A^{-1/2}\|_F^2
       + b\,\delta^T(H_A+H_P)\delta .
$$

For the covariance term put $W_s=Q_s^{1/2}U H_s^{-1/2}$, so $W_s^TW_s=I$. The matrix inside the Frobenius norm is
$W_P^T Q_P^{1/2}\Delta Q_A^{1/2}W_A$ by $Q_P-Q_A=Q_P\Delta Q_A$. Its norm is at most $k\sqrt c$. For the means subtract the two normal equations, once with each choice of residual. They give

$$
 H_P\delta=U^TQ_P(v+\Delta Q_A r_A),\qquad
 H_A\delta=U^TQ_A(v+\Delta Q_P r_P).
$$

Multiplication by the respective $H_s^{-1/2}$ and $\|W_s^T Q_s^{1/2}\|\le\sqrt k$ give the stated mean bound. For the normalizers let $\lambda_i$ be the eigenvalues of $H_A^{-1/2}H_P H_A^{-1/2}$. The squared Frobenius term is $\sum_i(\lambda_i+\lambda_i^{-1}-2)$. Each summand dominates $(\log\lambda_i)^2$ by $2|\sinh(t/2)|\ge |t|$. The equal-dimensional Gaussian masses give log difference $\tfrac12\sum_i\log\lambda_i$, hence the claim by Cauchy–Schwarz. Empty free dimension gives zero on both left sides.

## A direct bound with the phase included

A normalized complex Gaussian can be handled without a uniform smallness assumption on its phase difference over all free arguments. This is useful even when the hard decisions agree. Let $\operatorname{Re}\beta=a\ge b>0$, $\lambda=(\beta-b)/b$, and $t_s=-bE_s/2$. On a common history with Lebesgue free marginal let $D$ be the measurable union of test disagreements. Let $F_A,F_P$ be strongly measurable up to null sets in a complex Banach space. These whole signed maps exclude only the **normalized free Gaussian** now included in the density. Assume, almost everywhere,

$$
 w_s\|F_s\|\le M,\quad
 \min(w_A,w_P)\|F_A-F_P\|\le N\ \text{on }D^c,\qquad
 w_s=e^{\operatorname{Re}\lambda\,t_s},\quad M,N\ge0 .
$$

For $\mathcal I_s=\int p_{s,\beta}F_s$ and any upper bounds $\Gamma,\Lambda$ for $J_b$ and the absolute log mass difference, respectively,

$$
 \boxed{\displaystyle
 \|\mathcal I_A-\mathcal I_P\|
 \le (|\beta|/b)^{d/2}
 \left\{ M\left[(1+|\lambda|)\sqrt{\Gamma}
          +|\lambda|\Lambda+p(D)+q(D)\right]+N\right\}.}
$$

Indeed $p_{s,\beta}=(\beta/b)^{d/2}p_{s,b}\exp(\lambda t_s)$ by the Gaussian integral, with the shared branch as above. Each reading is absolutely integrable. Divide out the common factor. On $D$ charge $M(p+q)$. On $D^c$ split at the smaller density. The cost is bounded by

$$
 M|p-q|+\min(p,q)\left(M|\lambda||t_A-t_P|+N\right).
$$

For instance when $t_A\ge t_P$, write the damped difference as
$(e^{\lambda t_A}-e^{\lambda t_P})F_A+e^{\lambda t_P}(F_A-F_P)$.
Along that interval the exponential has modulus at most $w_A$, so integration of its derivative gives precisely the claimed first cost. Reversing the two roles proves the other case. Now
$t_A-t_P=\log p-\log q+\log Z'_A(b)-\log Z'_P(b)$ and
$\min(p,q)|\log p-\log q|\le |p-q|$. Integrate, using
$\int\min(p,q)\le1$ and $\int|p-q|\le\sqrt{J_b}$. The latter follows from $2(p-q)^2\le(p+q)(p-q)\log(p/q)$ and Cauchy–Schwarz. The same proof permits replacing the final $N$ by the integral over $D^c$ of $\min(p,q)\min(w_A,w_P)\|F_A-F_P\|$.

In this formula one may use either the bounds proved above or the original held estimates of [the window estimate](../19/README.md). For real $\beta=a$ the coefficient $1+|\lambda|$ is $a/b$, as in `weighted_window`. For $b=a$ the complex prefactor is exactly the modulus cost in Spin Gaussian (3). If $b=(1-2\alpha)a$, $0\le\alpha<1/2$, the real dilation adds $(1-2\alpha)^{-d/2}$. At fixed positive $\alpha$ this grows exponentially in $d$. Any claim of a small cost per unit of cover must separately control that growth. The density-ratio terms of Spin Gaussian (2), frozen deficits, scalar extraction, signed restorations, and all other outer factors remain to be accounted for exactly once. No change of numerical trial or physical denominator is involved.
