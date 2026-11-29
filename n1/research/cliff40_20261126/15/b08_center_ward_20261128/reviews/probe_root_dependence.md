# Dependence of the critical bare mass on the local clover probe

Use the convex probe $(1-u)\chi^E+u\chi^B$, $0\le u\le1$, in the original Wilson–Majorana Ward quotient. The full probe gives the same quotient as $u=1/2$ by homogeneity. Fix the physical separation fraction $\rho=1/3$. Use the original nonzero spatial momenta $x\in2\pi\mathbb Z^3\setminus\{0\}$, Wilson coefficient $L_x$, and thermal weight $W_\rho(x)$ of [the compact root theorem, (2)](../../b08_physical/determinant/sources/compact_ward_root.md). Every sum over $x$ below uses these momenta.

For each $M>\beta_B$ in that theorem, every sufficiently large prescribed $N$, and all sufficiently small positive $g$ at that $N$, the original signed compact Ward mass for **each** $u\in[0,1]$ has exactly one zero $m_{*,N}(u,g)$ in $[-M/N^4,0]$. This bare mass decreases strictly with $u$. In $C^1([0,1])$,

$$
 \lim_{N\to\infty}\lim_{g\downarrow0}[-N^4 m_{*,N}(u,g)]
 =\frac{24\sum_x L_xW_\rho(x)}{12-6u+24\sum_x W_\rho(x)} .
 \tag{1}
$$

In particular, if $u,v\in[0,1]$ are distinct, evaluate the Ward mass for the probe at $u$ on the bare zero tuned with the probe at $v$. Then uniformly for such $u,v$,

$$
 \lim_{N\to\infty}\lim_{g\downarrow0}
 \frac{N^4\mathfrak m_N^{(1-u)\chi^E+u\chi^B}(m_{*,N}(v,g),g)}{u-v}
 =
 \frac{144\sum_x L_xW_\rho(x)}
 {(12-6u+24\sum_x W_\rho(x))(12-6v+24\sum_x W_\rho(x))}>0.
 \tag{2}
$$

**Large-period calculation.** Write $m=\zeta/N^4$, $-M\le\zeta\le0$. Each of the six normalized rows is affine in $u$, before either determinant is formed. In the canonical scaling of [the compact root theorem, §3](../../b08_physical/determinant/sources/compact_ward_root.md), $N^4c_2/g^2$ has limit
$$
 12(1-u)+6u+24\sum_x W_\rho(x).
$$
The rescaled $-N^8s_2/g^2$ has limit
$$
 \zeta[12(1-u)+6u]+24\sum_x(\zeta+L_x)W_\rho(x).
$$
The first terms in both lines are the full spatial harmonic mode. The first $T_0$ differences have the same strictly negative limit for both probes: at zero scaled spin mass, the electric derivative is $24q^2(G'U-q^2GH)$, and the magnetic derivative is $-24q^2(q^2GH-G'U)$, where $q=|x|$ and $G,H,U$ are the two thermal propagators and the temporal component in (5) of that source. Both are strictly negative at $0<\rho<1/2$. The zero mode adds zero. The scaled $s_1$ tends to zero, while the additionally rescaled $c_1,\tau_2$ stay bounded there. Consequently $N^4\mathfrak m_N$ tends to $\zeta$ plus the right side of (1). The source proves the necessary primitive-row limits with one $\zeta$ derivative. Since the rows are affine in $u$, their limits and $u$ derivatives are uniform on the two-parameter rectangle. Both leading determinant factors are separated from zero there. The quotient therefore converges with each first partial derivative.

The limiting $\zeta$ derivative is one and the limiting $u$ derivative is
$$
 \frac{144\sum_x L_xW_\rho(x)}
 {(12-6u+24\sum_x W_\rho(x))^2}>0.
$$
Its minimum over the compact probe interval is positive. At $\zeta=-M$ all probes have negative limiting mass by $M>\beta_B$, while at zero all are positive. These four strict margins pass first to large fixed $N$ and then to its small positive $g$, uniformly in $u$. Monotonicity and implicit differentiation give (1). Integrate the $u$ derivative between the two probe parameters with the **bare mass fixed** at $m_{*,N}(v,g)$; uniform convergence of that derivative, followed by division by $u-v$, gives (2), including its continuous diagonal extension.

**Split determinants at every separated period.** For $3\mid N$, $N\ge9$, and arbitrary $m$ in the complete signed cap, use the [exact split traces](split_probe_roots.md). Here the mode sums include the zero mode with the weight $p$ in (11)–(13) of the [finite determinant theorem](../../b08_physical/determinant/all_period_reference_determinant.md); $D$ is its centered difference in $h=N/2-t$. The two pure-probe determinants are
$$
 \delta_{N,0}^{\chi^E}
 =\left[\sum p(Ex+Bry)\right]\left[\sum pE Dx\right]
    -\left[\sum pEa z\right]\left[\sum pEa Dz\right],\qquad
 \delta_{N,0}^{\chi^B}
 =\left[\sum pB(x+r y)\right]\left[\sum pBr Dy\right].
$$
Discarding the nonnegative $Bry$ from the electric first factor, using $|a|\le1$, and symmetrizing gives exactly the pair lower bound (23) of that theorem, including its strict axial contribution (26). The magnetic determinant is at least $(pB)^2r x Dy>0$ evaluated on the axial momentum $(2\pi/N,0,0)$, since each other term is nonnegative. Both pure determinants are therefore positive throughout the cap. Their Ward numerators factor as
$$
 P_{N,0}^{\chi^E}=\left[\sum pEa Dz\right]\left[\sum pBr Dy\right],
 \qquad
 P_{N,0}^{\chi^B}=\left[\sum pBa Dz\right]\left[\sum pBr Dy\right].
$$
Indeed the electric $s_2=-\tau_2$ cancels the $E Dx$ terms, and the magnetic $\tau_2=0$. These identities retain the full original currents. For $m\ge0$ both remaining scalar sums are positive by (32)–(33) and the strict axial mode. For $m<0$ their signs reduce to the indicated single sums.

**At the first two full roots.** At $N=39,42$ the [certified finite splittings](split_probe_roots.md) give opposite signs for the pure probe numerators even at sufficiently small positive $g$. At the full bare root, write the probe as $\chi^E+v\chi^B$, $v\ge0$. Linearity of every original row makes its numerator quadratic in $v$ with negative constant term and positive leading term. It vanishes at $v=1$. The second root is the ratio of the constant term to the positive leading term and is strictly negative. Thus the full ray is the only positive probe ray solving the original Ward equation at that bare mass in these two periods.

Equations (1)–(2) use the ordered limits of the compact Wilson theorem. The finite-period estimates do not supply rates along the prescribed simultaneous running coupling.
