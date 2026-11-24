# A compact Wilson-action bound for the full positive-mass gluino determinant

On a cubic periodic gauge torus of side $s\ge16$, take the original adjoint Wilson gluino with antiperiodic time seam and positive dimensionless bare mass $m$. Write $P_m(U)$ for its positive vacuum Pfaffian, $E(U)=\sum_{P\;\mathrm{plaquettes}}(1-\operatorname{tr}_{\mathbf2}U_P/2)$ for the original Wilson action at unit stiffness, and $q=4/(4+m)$. With $k=\lfloor s/4\rfloor$, put
$$
 A(m)=24\pi^2\sum_{n\ge4\;\mathrm{hopping\ powers}}
       q^n n(n+1)(2n+3)^4,\qquad
 R(s,m)=\frac{12s^4q^k}{k(1-q)}.
$$
Every compact link configuration satisfies
$$
 e^{-R(s,m)}e^{-[\beta+A(m)]E(U)}
 \le e^{-\beta E(U)}\frac{P_m(U)}{P_m(I)}
 \le e^{R(s,m)}e^{-[\beta-A(m)]E(U)}.                         \tag{1}
$$
The winding error includes flat connections with arbitrary torus holonomies. The bound applies pointwise at both signs of the stiffness shift.

**The local estimate.** Use the [original hopping contraction](wilson_majorana_three_moments.md), denoted by $V$. Its norm is at most one on every compact field. The logarithm of the Pfaffian ratio is minus one half of the sum of $q^n/n$ times the differences of the rooted spin and adjoint traces of $V^n$, summed over roots. Below length four the rooted traces agree. The total contribution for $n\ge k$ is at most $R(s,m)$ since each rooted trace has modulus at most twelve.

For $4\le n<k$ root a coordinate-order tree at $x$ in the box $x+[-n-1,n+1]^4$ and take the tree gauge there. The box embeds in the torus and the spin seam can be put outside it. For an edge in a direction $\mu$, move its final signed step left through the later coordinate runs of its tree path. Each interchange costs a conjugate of one fundamental plaquette or its inverse. The step then joins or cancels against the $\mu$ run. The strips in the distinct later directions have distinct plaquette orientations. In each strip the axis coordinate varies monotonically, so its plaquettes are distinct. There are at most $4(n+1)$ plaquettes, all in this box. Thus if $\alpha_e\in[0,\pi]$ is the principal fundamental eigenangle of a tree-frame link, the operator chord and product inequality give
$$
 (2\alpha_e)^2\le\pi^2\|U_e-I\|^2
 \le 8\pi^2(n+1)\sum_{P\;\mathrm{in\ the\ box}}
                (1-\operatorname{tr}_{\mathbf2}U_P/2).
$$
The factor two in $2\alpha_e$ is the adjoint generator norm. Interpolate these links by their compact exponentials from identity to their tree-frame values, and keep all links outside the patch flat. The rooted trace at either endpoint is the prescribed one since all its walks stay in the patch. If $a$ is the largest interpolated adjoint generator norm, the first and second derivatives of $V$ have operator norm at most $a,a^2$. For each direction the two hopping terms act on orthogonal spin projectors, and the oriented shifts and their color transports are unitary. Differentiating $V^n$ twice therefore costs at most $n^2a^2$. The first derivative of the rooted trace at identity is zero because every color term is the trace of one adjoint generator. Taylor's integral remainder and the twelve rooted components bound the absolute rooted trace difference by $6 n^2a^2$. Each plaquette is in at most $(2n+3)^4$ boxes. Summing the result with the exact Majorana weight $q^n/(2n)$ proves (1).

For fixed $m>0$, $A(m)$ is finite and $R(s,m)$ tends to zero with $s$. For $0<m\le1$, $A(m)\le C m^{-7}$: $n(n+1)(2n+3)^4$ is a polynomial of degree six and $1-q=m/(4+m)$. For example if $\beta$ grows as a fixed positive multiple of $\log s$ and $m\downarrow0$ with $\beta m^7\to\infty$, then $A(m)/\beta\to0$ and $R(s,m)\to0$.

**All coarse fields of a given history.** Apply any fixed sequence of the submitted nonnegative [gauge kernels](selected_history_comparison.md) to all three unnormalized densities in (1). By positivity, the two comparisons survive at every depth with the same single winding error. For kernels defined pointwise by Haar integrals they hold at each terminal field where those integrals are defined. They also hold after multiplication by any nonnegative gauge test, including all indicators of whole histories. Write $Z_b(F)$ for the pure unnormalized integral of such a test $F$ on this same chain started at bare stiffness $b$; all subsequent kernels stay fixed. Then the normalized positive-mass law obeys
$$
 e^{-2R}\frac{Z_{\beta+A}(F)}{Z_{\beta-A}(1)}
 \le \langle F\rangle_m \le
 e^{2R}\frac{Z_{\beta-A}(F)}{Z_{\beta+A}(1)} .
$$
The two partition denominators matter. The inequalities control positive probes of exceptional gauge fields. A transfer of the submitted continuum source rows would require bounds for their signed or complex insertions and relative partitions in the same limits.

**A sharp uniform heavy-mass threshold.** Let $h=(4+m)^{-1}$, take $s\to\infty$ and suppose $m\to\infty$. Once $s\ge6$, a closed walk of length below six is contractible unless its net displacement is zero already; every length-five term vanishes. The [four-hop calculation](../wilson/signed_window/positive_sea_vacuum_coefficient.md) gives, uniformly in the links,
$$
 \log\frac{P_m(U)}{P_m(I)}
   =-2 h^4\sum_{P\;\mathrm{plaquettes}} |v_P|^2+\epsilon(U),
 \qquad |\epsilon(U)|\le\frac{2s^4 q^6}{1-q},
$$
where $U_P=(\operatorname{tr}_{\mathbf2}U_P/2)I+i v_P\cdot\sigma$ in the fundamental Pauli basis. The range of the leading term is at most $12s^4h^4$. It reaches that value up to $O(s^3h^4)$: in coordinates $0,\ldots,s-1$ set $U_\mu(x)=\exp[i\pi\sigma_3(\sum_{\nu<\mu\;\mathrm{coordinate\ axes}}x_\nu)/2]$. Away from the wrapping faces every plaquette has $|v_P|^2=1$. For each plane the nonwrapping contribution is $(s-1)s^3$; the wrapping angles are $(1-s)\pi/2$ up to sign. Hence the sum is exactly $6s^4$ for even $s$ and $6(s-1)s^3$ for odd $s$. Consequently
$$
 \lim_{s\to\infty}\frac{\max_U\log P_m(U)-\min_U\log P_m(U)}
                            {s^4 h^4}=12 .
$$
For every positive full-support pure Wilson probability, the corresponding normalized Pfaffian converges uniformly to one exactly when $s/(4+m)\to0$. This equivalence concerns the vacuum weight uniformly over the compact field. Registered insertions whose norms grow with the cutoff require the additional mass choice in the [bosonic row reproduction](heavy_gluino_recovery.md).

**The thermal mean at the heavy-mass crossover.** On the submitted pure Wilson refinement at any fixed physical period, let $s$ and $\beta$ be its actual side and bare stiffness. Suppose $m\to\infty$ and $s^4h^4/\beta\to t<\infty$. Under the pure law,
$$
  \frac{\beta}{s^4}\sum_{P\;\mathrm{plaquettes}} |v_P|^2
      \longrightarrow 9\quad\text{in }L^1 .
$$
Indeed each of the six oriented-plane types has limiting mean $3/2$ for $\beta |v_P|^2$. The fixed-patch Maxwell convergence and the convergence of the mean of $2\beta(1-\operatorname{tr}_{\mathbf2}U_P/2)$ to $3/2$ give uniform integrability by the nonnegative moment criterion. For the clipped variable $\min(\beta|v_P|^2,M)$, replace its spatial average by the translates of a fixed cube average of side $L$. Translation invariance and the triangle inequality bound the expected absolute deviation of the spatial average from the limiting clipped mean by that of a single cube. At fixed $M,L$ the latter converges by the finite-patch law. In the lattice Maxwell field the off-diagonal covariance tends to zero at infinite separation since its momentum projection is bounded and hence integrable on the Brillouin torus. Two finite Gaussian vectors with vanishing cross-covariance converge to independent vectors, so the variance of the clipped cube average tends to zero by Cesàro summation as $L\to\infty$. Finally send $M\to\infty$ using uniform integrability. [Pure-law curvature and stiffness](selected_lattice_curvature.md)

Since $s^4q^6\to0$ at the indicated crossover ($\beta$ grows logarithmically in $s$), the uniform six-hop remainder and this empirical limit give
$$
 \log[P_m/P_m(I)]\longrightarrow -18t\quad\text{in }L^1(\mu_\beta),
 \qquad \mathbb E_{\mu_\beta}[P_m/P_m(I)]\longrightarrow e^{-18t}.
$$
The exponential stays bounded above by $\exp(2s^4q^6/(1-q))$, because the leading contribution is nonpositive. Hence the exact normalized vacuum density converges to one in every fixed finite $L^p$, $1\le p<\infty$. All bounded gauge probes of the whole history transfer in total variation. For $p>1$, the maximal $L^p$ martingale inequality applied to the conditional normalized density minus one also controls the maximum deviation over the visited depths with the same vanishing limit. This includes $t>0$, for which the pointwise log-Pfaffian oscillation diverges. The numerical coefficient $18$ uses six unoriented plaquette types per lattice site, the original fundamental trace and one adjoint Majorana field.
