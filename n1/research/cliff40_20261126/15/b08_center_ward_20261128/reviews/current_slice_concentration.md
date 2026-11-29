# Spatial action and kinetic energy in the propagated complete current

Independent scientific review, 29 November 2026. Use $n=N^3$, $V=N^4$, $3\mid N$, $N\ge36$, $t=N/3$, $|m|\le1/2592$, and $\beta=4\log N/K_0$ at fixed $K_0>0$. Let $\lambda=\int_{SU(2)}e^{-\beta(1-\operatorname{tr}_{\mathbf2}U/2)}dU$ for normalized Haar measure. The physical transfer $T$ is positive, compact and injective on the gauge-invariant space. At finite lattice size the Wilson convolutions have strictly positive representation eigenvalues, and the site-density factors are strictly positive with bounded inverses. Thus an orthonormal eigenbasis with eigenvalues $\lambda_r>0$ covers that space, including all multiplicities.

**Full spectral column.** Put $a=t-2$, $b=N-t-2$. Write $W_\alpha=T^{a/2}T_{\chi_\alpha}T^{b/2}$, with $T_{\chi_\alpha}$ the entire two-step current mark for the $\alpha$th of four spinor outputs. The exact squared sum of Hilbert–Schmidt column norms is $nZ_Nc_2(t)$. The full squared matrix elements of the unpropagated marks divided by $S=\sum_{\alpha\ {\rm spinors}}\|T_{\chi_\alpha}\|_2^2$ give a probability on ordered pairs of transfer indices $r,j$. Their spinor sum is symmetric under exchanging $r,j$ by the coherent adjoint identity. Let $C_T=e^{40n}\lambda^{3n}$ and $Y_r=\log(C_T/\lambda_r)\ge0$. The physical inverse moment $M=\sum_{\alpha\ {\rm spinors}}\|T^{-1/2}T_{\chi_\alpha}\|_2^2$ gives
$$
 \mathbb E e^{Y_r}= C_T M/S
 \le e^{740n}\lambda^{-15},\qquad
 \mathbb E Y_r=\mathbb E Y_j\le 740n+15\log(1/\lambda).
$$
The inputs here are $S\ge e^{-500n}\lambda^{12n+12}$ and $M\le e^{200n}\lambda^{9n-3}$. [Physical current bounds](physical_current_floor.md) · [Original source, spinor symmetry and time powers](../../b08_current_comparison_20261128/temporal/complete_current_absolute_normalization.md)

The propagated joint weight tilts this probability by $e^{-aY_r-bY_j}$, with normalization $D=\mathbb E e^{-aY_r-bY_j}$. Jensen gives $-\log D\le(a+b)[740n+15\log(1/\lambda)]$. For $0\le s\le1$ apply Hölder with fractions $1-s/a,s/a$ to
$$
 \mathbb E e^{-(a-s)Y_r-bY_j}
 \le D^{1-s/a}(\mathbb E e^{-bY_j})^{s/a}\le D^{1-s/a}.
$$
Thus, with the propagated probability denoted by $\mathbb E_{\rm prop}$,
$$
 \log\mathbb E_{\rm prop}e^{sY_r}
 \le sH_N,\qquad H_N=\frac{a+b}{a}[740n+15\log(1/\lambda)] .              \tag{1}
$$
The right-cut bound interchanges $a,b$. At the original running, $\lambda\ge\beta^{-3/2}/(24\sqrt e)$, so $H_N/n$ is uniformly bounded. The argument holds at each admitted neighboring separated time with its own two powers. All unbounded moments in (1) can be taken by monotone convergence of their spectral truncations. In particular $W_\alpha$ lies in the Hilbert–Schmidt quadratic-form domain for $T^{-s}$, meaning $T^{-s/2}W_\alpha$ is Hilbert–Schmidt.

**Physical spatial cut.** Write $v=e^{-\beta E_{\rm spatial}}$, where $E_{\rm spatial}$ sums the original Wilson prices over the $3n$ spatial plaquettes at the cut. In the potential-centered presentation $T=M_g K M_g$, $M_g^2=vF_m^{\rm can}$ with $\|F_m^{\rm can}\|\le e^{40n}$, and $K$ the product of the $3n$ normalized-link Haar convolutions with norm $\lambda^{3n}$ (their kernels integrate to $\lambda$ per link). Then $T/C_T\le vI$. For $0<s\le1$, add $\varepsilon I$ to both sides, invert and apply operator monotonicity of the power $s$, and then let $\varepsilon\downarrow0$ in forms. This gives $v^{-s}\le(C_T T^{-1})^s$ on the latter form domain. For positive gauge-invariant multiplication at the output cut, define
$$
 \Pr_{\rm cut}(E)=
 \frac{\sum_{\alpha\ {\rm spinors}}\|\mathbf1_E W_\alpha\|_2^2}
      {nZ_Nc_2(t)} .
$$
Consequently $\mathbb E_{\rm cut}e^{s\beta E_{\rm spatial}}\le e^{sH_N}$. In particular, for every fixed $d>0$,
$$
 \Pr_{\rm cut}\{\beta E_{\rm spatial}\ge H_N+d n\}\le e^{-dn},
 \qquad \mathbb E_{\rm cut}(1-\operatorname{tr}_{\mathbf2}U_p/2)
       \le H_N/(3n\beta).
$$
The local bound uses spatial translations and cubic rotations of the complete spinor sum. This cut is the one in the ordered column $W_\alpha W_\alpha^\dagger$. In spectral coordinates its off-diagonal entries in $r$ generally contribute to spatial multiplication, which is why the operator form inequality is required. [Physical cut and ordered column](../../b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md)

**A simultaneous lower bound for the three magnetic planes.** At a spatial site $x$ write $F_i(x)$ for the original adjoint color clover in oriented plane $i$, among $(2,3),(3,1),(1,2)$. Let $G_{ij}=n^{-1}\sum_{x\ {\rm spatial\ sites}}F_i(x)\cdot F_j(x)$, with the original Euclidean adjoint color inner product. This positive three-by-three matrix is gauge invariant. The clover is a signed sum of four vectors $-\operatorname{Im}U_p/2$, transported to the common base. Hence $\|F_i(x)\|\le2$, and Cauchy–Schwarz, $\sin^2\phi\le2(1-\cos\phi)$ and the four root corners per face give $\operatorname{tr}G\le8E_{\rm spatial}/n$.

For a fixed real unit plane vector $t'$ choose a plane with coefficient of modulus at least $1/\sqrt3$. Select the $k=n/27$ stars at sites whose three spatial coordinates are multiples of three. These stars have disjoint link sets. In each star an outer edge of a leaf in the chosen plane occurs once in that leaf and in no other of the twelve leaves. Fix all but these private edges in the product transition $K(U,dW)/\lambda^{3n}$ with $U$ held fixed. Changing to the active leaf quaternion $q$ by fixed left/right multiplication and possible inversion, its conditional density is proportional to $e^{\beta h\cdot q}$ for a unit four-vector $h$. The active vector in the plane combination $\sum_{i\ {\rm planes}} t'_i F_i(x)$ is a fixed shift plus a multiple of $\operatorname{Im}q$ with modulus at least $1/(2\sqrt3)$. In an orthonormal two-plane of imaginary quaternions perpendicular to $h$, the projection of uniform Haar $S^3$ is uniform on the unit disk. Its tilted density there is $I_0(\beta\sqrt{1-r^2})/[\pi e^\beta\lambda]\le C\beta/\pi$, where $r$ is disk radius and $I_0$ is the mean of $e^{z\cos\theta}$ over the unit circle at argument $z$. The inequality uses $I_0(\beta)\le C e^\beta/\sqrt\beta$ and the one-link lower bound. The conditional probability that the combined clover has norm at most $\sqrt{216b/\beta}$ is therefore at most $C b$ uniformly in $t',U$ and all fixed edges. These private edges retain conditional product measure.

If $\lambda_{\min}(G)\le b/\beta$, choose a unit minimizing vector and approximate it to distance $\sqrt{b/\beta}/(2\sqrt3)$ by a point $t'$ of a fixed sphere net. The triangle inequality in the direct sum of site color spaces and $\|F_i(x)\|\le2$ give $(t')^TGt'\le4b/\beta$. At least $k/2$ of its selected sites then have norm at most $\sqrt{216b/\beta}$. The union bound over the small sites and the net bounds the product transition probability of the bad eigenvalue by $(1+4\sqrt{3\beta/b})^3 2^k(C b)^{k/2}$. To pass to the actual cut event $E$, factor $\mathbf1_E W_\alpha=(\mathbf1_E T^{1/2})(T^{-1/2}W_\alpha)$. The scalar Schur test on the full kinematic space, using the positive symmetric product kernel, gives
$$
 \|\mathbf1_E T\mathbf1_E\|
 \le e^{40n}\|\mathbf1_E K\mathbf1_E\|
 \le C_T\sup_U \Pr_{K(U,\cdot)/\lambda^{3n}}(E).
$$
Equation (1) at $s=1$ bounds the resulting relative cut cost by $e^{H_N}$ times this transition probability. Thus for every $d>0$ one can choose fixed $0<b<B$ so that
$$
 \Pr_{\rm cut}\{(b/\beta)I\le G\le (B/\beta)I\}\ge1-e^{-dn}
$$
eventually, uniformly in the signed cap. For the upper inequality use the spatial-action tail and the trace estimate. This includes all spatial-plane mixtures on the same configuration.

**Kinetic presentation.** Conjugate the entire transfer and all source marks by their original common polar unitary. In this presentation $T=K^{1/2}vF_m^{\rm can}K^{1/2}\le e^{40n}K$, so $T/C_T\le K/\lambda^{3n}$. Regularizing as above gives both the fractional inverse comparison and the logarithmic form bound. On the complete transformed column,
$$
 \mathbb E_{\rm prop}\!\left[-\log(K/\lambda^{3n})\right]\le H_N,\qquad
 \mathbb E_{\rm prop}\!\left[-\log(K_e/\lambda)\right]\le H_N/(3n).
$$
For a positive operator the expectations here mean the sum of its quadratic forms on the transformed columns divided by $n Z_Nc_2(t)$. Products of the commuting one-link convolutions give the sum of the $3n$ individual logarithms, and spatial symmetry makes their expectations equal. The proven Wilson one-link transport inequality, before its general comparison with $\|T\|_{\rm kin}$, yields
$$
 \frac{\sum_{\alpha\ {\rm spinors}}\|
 (K^{-1/2}U_e K^{1/2}-U_e)(W_\alpha\otimes I_2)\|_2^2}
      {2nZ_Nc_2(t)}
 \le \frac{5H_N}{3n\beta}+\frac4{\beta^2}.
$$
Here $U_e$ is fundamental link multiplication and $I_2$ is its full color spectator. Its output norm is on the kinematic space, allowing charged intermediate states. The original four choices of link orientation and half-conjugation satisfy the same estimate. The propagation bound applies to these exact ordered columns with the stated unitary transformation; a mixed ordered insertion requires bounds for both of its actual columns before Cauchy–Schwarz. [One-bond transport form, (13)–(17)](../../b08_complete_current_energy_20261128/current/local_haar_current_transport.md)

**Global band in the original signed path integral.** Write $E$ for the sum of all spacetime Wilson plaquette prices and $Z_{\rm g}(\beta)$ for the original pure Wilson partition. For all fixed $q>0$ and sufficiently large $N$, the tree lower bound, open temporal-chain upper bound and original thermal denominator give
$$
 Z_m\ge e^{-C V}(c\beta^{-3/2})^{3V+1},\qquad
 Z_{\rm g}(q\beta)\le\big[C(q\beta)^{-3/2}\big]^{3V-3n}.
$$
The constants $c,C$ can be chosen independently of $q$ when $q\beta\ge2$. In the original complete $c_2(t)$ numerator the pointwise absolute cofactor with two unit rows is bounded by $(8+|m|)^{6V-1}$ by exterior norms, including at a singular matrix. All leaf vectors are bounded, the four spinors are retained and there are $O(n)$ translates. Thus the complete absolute integrand after removing the Wilson weight is at most $e^{C V}$ uniformly over the cap. The mismatch $(3n+1)\log\beta=o(V)$ is subextensive. The physical floor gives $\log c_2(t)\ge-740V-o(V)$. These bounds allow a constant $C_0$ independent of $q$ for which
$$
 \limsup_{N\to\infty}\frac1V
 \log\frac{e^{C V}Z_{\rm g}(q\beta)}{Z_m c_2(t)}
 \le C_0-\tfrac92\log q .
$$
Here all $N$ limits are along the stated physical family at fixed $q$. An upper-tail cutoff $E>B V/\beta$ therefore costs rate at most $C_0+\tfrac92\log2-B/2$ by taking $q=1/2$. A lower-tail cutoff $E<b V/\beta$ costs at most $C_0-\tfrac92\log q+(q-1)b$ with $q>1$. Given any prescribed $d>0$, choose $B$ large, then $q$ large, then $b>0$ sufficiently small to make both upper rates strictly below $-d$. The restricted original signed current with the original $Z_m$ consequently differs from $c_2(t)$ by at most $e^{-dV}c_2(t)$ eventually. The absolute vacuum obeys the same outside-band estimate in units of $Z_m$ by the vacuum exterior-norm bound, so normalization by the restricted signed partition preserves any prescribed rate after choosing the constants with slack. This is an extensive-action restriction on the actual original signed integral. No positive multitime density for the current has been assumed. A signed mixed current or Ward determinant would need its own magnitude estimate to claim relative precision in units of that signal. [Physical thermal denominator and pure pressure bounds][pressure] · [Full-current lower floor](physical_current_floor.md)

[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_running_pressure.md
