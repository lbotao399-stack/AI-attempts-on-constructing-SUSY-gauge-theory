# Bulk pressure with the original massless vacuum and complete physical sources

Use either native gauge action $S_g$, the original periodic unshifted gluino, $V=N^4$ and the inverse squared coupling $\beta=1/g_N^2=\log N/K$, with $K>0$. Write $Z_F(\beta)$ for the integral of the complete positive exterior source norm at fixed $t>0$, including exact-kernel saturation, and $Z_0(\beta)$ for the original source-free massless partition. In the original cell Hilbert norm assume
$$
       \sup_U\log\det(I+t F_N(U)F_N(U)^\dagger)=o(V).
$$
The finite number of outputs may grow and the rows may depend on the field. This includes all fixed bounded physical lists, with the original factor $\sqrt a$, and all $12V$ site rows $F_N=\sqrt a B$ at once because their log determinant is at most $12t aV$. In evaluating the pressure at another stiffness the rows are held fixed. Then for every $\lambda>0$,

$$
 0\le\log\frac{Z_F(\beta)}{Z_0(\beta)}=o(V),\qquad
 \frac1V\log\frac{Z_F(\lambda\beta)}{Z_F(\beta)}
       \longrightarrow -\frac92\log\lambda .                         \tag{1}
$$

The second limit includes the vacuum. Under either normalized law the actual $s=\beta S_g/V$ has a good large-deviation principle of speed $V$ and rate

$$
 I(s)=s-\frac92-\frac92\log(2s/9)\quad(s>0),\qquad
 I(s)=+\infty\quad(s\le0),\qquad \mathbb E\,s\longrightarrow\frac92 .
                                                                    \tag{2}
$$

The source ratio in (1) is subexponential in fine volume. A cutoff-independent bound at fixed physical strength requires additional control of its subextensive part.

**The native gauge integral.** Use the disjoint open tree gauges and Gaussian coordinates of the [periodic Wilson box comparison](../../wilson/signed_window/pure_su2_pressure_ratio.md), now with the actual native quadratic forms. Partition each axis into intervals of lengths between $l$ and $2l$, $l=\lceil(1+\log\beta)^3\rceil$. Put $r=\lceil C_0(1+\log\beta)\rceil$ and $\epsilon=1/(1+\log\beta)$. All comparisons below may use stiffness $x=\lambda\beta$ for any fixed positive $\lambda$, keeping these same boxes and matrices. Work in principal Pauli logarithms of the free internal and inter-box links after the open trees have been set to identity. Denote their Haar density at zero by the original group constant.

Truncate both gauge kernels in their original covariant convolutions to displacements of length at most $r$ in the max norm. Apply this to the shift defining $\nabla'$ before taking its curvature, as well as to the scalar plaquette filter. Each retained output is a nonnegative squared norm with range at most $d=C(r+1)$ original cells. Uniformly on the hard domain the difference of the full and truncated actions has absolute value at most $CV e^{-\kappa r}$. Indeed the curvature and a fixed number of its covariant spatial derivatives for $\nabla^0$ are bounded in each unit cell. A covariant endpoint derivative of a unitary straight transport inserts an integral of curvature of size at most $C|z|$ for displacement $z$. Thus the discarded shift and its first covariant derivative are bounded by the exponentially weighted tail of the continuum kernel, with a fixed polynomial in $|z|$. The discarded scalar part has the same bound by unitarity. All full and truncated outputs are bounded in supremum norm. This proves the action difference and works for each plaquette orientation. Choose $C_0$ so $x e^{-\kappa r}=o(1)$. The [defining kernels](../../../../gauge_block.md) and their [uniform link-derivative estimates](../../../../vacuum_gauge_integral.md) also give a uniform $C v R^3$ error when replacing a sum of these squared outputs on $v$ cells by its quadratic Taylor polynomial on a chart with edge supremum at most $R\ll1$. One can extend the needed input by identity outside a box for interior outputs. Each first and second derivative of one curvature or filter output is bounded by $C R$ and $C R^2$ in repeated directions of sup norm $R$, by the same summable path-length moments. The zero-order output at identity is zero.

For each box $Q$, keep truncated outputs whose base cells are farther than $d$ from its boundary, and denote their sum by $S_{{\rm int},Q}$. Write $E_Q$ for the sum of internal fundamental Wilson plaquette defects. The proved [global coercivity](../../../../plaquette_coercivity.md) supplies a fixed $c>0$ with $S_g\ge c\sum_QE_Q$ for either action. Thus

$$
 S_g\ \ge\ \sum_Q\big[(1-\epsilon)S_{{\rm int},Q}+\epsilon c E_Q\big]
                   - C V e^{-\kappa r}.
$$

On each box define the positive quadratic form as the quadratic Taylor term of this bracket and write it as $\langle A,H_QA\rangle/2$ in the original free internal logarithms $A$. Its three color components are equally normalized. On one color its eigenvalues lie in $[c'\epsilon l^{-8},C]$. The lower follows from the open-box tree filling bound for $E_Q$ and the upper from the bounded $\ell^2$ first-derivative estimates for the two truncated maps, extending free coordinates by zero. Let $G_Q(x)$ be the full Gaussian integral of this quadratic form at stiffness $x$, with the original constant Haar density for each internal free edge. The number $k_Q$ of these free edges is $3|Q|+O(l^3)$.

Dropping the inter-box Haar integrals gives the pure partition upper $\prod_Q G_Q(x)e^{o(V)}$. In detail on each box discard first the region where $x[(1-\epsilon)S_{{\rm int},Q}+\epsilon c E_Q]>D|Q|\log\beta$. Its contribution to the positive box integral is at most $e^{-D|Q|\log\beta}$ since the tree-gauge Haar mass is one. The truncations need only be evaluated on internal fields admissible for the local stencils; one may restrict to internal admissibility in the upper. The Gaussian is at least $e^{-C|Q|\log\beta}$ by the eigenvalue upper, so take $D$ larger than that constant. On the retained set the non-Abelian open-tree plaquette filling bounds every free link logarithm by $R=C_\lambda l^4\sqrt{\log\beta/(\epsilon\beta)}$. Here $x R^3+R^2=o(1)$, which bounds the action and log Haar Taylor errors per cell by $o(1)$. Extending the resulting Gaussian to all internal coordinates proves the upper.

For the reverse comparison use on the same coordinates the Gaussian with matrix $xH_Q/(1-\epsilon)$. Its normalizer relative to $G_Q(x)$ is $(1-\epsilon)^{3k_Q/2}$. Clamp every scaled internal edge $\sqrt{x}A$ within $3d+5$ cells of the box boundary to its unit ball; this clamps at most $Cl^3d$ independent edges per box. The marginal covariance has eigenvalues between a constant and $Cl^8/\epsilon$. Its Gaussian probability on these balls is at least $e^{-Cl^3 d\log l}$ by direct integration of the marginal density. The probability of any coordinate exceeding $l^8$ in scaled absolute value is at most $C l^4 e^{-c\epsilon l^8}$, by the upper variance and the Gaussian tail. After subtracting this event the same clamp has probability at least half its preceding lower. Also clamp every independent inter-box edge to a ball of original radius $x^{-1/2}$, with total Haar cost at most $C(V/l)\log\beta$ in the negative logarithm. All representatives in this domain have edge supremum at most $\delta=C_\lambda l^8/\sqrt\beta=o(1)$ and are strictly admissible. All truncated outputs omitted at the box boundaries involve only clamped logarithms and contribute at most $C Vd/(lx)$ in total, by the uniform first derivative in the sup norm. The retained quadratic energy is at most $\sum_Q \langle A,H_Q A\rangle/[2(1-\epsilon)]$. The full truncation and Taylor errors cost $o(V)$ in the exponent. The clamp, Gaussian scaling and Haar-Jacobian costs are $o(V)$ since $d\log l/l\to0$. This gives the same product lower for the pure partition. The following argument puts the original periodic massless matter into this lower at its actual intensive normalization.

**The massless Pfaffian in the lower.** Let $P(U)=\operatorname{Pf}(C D_{\rm site}(U))/\operatorname{Pf}(2C)$ in the original gapped-lift factorization. Define $p_N=2^{-6V}|\det{}' D_{\rm site}(\mathbf1)|^{1/2}$, with the twelve constant flat modes omitted. In the physical uniform flat trivialization, the nonzero free site singular values $s_j$ satisfy $\min s_j\ge c/N$ and

$$
       \sum_{\substack{j\\\text{nonzero free site modes}}}s_j^{-1}\le C V .
$$

This follows by summing the lower bound $c\min(1,|k|)$ over the nonzero four-dimensional free lattice momenta in the [original reference Pfaffian calculation](../../../../massless_partition_bound.md). Take its same noncommuting constant-link trial with link angle $t_0=N^{-2}$. The perturbed complementary singular values are at least $s_j-Ct_0$. Since $Nt_0=o(1)$ the logarithm of their product drops by at most $CVt_0$. The twelve-dimensional Schur block has each singular value at least $c t_0$, since its first-order compression is invertible and its correction is $O(Nt_0^2)$. Thus $P(U_*)\ge p_N e^{-C(Vt_0+\log N)}$. Put this trial in the same box tree gauge as the integration variables. Tree paths have length at most $8l$, so its global free-edge logarithms $A_*$ have supremum $Clt_0$. Gauge invariance preserves the Pfaffian.

For every restricted coordinate array $A$ above set $A(z)=(1-z)A_*+zA$. The normalized site Pfaffian is holomorphic for $|z|\le3$ and its site matrix differs in operator norm from the flat one by $C\delta$ from the uniform complex flat-chart Schur estimate. The top singular values are thus bounded by $s_j+C\delta$, and the twelve trailing ones by $C\delta$. Since $\log(1+C\delta/s_j)\le C\delta/s_j$, the disk supremum is at most $p_N e^{CV\delta}$ for all large $N$. The logarithm of the supremum relative to the nonzero value at zero is $o(V)$, uniformly in $A$.

Take $\eta=1/(1+\log\beta)$. The [real-interval interpolation estimate](massless_vacuum_macroscopic_profile.md) on $[1-\eta,1]$ now gives

$$
       \int_{1-\eta}^1 P\big(\exp A(z)\big)\,\mathrm dz
           \ \ge\ p_N e^{-o(V)}.                                    \tag{3}
$$

Indeed one can take $O(1+V\delta+Vt_0+\log N)$ interpolation nodes. The loss in the log of the maximum relative to the nonzero center is at most $C(1+V\delta+Vt_0+\log N)(1+|\log\eta|)=o(V)$. Cauchy's derivative bound is at most the disk supremum, so the same exponential precision holds for the integral on the interval by integrating on a one-sided neighborhood of the maximum of length at least $\min(\eta/2,e^{-o(V)})$. Original real Pfaffians are nonnegative throughout the chart.

Integrate (3) over the restricted Gaussian coordinates and the inter-box balls with their constant leading Haar densities. For each real $z$ used here the change to $A(z)$ has Jacobian $z^{3\sum k_Q+3\#\{\text{inter-box edges}\}}\ge e^{-C\eta V}$. Its new coordinates still have supremum $C\delta$ and its boundary inputs are at most $C/\sqrt{x}$. Positivity and convexity bound their retained quadratic form by the old Gaussian exponent plus $C x V (lt_0)^2=o(V)$, using the upper norm of $H_Q$. The preceding Taylor and boundary estimates consequently bound the new $xS_g$ by that same old exponent plus $o(V)$. The new variables' Haar Jacobians cost $o(V)$. Thus the original vacuum partition has lower bound

$$
 Z_0(x)\ \ge\ e^{-o(V)}\left(\prod_QG_Q(x)\right)
                         p_N\,\mathcal W(L(\mathbf1)).                \tag{4}
$$

Here the gapped heat weight obeys $\log\mathcal W(L(U))-\log\mathcal W(L(\mathbf1))=o(V)$ uniformly on the real chart. Indeed after the global polar identification $\|L(U)-L(\mathbf1)\|\le C\delta$, so all its singular values change by at most $C\delta$. For fixed proper times in a compact subinterval of $(0,\infty)$ their normalized heat traces differ by $o(1)$ using this bound and the uniform heat trace at half the smallest time. At small times the normalized subtracted remainders contribute at most $C\tau$ on $(0,\tau)$, and the fixed-time local subtraction coefficients per unit volume converge to the flat ones by the local curvature bounds. At large times the uniform gap bounds the tail exponentially. This proves the asserted comparison with the [original heat subtraction](../../../../fermion_refinement.md).

**The complete source upper.** Use the actual compatible finite row map $F$ at one field. Enlarge the original list by its charge and chirality transforms when needed, as in the [complete source formula](../../../stage30_20261124/infrared/full_source_mass_envelope.md); extracting the original coordinates is a contraction. The enlarged positive Gram on the input is a sum of a fixed number of unitary or antiunitary conjugates of $F^\dagger F$. The determinant bound $\det(I+X+Y)\le\det(I+X)\det(I+Y)$ for finite-rank $X,Y\ge0$ preserves the displayed hypothesis. It follows by factoring out $I+X$ and using $Y^{1/2}(I+X)^{-1}Y^{1/2}\le Y$. At each admissible field and $0<m\le1$,

$$
 \|P_U\|_t\le
 e^{CVm^2}\det(I+tFF^\dagger)^{1/2}\det(I+(t/m)FF^\dagger)^{1/2}\mathcal W(\not D+m).            \tag{5}
$$

To see this, take all unshifted singular energies $\sigma\le1$ with full complex multiplicity; their total count is at most $CV$. Separate their finite Gaussian from the original Majorana integral, with complementary factor

$$
 W_>=\lim_{v\downarrow0}\mathcal W(\not D+\sqrt v)
        \prod_{\substack{\sigma\le1\\\text{low singular energies}}}
                                    (\sigma^2+v)^{-1/4}.
$$

The derivative in $v$ of the log of this expression before its limit is at least $-CV$: the subtracted short-time derivative is bounded in absolute value by $CV$, and in the long-time derivative replacing $e^{-(v+\sigma^2)}/(v+\sigma^2)$ by $1/(v+\sigma^2)$ for each retained mode costs at most one. The unremoved high part is nonnegative. [Original squared-mass derivative](../../../../sector_mass_matching.md) Thus $W_>\prod_{\sigma\le1}(\sigma^2+m^2)^{1/4}\le e^{CVm^2}\mathcal W(\not D+m)$. The high-band covariance has the form $H=F A F^T$ with $A$ a contraction, including the unitary charge matrix. In its unitary skew-block basis the norm of multiplication by its Gaussian is at most the product of $1+t\sigma$ over blocks of amplitude $\sigma$, hence at most $\det(I+t|H|)^{1/2}$. For each exterior power $j$, Schatten Cauchy–Schwarz gives $\|\bigwedge^j H\|_1\le\|\bigwedge^j F\|_{\rm HS}^2$ since $\|\bigwedge^j A\|\le1$. Summing with weights $t^j$ bounds $\det(I+t|H|)$ by $\det(I+tFF^\dagger)$. This [skew Gaussian multiplication](physical_resolvent_source_comparison.md) also applies in the presence of a low-band kernel. In the finite low-band Hilbert space the complete norm is the square root of the determinant modulus of $D_<+tF_<^\dagger F_<$, where $D_<$ is the corresponding skew-adjoint restriction of $\not D$ and $F_<$ is the row restriction. The original Majorana formula here uses the full finite Gaussian, including all low-band zeros. In its ratio to $\prod_{\sigma\le1}(\sigma^2+m^2)^{1/4}$ the matrix $(D_<+m)^{-1}(D_<+tF_<^\dagger F_<)$ is the sum of a contraction and an operator whose $j$th largest singular value is at most $(t/m)s_j(F)^2$, with singular values of $F$ ordered decreasingly and extended by zero. Each singular value of the sum is then at most $1+(t/m)s_j(F)^2$ by min–max. This proves (5).

For fixed $m>0$ on any sequence of fields with $S_g/V\to0$,

$$
 \frac{\log\mathcal W(\not D+m)-\log\mathcal W(\not\partial+m)}{V}
                 \longrightarrow0 .                                 \tag{6}
$$

For every fixed-radius lattice patch, all but a vanishing fraction of its translates have maximum fundamental plaquette defect tending to zero. This follows by the Wilson coercivity, bounded overlap and Markov's inequality, taking the fourth root of the mean squared chord as threshold. In local tree gauges the finitely many links in those patches converge uniformly to identity by their word fillings. The unshifted connection converges in every fixed spatial derivative by the local polar identification. For each fixed heat time $\tau>0$, approximate $e^{-\tau u^2}$ in the norm $\sup_u(1+|u|)^6|\cdot|$ by Schwartz functions whose Fourier transform has compact support; cut off its Gaussian Fourier transform smoothly at growing time. The error in normalized global trace is bounded by a constant times this norm since the uniform singular count up to $T$ is at most $CV(1+T)^4$. For the compact-time multipliers, finite propagation of the original self-adjoint $i\not D$ makes their trace on a unit cell depend only on its fixed enlarged patch. On a good patch extend its small polar-frame connection by a smooth cutoff onto a fixed larger flat torus. The resulting Dirac operators converge in norm-resolvent sense and have a common counting bound. For a Schwartz multiplier their trace-class operators converge in trace norm: truncate above a fixed spectral gap of the limiting absolute Dirac operator, apply norm convergence on the finite low subspace and bound both tails by the uniform count. Thus the unit-cell trace converges there to the flat value. On bad cells the localized trace is bounded uniformly because the multiplier is dominated in modulus by $C(1+|i\not D|)^{-6}$, whose unit-cell trace is bounded by the local heat estimates. This proves convergence of the normalized fixed-time heat traces. The normalized local $a_4$ coefficient tends to zero by the same patch argument. The subtracted short-time remainder is integrable uniformly down to zero and the factor $e^{-m^2\tau}$ controls the large-time tail. These facts prove (6).

At identity the twelve exact modes contribute exactly $m^6$. The remaining normalized flat heat log satisfies

$$
 \big|\log\mathcal W(\not\partial+m)
       -\log[\mathcal W(L(\mathbf1))p_N]-6\log m\big|\le CVm^2 .
$$

For the constant at zero, the block $B$ is the isometry between the twelve normalized constant continuum and site spinors. On them the massive site matrix equals $2m/(2+m)$ and its other block converges to the primed flat site matrix. Use the original gapped factorization. The derivative of the log after removing the twelve zeros is bounded by $CV$ in absolute value: its short-time bound holds uniformly and the remaining long-time integral is bounded by the nonzero free momentum sum of $e^{-|k|^2}/|k|^2$, with momenta $k\in(2\pi/N)\mathbb Z^4$, at most $CV$ in dimension four.

Use (5)–(6) on $S_g/V\le\beta^{-1/2}$. For fixed $m$ their upper is uniform there by the sequential form of (6); the two determinant costs are $o(V)$ since $\log(1+y/m)\le m^{-1}\log(1+y)$ for $y\ge0$. On the complement, (5) at $m=1$, the uniform heat bound $\mathcal W(\not D+1)\le e^{CV}$ and the unit Haar volume cost at most $e^{CV-\lambda\sqrt{\beta}V}$. This is negligible against (4), since its right side is at least $e^{-CV(1+\log\beta)}$ by the free spectrum, uniform gapped heat and Gaussian eigenvalue upper. The pure gauge upper applied to the good fields, followed by $m\downarrow0$, yields

$$
 \limsup_N \frac1V\log
 \frac{Z_F(x)}{\mathcal W(L(\mathbf1))p_N\prod_QG_Q(x)}\le0 .
$$

The empty coefficient gives $Z_F(x)\ge Z_0(x)$, so (4) proves intensive equality for both original partitions. Finally $G_Q(\lambda\beta)/G_Q(\beta)=\lambda^{-3k_Q/2}$ and $\sum_Q k_Q=3V+O(V/l)$. Taking the two differences yields (1). For the original probability the limiting log Laplace transform at $u<1$ is $-(9/2)\log(1-u)$ by (1), at the common speed $V$ and with unchanged physical rows. Its derivative ranges over every positive $s$. Exponential tightness follows from any $0<u<1$; exponential tilting at $u=1-9/(2s)$ gives the local lower and the Chernoff bound gives the closed upper. At zero send $u\to-\infty$. Convergence of the derivative at zero by convexity gives the last assertion of (2).
