# Exact flux minima and the cost of a shrinking charge-one core

Use the periodic fundamental-admissible native lattice with the sufficiently small common physical threshold of the compact gauge estimates, and either native gauge action with the original Pauli normalization. At nonzero charge the equality $S_g=8\pi^2|q|$ is possible only on an Abelian constant flux, and its possible charges on a cubic period-$N$ lattice are precisely
$$
               q=\pm2(m_1^2+m_2^2+m_3^2)
$$
for integer flux triples obeying the original fine phase threshold. There is a stronger scale restriction at charge one. With $r_N$ the intrinsic physical half-energy radius of the original gluino curvature and $R_N=r_N/a$ on an action-minimizing sequence as in the [BPST profile theorem](physical_bpst_weyl_limit.md),
$$
  \liminf_{N\to\infty}R_N^4(S_g-8\pi^2)\ge \frac{512\pi^2}{625},
  \qquad
  N^4\left(\inf_{q=1}S_g-8\pi^2\right)\longrightarrow+\infty .      \tag{1}
$$
The second limit makes no requirement on how a competitor or its core size is chosen. Reflection gives the same charge-minus-one bounds.

**Exact equality.** If the action bound is saturated the based filter vanishes. The [unitary covariant filter inequality](covariant_filter_coercivity.md) gives $T_\mu P_{\rho\sigma}=P_{\rho\sigma}$ for every direction and every face orientation. If all six components vanish, strict fine admissibility forces all plaquettes to be the identity, so the connection is flat and $q=0$. Otherwise one nonzero component defines a globally parallel *oriented* adjoint axis of the same positive length at every vertex. Each other component is fixed by parallel transport around that component's noncentral elementary plaquette and hence lies on the same axis. In vertex frames making this axis constant all links belong to its $U(1)$ stabilizer. Write the fundamental face phases as $\operatorname{diag}(e^{i\theta_{\mu\nu}},e^{-i\theta_{\mu\nu}})$. Parallelism of the skew components now gives constant face phases because sine is one to one on the chosen small fundamental chart. Multiplying elementary faces on a full periodic coordinate two-torus gives identity by cancellation of Abelian links. Hence $N^2\theta_{\mu\nu}=2\pi m_{\mu\nu}$ with integers $m_{\mu\nu}$.

Conversely each constant Abelian plaquette array with these phases is a standard sampled uniform-flux connection, up to vertex frame changes and commuting flat holonomies. Indeed the ratio to such a sample is a closed Abelian one-cochain, classified modulo coboundaries by its four circle holonomies. The unshifted reconstructed connection retains the parallel Cartan axis, and its curvature coefficient on this axis is periodic in each fine cell on the cover: any integer translation of the links differs by an Abelian closed cochain from the original, exact on the cover. Its mean in the $\mu\nu$ plane has fundamental phase curvature $\theta_{\mu\nu}$, since the charged line Chern numbers equal those of the smooth constant-flux sample by the original equivariant polar bundle comparison. On the cover both the local bundle comparison and the uniform stencil curvature bound apply at the same small fixed threshold, independently of the integers when $|\theta_{\mu\nu}|$ stays in that range. At every nonzero reciprocal lattice frequency the original continuum curvature filter has value zero and the Abelian Bianchi identity identifies the $\mathrm d\mathrm d^*$ term with the full squared momentum on the closed curvature. The zero frequency has filter value one. Thus the shifted curvature is exactly the constant harmonic flux, and the covariant scalar filters vanish on the parallel plaquettes at all corners. [Exact native reciprocal-image calculation](hidden_flux_physical_log_rate_review.md)

In this orientation $q=2(m_{12}m_{34}-m_{13}m_{24}+m_{14}m_{23})$. Self-duality or anti-self-duality of the shifted harmonic two-form requires $(m_{34},m_{24},m_{23})=\pm(m_{12},-m_{13},m_{14})$, proving the classification and its sufficiency. For each fixed $N$ the closure of the fine hard domain stays strictly inside the larger smooth reconstruction domain, where integer charge is locally constant. If no such triple is allowed even with the closed face threshold, compactness gives a strictly positive action excess on the whole nonempty prescribed sector. This applies to all odd charges, independently of how close the threshold is approached.

**The quantitative charge-one scale bound.** Denote the based six-component adjoint plaquette field by $P$ in fine cells. Along a charge-one minimizing sequence the original [local curvature reproduction estimate](../../../../plaquette_coercivity.md) and the filter theorem give $\|F_{\nabla^0}-\widetilde P\|_2\to0$, where $\widetilde P$ is the piecewise constant local anchor-frame reconstruction. Indeed both its maximal plaquette chord and its nearest covariant first differences in $\ell^2$ tend to zero, and $\|P\|_2$ is bounded. Thus $\|P\|_2\to4\pi$. For each of the four corners let $P^c$ be its based six-component list; for the original action only its original corner is used. The scalar length of each individual face component differs from its counterpart at the original corner only by a site shift of at most two steps, since reversing and conjugating a based face preserve its magnitude. The ordinary first differences of those scalar lengths are bounded by the covariant differences of $P$. Therefore the norms of the scalar length differences of the complete corner lists tend to zero in $\ell^2$, and $\|P^c\|_2=\|P\|_2$.

In the centered $r_N$-rescaled coordinates the piecewise constant function with values $R_N^2 |P^c|$ converges locally in $L^2$ to $\sqrt{96}(1+|y|^2)^{-2}$. This follows from the previous paragraph and the BPST $L^1$ convergence of the unshifted energy: $|\sqrt u-\sqrt v|^2\le|u-v|$ for nonnegative densities and a rescaled cell has volume $R_N^{-4}$. On any compact set the forward differences of the rescaled function, divided by its mesh $1/R_N$, converge distributionally to the corresponding BPST derivatives by summation by parts against smooth tests. If their global squared norms have a bounded subsequence, weak $L^2$ compactness and lower semicontinuity give the corresponding lower limit. An unbounded lower limit already satisfies the inequality. Consequently
$$
 \liminf_N R_N^2\sum_{\mu\;\mathrm{axes}}
        \|(T^\mathrm{flat}_\mu-I)|P^c|\|_2^2
 \ \ge\ \int_{\mathbb R^4}
     \left|\mathrm d\frac{\sqrt{96}}{(1+|y|^2)^2}\right|^2\,\mathrm d^4y
 \ =\ 1536\pi^2\int_0^\infty\frac{u^2\,\mathrm du}{(1+u)^6}
 \ =\frac{256\pi^2}{5}.
$$
For each corner the covariant first differences dominate these scalar ones. Cauchy–Schwarz and the certified filter constant $1/10$ give
$$
        \liminf_N R_N^2\|L_{s,U}P^c\|_2
                  \ge\frac1{10}\frac{256\pi^2}{5(4\pi)}
                  =\frac{32\pi}{25}.
$$
The excess contains one half this squared norm, or one half its average over four corners. This proves the first assertion of (1). For the second, if a subsequence had bounded $N^4(\inf_{q=1}S_g-8\pi^2)$, choose admissible competitors within $N^{-5}$ of those infima. Their excess tends to zero. By the physical concentration result $R_N/N=r_N/\ell\to0$, contradicting the positive lower bound just proved. The claim concerns the original fine action, without assuming the approximating fields satisfy a field equation.
