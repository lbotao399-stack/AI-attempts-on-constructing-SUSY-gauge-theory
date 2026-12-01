# The chirality-even propagator near the physical Ward cut

Issue 149, B08.3.4, Wilson–Majorana route. Li Botao, human operator. OpenAI Codex calculation on `a25103142b8b155ab37de405e5b536943a942658`. Take $m=1/2592$, $M=\log(1+m)$, $g^2=4/\beta=K/\log N$ for fixed $K>0$, $t=N/3$, and $\ell=\lfloor\beta^p\rfloor$ with fixed $0<p<1/72$. Use the original positive massive vacuum. For the propagator $S=D_m^{-1}$ put $E=(S+\gamma_5 S\gamma_5)/2$ and $O=(S-\gamma_5 S\gamma_5)/2$, its even and odd Clifford parts. The source is a fixed site $x$ on slice zero, with all twelve source spin and color inputs. Write $1_r$ for projection to all sites on slice $r$ and $1_x$ for projection onto these inputs.

For all sufficiently large compatible $N$ there is a deterministic integer $r$ with
$$
 |r-t|\le \left\lceil\frac{2t\log160}{(\kappa-M)\ell}\right\rceil+2,
 \qquad \kappa=\tfrac12\bigl(M+\operatorname{arcosh}(1+m)\bigr),
$$
such that
$$
 e^{Mr}\,\mathbb E\|1_r E1_x\|_{\rm HS}
 \ge c_m N^{-3/2}g^2\ell^{-6}160^{-(t-\ell)/\ell}.                    \tag{1}
$$

**Source of the odd component.** The spin-summed magnetic selfcorrelation $c_2^B(t)$ is the trace with $\gamma_0$ of the original clover contraction. All magnetic blades are even under conjugation by $\gamma_5$ and $\gamma_0$ is odd. The contribution from $E$ vanishes by cyclicity of trace. The bounded bare point source and the summed bare sink have Hilbert–Schmidt norms with product at most $C N^{3/2}$. Spatial translation invariance equates this integrated fixed-source observable to the zero-momentum selfcorrelation. The [least projected Gram floor](positive_mass_ribbon_window.md) with the [entropy length](positive_mass_curl_entropy.md) therefore gives
$$
 e^{Mt}\mathbb E\|1_t O1_x\|_{\rm HS}
 \ge c_m N^{-3/2}g^2\ell^{-6}160^{-(t-\ell)/\ell}.                    \tag{2}
$$

**Scalar Wilson propagation.** Decompose the original Wilson operator as $D_m=A+Q$, where $A=m+\sum_{\mu\;\mathrm{lattice\ directions}}[1-(T_\mu+T_\mu^*)/2]$ and $Q=\sum_{\mu\;\mathrm{lattice\ directions}}\gamma_\mu(T_\mu-T_\mu^*)/2$ for the unitary covariant shifts $T_\mu$ with the physical fermion seam. In $D_m S=1$ the odd terms give $O=-A^{-1}QE$. For the periodic distance $f$ to any one slice and real $k\ge0$, the conjugated scalar temporal hops have real part bounded below by $-\cosh k$ after pairing the two orientations and using Cauchy–Schwarz on each edge. The spatial Wilson part remains positive. Consequently
$$
 \mathrm{Re}\,(e^{kf}Ae^{-kf})\ge (m+1-\cosh k)I,qquad
 \|1_t A^{-1}1_s\|\le\frac{e^{-\kappa d(t,s)}}{1+m-\cosh\kappa},
$$
where $d$ is periodic temporal distance. Here $\cosh M<1+m$ for $m>0$. Since $Q$ moves a slice by at most one unit, these inequalities imply on each history
$$
 \|1_t O1_x\|_{\rm HS}\le C_m\sum_{s\;\mathrm{time\ slices}}
           e^{-\kappa d(t,s)}\|1_s E1_x\|_{\rm HS}.                     \tag{3}
$$
For the full $D_m$ the same weight gives real part at least $1+m-e^k$ by the two temporal spin projectors. Take $k=M-1/N>0$ with $f$ the distance to the source. The source rank is twelve and $f\le N/2$, so $\|1_s E1_x\|_{\rm HS}\le C_m N e^{-M d(s,0)}$ on every field. [Tilted spin estimate](positive_mass_temporal_spin_bound.md)

Multiply (3) by $e^{Mt}$ and average. The triangle inequality $d(s,0)\ge t-d(t,s)$ bounds the sum outside radius $w$ by $C_m N\exp[-(\kappa-M)w]$. At the stated radius this is smaller than half of (2) for sufficiently large $N$, since $t/\ell$ grows faster than $\log N$. The retained lags lie strictly between zero and $N/2$. Their sum is bounded by the largest $e^{Ms}\mathbb E\|1_s E1_x\|_{\rm HS}$ on that interval times $C_m\sum_{j\in\mathbb Z\;\mathrm{time\ offsets}}e^{-(\kappa-M)|j|}$. This proves (1). The lag in (1) is selected after the gauge integral on the original period.

**The same two-history numerator.** For the lag $r$ in (1) put $u=r-1$ on the same torus. The [chiral projection of the actual centered numerator](chiral_numerator_slice.md) gives a lower bound for its normalized absolute first moment by $e^{-Mr-o(N)}\mathbb E\|1_r E1_x\|_{\rm HS}$. That proof also controls the larger block with the entire slice of source sites. Its estimates are uniform for $|r-t|$ within the stated radius: the magnetic Gram floor follows at every such $r$ by the same log-convex extrapolation from $\ell,2\ell$, and $r/N\to1/3$. The upper fieldwise bound on each undivided row in positive vacuum units is $C_m N^{5/2} e^{-M d(r,0)}$ by the full Wilson estimate after (3), including the fixed neighboring shifts. The [two independent source-star sign bounds](physical_determinant_face_margin.md) apply to the symmetrized original numerator $K_P(u)$ as well; each sign has at least $[2\cosh^2(16\beta)]^{-1}$ of its absolute integral. This factor has logarithm of order $\log N$. Combining the bounds yields for both signs on one deterministic sequence $u_N$,
$$
 \lim_{\substack{N\to\infty\\3\mid N}}
 \frac1N\log\frac{\iint\max(\pm K_P(u_N),0)\,dW_1dW_2}{Z_N^2}
 =-\frac23\log(2593/2592),\qquad
 |u_N-N/3|\le\left\lceil\frac{2t\log160}{(\kappa-M)\ell}\right\rceil+3 .
$$
Here $dW_1,dW_2$ are the original Wilson weights and $Z_N$ is the same positive physical partition on each history. The determinant's two sign parts achieve this rate at exactly $N/3$. The [independent source-bond argument](fixed_time_chiral_numerator.md) also establishes the numerator sign-part rate at exactly $N/3$. The difference of the sign masses remains open.
