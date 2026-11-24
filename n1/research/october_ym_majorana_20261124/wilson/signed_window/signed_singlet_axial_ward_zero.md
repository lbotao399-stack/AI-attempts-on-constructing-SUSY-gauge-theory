# A zero of the original point-split singlet axial Ward mass at logarithmic running

Take the signed thermal Wilson–Majorana theory on the cubic $N^4$ torus with $g^2=K/\log N$, $K>0$. Use the [original Wilson action and charge normalization](../../../stage30_20261124/wilson/axial_mass/center_axial_law.md). With $U$ denoting the adjoint transport from $y=x+\hat\mu$ to $x$, put
$$
 P(x)=\tfrac12\bar\lambda(x)\gamma_5\lambda(x),\qquad
 A_\mu(x)=\tfrac14\big[\bar\lambda(x)\gamma_\mu\gamma_5 U\lambda(y)
                  +\bar\lambda(y)\gamma_\mu\gamma_5 U^{-1}\lambda(x)\big].
$$
The spin and adjoint colors are contracted with their original pairings. At the site $x=R\hat1$ on the spectator's time slice, measure
$$
 \frac{\big\langle\sum_{\mu\;\mathrm{coordinate\ axes}}
       [A_\mu(x)-A_\mu(x-\hat\mu)] P(0)\big\rangle_m}
      {2\langle P(x)P(0)\rangle_m}.                                    \tag{1}
$$
There exists a common $L_N\to\infty$, $L_N\le\sqrt N$, such that for every integer $R=R_N\to\infty$ with $R\le L_N$, (1) has a real zero $m=m_N$ satisfying $R_N m_N\to0$. More precisely, at $m=\tau/R$, $R$ times (1) converges to $\tau$ uniformly on every compact interval of real $\tau$. Its denominator is nonzero throughout that interval for large $N$.

**The finite-cutoff identity.** The local variation $\delta\lambda=i\alpha\gamma_5\lambda$ has unit Berezin Jacobian. Collect the edge terms of $\tfrac i2\bar\lambda[K,\alpha]\gamma_5\lambda$ in (9) of the cited axial law, where $K$ in this commutator is its centered Dirac hopping. The $xy$ and $yx$ terms together give $i[\alpha(y)-\alpha(x)]A_\mu(x)$. In the same formula write $R_{\mathrm W}=\tfrac12\sum_{\mu\;\mathrm{coordinate\ axes}}(2-T_\mu-T_\mu^*)$ for the Wilson term, where $T_\mu$ is the original covariant forward shift. The local coefficient of $i\alpha(x)$ in the remaining action variation is
$$
 2mP(x)+\bar\lambda(x)\gamma_5(R_{\mathrm W}\lambda)(x).
$$
Indeed the two terms in $\{R_{\mathrm W},\alpha\}\gamma_5$ are equal as Majorana quadratic forms, by transposition of the spin and real transport matrices and interchange of the Grassmann rows. The variation of the spectator divided by $i$ is $\alpha(0)\bar\lambda(0)\lambda(0)$. Thus the numerator of (1) is exactly
$$
 2m\langle P(x)P(0)\rangle_m+
 \langle\bar\lambda(x)\gamma_5(R_{\mathrm W}\lambda)(x)P(0)\rangle_m
 -\mathbf1_{x=0}\langle\bar\lambda(0)\lambda(0)\rangle_m.             \tag{2}
$$
The contact vanishes at the separated sites. The entire singlet Wilson insertion, which contains the axial anomaly upon renormalization, is retained. No topological subtraction enters (1). All correlators here are full Majorana cofactors integrated over the original links, including disconnected contractions.

**The temporal edge in the measured current.** For $m$ in a sufficiently small fixed closed interval around zero, the [fixed-negative-mass pressure bound](fixed_negative_mass_pressure.md), the [pure equal-time argument](signed_slice_gluino_hierarchy.md) and the [neutral multitime reduction](signed_multitime_gluino_singlets.md) give the corresponding flat infinite Wilson correlators at the same limiting bare mass, uniformly on this interval at each fixed set of offsets. For clarity, any sequence of masses has a convergent subsequence. The pressure error is uniform, the flat one-particle conjugation varies continuously in operator norm, and the limiting flat excitation symbol is invertible away from spatial momentum zero. The same occupation and bounded-row argument hence yields the vacuum at the subsequence limit. Equation (6) of the [electric spectral bound](physical_running_pressure.md) gives $\mathbb E\min(d^2/\beta,d)\le C$ uniformly in this interval. At $J_0=\lceil A_0\beta\rceil$ it therefore gives $\mathbb E(j-J_0)_+\le C$ and $\Pr(j>J_0)\le C/\beta$. Integrating the [clipping recurrence (4)](signed_electric_casimir_tail.md) as in the multitime argument gives $\mathbb E[(j-J_0)_+^p]\le C_p\beta^{p-1}$ for each fixed integer $p\ge1$. The concentration and integrable relative-kernel ratios needed for that reduction follow uniformly. Its proof permits arbitrary bounded products of rows conjugated by fixed powers of the one-slice Fock density and contracted into a singlet on that slice. Uniformity at fixed offsets follows by subsequence compactness and continuity of the flat coefficients, also at zero mass by the integrable bound $C/|p|$ for the four-dimensional free inverse.

For a spatial edge the entire source is an ordinary same-slice singlet. For a temporal edge, use the transfer basis $\gamma_0=\mathrm{diag}(I,-I)$. Both $C$ and $\gamma_5$ anticommute with $\gamma_0$ in this basis (for $C$ use $\gamma_0^TC=-C\gamma_0$). Thus $C\gamma_0\gamma_5$ is block diagonal. Its edge word uses two components of the same coherent half: two annihilations or two creations, by the [original coherent identification](../../../stage35_20261124/sources/physical_resolution_transfer_bound.md). Temporally fix this single slab, retaining the Gauss projector at the remote seam. For two annihilations move its upper bare annihilation down across the convolution; for two creations move its lower bare creation up across the convolution. These moves are exact on the full space by the [three-slice transfer identity (1)](signed_gluino_temporal_star.md). Within each pre-existing coherent half order the moved row adjacent to the convolution, including the Grassmann interchange signs. On the receiving slice keep its indicated side of the spatial Fock density. The actual temporal color transport is identity in this gauge and the two rows at the receiver contract to a singlet. If the spectator is on that slice the source is one joint coherent word with its original ordering. If it is on the other slice the result is two individually neutral bounded insertions, separated by one transfer. The receiving rows carry only the usual two half-powers of the Fock conjugation. Undoing the temporal gauge restores the original edge. This proves the fixed-offset comparison for both terms of the temporal divergence as well as its spatial terms. It preserves the genuine Noether current.

**Free coefficients at the mass endpoints.** At $m=\tau/R$, for fixed compact $\tau$-intervals, $R^3$ times the free Wilson propagator from zero to $R\hat1$ converges uniformly to
$$
 \tau\Delta_\tau(1)-\gamma_1\Delta_\tau'(1),\qquad
 \Delta_\tau(r)=\int_0^\infty e^{-s\tau^2-r^2/(4s)}
                                  \frac{ds}{(4\pi s)^2}.
$$
This is the Fourier transform of the continuum inverse with the original measure $d^4p/(2\pi)^4$. To verify the uniform limit, rescale the fine momentum by $R$. On $|p|\le L$ the rescaled symbol $R^{-1}D_W(p/R,\tau/R)^{-1}$ converges uniformly in $\tau$ away from $p=0$ and is bounded by $C/|p|$ near zero, using the sine part of its squared singular value. For fine-momentum dyadic shells of radius $s\ge L/R$, $L>2(1+\sup|\tau|)$, the inverse symbol and its derivatives of order $h$ are bounded by $C_h s^{-1-h}$. Near zero this follows from the explicit inverse with scalar part $m+\sum_\mu(1-\cos p_\mu)$ and vector part $i\gamma_\mu\sin p_\mu$. The complement of a fixed zero neighborhood is smooth with uniform bounds. A shell contributes at most $C_hs^3(1+Rs)^{-h}$ to the value at $R\hat1$ by integration by parts. Its rescaled tail vanishes as $L\to\infty$ for $h>3$. The same estimates with the Wilson multiplier $\sum_\mu(1-\cos p_\mu)$ insert two additional powers of $s$; the low rescaled region is bounded using $C|p|^2/R^2$. Hence the Wilson-term propagator at that separation is $O(R^{-5})$, uniformly for bounded $\tau$ (fix $L$ in this bound).

In the flat theory both one-point pseudoscalar traces, including the one with the Wilson multiplier, vanish by the spin trace. The Majorana bilinears supply half a Dirac loop; the sign from the fermion loop is minus. For $S$ the free propagator, $S(-x)=\gamma_5 S(x)^*\gamma_5$, and the color multiplicity is three. Consequently
$$
 \lim R^6\langle P(x)P(0)\rangle_{\rm flat,\tau/R}
       =-\tfrac32\operatorname{tr}_4
       [(\tau\Delta_\tau(1)-\gamma_1\Delta_\tau'(1))^*
        (\tau\Delta_\tau(1)-\gamma_1\Delta_\tau'(1))]
       =-6[\tau^2\Delta_\tau(1)^2+\Delta_\tau'(1)^2].                \tag{3}
$$
The negative radial derivative is strictly positive by the integral and is continuous on compact $\tau$-intervals. The modulus of (3) has a positive minimum there. The separated flat Wilson insertion in (2) is $O(R^{-8})$ by the two propagator bounds. Thus $R^7$ times the flat numerator differs from $2\tau R^6\langle PP\rangle_{\rm flat,\tau/R}$ by $O(R^{-1})$.

**One window and an actual zero.** For every integer $j$ include all sites and point-split words above for $2\le R\le j$. Fixed-offset uniform convergence gives $N_j\ge j^2$ increasing strictly such that all these full correlators differ from their flat values by at most $e^{-j}$ for all $N\ge N_j$, uniformly in the fixed bare-mass interval. Put $L_N=\max\{j:N_j\le N\}$ after the first threshold. Then $R^7e^{-L_N}\to0$ throughout the asserted window. For any compact $\tau$-interval, $|\tau|/R$ enters the fixed bare-mass interval, and (2)–(3) give the uniform signed limits for the denominator and the ratio. At finite $N$ the unnormalized functionals are real polynomials in $m$ for these even Euclidean axial products, and the positive thermal trace normalizes them. Reality also follows from the spin pseudoreality: complex conjugation of all four Euclidean gamma matrices is a single similarity preserving the trace products, and the real adjoint links are fixed. In particular normalized correlations are continuous across all background Dirac kernel strata. For any fixed $M>0$ the signs of (1) at $-M/R,+M/R$ are minus and plus. Choose the zero closest to zero in $[-1/R,1/R]$. Uniform convergence of the scaled ratio shows $R|m|\to0$. The cutoff Ward root uses a physical separation $\ell R/N\to0$ at fixed torus side $\ell$. Its equality to an anomaly-subtracted physical-scale critical mass and to a supersymmetry Ward root remains open.
