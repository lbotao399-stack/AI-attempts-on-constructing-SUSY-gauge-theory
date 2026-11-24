# The signed fermionic pressure from positive-mass integration

OpenAI Codex for Li Botao. Let $Z_m$ be the original thermal adjoint Wilson–Majorana partition and $Z_{\rm g}$ the pure partition at the same plaquette coefficients. On the cubic $N^4$ torus assume $\beta\to\infty$, $N\ge2\lceil(\log\beta)^2\rceil$, and multiply each of the six plaquette orientations by a positive constant from a fixed compact subinterval of $(0,\infty)$, allowing their values to vary with $N$. For every real $m_N\to0$ in the signed transfer interval,
$$
 \lim_{N\to\infty}\frac1{N^4}\log\frac{Z_{m_N}}{Z_{\rm g}}
 =3\int_{[-\pi,\pi]^4}\log\!\left[
   W(k)^2+\sum_{\mu\;{\rm axes}}\sin^2 k_\mu\right]
                  \frac{d^4k}{(2\pi)^4},\qquad
 W(k)=\sum_{\mu\;{\rm axes}}(1-\cos k_\mu).                       \tag{1}
$$
This comparison of vacuum pressures requires no bound on the negative vacuum variation at $m_N$. With periodic gauge links and one antiperiodic-time Majorana, the transfer mass comparison below uses the same action and the unchanged spin seam.

## Fixed positive masses

For $m>0$ the Hermitian part of $D_W(m)$ is at least $mI$, hence its least singular value is at least $m$ at every gauge configuration. All physical Pfaffians have positive orientation there. The largest singular value is at most $m+12$ by the eight nearest-neighbor hopping projector norms and the diagonal. Thus
$$
 m^{6V}Z_{\rm g}\le Z_m\le(m+12)^{6V}Z_{\rm g},\qquad V=N^4.    \tag{2}
$$
The exponent is half the $12V$ fine spin-color dimension. At fixed $m>0$ and positive orientation-dependent multipliers the true log partition is convex under a common fractional change of all plaquette coefficients, because the original Pfaffian is pointwise positive and independent of those coefficients. Lower all stiffnesses by one half. By (2) and the [pure pressure comparison](pure_su2_pressure_ratio.md), the log ratio costs $C_m V$ uniformly for the specified compact multipliers. The convex slope bounds the original expectation of the total plaquette energy, with its multipliers, by $C_m V/\beta$. Positivity of individual defects, their translation invariance, and the fixed lower multiplier bound make the mean of each of the six plaquette defects at any one site at most $C'_m/\beta$.

At fixed $m$ this makes each bounded local tree patch converge in probability to identity: an unpinned off-tree link is a product of finitely many conjugated plaquettes in its ordered tree filling, and the mean of each fundamental chord tends to zero by Cauchy–Schwarz. The norm of the inverse is at most $1/m$. At a fixed site it follows that its diagonal spin-color trace tends in expectation to the free infinite-lattice value. In detail, for any sequence of good patches converging to identity on successively larger boxes, a subsequential bounded kernel limit solves the free equation $(m+D_{W,\infty}(0))G=\delta$ by locality. The free symbol is smoothly invertible on the entire Fourier torus; multiplication by that inverse in Fourier distributions gives a unique bounded solution. The usual diagonal selection then promotes this deterministic convergence to convergence in probability in the original positive ensemble. The bound $1/m$ gives convergence in mean. A temporal seam can be placed outside the patch by a spin trivialization, preserving this diagonal trace.

Pointwise positive-mass Pfaffian differentiation and translation invariance now give
$$
 \frac{1}{V}\partial_m\log Z_m
  =\frac12\left\langle \operatorname{tr}_{12}D_W(m)^{-1}(0,0)
                \right\rangle_m
 \longrightarrow
 6\int_{[-\pi,\pi]^4}
 \frac{m+W(k)}{(m+W(k))^2+\sum_{\mu\;{\rm axes}}\sin^2 k_\mu}
 \frac{d^4k}{(2\pi)^4}.                                          \tag{3}
$$
The right side is the derivative of the expression in (1) with $W$ replaced inside the logarithm by $m+W$. The same finite-volume logarithmic derivative is bounded in magnitude by $6/m$, uniformly in the lattice, so it may be integrated on any $[\delta,M]$ with $0<\delta<M<\infty$. At large $M$, (2) bounds $|V^{-1}\log(Z_M/Z_{\rm g})-6\log M|$ by $6\log(1+12/M)$. The corresponding free integral differs from $6\log M$ by $O(1/M)$ as well. Integrate (3) from $\delta$ to $M$ at fixed endpoints, then let $M\to\infty$. This proves the limiting pressure formula at each positive $\delta$.

## Zero mass and the original signed transfer

For the canonical Fock density, increasing the mass from zero to $\delta>0$ multiplies each unoccupied eigenvalue factor $b$ of the spatial Wilson matrix by $(b+\delta)/b$, with $1\le b\le7$. Its pairing congruence is unchanged. For $-1/2592\le m\le0$ use the corresponding factor $(b+m)/b$. The [positive transfer comparison](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) thus gives
$$
 1\le Z_\delta/Z_0\le(1+\delta)^{6V},\qquad
 (1+m)^{6V}\le Z_m/Z_0\le1 .
$$
Here the original $D_W$ normalization uses the canonical determinant in the transfer; the hopping change of variables cancels its $(2\kappa)^{6V}$ factor. The six fixed orientation coefficients are spatial multiplication or positive temporal Wilson convolutions independent of the mass, with the same transfer at each time step. The eigenvalue min–max comparison therefore applies to these coefficients too. For sufficiently small $\delta>0$ it stays inside the declared transfer interval.

The free integral at $\delta$ tends to (1) as $\delta\downarrow0$: the only zero is at $k=0$, the integrable dominating singularity for the logarithm there is bounded by $C+2|\log |k||$. The uniform vacuum ratios give the same limit at $m_N\to0$ of either sign. Consequently the Pfaffian contribution to a ratio of any two such fixed-multiplier pressures is $o(V)$, even when the two mass choices both tend to zero through different parts of the transfer interval. This proves (1).
