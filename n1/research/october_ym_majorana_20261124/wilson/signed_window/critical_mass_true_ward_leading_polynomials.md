# Exact degrees and leading signs of the full Ward numerator and fitting determinant

On the actual one-antiperiodic thermal torus at $t=N/3$, with $3\mid N$ sufficiently large, let $Z_m$ and $Z_{\rm g}$ be the original signed Wilson–Majorana and pure Wilson partitions at the same $\beta>0$. Write $B=s_2\tau_1-s_1\tau_2$ and $D=c_1\tau_2-c_2\tau_1$ for the full condition-RC numerator and fitting determinant. The two rescaled measurements are polynomials in $z=m+4$ of exact degrees

$$
 \deg[(Z_m/Z_{\rm g})^2 B]=12N^4-2t,\qquad
 \deg[(Z_m/Z_{\rm g})^2 D]=12N^4-2t-1 .                             \tag{1}
$$

Both leading coefficients are strictly positive for every $\beta>0$. Thus neither polynomial vanishes identically on any bare-mass interval at the prescribed time $N/3$. Across any countable collection of these physical cutoffs with fixed running $K>0$, outside at most countably many scaled coefficients $b$ the exact fit at $m=-b/\beta$ is defined and nonzero at every cutoff where the thermal partition is positive. The exceptional set can depend on $K$.

**Static temporal projections.** For a time separation $l<N/2$, normalize the original undifferenced mass correlations by $Z_m/Z_{\rm g}$. The shortest Wilson inverse path in the spatial sum has exactly $l$ forward steps and no spatial displacement. Its spin projector is $P_+=(I+\gamma_0)/2$, its color is the straight adjoint transporter, and the common power is $z^{6N^4-l-1}$, by the [undivided hopping calculation](critical_mass_true_mixing_hopping.md). Define $E_l,H_l$ as its two contributions to the leading temporal-spin-trace coefficient $c_2$, from equal electric and equal magnetic blades respectively, in the original common units. The magnetic blades commute with $\gamma_0$ and the electric blades anticommute. Each magnetic blade maps the range of $P_+$ into positive temporal spin and each electric blade into negative temporal spin. The mixed electric–magnetic trace vanishes in both projections, since its two ends have opposite temporal spin and both trace projectors are diagonal there. Within each sector the normalized spin trace is diagonal in the three planes: the equal magnetic trace has sign plus and the equal electric trace has sign minus, the latter being precisely the time-reflection sign of its electric face. Thus the leading pair $(c_1,c_2)$ is $(H_l-E_l,H_l+E_l)$, with positive reflected autocorrelations for the two coefficients.

For the electric coefficient $E_l>0$ the exact charged-neutral static-adjoint transfer proof is given in the hopping calculation. For the magnetic coefficient the open operator is simply multiplication by the three spatial magnetic-clover components at the charged site, with common positive injective padding. Its action on the neutral constant is a nonzero adjoint-valued function: in one plane choose a spatial link on the outer side of one leaf of its four-leaf clover which belongs to no other leaf, set all other links to identity and choose this link to have nonzero imaginary part. The corresponding clover is nonzero on a positive-measure open set. The spatial Wilson multiplier is strictly positive, the pure kinetic convolution has positive eigenvalues on every representation, and the neutral and charged Gauss sectors are preserved. One can test a constant through the kinetic convolution because that constant is an eigenfunction; multiplication by the spatial Wilson factor commutes with the magnetic clover and is invertible at finite volume. The charged-neutral reflected spectral sum therefore gives $H_l>0$ at every disjoint interior separation in use here.

**Multiplication of the actual leading pairs.** The identities $T_0=\gamma_0\chi^E$ and $S_0+T_0=\gamma_0\chi^B$ interchange the scalar and temporal traces. At $l=t-1$ they supply the leading coefficients at power $z^{6N^4-t}$ of the two normalized central-difference vectors:

$$
 (Z_m/Z_{\rm g})\tau:\;(-E_{t-1}/2,E_{t-1}/2),\qquad
 (Z_m/Z_{\rm g})(s+\tau):\;(-H_{t-1}/2,-H_{t-1}/2).                \tag{2}
$$

The $t+1$ path and reverse thermal windings are strictly longer. At $l=t$ the normalized undifferenced mass column has leading pair $(H_t-E_t,H_t+E_t)$ one power lower. Since $B=(s+\tau)_2\tau_1-(s+\tau)_1\tau_2$, the two leading coefficients in (1) are exactly

$$
                    \frac{H_{t-1}E_{t-1}}{2},\qquad H_tE_{t-1}.      \tag{3}
$$

This also gives the original finite-cutoff static slope

$$
             \lim_{m\to+\infty}\frac{\mathfrak m_{N,t}(m)}{m+4}
                                =\frac{H_{t-1}}{2H_t}>0 .            \tag{4}
$$

**Logarithmic running.** At $\beta=4\log N/K$, both leading coefficients in (3) have logarithm divided by $N$ tending to zero. For $E_l$ this is the [pure electric static bound](critical_mass_true_mixing_hopping.md). For $H_l$ its divided-clover static correlation at each fixed disjoint gap tends to the pure infinite-lattice magnetic Maxwell autocorrelation by the same finite-patch law. A photon with small spatial momentum along axis 3 and transverse polarization in direction 1 has nonzero $31$ curl, also on a nearby open patch. This reflected positive amplitude exists below each positive fine energy, giving a lower bound $c_\epsilon e^{-\epsilon l}$ for the free static correlation at every fixed disjoint $l$. The true positive charged-neutral transfer sum is log-convex in the marked arc length. The short-gap upper is uniform by the one-face moments, also at every later gap by pure-measure Cauchy–Schwarz on the two clovers and unitarity of the straight transporter. From a fixed initial gap to a sufficiently large fixed gap the resulting log secant is at least $-2\epsilon$ eventually. Continuing it to fixed positive fractions of the period and restoring the common $g^2$ proves $N^{-1}\log H_l\to0$ there, including their neighboring gaps. Log convexity now bounds $\log H_t-\log H_{t-1}$ between the secants from two fixed fractions strictly to either side of $1/3$. Both secants tend to zero. In particular

$$
            \lim_{N\to\infty}\lim_{m\to+\infty}
                   \frac{\mathfrak m_{N,N/3}(m)}{m+4}=\frac12 .       \tag{5}
$$

The finite exception statement follows directly from (1) after the linear substitution $m=-b/\beta$, with at most $24N^4-4t-1$ real exceptional masses in the union at one cutoff. These positive leading coefficients concern the static limit of the true finite-cutoff polynomials. Their signs do not determine a sign bracket in the physical negative-mass window.
