# Nonsingularity of the full signed Ward fit at growing logarithmic-coupling separations

Use the original signed one-antiperiodic Wilson sea on the compatible strict-subpole refinements, $g^2=K/\log N$, $K>0$, and $-b/\beta\le m\le0$ with fixed $b<b_{\rm pole}$. Both projections have the **full** condition-RC mass-spinor spectator and the original unsplit currents. There are integers $L_N\to\infty$, $L_N^4/\beta\to0$, such that uniformly for $t\to\infty$, $t\le L_N$, the actual mixing components satisfy $-\tau_1>|\tau_2|$. The full RC fitting determinant $c_1\tau_2-c_2\tau_1$ is strictly positive. Moreover the full fitted mass obeys

$$
              \limsup_{N\to\infty} t|\mathfrak m_{N,t}|\le2 .          \tag{1}
$$

**Lower bounds on each measured spin projection and its derivative.** For this calculation divide each source by $g$ and use throughout the common color and clover units of the [magnetic fixed-gap calculation](critical_mass_signed_ward_magnetic_time.md). This scales both determinants equally and leaves the mass unchanged. Write $P_\pm=(c_2\pm c_1)/2$ for the two reflected full-probe correlations. For each fixed, separated integer gap $t$ with disjoint neighbors their lower limits, and the lower limits of their *negative central derivatives*, satisfy

$$
  \liminf_N P_\pm(t)\ge P_\pm^{\rm free}(t),\qquad
  \liminf_N[-\partial^cP_\pm(t)]\ge -\partial^c P_\pm^{\rm free}(t).       \tag{2}
$$

The right sides are massless infinite-volume Wilson–Maxwell pairings at the same fine-lattice gaps. The limits are uniform in the sea mass in the stated band.

Indeed fix one sign and a spatial averaging radius $R$. Let $X$ be that projected full row and $Y$ the same row with the original spatially transported gluino difference of multiplier $(1-\widehat a_R)^2$, where $a_R$ is the symmetric cube average. The [true signed mixed- and test-Gram limit](critical_mass_subpole_ward_sheet.md) applies to this fixed fourth-order filter, also at the two neighboring gaps. Thus both reflected mixed orderings and the test square tend to their free values. The reflected square of $X-Y$ is nonnegative, proving the first inequality on passing successively to $N\to\infty$ and $R\to\infty$. In the free Fourier integral the multiplier tends to one at every nonzero spatial momentum and is bounded by four. The integrals at each of these separated gaps are finite.

For the central derivative consider the same square of $X-Y$ in the physical transfer. Its reflected spectral weights are positive. For a transition of frequency $E$, oriented so that its weight evolves with $t$ as $e^{-tE}$, the negative central derivative multiplies the weight by $\sinh E$. Choose a fixed short disjoint gap $d$. For $E=-v<0$ the modulus of this contribution at $t$ relative to its weight at $N-d$ is

$$
             \sinh v\,e^{-(N-d-t)v}\le\frac{1}{e(N-d-t-1)},
                  \qquad N-d-t>1 ,                                  \tag{3}
$$

by $\sinh v\le ve^v$. The total square of $X-Y$ at $N-d$ is bounded by $C_R$ uniformly in the physical cutoff: reflection exchanges its parity projections with those at $d$, since the filter uses spatial transports on the gluino slice and preserves time reflection. The unfiltered squares at $d$ have the [full thermal upper bound](critical_mass_full_current_spatial_profile.md), and the filtered squares are bounded by their fixed-gap convergence. The triangle inequality in the positive reflected form proves the claimed bound for the difference. Positive-frequency derivative contributions to the square are nonnegative; the entire negative part costs at most $C_R/(N-d-t-1)$. Expanding the square and again using the mixed fixed-gap limits proves the second inequality in (2). There is no assumption on the low-energy spectral density of the unfiltered electric–electric pair.

**Mixing sign and determinant.** In the common units just specified, the two free quantities in (2) satisfy

$$
 \lim_{t\to\infty}t^4P_\pm^{\rm free}(t)=\frac{3}{16\pi^2},\qquad
 \lim_{t\to\infty}t^5[-\partial^c P_\pm^{\rm free}(t)]
                                 =\frac{3}{4\pi^2}.                   \tag{4}
$$

In the infinite-time limit the full temporal spin trace has integrand $2r e^{-2r}$ at rescaled spatial momentum of length $r$, by the electric and magnetic polarization sum of the [original clover trace](critical_mass_weak_torus_explicit_coefficient.md). Its integral against $r^2dr/(2\pi^2)$ is $3/(8\pi^2)$. The scalar spin trace has no vector-gluino contribution by odd Clifford trace, and its massless separated Wilson scalar residue is quartic in spatial momentum, giving $O(t^{-7})$ with central derivative $O(t^{-8})$. A central derivative on the full temporal trace introduces the leading factor $-2r/t$. The lattice-to-continuum dilation and exponential majorants are those of the magnetic fixed-gap calculation. This gives (4) for both projections.

Write $a_i=s_i+\tau_i$ for the measured magnetic-sink combinations. The magnetic theorem gives $t^5 a_1\to-3/(4\pi^2)$ and $t^5 a_2\to0$ on its slowly growing interval. By (2) take a common diagonal $L_N$ so that at every gap through $L_N$ each lower bound holds up to $L_N^{-10}$ and both magnetic asymptotics retain that theorem's accuracy. One can reduce this diagonal to impose $L_N^4/\beta\to0$. Thus (4) also gives the same lower limits on the two actual quantities after multiplication by their respective powers of $t$. Since $s+2\tau=(\partial^c c_2,\partial^c c_1)$ in exactly the original spin trace order,

$$
 \liminf_N t^5(-\tau_1\mp\tau_2)
 =\liminf_N t^5[-2\partial^c P_\pm+a_1\pm a_2]
 \ge\frac{3}{4\pi^2}.                                                 \tag{5}
$$

Both weights on the right side of the following determinant identity are consequently positive:

$$
 c_1\tau_2-c_2\tau_1
   =P_+(-\tau_1+\tau_2)+P_-(-\tau_1-\tau_2),\qquad
 \liminf_N t^9(c_1\tau_2-c_2\tau_1)\ge\frac{9}{32\pi^4}.            \tag{6}
$$

Restoring the common positive per-pair normalization multiplies (5) by that factor and (6) by its square. The numerator is exactly $a_2\tau_1-a_1\tau_2$. Since (5) gives $|\tau_2|<-\tau_1$, the determinant in (6) is also at least $2\min(P_+,P_-)(-\tau_1)$. Hence

$$
 |\mathfrak m_{N,t}|\le
     \frac{|a_1|+|a_2|}{2\min(P_+,P_-)} .                            \tag{7}
$$

Equations (2), (4), and the magnetic coefficient give (1) without an upper asymptotic for the electric–electric spin trace. These estimates prove full-probe regularity at the stated growing separations. They do not bracket the numerator or reach $t=N/3$.
