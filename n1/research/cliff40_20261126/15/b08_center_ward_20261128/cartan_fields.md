# Both Ward integrand signs at the physical bare-mass endpoints

Human operator Li Botao. OpenAI Codex, original mixed-history calculation. The constant noncommuting weak fields and the restricted-measure corollary are due to the distinct AI reviewer transfer_review. Input `6e6b8a885167a7d4005d531344b4b8f713c34380`, task cliff40-15, Issue 149. Keep the [two original spin traces, orientations and centered difference](../b08_numerator_conditioning/mass/full_ward_numerator_calibration.md). Take $3\mid N$, $N\ge36$, $t=N/3$, $|m|\le1/2592$, $\beta=4\log N$. Each of the two histories has its own gauge field, clovers and oriented Pfaffian.

## The magnetic history

In the spatial $12$ plane set $U_2(x)=\exp(-2\pi i\sigma_3 x_1/N^2)$ and $U_1(x)=\exp(2\pi i\sigma_3 x_2/N)$ at $x_1=N-1$. All other links are the identity. The seam factors cancel the jump of $U_2$ at $x_1=N-1$; the last corner differs in angle by an integer multiple of $2\pi$. Every positive $12$ plaquette is therefore $\exp(-2\pi i\sigma_3/N^2)$. In the original basis $T_3=-i\sigma_3/2$ the only clover component is the spatial constant $b=2\sin(2\pi/N^2)$, including all four leaves.

Adjoint transport fixes color 3 exactly. Both clovers select this invariant block, and the spatial sink sum selects zero spatial momentum. Put $a=1+m$. On the two eigenspaces of the temporal gamma matrix, the antiperiodic one-dimensional inverses at separation $0<u<N$ have scalar values
$$
 G_+(u)=\frac{a^{N-u-1}}{1+a^N},\qquad
 G_-(u)=-\frac{a^{u-1}}{1+a^N}.
$$
Indeed the temporal forward shift and its inverse both have $N$th power $-I$. Multiplying the finite geometric series by $a$ minus the appropriate shift gives $a^N+1$.

For the rest of the field calculation divide each history's readouts by its own oriented vacuum Pfaffian and omit the common positive Wilson weight. The restored factors are included below. The original magnetic source matrix is $\gamma_1\gamma_2$. It commutes with $\gamma_0$, squares to $-I$, and the Majorana spin trace has the prefactor $-1$. The two projections of the magnetic mass insertion and those of the supercurrent obey
$$
\begin{aligned}
 c_1&=2b^2(G_++G_-)(t), & c_2&=2b^2(G_+-G_-)(t),\\
 \tau_1&=\tau_2=0, &
 s_i&=-\frac{a-a^{-1}}2\,c_i\quad(i=1,2).
\end{aligned}
$$
In the last identity $S_0$ inserts one more $\gamma_0$. The centered difference of $G_+$ is $-(a-a^{-1})G_+/2$, and that of $G_-$ is $(a-a^{-1})G_-/2$. These identities keep both thermal images.

For this first history and **any** second history, substituting into the ordered products $s_2\tau_1-s_1\tau_2$ and $c_1\tau_2-c_2\tau_1$ makes the first equal to $(a-a^{-1})/2$ times the second. Interchanging histories gives zero for both reversed products because the magnetic mixing current vanishes. The same ratio holds for the symmetrized integrands wherever the denominator is nonzero.

## The electric history and its sign

On every spatial slice let the direction-1 link be $\exp(-i\sigma_3\phi_s)$, where $s$ is time, $\phi_1=\epsilon_N$, $\phi_{t-2}=\pm\epsilon_N$, $\epsilon_N=\sin(\pi/(2N))/16$, and the other angles are zero. All other links are identity. The only clover component is electric:
$$
 e(s)=\sin(\phi_{s+1}-\phi_s)+\sin(\phi_s-\phi_{s-1}).
$$
Thus $e(0)=\sin\epsilon_N$, $e(t-1)=\mp\sin\epsilon_N$, and $e(t)=e(t+1)=0$. Color 3 again sees the full free thermal propagator. The probe inserts $\gamma_0\gamma_1$ and the mixing current inserts $\gamma_1$. The trace before the earlier centered-difference factor $-1/2$ is $2(G_--G_+)$ in the first projection and $2(G_-+G_+)$ in the second. Consequently the ordered determinant in these two histories, after division by their vacuum factors, equals
$$
 -4b^2e(0)e(t-1)
 \big[G_+(t)G_+(t-1)+G_-(t)G_-(t-1)\big].
$$
The bracket is strictly positive. Symmetrizing divides the expression by two. Multiplication by $(a-a^{-1})/2$ gives the corresponding numerator. Both choices of sign occur for each integrand at either nonzero physical mass endpoint.

For the magnetic history, along any static interpolation of the spatial links from identity, temporal Fourier transformation gives $\gamma_0D_W(p_0)=H+i\sin(p_0)I$ with $H$ Hermitian. This follows from $D_{\rm spatial}^\dagger=\gamma_0D_{\rm spatial}\gamma_0$; the temporal scalar term is real. The antiperiodic frequencies exclude zero. If $p_0=\pi$ on an odd period, $\operatorname{Re}D_W\ge(m+2)I>0$. Thus the oriented Pfaffian remains positive from its free value. For the electric field the free squared singular values exceed or equal
$$
 m^2+4(1+m)\sin^2(\pi/(2N)).
$$
To see this, expand $[m+\sum_\mu(1-\cos p_\mu)]^2+\sum_\mu\sin^2p_\mu$; the distinct-direction cross terms are nonnegative. The perturbation of the two direction-1 hops has norm at most $4\sin\epsilon_N$. This is strictly below the free gap on the whole cap. The path scaling all electric angles to zero stays nonsingular. Restoring the two Pfaffians and the actual Wilson weights hence preserves the signs. Continuity gives open subsets of the original two-history configuration space on which each inequality is strict.

## Arbitrarily small Wilson action and the October kernel

Replace the quantized magnetic flux by the spatially and temporally constant links $U_1=\exp(-i\theta\sigma_1)$, $U_2=\exp(-i\theta\sigma_2)$, with other links one. The four $12$ leaves have equal third quaternion component $2\cos^2\theta\sin^2\theta$ and opposite pairs of first and second components. The single nonzero clover color is $\sin^2(2\theta)$ along $T_3$. For $\theta\ne0$ near zero divide the two magnetic insertions by $\sin^4(2\theta)$. Their remaining propagator converges to the free one, with the original seam and mass fixed. Scale the electric pulse angles to zero independently. Their color-3 propagator stays exactly free. After these explicit positive factors are removed, both endpoint determinants and numerators tend to the nonzero signed limits computed above. The restored Pfaffians tend to their positive free values. For each admitted $N$ and either physical endpoint there are therefore open sets of both signs **in every neighborhood of the vacuum pair**, even after imposing any positive upper bound on the Wilson action.

For any fixed coarse output field at any one admitted October step, the finite tag probabilities are nonnegative and sum to one. Each product of normalized exponential bond noises is strictly positive. The resulting likelihood is strictly positive at every fine field. Multiplying the two fine measures by the two original coarse-output likelihoods preserves the positive measure of all the open sign sets just constructed. The same reasoning applies through any fixed finite history of these kernels, with the actual level sizes and running parameters. Thus a fieldwise sign on a small-field region cannot supply either sign of the integrated physical Ward numerator, even with this coarse observation. [October kernel definition](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Block.lean) · [Recovered kernel and tag comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2144f6f88e5c2a404dcf7083e29d1a7f72432c86/n1/research/october_ym_majorana_20261124/october/OctoberOutputComparison.lean)

For a probability mixture supported on the quantized magnetic fixture and the electric fixture with one fixed pulse sign, both with positive mass, the electric rows satisfy $c_i=0$ and $s_i=-\tau_i$. The integrated rows therefore satisfy $s_i=-(a-a^{-1})c_i/2-\tau_i$, including their respective Pfaffians. Its Ward ratio is exactly $(a-a^{-1})/2$ and is regular through $m=0$. This fixture has Haar measure zero. On the full original Wilson law the missing quantity is the relative weight of the opposite signs. No B08.3 credit follows. [Distinct analytic review](reviews/cartan_fields.md)

## Lower bounds for the two actual sign-part integrals

For the real symmetrized numerator or determinant integrand $K$, let $K_+=\max(K,0)$ and $K_-=\max(-K,0)$. In this section the integral includes both independent unnormalized Wilson weights and both oriented Pfaffians in their original positions in $K$. At each physical endpoint, each sign part has a positive lower bound **after integrating on the original compact lattice**. The explicit all-period bound, the exact constants and the upper bound on the relative cancellation are in the [separate calculation](reviews/endpoint_parts.md).

A stronger asymptotic bound at the same two fixed masses is
$$
 \liminf_{\substack{N\to\infty\\3\mid N}}
 \frac{\log\int K_\pm}{N^4\log N}\ \ge\ -18 .
$$
Here the logarithm is taken after the two-history integration. Division by the original $Z_N^2$ gives the same lower rate, since $0<Z_N\le13^{6N^4}$.

Keep the two fixed noncommuting magnetic links from the preceding section only on time slices $-1,0,1,t-2,t-1,t,t+1,t+2$ modulo $N$. The original three sink times and the point probe retain their magnetic clovers and have zero electric clover. Take fixed small pulse angles for the electric background. For either endpoint set $E=|\log(1+m)|>0$. The free inverse between any two time slices has norm bounded by a constant depending on $m$ times $\exp(-E\operatorname{dist}_N(s,u))$. Spatial Fourier inversion gives this precise exponent: with $a=1+m$, $W=\sum_i(1-\cos p_i)$ over the three spatial axes and $A=a+W$, the free scalar denominator is $2A(\cosh\omega-\cos p_0)$, with
$$
 2A(\cosh\omega-\cosh E)
 =(2+a-a^{-1})W+2\sum_{\substack{i<j\\\mathrm{spatial\ axes}}}
                 (1-\cos p_i)(1-\cos p_j)\ge0 .
$$
The inverse scalar symbol has infinite-time coefficients $e^{-\omega|u|}/(2A\sinh\omega)$. Summing the antiperiodic images and applying the original range-one numerator gives the slice bound including the seam.

The two localized backgrounds change only spatial hops on at most eight slices. In the Neumann series for the inverse, every intervening slice sum consequently has at most eight terms. The triangle inequality for time distance preserves the full exponential in each term. Sufficiently small fixed link angles thus give a convergent series with error bounded by a constant times the angle times $e^{-E\operatorname{dist}_N}$. In the magnetic history the two curvature factors contribute $b^2=\sin^4(2\theta)$ to each nonzero reference row. The electric history still selects the free color. The larger of the two thermal images in the exact mixed determinant is at least $e^{-Eu}/(2a)$ at both required separations. Choose the fixed magnetic angle small enough that the magnetic inverse correction preserves both strict mixed signs. Their magnitudes have lower bounds equal to positive constants depending only on the fixed angles and endpoint mass times $e^{-2Et}$. The link-angle error enters after the magnetic curvature factors have been extracted.

Now allow every link to vary within quaternion distance $r=1/(N\log N)$ of its reference link. Use on slice blocks the weight $\exp[(E-1/N)\operatorname{dist}_N]$. The weighted row-sum norm of each reference inverse is bounded by $C_m N$, and its weighted block supremum by $C_m$. A range-one perturbation of size $r$ has weighted row-sum norm at most $C_m r$. Keeping the final inverse factor in block supremum in the resolvent series gives a block error at separation $u$ bounded by $C_mNr e^{-E\operatorname{dist}_N(0,u)}$. The change of each endpoint clover is at most $8r$. Average the spatial probe origin independently on the two histories. Its source map has norm bounded by the maximum local norm times $N^{-3/2}$; the spatially summed sink map has the factor $N^{3/2}$. Uniformly on either pair of balls the projected determinant and numerator therefore retain their respective reference signs and margins for all sufficiently large $N$. Translation invariance and convexity of the two sign-part functions lower-bound the original point-probe integrals by these spatially averaged sign-part integrals.

Product Haar measure permits arbitrary vertex gauges on a rooted spanning tree. Fixing its $N^4-1$ links to the corresponding reference values leaves $3N^4+1$ independent Haar variables in each history. Each distance-$r$ ball on a link has measure at least $r^3/16$. The gauge-extended pair of neighborhoods consequently has measure at least $(r^3/16)^{6N^4+2}$. Gauge-invariant contractions keep their signs throughout. The localized reference action is $O(N^3)$, and changing all its links by $r$ increases the Wilson plaquette price by at most $24N^4r$ per history. On these neighborhoods the positive oriented Pfaffians have a fixed lower bound per lattice degree of freedom, by the endpoint free gap and the uniformly small operator perturbations. Taking logarithms gives the displayed $-18$. The sign of $\int K_+-\int K_-$ is still open. [Independent rate and Fourier analysis](reviews/endpoint_rate.md) · [Independent localized-field review](reviews/flux_rate.md)
