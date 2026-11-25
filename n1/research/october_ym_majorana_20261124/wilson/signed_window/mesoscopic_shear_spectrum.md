# Joint energy and momentum of the Wilson shear insertion

Use the original shear $T_{12}$ from the [supercurrent variation](mesoscopic_stress_multiplet.md), centered in the thermal Wilson ensemble. Fix $K>0$, $g^2=K/\log N$, $m_N\to0$ and $-d_0(\beta)/2\le m_N\le1/2592$. At diverging fine scales $R\le L_N$ on its common microscopic diagonal, the joint transition measure of the source converges, after multiplying the weight by $R^8$ and the fine energy and momentum by $R$, to
$$
 \frac{3}{512\pi^5}\,\mathbf1_{E\ge|\mathbf p|}
 \left[\frac12(E^2-|\mathbf p|^2)^2
       +\frac12(E^2-|\mathbf p|^2)(p_1^2+p_2^2)
       +\frac23p_1^2p_2^2\right]dE\,d^3\mathbf p .                 \tag{1}
$$
Here $E$ is the rescaled energy difference of a transition and $\mathbf p$ its rescaled spatial momentum difference, using the Brillouin representative before dilation. Convergence holds against continuous compactly supported functions. The energy marginal of (1) is $15E^7\mathbf1_{E>0}\,dE/(2\pi^4 7!)$. Consequently the limiting mass of the energy cap $E\le1$, including all momenta, is $15/(2\pi^4 8!)$.

**Original transfer measure.** Use the positive physical transfer $T_m$ and pad the centered shear by a fixed number $d$ of steps just as for the [reflected Wilson Gram](reflected_physical_ward_gram.md). Let $A$ be its actual source kernel at the spatial origin. Centering subtracts its thermal scalar multiple of $T_m^d$. Take a common spectral basis for the commuting spatial shifts and $T_m$, whose eigenvalues $\lambda_i$ are strictly positive. For each ordered pair of eigenstates put unscaled weight
$$
  (\operatorname{Tr}_{\rm phys}T_m^N)^{-1}\lambda_i^{N-2d}
                                    |\langle j|A|i\rangle|^2
$$
at energy $\log(\lambda_i/\lambda_j)$ and at the spatial momentum difference with sign chosen for the Fourier character $e^{i\mathbf p\cdot\mathbf x}$. The difference is unchanged by choosing the other sign in (1). The tilted total weight is finite at every interior empty time gap. Inserting a spatial translation on one side gives the corresponding two-site reflected correlation exactly by the positive spectral expansion. The shear is even under time reflection: its electric clovers occur in pairs, its magnetic clovers are even, and reversal of the fermion order and the spatial gamma reflection preserve the spatial two-sided derivative bilinear. Equivalently one can take the ordered reflected adjoint of the whole finite cluster. Its separated continuum kernel is the same shear by Euclidean reflection of the free fields. Constant time offsets from padding disappear after dividing the displacement by $R$.

For each $t>0$ and spatial $\mathbf x$, the transform with empty time gap $\lfloor Rt\rfloor$ and lattice displacement $\lfloor R\mathbf x\rfloor$, multiplied by $R^8$, tends to the shear covariance (2) of the cited proof at $(t,\mathbf x)$. The convergence is uniform on compact spatial sets and compact time intervals away from zero by the off-diagonal estimates and common diagonal.

**Tightness of the tilted measures.** Tilt the dilated measure at the time $t_R=\lfloor Rt\rfloor/R$. Its energy tails at $|E|>B$ are bounded by $C_t e^{-tB/4}$ for all large $N$ by comparing the integer gaps near $Rt/2$ and $3Rt/2$ to the central gap. To control spatial momenta despite the integer sampling, take a fixed small $h>0$, $m=\lfloor hR\rfloor$, and average the spatial transform by the product of the three triangular probability weights of half-width $m$ on the fine sites. This multiplies the positive measure by the product over the three axes of
$$
  \left|m^{-1}\sum_{\substack{j=0,\ldots,m-1\\\mathrm{lattice\ sites}}}
                    e^{ij p_i/R}\right|^2 .
$$
The product is in $[0,1]$. In a Brillouin representative $|p_i|\le\pi R$, each factor is bounded by $\min(1,\pi^2R^2/(m^2p_i^2))$. Thus the product is at most $1/2$ outside a cube of radius $4\pi/h$ for all large $N$. The difference of the unaveraged total mass and this average tends, as $h\downarrow0$ after the lattice limit, to zero by compact uniform convergence and continuity of the limiting shear kernel at $(t,0)$. The tilted masses are jointly tight. This step permits replacing each floored spatial displacement by its precise rescaled argument in the characteristic function; on compact momenta the difference tends to zero. The two surrounding time tilts similarly justify using exact time arguments in the limit. At any chosen time tilt, subsequential limits then have the same mixed Laplace–Fourier transforms for all positive times. Uniqueness follows by spatial Fourier uniqueness and bilateral Laplace uniqueness on each open time interval. Removing the tilt gives the asserted vague convergence; for $E\le1$ the tilt also controls the entire negative tail and all momenta.

**Inverting the transform.** In the Lebesgue convention of the [October trace spectral calculation](../../october/trace_spectrum_and_wick.md) one has, for $t>0$,
$$
 \int_{E\ge|\mathbf p|}e^{-tE+i\mathbf p\cdot\mathbf x}\,dE\,d^3\mathbf p
       =\frac{8\pi}{(t^2+|\mathbf x|^2)^2}.
$$
The energy integral gives $e^{-t|\mathbf p|}/t$ and the radial three-dimensional transform gives the displayed expression, including at $\mathbf x=0$. Multiplication by $E^2-|\mathbf p|^2$ acts on this expression by the Euclidean Laplacian $\Delta$ in $t,\mathbf x$. The remaining spatial multipliers act by the corresponding derivatives. For $s^2=t^2+|\mathbf x|^2$ the differentiated identity is
$$
 \frac{3}{512\pi^5}
 \left[\tfrac12\Delta^2-\tfrac12\Delta(\partial_1^2+\partial_2^2)
                         +\tfrac23\partial_1^2\partial_2^2\right]
             \frac{8\pi}{s^4}
 = \frac{15}{2\pi^4s^8}
     \left[(1-2x_1^2/s^2)(1-2x_2^2/s^2)+4x_1^2x_2^2/s^4\right] .
$$
This is exactly the original shear covariance, which proves (1). The angular averages of the squared components and the quartic mixed component at radius $v$ are $v^2/3$ and $v^4/15$ respectively. At fixed energy set $v=|\mathbf p|/E$. The angularly averaged radial integral is
$$
 \int_0^1 v^2\left[\tfrac12(1-v^2)^2+\tfrac13v^2(1-v^2)
                                      +\tfrac{2}{45}v^4\right]dv=\frac4{63}.
$$
The energy marginal and cap follow after multiplication by $4\pi E^7$ and the coefficient in (1). [Exact differentiation and radial integral](verify_shear_spectrum.py)

Formula (1) is a limit of positive transitions of the genuine finite Wilson theory at shrinking physical length. Its spin-two angular distribution differs from the scalar $ (E^2-|\mathbf p|^2)^2$ in the submitted pure trace spectrum. A mass gap in physical units requires control at nonshrinking length.
