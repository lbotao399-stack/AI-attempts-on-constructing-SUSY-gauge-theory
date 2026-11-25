# A dynamical odd-sector gap at zero bare Wilson mass

Use periodic spatial side $N$, temporal length $n$, spatial volume $M=N^3$, and the original oriented Wilson–Majorana integral. Let $d>0$ be the spatial Neumann threshold in the [conditional spatial plaquette bound](spatial_slice_neumann_gap.md), with box side $L$. Suppose $N\ge2L$ and $M2^{-2L^3}\le2^{-16}$. In particular these conditions eventually hold at $\beta=4\log N/K$ for every fixed $K>0$, where $d\ge c_K/\log N$. For nonnegative bare mass $m\le1/4$, let $p_-(n;m)$ be the odd parity probability in the ordinary trace of the physical transfer $T_m^n$. Let $\Lambda_\pm(m)$ be the respective top eigenvalues on the even and odd physical subspaces. Uniformly for $n\ge 128/d$, one has
$$
 p_-(n;m)\le C M n[1+\log(2Mn)]e^{-nd/32}+2 e^{-n},
 \qquad
 \log\frac{\Lambda_+(m)}{\Lambda_-(m)}\ge \frac{d}{32}.           \tag{1}
$$
One can reduce the constant in the exponential without changing any conclusion below. Together with the [ground-state upper and positive-mass lower bounds](ground_state_wilson_parity.md), at zero bare mass on logarithmic spatial refinement this gives an even ground space and
$$
    \frac{c_K}{\log N}\le \log\frac{\Lambda_+(0)}{\Lambda_-(0)}
                          \longrightarrow0 .
$$
The odd-sector gap in physical units grows at least as $c_K N/(\ell\log N)$ on the fixed spatial side $\ell$. The bound comes from temporal winding in the original fermion determinant and a gap of the spatial covariant Laplacian in the fluctuating law.

**Spatial event.** At time $t$ let $H_s(t)$ be half the sum of the three squared covariant spatial differences. Call the slice good when $H_s(t)\ge dI$. The [spatial plaquette estimate](spatial_slice_neumann_gap.md) gives a conditional bad probability at most $p=M2^{-2L^3}$, with all other slices and temporal links held fixed in the positive periodic or antiperiodic absolute Pfaffian law. Consequently the event that more than $n/4$ slices are bad has probability at most $2^n p^{n/4}\le e^{-n}$ in each law. On its complement at least $n/2$ oriented forward time edges lie between two good slices. Denote their number by $b$. This event is a function of the spatial links alone.

**Temporal fugacity.** First take $0<m\le 1/3$, so both real Pfaffians are positive by accretivity and continuation from large positive mass. At fixed links write $D(z)$ for the original complex Dirac matrix with forward temporal seam multiplied by $z\ne0$ and backward seam by $z^{-1}$, in the periodic reference convention. Its determinant is a Laurent polynomial. On any circle $z=e^{s+i\theta}$, spread the unit phase as a unitary temporal twist, and put the real logarithmic twist $s/b$ on each of the $b$ good–good edges and zero elsewhere. A scalar change of variables at each time conjugates the matrix with the original seam to this matrix because the products of the oriented factors agree. The change of variables leaves its determinant invariant.

For $|s|\le bd/16$ the real part of the unitary-twisted operator dominates $mI+H_s$. Its change on each good–good edge has forward and backward Wilson hopping projectors of norm one, with coefficient changes bounded by $e^{d/16}-1$. In its quadratic form each endpoint pair costs at most $(e^{d/16}-1)(\|v_t\|^2+\|v_{t+1}\|^2)$. Summing over the edges charges each good site at most $2(e^{d/16}-1)<d$. Thus the distributed matrix is bounded in norm by 12 and its real part is at least $mI$ at every angle. Its singular values are in $[m,12]$. Throughout this annulus the periodic harmonic function $u(s,\theta)=\log|\det D(e^{s+i\theta})|$ satisfies
$$
    |u(s,\theta)|\le 12Mn(\log 12+|\log m|).
$$
Only the determinant is continued in $z$; no complex Pfaffian orientation is required.

On the good event the annulus contains $|s|\le a=nd/32$. The $k$th angular Fourier coefficient of $u$, $k\ne0$, satisfies $u_k''=k^2u_k$. Its value at zero is $[u_k(a)+u_k(-a)]/[2\cosh(|k|a)]$. The boundary bound and the geometric series show that $|u(0,0)-u(0,\pi)|\le C Mn(1+|\log m|)e^{-a}$ when $a\ge1$. The two real oriented Pfaffians have log ratio equal to half this signed log-determinant difference. Hence the positive periodic partition on this common event is at least the antiperiodic one times $\exp[-CMn(1+|\log m|)e^{-a}]$. The omitted antiperiodic event has relative weight at most $e^{-n}$. The exact parity closure $2p_-=1-Z_{\rm per}/Z_{\rm ant}$ now bounds $p_-$ by half the sum of those two error bounds, using $1-e^{-x}\le x$ for $x\ge0$.

**Removing the mass floor.** For $-1/2\le m\le m'$ the [canonical Fock factor](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) is a fixed pair shear times $\det(B_m)\Gamma(B_m^{-1})$ times the adjoint shear. The spatial matrix $B_m=B_0+mI$ has eigenvalues at least $1+m$. In its occupation basis the middle eigenvalue is the product of the unoccupied eigenvalues. There are $6M$ modes. Thus
$$
 F_m\le F_{m'}\le\exp[6M(m'-m)/(1+m)] F_m
$$
pointwise. Pure electric conjugation and Gauss projection preserve this order on each parity sector. The min–max principle gives the same eigenvalue inequalities there, so raising the ordered scalar eigenvalues to power $n$ and summing bounds the traces. In particular $p_-(n;m)\le e^{6Mn(m'-m)/(1+m)}p_-(n;m')$. Taking $m'=\max(m,1/(Mn))$ removes the logarithmic divergence at the origin at constant cost. For the bad probability term one may retain $2^np^{n/4}\le2^{-3n}$ before absorbing this constant. This proves the first bound of (1). At fixed spatial volume the $n$th root of $p_-$ tends to $\Lambda_-/\max(\Lambda_+,\Lambda_-)$ by compact positive transfer and finiteness of its square trace. This proves the second bound, including $m=0$. The same mass order on the two top eigenvalues extends the lower gap to
$$
 \log(\Lambda_+(m)/\Lambda_-(m))\ge d/32-12M |m|,
                \qquad -1/2\le m\le0 .
$$
This last lower bound only excludes a small additional interval at negative bare mass. A nonzero odd state at finite physical energy on the expected negative critical trajectory still requires a genuine soft-mass condition there.

On the cubic thermal lattice, (1) gives $p_-(N;m)\le e^{-c_K N/\log N}$ for every $0\le m\le1/4$ at large $N$. For two bounded physical odd slice operators at time fraction $0<\tau<1$, trace Hölder in the two parity sectors bounds their absolute correlation by twice the product of their norms times $p_-^{\min(\tau,1-\tau)}$. Thus every polynomially bounded normalization of these reflected odd correlations tends to zero at positive physical time separation. For an odd unitary the two-sector transition weight in a fine energy-difference window $[-\omega,\omega]$ is at most $(1+e^{N\omega})p_-$, since its rows and columns have squared sum one. On this mass interval windows $\omega\le c'_K/\log N$ with sufficiently small $c'_K$ therefore have exponentially vanishing thermal weight. [Positive transition sum and detailed-balance argument](thermal_parity_low_energy.md)
