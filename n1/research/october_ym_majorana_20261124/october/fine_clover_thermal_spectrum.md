# The physical-time Gram matrix of the six magnetic clover bilinears

Issues 85 and 149, Wilson–Majorana B08/C14. Li Botao and OpenAI Codex at input `8005d7abee003fae60738465386679a97d93e301`. Keep $m=-12/(25\beta)$, $g^2=4/\beta=K_0/\log N$ and the one-antiperiodic thermal sea of the [fine-clover calculation](fine_clover_two_site.md). Take the direction transverse to the magnetic plane in that calculation to be time. Use the same spatial site on each time slice. Let $H$ be a real symmetric matrix on the three spatial plane labels. The slice observable is the energy in polarization $H$,
$$
 O_H=\frac{1}{3g^2}\sum_{P,Q\;\mathrm{spatial\ planes}}
       H_{PQ}\,B_P\mathbin{\cdot}B_Q ,
$$
where the dot is the supplied Euclidean color inner product. The factor $1/3$ is the color average of the two coincident fine sources in the preceding calculation. Let $C_N(t)[H,H]$ be the signed thermal expectation of the centered $O_H$ at time zero times the centered $O_H$ at time $t$. Use the Frobenius norm on the six-dimensional real space of symmetric plane matrices.

For each fixed $n\ge1$, in operator norm on these six polarizations,
$$
 \lim_{N\to\infty} C_N(n)=\frac23\rho_n^2 I.
 \tag{1}
$$
Indeed reflections in the spatial axes kill the Maxwell cross covariance of distinct planes at temporal displacement. Spatial permutations identify all three diagonal entries with $\rho_n$ of the preceding calculation. The colors are independent. The two cross pairings in the Gaussian fourth moment give $2\operatorname{tr}(H^2)\rho_n^2$ per color. Summing over the three colors and dividing by nine proves (1). The constant within-site pairing is canceled by centering. Uniform integrability follows from the bounded absolute exponential moments of the fine clovers. There are only six polarizations, so entrywise convergence by polarization gives operator-norm convergence.

**Propagation at the physical separation.** On admissible periods divisible by three, the actual matrix satisfies
$$
 \lim_{N\to\infty}\|C_N(N/3)\|=0,\qquad
 \lim_{N\to\infty}\frac{\log\lambda_{\min}(C_N(N/3))}{N}=0.
 \tag{2}
$$
For any integers $u_N\to\infty$ with $u_N+1\le N/2$, all its unit polarizations have the same limiting consecutive ratio, uniformly for $u_N\le t$ and $t+1\le N/2$:
$$
 \lim_{N\to\infty}\inf_{\substack{u_N\le t,\ t+1\le N/2\\ \|H\|_{\rm F}=1}}
       \frac{C_N(t+1)[H,H]}{C_N(t)[H,H]}=1.
 \tag{3}
$$

For the trace representation use the positive transfer on the spatial slice: if $A$ is the positive spatial gauge and Fock density and $K$ the positive gauge kinetic convolution, take $T=A^{1/2}KA^{1/2}$ on the physical Gauss space. At the stated mass $m>-1$ eventually. The centered observable $M=O_H-\langle O_H\rangle$ acts by a real gauge-invariant multiplication commuting with $A$. Cyclically combining the halves of $A$ in the marked trace gives the original signed thermal correlation with its two slice marks. If $\lambda_i$ are the positive transfer eigenvalues and $i,j$ label their orthonormal eigenstates, then for $0<t<N$
$$
 C_N(t)[H,H]=\frac{1}{\operatorname{Tr}(T^N)}
  \sum_{i,j\;\mathrm{physical\ transfer\ states}}
  \lambda_i^{N-t}\lambda_j^t\,
       |\langle i|M|j\rangle|^2.
 \tag{4}
$$
Zero eigenvalues drop out at interior times. The bounded slice multiplication at each finite cutoff and trace class give convergence there. Interchanging $i,j$ gives symmetry around $N/2$. Cauchy–Schwarz gives log convexity, hence monotonic decrease through $N/2$ and increasing consecutive ratios. [Canonical thermal transfer and the two cuts](../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md)

By (1) and $n^4\rho_n\to1/\pi^2$, the ratio of limiting scalar correlations at $2L$ and $L$ tends to $2^{-8}$ as $L\to\infty$. For each sufficiently large fixed integer $L$ and then every sufficiently large cutoff, uniformly over unit $H$,
$$
 C_N(2L)[H,H]\ge\rho_{2L}^2/3,qquad
 C_N(2L)[H,H]/C_N(L)[H,H]\ge2^{-9}.
$$
Positivity of one interior correlation in (4) implies positivity at every interior time. The geometric mean of the $L$ consecutive ratios between $L$ and $2L$ is at least $2^{-9/L}$. Every later consecutive ratio through the midpoint lies in $[2^{-9/L},1]$. Taking $N$ and then $L$ to infinity gives (3). For $t=N/3\ge2L$ this gives
$$
 (\rho_{2L}^2/3)2^{-9(t-2L)/L}
 \le C_N(t)[H,H]\le C_N(L)[H,H].
$$
The outer large-$L$ limit of the norm upper bound is zero. Dividing the lower logarithm by $N$ gives a lower limit at least $-3\log(2)/L$, proving (2).

For the one-plane diagonal, independent site gauge rotations identify $C_N(t)$ at distinct sites exactly with the mixed fourth derivative of the signed log generating function at zero for two fixed unit-color clovers. At the temporal cut $N/3$ it is strictly positive for all sufficiently large periods and has (2). The magnetic bilinears are even observables; the B08 numerator and determinant also contain the original odd clover–gluino rows.

**Which energies contribute.** The same two inequalities prove $\|C_N(t_N)\|\to0$ and $\log\lambda_{\min}(C_N(t_N))/t_N\to0$ whenever $t_N\to\infty$ and $t_N\le N/2$. Normalize the positive summands of (4) to a probability and write $E=\log(\lambda_i/\lambda_j)$ for the transition energy in lattice units. Then
$$
 \mathbb E_t E^2
 \le\mathbb E_t[2(\cosh E-1)]
 =\frac{C_N(t+1)[H,H]+C_N(t-1)[H,H]}{C_N(t)[H,H]}-2 .
$$
At interior gaps tending to infinity through the midpoint, (3) and reflection send this bound to zero, uniformly in unit $H$. Zero-energy terms with $i=j$ are included.

At one fixed time tilt the full limiting energy measure is explicit. Take the positive measure from (4) at $t=1$ before dividing by $C_N(1)[H,H]$. For unit $H$ it converges weakly, in the variable $x=e^{-E}$, to the following finite measure. Push forward the normalized three-dimensional Brillouin measure multiplied by
$$
 \frac{c_1 c_2(2-c_1-c_2)}{\sqrt{A(1+A)}}
$$
under $k\mapsto E=2\operatorname{arsinh}\sqrt A$, with $A=3-c_1-c_2-c_4$ as in the [Fourier calculation](fine_clover_two_site.md). Denote that one-color measure by $\nu$. It has $\rho_n=\int e^{-nE}\,d\nu(E)$. Take two independent integration variables with measure $\nu$, add their energies, multiply the resulting measure by $(2/3)e^{-E}$, and push it forward by $E\mapsto x=e^{-E}$. Its moment of order $k\ge0$ is exactly $(2/3)\rho_{k+1}^2$. The finite-cutoff measure has that moment in the limit by (1) and (4). Uniform boundedness of the first moment gives tightness on $[0,\infty)$; each fixed higher moment passes to every weak limit by its next-moment bound for sufficiently large $N$. At finite cutoff $E$ can be negative and $x$ can exceed one. These limiting moments are uniformly bounded in their order since $\nu$ has finite mass and support in $[0,2\operatorname{arsinh}\sqrt3]$. They force support in $[0,1]$, where polynomial approximation determines the measure. The argument also applies to any varying sequence of unit $H$ because (1) is a matrix limit.

The one-color measure has no atoms: for each fixed pair $k_1,k_2$, the energy increases strictly with $|k_4|$ on $(0,\pi)$. Fubini applies to its integrable density. Its convolution has no atoms either, so the mass of each closed energy window converges. For $h\downarrow0$ this limiting measure assigns the energy window $[0,h]$ the mass
$$
 \lim_{h\downarrow0}h^{-8}\,\frac23
 \int_{E+E'\le h} e^{-E-E'}\,d\nu(E)d\nu(E')
 =\frac{2}{3\pi^4\,8!}.
$$
Indeed $E(k)/|k|\to1$ and $E(k)\ge c|k|$. Rescaling both momenta by $h$ restricts them to bounded balls. The rescaled one-color density tends to $(y_1^2+y_2^2)/(2|y|)$ with the normalized Lebesgue factor $(2\pi)^{-3}$, dominated on each ball by $C|y|$. The limiting radial measure is $u^3du/(6\pi^2)$. Integrating $u^3v^3$ over $u,v\ge0$, $u+v\le1$ gives $(3!)^2/8!$. This coefficient describes the original connected slice insertion in the cutoff-then-energy-window order.
