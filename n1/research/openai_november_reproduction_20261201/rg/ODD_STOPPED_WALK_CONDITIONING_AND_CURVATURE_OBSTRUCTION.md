# Covariant stopped-walk conditioning is not controlled by total plaquette action

The [coherent stopped-walk odd dresser](ODD_STOPPED_WALK_DRESSER_FLAT_ELECTRICAL_COST.md) uses the averaged transport matrix \(B_x\) to a fixed root, with \(B_a=I\). Choose the parallel transport convention or its transpose consistently so the first-step random-walk recursion is the harmonic equation of the covariant difference form
\[
 E_R(B)=\sum_{\langle xy\rangle}\|B_x-R_{xy}B_y\|_F^2 .
\]
There is a unique minimizer with the stated root condition: for a variation vanishing at the root, zero energy would imply zero throughout a connected graph. As an average of orthogonal matrices \(B_x\) has operator norm at most one. In an actual gauge with link rotations \(R_{xy}\), comparison to the constant competitor gives \(E_R(B)\le E_0=\sum_{\langle xy\rangle}\|I-R_{xy}\|_F^2\). Then \(E_I(B)\le2E_R(B)+2E_0\le4E_0\). Electrical resistance yields
\[
 \|B_x-I\|_F^2\le 4R_{\mathrm{eff}}(x,a)E_0 .
\]
On the three-dimensional torus the supremum of \(R_{\rm eff}\) is bounded independently of \(N\), by the Fourier sum of \(\Delta^+\) times \(4/N^3\); regular cubical reflecting blocks have the corresponding cosine-series bound. Thus if **total squared link deviation** \(E_0\) is small, every \(B_x\) is uniformly close to identity and the whitening matrix \(\sum f_x^2 B_xB_x^\ast\) has a uniform positive lower bound. This uses a verified link-frame shell, avoids a worst-case walk length factor, and requires no commutation assumption.

## Bounded action does not suffice

Consider spatially constant links with \(R_j\) the spin-one rotations about three orthogonal axes of angle \(\vartheta=2M/N\), \(M>0\) fixed, and static identity temporal links. Every spatial plaquette's fundamental squared-action defect is \(O(\vartheta^4)\) and hence the total **four-dimensional** action before the factor \(\beta\) is \(O(M^4)\). Adjoint covariant spatial Laplacian satisfies
\[
 \Delta_R(k)=\sum_j (I-e^{ik_j}R_j)^\ast(I-e^{ik_j}R_j)
 \succeq c\big(|k|^2+\vartheta^2\big)I
\]
for symmetric Fourier representatives and all sufficiently large \(N\). If \(|k|\ge C\vartheta\), compare the stacked map to the ordinary differences and use \(\|R_j-I\|\le\vartheta\). On the remaining compact scaled momentum range, the leading sum is \(\vartheta^2\sum_j \|(i k_j/\vartheta+J_j)v\|^2\). For unit \(v\) the sum is bounded below by \(\vartheta^2\big(\sum_j\|J_jv\|^2-\sum_j|\langle iJ_j\rangle_v|^2\big)\ge\vartheta^2\): the spin-one Casimir is 2, and its polarization vector has norm at most 1 by rotating its direction to one axis. Uniform Taylor error \(O(\vartheta^3)\) is absorbed.

With full covariant Green function \(G_R=\Delta_R^{-1}\), the rooted harmonic solution is \(B_x=G_R(x,a)G_R(a,a)^{-1}\); the resolvent is harmonic off the root and gives identity at it. The inverse diagonal factor is uniformly bounded because \(G_R\succeq \|\Delta_R\|^{-1}I\). For uniform \(f\), Parseval then gives
\[
 \left\|\frac1{N^3}\sum_x B_xB_x^\ast\right\|
 \ \le\ C N^{-6}\sum_k (|k|^2+\vartheta^2)^{-2}=O_M(N^{-2}).
\]
The 3D series in the rescaled momenta is summable for fixed \(M>0\). Thus all whitening eigenvalues vanish along a genuinely non-Abelian bounded-action family; this is a gauge-covariant spectral statement at the root, not an artifact of rotating the local frame. It rules out a uniform whitening bound using only the \(O(1)\) plaquette action. It does not rule out a probability-weighted estimate in the physical AP ensemble or a different local dressing.
