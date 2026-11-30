# Opposite parity above the actual Wilson ground space at the fixed negative endpoint

Issue 149, original Wilson–Majorana transfer at $m=-1/2592$, $\beta=4\log N/K$, fixed $K>0$. Li Botao, human operator. OpenAI Codex, calculation on `905495c`. On the spatial torus of side $N$ let $T$ be the positive physical one-step transfer and $\Lambda_\pm$ its two largest eigenvalues in the even and odd fermion sectors, respectively. Then
$$
 \limsup_{N\to\infty}|\log(\Lambda_+/\Lambda_-)|\le 3\log(2592/2591).       \tag{1}
$$
Both spin closures here are those of the original thermal construction. The conclusion uses its actual ground eigenspace on each finite spatial torus.

Fix a site, one canonical spin component, and let $c_i$ be its annihilators in the three orthonormal adjoint color directions $i=1,2,3$. The odd physical unitary $O=i(c_1+c_1^*)(c_2+c_2^*)(c_3+c_3^*)$ is Hermitian. Each Majorana factor has square one, distinct factors anticommute, and their completely antisymmetric product transforms by the determinant of the adjoint color rotation, which equals one. Use the probability that gives each transfer eigenstate $j$ at energy $E_j=\log(\|T\|/\lambda_j)$ weight
$$
 \frac1{\operatorname{rank}P_0}
 \sum_{\alpha\,\mathrm{ground\ states}}|\langle j|O|\alpha\rangle|^2,
$$
where $P_0$ is the projection onto the complete largest eigenspace and $\lambda_j$ is the eigenvalue of $j$. States and multiplicities are taken in the physical gauge-invariant Hilbert space. This probability converges weakly to the sum of three independent free one-gluino energies, each evaluated at a uniformly distributed spatial Brillouin momentum. Its support is the full interval $[3M,3\log(7+m)]$, where $M=-\log(1+m)$. In particular the greatest distance of any point of this interval from the energies of transitions with nonzero finite-volume weight tends to zero.

## Taking the time period to infinity first

For temporal length $n\ge N$ and integer $t\ge0$ fixed, the thermal moment is $\operatorname{Tr}(T^{n-t}OT^tO)/\operatorname{Tr}T^n$. The [fixed-negative pressure and multitime source estimates][pressure] give its flat massive vacuum limit along every sequence of such rectangles. The underlying uniformities are as follows.

* The [pure stiffness comparison][pure] partitions each of the four axes into intervals of lengths between $\lceil(\log\beta)^2\rceil$ and twice this length. This partition exists separately for lengths $N,N,N,n$. Its cut-face density and its local Gaussian comparison are uniform in the four lengths. A temporal stiffness between $\beta/2$ and $\beta$ is bounded by the two isotropic choices by monotonicity of the positive pure Wilson integral.
* In the fixed-negative pressure lower bound the axial tree and trial Fock vector are spatial, the form comparison is per time step, and raising it to the $n$th trace power leaves its error per spacetime site unchanged. The upper Fock-dimension term is at most $6\log2/n$. The excitation inequality and the fixed spatial root-frame estimates thus still tend to zero uniformly in $n\ge N$.
* The [one-link electric moment bound][electric] already allows arbitrary time length. Its positive state has $d/\beta\to0$ in probability for each fixed bond with representation dimension $d$. Above any fixed sufficiently large multiple of $\beta$ the component-clipping recursion in the [multitime source proof][time] bounds every fixed moment of $d/\beta$ on that tail by $O(1/\beta)$. The constants use only spatial couplings and the preceding uniform slice estimates. Thus fixed-degree gauge-row commutators tend to zero in the electric thermal norm also on these rectangles. Spatial finite-range approximations to the one-particle Fock conjugation are independent of $n$. Moving the bounded insertions across the $t$ consecutive transfers leaves an empty arc of length $n-t$. Thermal trace Cauchy–Schwarz in the stated proof uses at most half this period for its square estimate when $n>2t+2$. This proves the same fixed-time canonical singlet limit, including $O$ at both ends.

At fixed $N$, $T$ is positive, injective and trace class. As $n\to\infty$ the normalized $(n-t)$th trace power converges in trace norm to $P_0/\operatorname{rank}P_0$, and $\operatorname{Tr}T^{n-t}/\operatorname{Tr}T^n\to\|T\|^{-t}$. Hence the thermal moment tends to the ground measure's Laplace moment. Choose $n\ge N$ at each $N$ so that the two differ by at most $1/N$ for the specified fixed $t$. The rectangle limit then proves convergence of that ground moment. This step requires no lower bound on the level spacing within either parity sector.

## Threshold and parity

In the [canonical free calculation][cubic] use $B(k)=1+m+\sum_{i\,\mathrm{spatial\ axes}}(1-\cos k_i)$ at spatial momentum $k$. Each creation mode has energy $E(k)\ge0$ with
$$
 \cosh E(k)=\frac{1+B(k)^2+\sum_{i\,\mathrm{spatial\ axes}}\sin^2 k_i}{2B(k)}.
$$
Row adjunction exchanges the two creation and annihilation subspaces at $k$ and $-k$. The local self-adjoint row has squared canonical norm two and $E(k)=E(-k)$, so its integrated spectral weight against any function of $E$ equals the normalized spatial momentum integral. Wick contraction across the three distinct colors gives the limiting ground moment
$$
 \left(\int_{[-\pi,\pi]^3}e^{-tE(k)}\frac{d^3k}{(2\pi)^3}\right)^3 .
$$
Polynomials in $e^{-E_j}\in[0,1]$ determine the pushforward of the ground probability. The limiting compactly supported free energy law gives zero mass at $e^{-E}=0$. Thus the original energy measures converge weakly as claimed.

For $c=1+m$, put $x_i=1-\cos k_i$ and $v=\sum_{l\ne i\,\mathrm{spatial\ axes}}x_l$. Direct differentiation yields
$$
 2 B^2\,\partial_{x_i}\cosh E=(c+v)^2+2c-1+
                         \sum_{l\ne i\,\mathrm{spatial\ axes}}x_l^2>0 .
$$
The minimum occurs only at zero and the maximum at the opposite Brillouin corner. The sum-energy image of the three connected tori is the whole displayed interval. Every open interval meeting its interior has positive preimage measure. Cover the interval by finitely many such neighborhoods of arbitrarily small diameter and use weak convergence. This proves the asserted uniform distance to the contributing spectrum. Every weight is a transition from a ground state to the opposite parity. At cutoffs with both parities in the ground space their two largest eigenvalues agree. Otherwise all contributing states have the other parity, whose lowest excitation is $|\log(\Lambda_+/\Lambda_-)|$. Positive limiting weight arbitrarily close to $3M$ proves (1).

At small momentum,
$$
 E(k)=M+\kappa|k|^2+O_m(|k|^4),\qquad
 \kappa=\frac{c^2+2c-1}{4c^2\sinh M}>0 .
$$
For $\Delta>0$, let the probability refer to the ground transitions above. The limiting energy level sets have zero measure by strict coordinate monotonicity. Rescale the three independent spatial momenta by $\sqrt{\Delta/\kappa}$. The limiting threshold domain is the Euclidean unit ball in nine dimensions, of volume $32\pi^4/945$. Thus
$$
 \lim_{\Delta\downarrow0}\Delta^{-9/2}\lim_{N\to\infty}
          \Pr(3M\le E_j\le3M+\Delta)
 =\frac1{15120\pi^5\kappa^{9/2}} .                                      \tag{2}
$$
The odd unitary probes three canonical gluinos. The actual two-history Ward sign tests the electric and magnetic single-gluino clover rows at $N/3$.

To test higher energies in the opposite parity, take a product of an odd number $r$ of translates of $O$ at distinct sites and multiply it by the phase making it Hermitian. It is again a physical odd unitary. On the ground measure repeat the finite-word argument at fixed separations. As all mutual separations grow in the limiting free state, every cross-site contraction tends to zero by its bounded Fourier density, leaving the product of $r$ one-site moments. Thus the iterated limiting law has support $[3rM,3r\log(7+m)]$. Every open interval meeting its interior has positive transition weight for some fixed finite choice of sites and all sufficiently large cutoffs. These intervals overlap for successive odd $r$, since $\log(7+m)>3M$. Opposite-parity transitions from the actual finite-volume ground spaces therefore accumulate at every energy in $[3M,\infty)$ in fine lattice units. The choice of the operator may depend on the tested energy neighborhood. [Independent spectral review](../reviews/fixed_negative_ground_scope.md)

[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md
[pure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md
[electric]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_running_pressure.md
[time]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_multitime_gluino_singlets.md
[cubic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/three_gluino_transfer_spectrum.md
