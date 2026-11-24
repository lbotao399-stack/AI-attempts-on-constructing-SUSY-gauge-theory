# Sharp free spin-seam bound and the iterated Wilson limit

On the isotropic $N^4$ thermal torus, $N\ge3$, write $R_N(m)$ for the free adjoint Majorana Pfaffian with antiperiodic temporal and one antiperiodic spatial direction $r$, divided by its value with only temporal antiperiodicity. All links have trivial adjoint holonomy. The cutoff-uniform bound is sharp:
$$
 1\le R_N(m)\le R_3(-1/2592),\qquad m\ge-1/2592,
 \qquad 505.77220<R_3(-1/2592)<505.77222.                           \tag{1}
$$
The mass range includes the full signed transfer interval, all nonnegative masses, and zero. On the original unconstrained Wilson integral the fixed-volume weak-coupling limit is precisely this three-color free problem. For $N m_N\to M\in\mathbb R$, the subsequent refinement has the limiting ratio
$$
 \lim_{N\to\infty}\lim_{g\downarrow0}
 \frac{Z_{m_N}^{(r,-)}}{Z_{m_N}}
 =\prod_{k\in(\mathbb Z+1/2)\times\mathbb Z^2}
 \coth^6\!\left(\tfrac12\sqrt{M^2+4\pi^2|k|^2}\right).
                                                                         \tag{2}
$$
Here $M$ is the physical mass times the common torus period. In particular at zero mass this ratio lies strictly between $3.109969455631$ and $3.109969455633$.

## Exact dispersion and maximum in (1)

For the three momenta perpendicular to $r$, use $p=2\pi k/N$, taking one representative per component in $[-\pi,\pi)$. The temporal label is half-integral, the other two integral. Write $d_i=1-\cos p_i$, $s=\sum_i d_i$, $B=1+m+s$ and $C=\sum_{i<j} d_i d_j$; here the sums are over the three perpendicular directions. At all masses in (1), $B>0$. The [finite Wilson seam determinant](static_spatial_transfer.md) has exact energy and one-color log factor
$$
 E=2\operatorname{arsinh}
  \sqrt{\frac{m^2+2(1+m)s+2C}{4B}},\qquad
 f(u)=2\log\frac{1+e^{-u}}{1-e^{-u}},\qquad
 \log R_N(m)=3\sum_{k\ {\rm modes}} f(NE).
                                                                         \tag{3}
$$
Equivalently $\cosh E=(B^2+1+\sum_i\sin^2p_i)/(2B)$. For $m\ge0$ this increases with $m$ since $B^2-1-\sum_i\sin^2p_i=2m+m^2+2ms+s^2+\sum_i d_i^2\ge0$. For $-1/2592\le m\le0$ the same derivative is positive for $N=3,4,5$: $s\ge1-\cos(\pi/5)>1/6$ and $s\le6$ give $s^2-14/2592>0$. Thus each of these cutoffs attains its maximum at $m=-1/2592$. The finite products in (3), enclosed by the [interval replay](verify_free_spin_limit.py), obey
$$
 505.77220<R_3(-1/2592)<505.77222,\qquad
 106<R_4(-1/2592)<107,\qquad 28<R_5(-1/2592)<29 .
$$

For every remaining cutoff take $\rho=2591/2593$. Equation (3) implies $\cosh E-1\ge\rho s/(1+s)$: for negative mass use its numerator lower bound $(1-1/2592)s$ and denominator upper bound $1+s$ in $\cosh E-1$, and for nonnegative mass use monotonicity. For each mode set $n=\max(6,2\|k\|_\infty)$ and $x_n^2=\sum_{i\ {\rm perpendicular}}\sin^2(\pi k_i/n)$. As $N\ge n$, concavity of sine on $[0,\pi/2]$ implies $x_N\ge(n/N)x_n$. The function $x\mapsto\operatorname{arsinh}(\sqrt\rho\,x/\sqrt{1+2x^2})$ is increasing, concave and vanishes at zero: both $x/\sqrt{1+2x^2}$ and $\operatorname{arsinh}x$ have these properties on $[0,\infty)$. Hence
$$
 NE\ge 2n\operatorname{arsinh}
          \frac{\sqrt\rho\,x_n}{\sqrt{1+2x_n^2}}.                     \tag{4}
$$
Extend the right-side mode bound to the whole half-shifted integer lattice. Its finite sum of $f$ for $\|k\|_\infty\le8$ is below $2.009$ by outward interval arithmetic. For $r_0=\|k\|_\infty>8$ one has $n=2r_0$, $x_n\ge1$, so (4) gives $NE\ge4r_0\operatorname{arsinh}\sqrt{\rho/3}>(218/100)r_0$. Since $f(u)\le4e^{-u}/(1-e^{-2u})$ and the shell $l<r_0\le l+1$ contains at most $(2l+3)^3$ modes, its complete outer tail is bounded by
$$
 \frac{4\cdot19^3 e^{-8\alpha}}
 {(1-e^{-16\alpha})[1-(21/19)^3e^{-\alpha}]}<0.001,
 \qquad\alpha=218/100 .
$$
This sums the geometric majorant of successive shell bounds for integers $l\ge8$. The three-color ratio for all $N\ge6$ is therefore below $\exp[3(2.009+0.001)]<420$. This proves the exact supremum (1). The replay checks the displayed finite enclosures with directed rounding at 36 decimal digits.

If arbitrary negative Wilson masses outside (1) are admitted on odd tori, an all-real-mass bound is impossible. At $m=-2$ the original temporal momentum $\pi$ and zero spatial momenta give zero Pfaffian, whereas an extra antiperiodic $r$ direction forces at least two $\pi$ momenta at any simultaneous sine zero, giving strictly positive numerator. On even tori a finite mass-independent bound holds for *every real mass*. In the energy formula replace $B$ by $|B|$; as $N$ is even its sign does not affect the two root products. At $B=0$ their ratio is one. Otherwise $E\ge\operatorname{arsinh}\sqrt{\sum_i\sin^2p_i}$. With $d(p_i,\pi\mathbb Z)$ the distance to the nearest doubler momentum, $E\ge |d(p,\pi\mathbb Z^3)|/\pi$ by $\sin t\ge2t/\pi$ on $[0,\pi/2]$ and $\operatorname{arsinh}u\ge u/2$ on $[0,\sqrt3]$. Splitting into the eight nearest-doubler patches gives $NE\ge2|k|$ with the same half-shifted labels translated to each patch. Thus $\log R_N(m)\le24\sum_{k\in(\mathbb Z+1/2)\times\mathbb Z^2} f(2|k|)<\infty$.

## Limiting product, quantitative truncation and holonomies

For fixed $k$, direct evaluation of (3) gives $NE\to\sqrt{M^2+4\pi^2|k|^2}$ when $N m_N\to M$. The summable envelope (4) proves convergence of the whole product by dominated convergence. At each fixed finite torus the [weak-coupling center theorem](../mass_root/thermal_center_limit.md) applies to both full Pfaffians in the pure Wilson expectation. All sixteen central holonomies act as identity in the adjoint representation. The common original free thermal denominator is positive, so their ratio tends to (3), proving the inner limit in (2). The fixed-volume error is bounded by $C_{N,m}/\log(1/g)$. This ordering of limits also gives $3^q$ for the full static-to-physical trace ratio for $q$ adjoint charges. If the mass tends to zero with $g$ at each fixed cutoff, the second limit in (2) is its massless value.

For the one-color logarithm in (2), truncate to $\|k\|_\infty\le K$, $K\ge1$. Uniformly in $M$, the omitted positive tail is at most
$$
 \frac{4 e^{-\pi K}}{1-e^{-2\pi}}
 \frac{2 e^{-t/2}(1+e^{-t})^2}{(1-e^{-t})^3},\qquad t=\pi/\sqrt3.       \tag{5}
$$
Indeed $u=\sqrt{M^2+4\pi^2|k|^2}\ge2\pi|k|\ge\pi$, and outside the cube $e^{-u}\le e^{-\pi K}e^{-t\|k\|_1}$. The three geometric series for the half-shifted temporal and integral spatial coordinates give (5). For $M=0$, $K=10$, the single-color product lies strictly between $1.459661123519$ and $1.459661123520$. Cubing its outward-rounded enclosure before rounding the displayed decimals gives the interval following (2). The limiting product decreases as $|M|$ increases and tends to one, again by domination.

For arbitrary commuting torons let $\phi_\mu$ denote the adjoint rotation angle in direction $\mu$. Their three color eigenlines have phases $0,+\phi_\mu,-\phi_\mu$. In (3) shift the corresponding momenta in the three perpendicular directions by these phases divided by $N$. For one color and such a perpendicular mode, the $r$-direction ratio is exactly
$$
 \frac{\cosh(NE)+\cos\phi_r}{\cosh(NE)-\cos\phi_r},
$$
using zero angle on the neutral line. At $m=0$, $\phi_0=\pi$, $\phi_i=0$ in all spatial directions, the charged modes become fully periodic in the denominator. Both original charged Pfaffian factors vanish there, whereas the added spatial seam removes every zero. Thus the pointwise free ratio is unbounded over torons at zero mass.

There is nevertheless an exact toron-integrated identity. Take *any* probability law on the commuting adjoint phases invariant under $\phi_r\mapsto\phi_r+\pi$ modulo $2\pi$, for example normalized Haar of the four maximal tori modulo their common Weyl reflection. This shift exchanges periodic and antiperiodic $r$-phases simultaneously on the positive and negative charged lines, leaving their perpendicular momenta unchanged. Hence the integrals of their complete unnormalized products are identical. At $m=0$ their zeros can occur only at $\phi_r=0$ modulo $2\pi$ in the periodic $r$-case for the physical branch $m=0$; the shift moves those points to nonsingular $r$-phases. The common charged integral is positive. The resulting ratio of full Pfaffian integrals is exactly $R_N(m)^{1/3}$, including at zero mass. This conclusion uses the stated shift-invariant prior. The actual weak-coupling Wilson measure at fixed volume concentrates at adjoint identity by the center theorem and gives $R_N(m)$ instead.

A uniform estimate along the interacting diagonal refinement would require a volume-uniform comparison in the center theorem, or direct control of the signed near-zero spectral factors in the [arbitrary-background spin-seam formula](spin_seam_spectrum.md). The finite-volume constants in the inner limit of (2) do not establish either estimate.

## Leading massless cutoff correction

At $m=0$, write $P=2\pi k$, so the continuum energy in (2) is $|P|$. Expanding $d_i=p_i^2/2-p_i^4/24+O(|p|^6)$ in (3) and comparing the fourth-order terms of $\cosh E$ gives
$$
 E(p)=|p|-
 \frac{\sum_i p_i^4+\sum_{i<j}p_i^2p_j^2}{3|p|}
 +O(|p|^5).
$$
Since $f'(u)=-2/\sinh u$, the full three-color first correction is the strictly positive constant
$$
 \lim_{N\to\infty}N^2\big[\log R_N(0)-\log R_\infty(0)\big]
 =2\sum_{k\in(\mathbb Z+1/2)\times\mathbb Z^2}
 \frac{\sum_i P_i^4+\sum_{i<j} P_i^2P_j^2}{|P|\sinh|P|}.                \tag{6}
$$
Here $R_\infty(0)$ is (2) at zero mass. For domination, $|E(p)-|p||\le C|p|^3$ holds near zero by the expansion, and extends to the compact momentum cube by continuity away from zero. For included modes (4) bounds the intermediate arguments of $f'$ below by a fixed positive multiple of $\|k\|_\infty$; for $\|k\|_\infty\le8$ the finite-set positive minimum is enough. The scaled difference is consequently bounded by a constant times $|k|^3 e^{-c\|k\|_\infty}$ for some $c>0$. For omitted modes $N\le2\|k\|_\infty$ gives the same summability. This proves (6) by dominated convergence. To truncate (6) outside $\|k\|_\infty\le K$, use $\sum_i P_i^4+\sum_{i<j}P_i^2P_j^2\le |P|^4$ and $u^3e^{-u/4}\le(12/e)^3<87$. The resulting error bound is (5) multiplied by $87e^{\pi K/2}$.

At $K=18$, the replay gives a strict enclosure of (6) between $21.9301020621$ and $21.9301020626$.
