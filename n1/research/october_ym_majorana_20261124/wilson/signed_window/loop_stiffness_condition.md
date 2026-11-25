# Bare stiffness required to fix a thin physical Wilson loop

Fix a nonwrapping rectangular contour with one temporal side, both lengths tending to fixed positive fractions of the side of a periodic $N^4$ lattice. Use $q_W=\operatorname{tr}_{\mathbf 2} W/2$, with $W$ its bare ordered holonomy, and fix a target $0<u<1$. For all sufficiently large $N$ there is a stiffness where $\langle q_W\rangle=u$ in the pure $SU(2)$ Wilson law, and separately in the original thermal adjoint Wilson–Majorana law at **zero bare mass**. On the branch sought above $b\log N$ for any fixed $b>0$, every solution satisfies
$$
 \begin{array}{ll}
 c_u N\le\beta\le C_u N^4 &\text{(pure Wilson)},\\[2pt]
 c_{u,b}\sqrt{N/\log N}\le\beta\le C_u N^4
       &\text{(massless Wilson--Majorana)} .
 \end{array}                                                     \tag{1}
$$
The upper bound here also applies to all solutions for this temporal rectangle. Its coefficient uses the fine area of the chosen rectangle. This is a finite-cutoff gauge-invariant renormalization condition whose bare coupling violates the submitted logarithmic running; it employs the unrenormalized thin line.

## Quantitative mixing for a single positive Wilson bond

Write its conditional weight as $w(U)P(U)$ with $w=\exp(t\langle U_*,U\rangle)$, $0\le t\le6\beta$, and $P\ge0$ the scalar complementary vacuum polynomial with all other variables fixed. In the Majorana proof use it at a good exterior as in the [thin holonomy theorem](physical_thin_holonomy.md); in pure theory put $P=1$. The [five Fourier modes](five_mode_link_window.md) hold along any great circle and $P$ is nonnegative on the whole group. Define $r=\min(1/8,(1+t)^{-1/2})$ and $M=\max_{d(U,U_*)\le r}P(U)$ using fundamental angle distance. Positive conditional normalizer implies $M>0$ by analyticity.

Along every radial great circle the trigonometric polynomial multiplied by $e^{4i\theta}$ is quartic in $e^{2i\theta}$. Interpolate at $0,r/4,r/2,3r/4,r$. Denominator chords are bounded below by $cr$ while numerator chords at angle $\theta\in[0,\pi]$ are at most $C(\theta+r)$. Hence $P(U)\le C(1+d(U,U_*)/r)^4 M$. Also $w(U)/w(U_*)\le\exp[-2t\,d(U,U_*)^2/\pi^2]$. Integration in radial Haar measure therefore gives $\int wP\,dH\le Cw(U_*) M r^3$. For $r=1/8$ the same bound follows by bounded $t$ and the preceding fixed-degree inequality with absolute constants.

Choose a maximizer of $P$ in the radius-$r$ ball. Along any great circle through it, $P$ has modulus at most $CM$ on the radius-$r$ subinterval about that point by the global inequality. Interpolating again at five equally spaced angles on this interval and differentiating the Lagrange formula on its inner half gives derivative bounded by $CM/r$: each derivative on a numerator removes one of four $O(r)$ chord factors while the denominator is bounded below by $cr^4$; differentiating the unit phase costs only $CM$. Hence $P\ge M/2$ on the radius-$c'r$ ball about that maximizer with absolute $c'>0$. On this entire ball $w/w(U_*)\ge c''>0$ since $tr^2\le1$. The normalized one-link law thus contains uniform Haar probability on a translated ball of radius $c'r$ with a coefficient bounded below by a positive universal constant. The same estimates give its density supremum at most $Cr^{-3}$ (use the Gaussian envelope with the quartic bound).

The character estimate in the [thin holonomy proof](physical_thin_holonomy.md) now bounds its convolution on mean-zero $L^2$ by $1-c/(1+\beta)$, uniformly over all spins, exteriors, and positive five-mode polynomials. In particular in each nontrivial unitary irreducible representation the expected representation matrix has operator norm at most this number. This also follows by restricting convolution to its corresponding matrix-coefficient space. Inversion and fixed left or right translations preserve the bound.

## Lower and upper ends of the physical tuning

In pure gauge theory all collinear links on a straight side can be resampled independently conditional on the other links: two distinct collinear bonds on the same line never occur in the same elementary face. Using $n\ge cN$ such bonds once in the loop gives $|\langle q_W\rangle|\le\exp[-c N/(1+\beta)]$. This proves the first lower bound.

For zero-mass adjoint matter take $b\log N\le\beta\le\sqrt N$; a larger value already exceeds the claimed lower bound. The five-mode Neumann construction uses $D_N\ge c/\beta$ and translated cubes of side $\ell$ between positive fixed multiples of $\sqrt\beta$. These follow directly from their formulas since $\beta\to\infty$ and the cube fits in the torus. Its probability error is $CN^4e^{-c\beta^2}$ uniformly in this range, by the same parity class count. Resample now at spacing $R=\lceil A(1+\beta)\log N\rceil$ with a fixed sufficiently large $A$, uniformly in this entire stiffness interval. Formula (1) of the [sparse link comparison](physical_thin_holonomy.md) costs at most $C N^2\beta^2 e^{-cR/\beta}\le N^{-2}$ after increasing $A$. The representative one-link densities are positive Pfaffians with all other marks frozen on a robust good exterior, so the sharp single-bond contraction applies to their product. Using the fundamental representation directly avoids any initial density factor. Thus
$$
 |\langle q_W\rangle|\le
 \exp[-cN/((1+\beta)^2\log N)]+C N^{-2}+CN^4e^{-c\beta^2}.
$$
For large $N$ a solution in the stated interval must have the exponential term at least $u/2$. Rearrangement proves its lower bound in (1). Mass zero has a nonnegative Pfaffian on every field by accretivity and continuation from positive mass, including zeros.

Let $A_N$ now denote the number of plaquettes of the rectangle ($A_N\le N^2$). Tiling its boundary holonomy by a product of $A_N$ transported faces and using the unitary operator chord gives pointwise
$$
 1-q_W\le A_N\sum_{P\,\mathrm{in\ the\ rectangle}}(1-q_P).
$$
Indeed $\|I-U\|^2=2(1-\operatorname{tr}_{\mathbf2}U/2)$ and the chord of a unitary product is at most the sum of its chords. In both positive measures every plaquette of this temporal rectangle obeys $\langle1-q_P\rangle\le3/(2\beta)$ by the right derivative at zero of the [electric exponential bound](temporal_plaquette_transfer.md), which equals one at zero. Hence $1-\langle q_W\rangle\le3 A_N^2/(2\beta)$, proving the common upper bound. At $b\log N$ the expectation tends to zero, and at any $\beta>3 A_N^2/[2(1-u)]$ it exceeds $u$. Continuity of the compact integrals in $\beta$ and their positive scalar normalizations give a crossing. No assumption of monotonicity of the loop expectation enters.
