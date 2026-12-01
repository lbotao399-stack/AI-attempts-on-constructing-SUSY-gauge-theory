# An explicit simultaneous weak-coupling domain for the original signed Ward root

Let $N$ be the common lattice extent and $t_N/N\to\tau\in(0,1/2)$. For every sufficiently large $N$ and every coupling in the explicit interval

$$
                      0<g\le\exp[-\exp(N^5)]                      \tag{1}
$$
there is a unique simple zero of the [original separated supersymmetry Ward estimator](separated_point_split_ward_mass.md) in any fixed $N^{-4}$-rescaled interval whose interior contains the negative constant in (1) of the [refinement formula](separated_ward_refinement.md). Along **every** sequence in (1), $N^4m_{\rm WI,N}(g)$ tends to that constant. Both rescaled current projections and $N^2z$ have their same limits as in the ordered calculation. This is a sufficient simultaneous domain in the full interacting compact integral. It describes couplings much smaller than physical logarithmic gauge running.

## Dependence of the original compact bounds on the size

Write $V=N^4$, $D=9V-3$ and $L=\log(1/g)$. All constants $C,c$ in this calculation are independent of $N,g$ and of $|m|\le1/2592$, and may be enlarged between inequalities. Polynomial factors in $N$ are absorbed in $\exp(CV\log N)$. In the spanning-tree proof of the [compact Wilson comparison](thermal_center_limit.md) take sorted coordinate paths from the root, each of length at most $4N$. The path for a remaining edge followed by the inverse reference cycle has length at most $9N+1$. A pair of distinguished windings has commutator word of length $4N$. Sorting each closed lifted word and deleting inverse pairs takes at most $(9N+1)^2$ elementary plaquettes counted with multiplicity. Each fundamental chord of a word is at most the number of these squares times the largest physical plaquette chord. There are at most $4V+6$ required words. Conversely every original plaquette differs from its reference commutator or identity by at most its four displacement chords. Thus, with $E$ the sum of squared free displacement chords and six squared toron commutator chords in (2) of that proof,

$$
                 C^{-1}N^{-8}E\le S_W\le C N^4 E.                \tag{2}
$$
The free Haar integrals of a Gaussian with coefficient between these two polynomial powers cost at most $\exp(CV\log N)$ after removing $g^{9V-9}$. For the lower bound one may also simply restrict every free displacement chord to at most $gN^{-4}$: each link costs at least $c g^3 N^{-12}$, and (2) keeps their exponent bounded. In the toron lower-bound shells take the angular apertures $gN^{-4}/(4R^2)$ with $\sqrt{g}\le R\le 1/8$ as in the center proof. They cost only another polynomial factor in $N$ in addition to $g^6$. The upper-bound angular integral there with coefficient $cN^{-8}$ costs at most a polynomial in $N$ for each of the three remaining torons. For $r$ the largest imaginary toron length, this gives

$$
 e^{-CV\log N}g^D L\le Z_{\rm gauge}\le e^{CV\log N}g^D L,
$$
$$
 g^{-D}dZ_{\rm gauge}(r)\le e^{CV\log N}\frac{dr}{r\sqrt{1-r^2}}\quad (\sqrt g\le r<1),
 \qquad g^{-D}Z_{\rm gauge}(r<\sqrt g)\le e^{CV\log N}.           \tag{3}
$$
Replacing the exponent by half the original one costs the same bounds, since replacing $g$ by $\sqrt2g$ in the powers costs at most $2^{D/2}$. The proof of the radial bounds with half the exponent can equally use the original split at $\sqrt g$. This controls bounded powers of $S_W/g^2$ throughout.

The entries of the original Pfaffian, the two-source minors and their first two mass derivatives, including their link Lipschitz constants for a fixed choice of spin and site rows, are bounded by $\exp(CV\log N)$. Indeed their defining matrices have dimension $12V$, each entry has a fixed bound and fixed Lipschitz bound in the product maximum chord metric. Direct Pfaffian expansion, termwise differentiation, and the finite (at most polynomial in $V$) sums of rows give the bound, also on singular backgrounds. At a central seam the thermal Wilson singular gap is at least $c/N$ on the full mass interval: if $\cos k_0\le0$, $W\ge1$; otherwise $|\sin k_0|\ge c/N$. Thus $P_m(I)\ge(c/N)^{6V}$. Its reciprocal and the derivatives needed when taking a ratio cost at most $\exp(CV\log N)$. No inverse away from these central representatives is required.

## A quantitative curvature-moment comparison

In the [exact toron coordinates](thermal_curvature_covariance.md) keep the middle interval

$$
                    \sqrt{g}\,e^{\sqrt L}\le r\le e^{-\sqrt L}.    \tag{4}
$$
In $dr/r$ the combined logarithmic length of the discarded pieces above $\sqrt g$ is $2\sqrt L$. By (3) their absolute contributions after division by $g^D L$ are at most $e^{CV\log N}/\sqrt L$. The same holds with two scaled curvatures inserted, even after the mass derivative of a source minor, since the two curvatures cost $C S_W/g^2$. This also bounds the part below $\sqrt g$.

On (4) use the exact variables $v_i=r a_i n+(g/r)y_i$ for the imaginary torons and $w_e=\exp(ig z_e\cdot\sigma/2)$ for each principal displacement. With Euclidean norms over all these variables, (2) bounds the divided action below by $cN^{-8}(|z|^2+|y|^2)$: principal quaternion chord dominates its angle by a universal constant, and the three maximizing-axis commutators supply exactly the transverse squares with the common factor $g^2$. The same bound holds for the limiting linear action by passage to the limit in these fixed coordinates. The toron and displacement Haar factors after extracting $g^Ddr/r$ are bounded by $C^{V}$ on (4); the face variables $a$ range over $[-1,1]^3$. Thus the region $|y|+|z|>L^{1/32}$ costs at most

$$
          e^{CV\log N}\exp[-cN^{-8} L^{1/16}]
$$
per $dr/r$ in both the true and limiting integrals, also for the energy-weighted source. Absorb the divided energy in half the exponential before integrating the Gaussian. The remaining normal Jacobian of the limiting chart is constant in $z,y$.

On the complementary bounded region, $r,g/r^2\le e^{-\sqrt L}$. With $F_0$ the explicit linear limiting plaquette array $dz+B(y)$ in (1) of the covariance note, every scaled physical curvature component differs from its limiting value by at most $C N^C(1+L)^C e^{-\sqrt L}$ with a **fixed** exponent $C$. Indeed each plaquette has exactly four unitary factors. Expanding a displacement exponential to first order has error at most $C g^2|z_e|^2$. In a two-seam plaquette the commutator minus identity is the quaternion cross product times the two inverse torons; the $y_i\times y_j$ term after division by $g$ carries $g/r^2$, and the inverse rotations differ from their centers by at most $C(r+(g/r)|y|)$. Products with displacements have the same bound. Only finitely many such factors occur per plaquette. The sum of their squared norms over at most $6V$ plaquettes and the identity $1-\cos\theta=\sin^2\theta/(1+\cos\theta)$ give the same form of bound for $|S_W/g^2-\|F_0\|^2/2|$. Products of the two clovers and the two point-split transports inherit it. The smooth toron Haar factors differ from one by at most $Cr^2$, and the product of displacement Haar ratios differs from one by at most $C g^2|z|^2$ using the radial sine Jacobian. Source and Pfaffian center replacements now cost the extra $e^{CV\log N}$ proved above.

The exact face constraints are $a_i^2+(g/r^2)^2|y_i|^2\le1$. Replacing them by the full cube discards boundary strips of total width at most $C e^{-2\sqrt L} L^{1/16}$ on this bounded region. Both nonnegative exponents give Boltzmann weights at most one. The volume of the bounded $y,z$ region, including all unscaled fixed Haar factors, is at most $\exp(C V\log(2+L))$. Thus all middle-region replacements together have absolute error at most

$$
              \exp[CV\log N+CV\log(2+L)-\sqrt L]
$$
per $dr/r$ after extraction of $g^D$. For $L\ge e^{N^5}$ and sufficiently large $N$, both middle-region errors are smaller than $L^{-1/2}$. The middle interval itself has length $L/2-2\sqrt L$. The limiting numerator and denominator each have constant density in this logarithmic coordinate. Its positive gauge density lies between $e^{-CV\log N}$ and $e^{CV\log N}$: (2) bounds its Gaussian form above and below by polynomial multiples of $|y|^2+|z|^2$; the $a,n$ measures and the Haar constants in the chart cost at most $C^{V}$ or its inverse. Thus division by the limiting gauge integrals, then the central signed Pfaffian, and differentiation of the quotient preserve an error of the form

$$
 \max_{X=S,T,\chi\,;\,R=1,\gamma_0}
 \|C_{RX,N}(g,\cdot)-C_{RX,N}(0^+,\cdot)\|_{C^1(|m|\le1/2592)}
                 \le\frac{e^{CV\log N}}{\sqrt{\log(1/g)}} .       \tag{5}
$$
Here $C$ uses the same normalization by $3g^2$ and the signed physical vacuum as the fixed-volume theorem. The harmless spatial sum in a current column costs at most $N^3$. The limiting $C(0^+)$ is precisely the full toron-averaged matrix, since the exact and harmonic Gaussian images and the face weight of the linear chart are unchanged.

On (1) the right side of (5) is at most $e^{-N^5/4}$ for all sufficiently large $N$. Multiplication by any fixed power of $N$ preserves convergence to zero. The scaled determinant in (7) of the refinement theorem stays uniformly nonzero on every fixed rescaled mass interval, and its fitted mass has derivative tending to one there. Quotient differentiation in (3) and (5) transfers the same bounds to the original signed mass and mixing, including their polynomially scaled terms. The endpoint signs and monotonicity then prove the asserted simultaneous simple root. Equation (5) includes the two-source mass derivative, with its four-field contact, at every coupling in (1).
