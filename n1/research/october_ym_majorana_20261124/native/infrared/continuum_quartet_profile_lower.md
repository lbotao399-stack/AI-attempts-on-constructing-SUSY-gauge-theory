# A fieldwise comparison for the two separated continuum chiral mass profiles

Use the true unshifted physical adjoint Dirac operator on the fixed flat torus, coupled to any smooth unitary connection. Write $F$ for its curvature in physical units. For any nonempty physical ball $B$ there is a constant depending only on the ball and the fixed torus such that every zero mode $\psi$ satisfies

$$
     \|\psi\|_{L^2(B)}
          \ge e^{-C_B(1+\|F\|_\infty)}\|\psi\|_{L^2(T^4)} .           \tag{1}
$$

The bound uses no sup norm of a connection potential, derivative norm of curvature or global choice of gauge. In particular, on all admissible lattice reconstructions $\|F\|_\infty\le C/a^2$ and the exponent in (1) is at most $C_B N^2$.

Let $f,h$ be two fixed nonnegative smooth physical profiles, each positive on some ball, with disjoint supports. On a field with exactly four negative gluino zero modes and no positive one use the original quaternionic kernel Grams of the two continuum multiplication operators $f,h$. Denote by $w_{f,h}$ their full unnormalized two-bilinear coefficient, and by $w_{1,1}$ the same coefficient at both profiles equal to one. The measures use the same true physical normalization and mass conversion. Then

$$
          e^{-C_{f,h}(1+\|F\|_\infty)} w_{1,1}
          \ \le\ w_{f,h}\ \le\ \|f\|_\infty\|h\|_\infty w_{1,1}.   \tag{2}
$$

At the other kernels and invertible backgrounds both these same-chirality coefficients vanish. Equation (2) therefore holds pointwise everywhere and after integration against any nonnegative gauge spectator under either native hard action. The universal lower at cutoff $N$ is $e^{-C_{f,h}N^2}$. The statement is for actual continuum mass profiles on the kernel. Replacing a multiplication operator by the site Gram $B^\dagger f B$ is a separate observation problem.

**Covariant annular estimate.** Use physical units and normalize the zero mode to norm one. On a Euclidean ball of fixed radius less than the injectivity radius, the Weitzenböck identity gives $\nabla^\dagger\nabla\psi=V\psi$ with $\|V\|_\infty\le C\|F\|_\infty$ on the spin-color fiber. Trivialize radially, writing $u=\log|x-x_0|$ and using the fixed Cartesian spin frame. On an annulus of radii between $b/2$ and $4b$ at fixed sufficiently small $b$, conjugation by $e^u$ removes the first derivative from the radial Laplacian. Up to the potential of norm $C_b\|F\|_\infty$, the equation for $v=e^u\psi$ is

$$
        [\partial_u^2+\Delta_{A(u),S^3}-1]v=0 .
$$

Here $\Delta_{A(u),S^3}$ is the nonpositive covariant angular Laplacian. Radial gauge implies $\|\partial_u A_{\rm angular}(u)\|\le C_b\|F\|_\infty$, by contracting curvature with the radial and angular tangent vectors. The angular adjoint is taken in the fixed round volume on the unit sphere. For any compactly supported smooth spinor $z$ on this cylinder this gives the quadratic-form estimate

$$
  \left|\int\langle z,(\partial_u\Delta_{A(u),S^3})z\rangle\right|
    \le C_b\|F\|_\infty
                    \|z\|_2\|\nabla_{\rm angular}z\|_2 .
$$

It follows by differentiating the quadratic angular energy on a fixed test, where the variation has one undifferentiated factor and one angular derivative. This avoids any derivative of $F$.

Take a smooth strictly decreasing strictly convex $\phi$ on this fixed $u$ interval with $|\phi'|,\phi''$ bounded above and below by positive constants. Conjugating by $e^{\tau\phi}$ gives the symmetric operator $S=\partial_u^2+\Delta_{A(u),S^3}-1+\tau^2(\phi')^2$ and the skew operator $T=-2\tau\phi'\partial_u-\tau\phi''$. Integrating their commutator gives the same radial terms as in the [original annular proof](simultaneous_separated_charge_one_radius.md): $4\tau\phi''|\partial_u z|^2$ and $(4\tau^3(\phi')^2\phi''-\tau\phi'''')|z|^2$. The additional angular commutator is $2\tau\phi'\partial_u\Delta_{A(u),S^3}$, whose quadratic form has modulus at most $C_b\tau\|F\|_\infty\|z\|_2\|\nabla_{\rm angular}z\|_2$. To absorb it, the form identity for $S$ first gives

$$
  \tau\|\nabla_{\rm angular}z\|_2^2
       \le \tau|\langle Sz,z\rangle|+C_b\tau^3\|z\|_2^2
       \le \|Sz\|_2^2+C_b'\tau^3\|z\|_2^2 .
$$

Use a sufficiently small fixed multiple of this bound with the positive $\|Sz\|_2^2$ and radial commutator terms before absorbing the angular commutator by Young's inequality. Its remaining cost $C_b\tau\|F\|_\infty^2\|z\|_2^2$ is absorbed by the cubic term when $\tau\ge C_b(1+\|F\|_\infty)$. The squared potential costs $C_b\|F\|_\infty^2\|z\|_2^2$ and is absorbed at the same threshold. Thus the resulting weighted operator controls a fixed multiple of $\tau^3\|z\|_2^2+\tau\|\partial_u z\|_2^2+\tau\|\nabla_{\rm angular}z\|_2^2$.

Apply it to $v$ with a cutoff vanishing on $B_{b/2}$, equal to one from radius $b$ through $5b/2$, and vanishing again near $4b$, with outer derivatives at radii at least $3b$. Choose the inner-derivative support strictly inside $B_b$. Caccioppoli on the derivative annuli gives a gradient bound $C_b(1+\|F\|_\infty^{1/2})$ times the $L^2$ norm on a fixed enlargement; the inner enlargement stays inside $B_b$. This is the covariant integration-by-parts estimate for $\nabla^\dagger\nabla\psi=V\psi$, with the derivative of the cutoff bounded. The exponential weight is radially decreasing, with a fixed strictly positive difference from radius $2b$ to $3b$. Absorbing the polynomial cutoff prefactors by adjusting constants yields

$$
 \|\psi\|_{L^2(B_{2b}(x_0))}
    \le e^{C_b\tau}\|\psi\|_{L^2(B_b(x_0))}+e^{-c_b\tau},
 \qquad \tau\ge C_b(1+\|F\|_\infty).
$$

The interior up to $b$ can be added directly on the right. Cover the torus by finitely many $b$-balls, with $b$ chosen to allow a final ball inside $B$. At least one has norm bounded below by a positive cover constant. Join its center to the final center by a chain of bounded length with inter-center steps at most $b$. If the previous norm is at least $e^{-D(1+\|F\|_\infty)}$, use $\tau=C_b'(1+D)(1+\|F\|_\infty)$ at the next center to make the outer error less than half that lower. Each step produces another bound of the same form with an enlarged fixed $D$. This proves (1) in a number of steps independent of the connection, bundle and cutoff.

Finally the two multiplication Grams on the quaternionic kernel lines are positive operators each bounded below by $e^{-C(1+\|F\|_\infty)}I$ using (1) on a ball where the respective profile is bounded below. They are bounded above by their respective profile suprema. The mixed coefficient in the two-line quaternionic determinant is separately order preserving: after diagonalizing the first Gram it equals its first eigenvalue times the second diagonal entry of the second Gram plus its second eigenvalue times the first diagonal entry. For the pair $(I,I)$ it equals two. Multiplying by the common positive primed weight and $a^2$ proves (2).
