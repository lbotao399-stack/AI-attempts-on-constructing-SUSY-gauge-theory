# Small-mass expansions at fixed compact cutoff

At a fixed finite box one can give a rate for the limits with a soft scalar mass, even when several stabilizers are present. We give an expansion of **signed** insertions. It applies before dividing by the vacuum, at the level of the actual Grassmann coefficient. It also gives simultaneous limits with a narrowing scalar probe in [the rank-resolved SQCD response](sqcd_window.md). No scale in this result is uniform as the lattice changes.

## 1. Scope and estimate

Use [Regulator (1)–(8)](regulator.md) with compact Lie group, real matter dimension $n>0$ and $V$ sites, with the smooth supported overlap band. Put $t>0$ for the soft mass squared. Allow any fixed polynomial in the elementary slots, link-smooth coefficients, scaled slots $\sqrt t\,\phi$ and finite explicit powers of $\sqrt t$. Take the odd coefficient before integration over links and scalars. All odd integrations, finitely many link derivatives with the supported weights, and polynomial source multiplications are allowed. This includes the fixed components of [the ordinary](off_shell.md) and [extended](extended_wick.md) weighted BV equations after the indicated auxiliary evaluations. Keep the unnormalized weight. Do not take the absolute value of the resulting Pfaffian. Allow a fixed gapped index sector or a finite sum of them. In each case use smooth zero extension of the weighted terms past the band.

Assume the remaining scalar exponential is
$$
          \exp[-t\|\phi\|^2-K(U,\phi)-P(U,\phi)] ,                  \tag{1}
$$
with $K,P\ge0$ real analytic and homogeneous of degrees two and four in the real scalar coordinates. The standard hopping and D potential have this form. One can include a homogeneous cubic superpotential with its gradient square in $P$, or a homogeneous quadratic one with its gradient square in $K$. We require that $K^2+P$ is not identically zero on any connected open angular component used below. The hopping already suffices on a lattice with two distinct neighboring sites, by putting a nonzero field at just one site. No bound is imposed on the dimension of its zero set. We make no assertion here about inhomogeneous cubic and quadratic superpotentials with a sign-indefinite cubic cross term.

One may multiply each term by $f(X)$ where $X\ge0$ is homogeneous of degree two and, on a neighborhood of the angular support,
$$
                   X\le C\sqrt{K^2+P}.                              \tag{2}
$$
The function $f$ is smooth on $[0,\infty)$ with bounded derivatives of all orders, including order zero. Polynomial growth of a fixed order in these bounds also works. Take $X$ real analytic on the angular variables, or use the singular-value tests in section 3. With no probe use $f=1$. Finitely many $X_i$ with (2) work by the same argument with partial derivatives.

**Expansion.** Write $I_f(t)$ for any such integral. There is an integer $q>0$ and an exponent $a_0\in q^{-1}\mathbb Z$ such that it has an asymptotic expansion in
$$
                     t^{a}(\log t)^h,\qquad
        a\in q^{-1}\mathbb Z,\ a\ge a_0,\quad 0\le h\le H .          \tag{3}
$$
Here $H$ is finite, and through any order the coefficients are continuous linear functionals of $f$. More precisely for each real $B$ off the exponent grid one can keep all terms with $a<B$ and bound the remainder, for $0<t\le1$, by
$$
                      C_B t^B \|f\|_{C_b^{D_B}} .                   \tag{4}
$$
A weighted derivative norm is used for polynomial growth. Any fixed number of $t\partial_t$ derivatives is allowed in the expansion, keeping $f$ fixed. In particular, if $t^\lambda I_f(t)$ has a finite limit for every fixed such $f$, with rational $\lambda$, then
$$
         \left|t^\lambda I_f(t)-I_f^{\rm lim}\right|
                          \le C t^\delta \|f\|_{C_b^D}              \tag{5}
$$
for some $\delta>0$ and finite $D$. The differentiated versions of (5) have zero limit for positive orders of the logarithmic derivative. This last conclusion does not follow just by differentiating an unspecified little-oh term.

## 2. One Mellin parameter for both potentials

By homogeneity and finite expansion it suffices to take one power $t^{j/2}$ times a homogeneous scalar polynomial of degree $l$ with smooth angular coefficients, including the gauge measure. Empty rank and index contributions are allowed. Set $\phi=\sqrt u\,\omega$ on the unit real sphere, and $\alpha=nV+l/2>0$. Absorb all constant measures and the angular volume into a smooth density $A$. On that sphere write
$$
      F=\sqrt{K^2+P},\qquad h=K/F,\qquad b=X/F .
$$
The potentials here use $\omega$ in place of $\phi$. Ignore $F=0$ for the moment, an angular null set by real analyticity. Then $0\le h\le1$, $0\le b\le C$, and the radial integrand beside $u^{\alpha-1}e^{-tu}$ is
$$
         \exp[-v h-v^2(1-h^2)] f(v b),\qquad v=u F.
$$
Its Mellin transform in $v$ is
$$
         L_f(s;h,b)=\int_0^\infty v^{s-1}
                          e^{-v h-v^2(1-h^2)} f(v b)\,dv .
$$
It is holomorphic for $\Re s>0$ and smooth up to the displayed parameter boundaries from inside. On compact real strips there, it decays faster than any required inverse power of $|\Im s|$, including under a fixed number of parameter derivatives. Indeed the large-$v$ exponential is bounded by $e^{-v}$ for $v\ge1$, since $h+1-h^2\ge1$ on this interval of $h$. At zero derivatives in the parameters create no negative powers of $v$. Integrate by parts in $\log v$ for the vertical bounds. Every prescribed bound costs a finite number of the indicated norms of $f$.

Consider
$$
                   J_f(s)=\int A\, F^{-s} L_f(s;h,b) .
$$
We give the continuation used in the proof. Use the real analytic normal-crossings theorem for the ideal of one analytic function on the compact angular manifold, for instance [Bierstone and Milman, Theorem 1.10 and the following Jacobian assertion](https://arxiv.org/pdf/alg-geom/9508005). Resolve $K^2+P$, multiplying by the boundary equations when needed in section 3. In local coordinates on the resulting manifold, on each sign orthant after a smooth partition, the function $F$ is a positive unit times a product of nonnegative coordinate powers. The powers are half-integers. The absolute Jacobian is also a monomial times a unit. This change of variables is legitimate for integration since the blowups are isomorphisms off lower-dimensional sets. If necessary square the nonnegative coordinates of the orthant to make the powers integers, retaining the Jacobian. The bounded quotients $h,b$ are smooth up to the closed orthant. Indeed the analytic numerators must vanish to at least the denominator orders at each coordinate face by boundedness, so the monomial divides them. This argument is local on the support; resolve on compact charts or restrict the resolution of the full analytic functions to their needed neighborhoods. The collar and spin factors only have to be smooth in $A$. There is no claim that a zero-extended collar is real analytic.

In particular $J_f$ converges for $0<\Re s<c_0$ for some $c_0>0$. To continue it past any fixed positive real part the only exceptional integrations are of the form
$$
        \int_{[0,1]^d} \prod_i x_i^{e_i-d_i s}
                       H_f(x,s)\,dx,\qquad e_i,d_i\ge0
                               \text{ integers}.                    \tag{6}
$$
The powers of the unit in $F^{-s}$ cost at most a polynomial in $|\Im s|$ on differentiation. The other bounds just proved allow all the fixed derivatives of $H_f$ with any remaining vertical decay. Expand at zero independently in each variable with $d_i>0$, using the Taylor integral remainder up through an order making that remainder integrable on the required strip. The polynomial terms have denominators $e_i+1+k-d_i s$ for $k\ge0$. This argument can be iterated on the remainders, since mixed derivatives through the sum of the required orders are bounded. It proves the continuation, with poles on finitely many positive rational progressions and bounded order. There are only finitely many charts. It also gives the same vertical controls away from the poles with finite profile losses.

Take $0<c<\min(c_0,\alpha)$. Mellin inversion, absolute convergence on this line and the elementary radial gamma integral give exactly
$$
         I_f(t)=\frac{t^{j/2}}{2\pi i}
          \int_{c-i\infty}^{c+i\infty}
              \Gamma(\alpha-s)t^{s-\alpha} J_f(s)\,ds .            \tag{7}
$$
Move the line to the right, taking the negative residues of the crossed poles for this upward line convention. In addition to (6) the poles come from $s=\alpha+k$, $k\ge0$. This gives (3) and (4) by the finite vertical bounds and the gamma decay, with the same conclusion after multiplying the integrand by any fixed power of $s-\alpha+j/2$. A finite sum has a common denominator for the exponents. If the limit in (5) exists for every fixed test, the coefficients of all divergent powers and logarithms in that sum vanish as functionals by uniqueness of the asymptotic scale. Shift to a line strictly between zero and the first possible positive exponent after the prefactor. This proves (5), with a bound that can now be used on varying tests.

## 3. Singular values and consequences

In particular allow $X$ on defining SQCD pairs to be a sum of squared singular values in selected ordered places of $Q_x$ and $P_x=\widetilde Q_x^\dagger$ over sites, provided (2) holds. Here is a resolution of the angular-coordinate issue independent of differentiability of singular vectors. Take the ordinary rectangular complex singular-value integration formula on each matrix, retaining both full unitary frame integrals with probability Haar measure. On an $N$ by $f$ matrix the density in the decreasing nonnegative singular values is, up to a constant,
$$
      \prod_i s_i^{2|N-f|+1}
                       \prod_{i<j}(s_i^2-s_j^2)^2\,ds .
$$
This follows by the Euclidean change of variables on the full-rank distinct stratum. Each pair of off-diagonal frame entries gives determinant $(s_i^2-s_j^2)^2$ in real volume, the diagonal phases give $s_i$ and the rectangular complement contributes $s_i^{2|N-f|}$. The omitted strata are null. Extract the common radial variable from all the $s_i$ to recover the same angular integral on their joint unit sphere, restricted by the order and positivity inequalities. The frames range over compact analytic manifolds, and the matrices are analytic functions of the new variables. The selected $X$ is a polynomial in the ordered coordinates. Include the order and sign walls in the product resolved in section 2. Each factor is then a monomial times a unit since it divides that product, and the required inequalities select sign orthants. The angular Jacobian is smooth there. The argument for (6) now applies also to these invariant tests, even at repeated singular values.

For the unmodified vectorlike vacuum with $g>0$, nonzero conjugate Yukawa coupling and no superpotential, [Small mass (2)](higgs_limit.md) gives $t^{n-k}Z(t)\to C>0$ for $k$ the largest real orbit dimension. Thus (5) gives an actual positive power rate for the **signed** vacuum and for the stated smooth gauge spectators. Division of expansions gives (3) for the corresponding normalized signed polynomial insertions, enlarging the exponent grid as needed. In a quotient the maximum logarithmic power can grow with the order of the expansion. The leading constant in the denominator is essential. The proof does not supply a comparable rate for an absolute value of a fluctuating spin polynomial, a uniform estimate through increasing volume, or a nonperturbative coupling trajectory.

[Finite examples](check_soft_expansion.py) test the radial sign, powers, logarithm and a varying test. The small-mass application with a bounded insertion at the prescribed Yukawa coupling is [SQCD scalar window](sqcd_window.md).
