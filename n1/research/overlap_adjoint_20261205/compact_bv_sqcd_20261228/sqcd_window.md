# A positive SQCD response at the exact Yukawa coupling

We resolve a small part of the scalar distribution in the **original** soft-mass integral, with no change of its action or denominator. This gives a bounded insertion, independent of the gauge links, spin variables and couplings. In contrast with a projection by powers of the total energies, the insertion has a pointwise interpretation in terms of squark ranks. For $f\ge N-1$ the leading signed density at one end of this distribution is strictly positive for every prescribed $g,y>0$, in particular $y=g/\sqrt2$. We also give a smooth site-local variant in [Scalar weight](sqcd_site.md).

## 1. Observable and result

Take [Two colors (1)–(5)](sqcd_two.md) and the original fixed $SU(N)$ action, $N\ge2$, with $f\ge N-1$ defining pairs, zero superpotential, soft mass squared $t$, positive couplings and a sufficiently fine fixed even torus. Use all hypotheses of [Positive scalar response](sqcd_response.md) for $f\le N$ or [Above equal flavor](sqcd_excess.md) for $f>N$, including the support conditions on the profiles. In particular use the simultaneous collar, AP spinors and original sign of the exponent. Put
$$
 r=N-2,\qquad b=f-r,\qquad L=bj,\qquad
 u=(N-f)_+ j,\quad v=(f-N)_+ j,\qquad j\ge1.
$$
The original word $\mathcal O=\mathcal D(c)^j\mathcal R$ has the determinant after a common nonnegative smearing $c$ of the meson and the indicated $u,v$ full-color gluino bilinears. Use the unscaled mesons. All profiles are fixed as in the preceding references. In particular $c$ is positive on an open set. Use $\Delta=1$ at $f=N-1$, $\Delta=4(f-N)+5$ at $f\ge N$.

At each site order the singular values of each $N$ by $f$ matrix decreasingly. Put $P_x=\widetilde Q_x^\dagger$ as in [Rank](sqcd_rank.md) and define
$$
       X_x=\sum_{i>r}\big(\sigma_i(Q_x)^2+\sigma_i(P_x)^2\big),
                         \qquad X=\sum_x X_x.                      \tag{1}
$$
Thus $X$ is a sum of squared distances to the matrices of rank at most $r$, separately in the two species. For $N=2$ it is the entire scalar norm squared. This is a continuous gauge and flavor invariant, invariant also under the two axial tests of [Meson angle](sqcd_phase.md). There is no choice of a large-color subspace at a degenerate matrix.

Let $V$ be the number of sites and $p=4bV+2L$. Write
$$
     A_y=\frac{C_r(1)}{C_{\rm vac}}
                 (2/y^2)^{rj}\gamma(c)^{rj},\qquad
                     \gamma(c)=\sum_x c_x .
$$
All these constants are positive, with the original normalization of Two colors. For any continuous bounded test $f_0$ on the half-line one has a limiting real signed density
$$
   \boxed{\displaystyle
     \lim_{t\downarrow0}t^{-\Delta}
                  \langle f_0(X)\mathcal O\rangle_t
              =\int_0^\infty f_0(s)\,s^{p-1}D(s)\,ds,\qquad
              D(0)>0 .}                                            \tag{2}
$$
Here $D$ is real analytic, with an entire extension in $s$. Its sign **away** from zero is not asserted. The large-$s$ integrand at real positive $s$ is bounded in absolute value by a polynomial times a decaying exponential. In particular every sufficiently small fixed interval from zero gives a strictly positive limiting response. A bounded probe of arbitrarily small width suffices.

For the exponential test the following also holds **jointly**:
$$
       \boxed{\displaystyle
          \lim_{t\downarrow0}
            t^{-\Delta}\,\alpha(t)^p
                  \left\langle e^{-\alpha(t) X}\mathcal O
                                                \right\rangle_t
                        =\Gamma(p)D(0)>0 .}                         \tag{3}
$$
One may take $\alpha(t)=\log(1/t)$, or any positive $\alpha(t)\to\infty$ bounded eventually by $t^{-\epsilon}$ for some sufficiently small $\epsilon>0$ depending on the finite problem. In particular the nonzero power test costs just a logarithm besides $t^\Delta$ with the first choice. All statements refer to the original signed vacuum in the denominator. They do not assert that the integral of $s^{p-1}D(s)$ over the whole half-line is positive for every $y$.

## 2. What the distance measures in the selected sector

By the two axial identities only the sector $\kappa=j$ contributes to the numerator. Keep that sector for all bounds. In the coordinates of Two colors (8), on any compact surviving patch, each matrix is, up to left and right unitary changes,
$$
   \begin{pmatrix}
          t^{-1/2} S^{1/2}+O(1)&O(1)\\
          O(1)&w_{\rm block}+o(1)
   \end{pmatrix},\qquad S>0 .
$$
Indeed the last two rows and last $b$ columns are exactly the charged normal module $E'$ for each species. The neutral $Uv_x$ is $H$-fixed and the lower two rows of the tangent use only the first $r$ flavors. Lower right blocks of the two matrices are the two charged squarks at that site, with the same adjoint on $\widetilde Q$ as in (1). If $r=0$ these statements are immediate.

For $r>0$ eliminate the off-diagonal rectangles by two triangular matrices with diagonal identity and off-diagonal norm $O(\sqrt t)$. The bottom block changes by $O(\sqrt t)$ and every singular value is squeezed between the corresponding diagonalized one times $1\pm O(\sqrt t)$, by the operator norm bounds on the two multipliers and their inverses. The top $r$ singular values diverge. Thus
$$
                            X_x\longrightarrow\|w_x\|^2 .           \tag{4}
$$
The neutral integration of Two colors section 4 can still be done by its circular symmetry, since the new test in (4) is independent of all neutral variables. The same compact-patch exhaustion and absolute majorants apply by boundedness. It follows from Two colors (5) that the right side of (2) is exactly
$$
             A_y\,\mathcal H_j
             [f_0(\|w\|^2)\mathcal R_H\mathcal D_b(c)^j].            \tag{5}
$$
One may keep arbitrary joint bounded continuous tests on the $X_x$ in this step. The link weight $\mathcal W_g$ and factor $T_{r,j}$ are the inherited ones. In particular the residual integral is not divided by its own vacuum.

For later use, $X$ satisfies (2) of [Small-mass expansions](soft_expansion.md) in the selected sector. In fact $X\le C K_G$. In tree gauge every site differs from the root by at most $C\sqrt{K_G}$, and the displacement sum $L_{\rm chord}$ of the root columns in Rank section 2 is at most $C\sqrt{K_G}$ by the triangle inequality. Apply (3) there to $[Q,P]$ at the root. The $(r+1)$st singular value of either species is bounded by that of this joint matrix and changes by at most the norm of the site offset. This proves the bound, also for $r=0$. The estimate uses only the gap from identity required by the nonzero index, so holds on an open neighborhood in the band of the supported sector.

## 3. The leading density

Put $d_0=4bV$. At fixed residual links $h$ expand the odd polynomial with the indicated gluino insertions as
$$
        I^{H,b}_{h,w}(\mathcal R_H)
           =\sum_{\ell\ge0} y^{2L+2\ell} P_{h,\ell}(w,\bar w),
               \qquad P_{h,0}=P_h(\bar w).
$$
The sum is finite and the degree of each scalar polynomial is $2L+2\ell$. This follows because each Yukawa vertex uses one scalar, odd powers are excluded and every matter zero has to be supplied at the first order. The first coefficient on the real form is the nonnegative polynomial of [Positive scalar response (4)](sqcd_response.md) or [Above equal flavor (3)](sqcd_excess.md), with zero on the prohibited ranks. Evaluate the coefficients by the original finite expansion even at a rank change.

Use $w=\sqrt s\,\omega$ with the probability measure on the unit sphere of $\mathbb C^{d_0}$. The scalar measure is $s^{d_0-1}ds\,d\omega/\Gamma(d_0)$. The determinant power supplies $s^L$ and the spin polynomial supplies $s^{L+\ell}$. Formula (5) therefore gives
$$
 \begin{split}
 D(s)=\frac{A_y y^{2L}}{\Gamma(d_0)}
 \int dh\,\mathcal W_g(h)T_{r,j}(h)
 \int d\omega\ &\mathcal D_b(c;\omega)^j
             \sum_{\ell\ge0}(s y^2)^\ell P_{h,\ell}(\omega,\bar\omega)\\
       &{}\cdot \exp[-s K_H(h,\omega)-s^2g^2\|\mu_H(\omega)\|^2/2] .
 \end{split}                                                       \tag{6}
$$
The notation $\mathcal D_b(c;\omega)$ evaluates the residual determinant on the sphere. Compactness gives the entire extension. The conjugation in Positive scalar response section 3 preserves the radius, giving reality on the real axis. The strict uniform hopping bound in Two colors (3) gives the real positive-axis decay.

At zero only the first polynomial is needed. To fix its sign and constant, integrate the homogeneous angular coefficient against a scalar Gaussian of unit inverse covariance. This multiplies its spherical integral by $\Gamma(p)/\Gamma(d_0)$. The flavor averaging and real Gaussian formula (5)–(6) of Positive scalar response with $R=I$ give
$$
       \boxed{\displaystyle
       \Gamma(p)D(0)= A_y y^{2L}\frac{L!}{a_{b,j}}
             \int dh\,\mathcal W_g(h)T_{r,j}(h)
                   \mathbb E_\xi P_h(C_c^{1/2}\xi)>0 .}            \tag{7}
$$
Here $\xi$ is a standard **real** Gaussian, $C_c$ multiplies by $c_x$ and $a_{b,j}=L!\prod_{i=0}^{b-1}i!/(j+i)!$. The support argument there or in Above equal flavor gives a real witness supported strictly inside $\{c>0\}$ on a nonempty open gauge set of simultaneous required ranks. The Gaussian on that range sees it. All weights in (7) have the inherited nonnegative convention. This establishes the strict inequality for every prescribed $g,y>0$ at the indicated fixed lattices.

There is no singular component at either endpoint in (5). For interval indicators apply the same exhaustion with (4) away from the two limiting spheres, which have zero volume. This justifies the interval claim without invoking positivity of a signed measure. For any small enough fixed interval with a positive limiting coefficient the original response is positive for sufficiently small $t$.

## 4. Moving the observation while removing the mass

For a bounded smooth $f_0$ with bounded derivatives use [Small-mass expansions (5)](soft_expansion.md) on the sector-restricted numerator, using $m_r$ as the compensating mass exponent and (1) as the singular-value observable. Apply it also to the original vacuum with exponent $m_{\rm vac}$. The limits for all fixed such tests are (5) above before division, and the positive vacuum of [Small mass (2)](higgs_limit.md). It follows by division with $\Delta=m_{\rm vac}-m_r$ that
$$
 \left|t^{-\Delta}\langle f_0(X)\mathcal O\rangle_t
              -\int f_0(s)s^{p-1}D(s)\,ds\right|
                \le C t^\delta\|f_0\|_{C_b^D}                       \tag{8}
$$
with fixed finite order $D$ and $\delta>0$. In the derivative norm $D$ denotes an integer independent of the density $D(s)$. Take $f_0(s)=e^{-\alpha s}$ for $\alpha\ge1$. The error after multiplying by $\alpha^p$ is at most $C t^\delta\alpha^{D+p}$. In the limiting integral put $u=\alpha s$ and use (6) and dominated convergence. The limit is (7), with error $O(1/\alpha)$ by the bounded first derivative on the positive axis. This proves (3) whenever $\epsilon(D+p)<\delta$.

The same argument for $f_0(s)=\psi(\alpha s)$ with nonnegative nonzero smooth compactly supported $\psi$ replaces $\Gamma(p)$ in (3) by $\int_0^\infty \psi(u)u^{p-1}du$. For a **fixed** strength the Laplace transform in (2) is real analytic in $\alpha$ in a neighborhood of the closed positive axis by the hopping bound. Its zeros for $\alpha\ge0$ are finite, since (7) excludes zeros for sufficiently large $\alpha$. Thus a common arbitrarily small positive strength works for nonvanishing on any given countable list of these problems. A zero at $\alpha=0$ is not excluded. [Checks](check_sqcd_window.py) test the powers, triangular elimination and the scalar angular factors.
