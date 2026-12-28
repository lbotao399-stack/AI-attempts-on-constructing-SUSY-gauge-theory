# The four constant modes, including the logarithmic case

The [weak-coupling limit](localization.md) needs an integrability result with the **angular law of the curvature**, including a case in which the matrix integral diverges. We give the argument since it also controls proper stabilizers elsewhere on the lattice. For related convergence results on reduced Yang–Mills integrals see Austing and Wheater, [hep-th/0101071](https://arxiv.org/abs/hep-th/0101071) and [hep-th/0103159](https://arxiv.org/abs/hep-th/0103159).

Throughout, real Lie algebras have positive invariant metrics. Use metric volume, all six planes with $\mu<\nu$, and
$$
   K(B)_{\mu\nu}=[B_\mu,B_\nu],\quad Q(B)=\|K(B)\|^2,\qquad
   J_{\mathfrak h}(R)=\int_{\|B\|\le R}\exp(-Q(B)/2)\,dB,\quad
                       B\in\mathfrak h^4 .                                   \tag{1}
$$
Write $d,c,l$ for the dimension, center dimension and number of simple ideals isomorphic to $\mathfrak{su}(2)$ in a compact Lie algebra $\mathfrak h$. An orthogonal decomposition into center and simple ideals is understood.

## 1. The stabilizer inequality

For any Lie subalgebra $\mathfrak k\subset\mathfrak h$ of dimension $s$, center dimension $u$ and number $l'$ of doublet-algebra ideals ($\mathfrak{su}(2)$), one has
$$
       d-s+2(c-u)\ge0.
                                                                            \tag{2}
$$
If equality holds, $\mathfrak k$ contains the full center and all simple ideals except for replacing some of the $\mathfrak{su}(2)$ ideals by one-dimensional toral lines. In particular a **proper** subalgebra at equality has $l'<l$.

To prove it, let $\mathfrak t$ be the center of $\mathfrak k$ and $a=\dim(\mathfrak t\cap\mathfrak z(\mathfrak h))$. The commuting skew actions of $\mathfrak t$ on $\mathfrak k^\perp$ have effective dimension $u-a$, since they act trivially on $\mathfrak k$. Their real rotation planes therefore number at least $u-a$. This gives $d-s\ge2(u-a)$, proving (2). At equality $a=c$, and the complement consists of $u-c$ rotation planes $P_i$ with independent nonzero weights. By the weight addition rule different planes commute. The derived algebra of $\mathfrak k$ preserves each plane, acting trivially since it is perfect and $\mathfrak{so}(2)$ is abelian. The bracket of each plane with itself consequently spans a nonzero line in $\mathfrak t$, metric-dual to its weight. Indeed the bracket has weight zero, and pairing with $\mathfrak t$ gives the weight times oriented area by invariance. Jacobi shows this line acts trivially on every other plane. Thus each plane and its line form a three-dimensional compact simple ideal, the lines are orthogonal, and the remaining summand is the center and the derived algebra of $\mathfrak k$. This proves the equality classification. No assumption that a commuting group tuple lies in a common torus is used in (2).

## 2. Convergence away from the marginal case

For $R\ge2$,
$$
                   J_{\mathfrak h}(R)\le C R^{4c}(1+\log R)^l .               \tag{3}
$$
If $\mathfrak h$ is simple of dimension greater than three, the integral on the complement of the ball is $O(R^{-\epsilon})$ for some $\epsilon>0$. Both estimates permit a fixed polynomial of $K$ in absolute value, with different constants. They also hold for any fixed positive coefficient of $Q$ by scaling.

Here is an induction on dimension. A product upper bound proves the reducible case and the center is elementary. The simple three-dimensional case is evaluated in section 3. For a larger simple algebra put $B=T A$ on $1\le\|A\|\le2$. Away from the compact commuting set the cost is $O(T^{4d}e^{-c_0 T^4})$ with a positive constant after choosing fixed neighborhoods. At a commuting $A^0$ the common centralizer $\mathfrak k$ is proper. Write local coordinates by conjugating
$$
                    A^0+Z+Y,\qquad
              Z\in\mathfrak k^4,\quad Y\in\mathcal Y\subset(\mathfrak k^\perp)^4
$$
by the exponential of a small vector in $\mathfrak k^\perp$. Here $\mathcal Y$ is orthogonal to the conjugation tangents in that complement. These are smooth coordinates with bounded Jacobian by the inverse function theorem. The linearization of $K$ at $A^0$ is injective on $\mathcal Y$. On each simultaneous complex weight space of $\operatorname{ad} A_\mu^0$ outside $\mathfrak k$ it is wedge by a nonzero covector. Its kernel is exactly the conjugation direction. Thus $\dim\mathcal Y=3(d-s)$.

The linear image lies in $(\mathfrak k^\perp)^6$ and is orthogonal to $K(Z)$. The remaining terms are bounded by $C(\|Y\|+\|Z\|)\|Y\|$ since $[A^0,Z]=0$. Shrinking the chart gives
$$
             Q(A)\ge c_1\big(\|Y\|^2+Q(Z)\big).                              \tag{4}
$$
Integrate $Y$ at scale $T^{-2}$ and put $Z=B'/T$. The annulus integral from this chart is bounded by
$$
 C T^{4d-6(d-s)-4s} T^{4u}(1+\log T)^{l'}
   = C T^{-2(d-s-2u)}(1+\log T)^{l'}
$$
by induction in $\mathfrak k$. The exponent is strictly negative by (2) for this simple algebra. A finite cover and dyadic summation prove the tail. A polynomial of $K$ can be absorbed by decreasing the coefficient of $Q$. This argument does not assert arbitrary moments of the four matrices $B$ themselves.

## 3. The exact logarithm and its probability law

In dimension three use an oriented orthonormal basis with $[x,y]=\kappa\,x\times y$ for $\kappa>0$. Then
$$
       J_{\mathfrak{su}(2)}(R)\sim 32\pi^6\kappa^{-6}\log R .                 \tag{5}
$$
There is a probability limit for $K(B)$ with all its moments under this normalized cut integral. Sample independent uniform $n\in S^2,\ u\in S^3$. On $n^\perp\otimes u^\perp$ take a centered six-dimensional Gaussian $Y$ with covariance $\kappa^{-2}I$. The limit is
$$
           K_{\mu\nu}=u_\mu[n,Y_\nu]-u_\nu[n,Y_\mu].                         \tag{6}
$$

Indeed in polar variables $B=r\omega$ the zeros on $S^{11}$ have rank one as $3$ by $4$ matrices. They form the smooth submanifold $M=(S^2\times S^3)/\{\pm1\}$ by $\omega=n\otimes u$ with the simultaneous sign. The induced metric is the product metric and $\operatorname{vol} M=4\pi^3$. The normal space within the sphere is exactly $n^\perp\otimes u^\perp$. The normal derivative of $K$ is (6), with norm $\kappa\|Y\|$. Use a normal chart about $M$. The volume Jacobian at its zero section is one, $Q(\omega)$ bounds the squared normal distance below by a positive constant times it, and outside the tube the angular contribution is exponentially small. Rescale the normal coordinate by $r^{-2}$. For a continuous test $f$ of polynomial growth,
$$
 \lim_{r\to\infty}r^{12}\int_{S^{11}}
       f(r^2K(\omega))\,e^{-r^4 Q(\omega)/2}\,d\omega
       =4\pi^3 (2\pi)^3\kappa^{-6}\ \mathbb E f(K)
$$
by Gaussian domination. With the radial Jacobian $r^{11}$, logarithmic averaging gives (5) and the claimed moment law. In particular the matrices explore a whole range of radial scales. Replacing the commuting valley by one fixed radius loses the logarithm.

## 4. Curvature distribution for all factors

On $\mathfrak h_{\rm ss}=[\mathfrak h,\mathfrak h]$ take independent **normalized** laws from (1) without a cutoff on the simple factors of dimension above three, and (6) for each three-dimensional factor. Set the central curvature to zero. Denote the resulting random two-form by $K_*$ and put
$$
 J_*=\prod_{\dim\mathfrak h_i>3} J_{\mathfrak h_i}(\infty)
            \prod_{\dim\mathfrak h_i=3}32\pi^6\kappa_i^{-6},                  \tag{7}
$$
where the indices are simple ideals. The normalized law of $K$ on the semisimple ball tends to that of $K_*$ and its normalizing integral is asymptotic to $J_* (\log R)^l$. Compare with a product of balls of radius $R$ and of radius $R/\sqrt{\#\text{ factors}}$. Both have the same leading coefficient. The difference for polynomially weighted tests is negligible too, by applying this comparison to a positive majorant $C(1+Q^m)$. The empty product and the zero-dimensional integral equal one.

Two identities useful for distinguishing this limit from a free Gaussian with a zero-mode convention are
$$
   \mathbb E e^{-t\|K_*\|^2/2}=(1+t)^{-(d-c)},\quad t\ge0,\qquad
        \sum_{\mu\nu\rho\sigma}\epsilon_{\mu\nu\rho\sigma}
            \langle K_{*,\mu\nu},K_{*,\rho\sigma}\rangle=0 .                 \tag{8}
$$
The first is scaling of the $4\dim\mathfrak h_i$ variables in each quartic integral and the six real Gaussian coordinates in (6). For the second identity use invariance and Jacobi for each commutator, or the common $u$ in (6). In particular $\|K_*\|^2/2$ has the unit-rate gamma law of shape $d-c$ for $d>c$. For a purely abelian algebra it is zero. All formulas use the actual metric, so the $\kappa$ dependence in the normalization is retained.
