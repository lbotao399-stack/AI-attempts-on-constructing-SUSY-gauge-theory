# Weak coupling on the original compact box, including all flat backgrounds

This is a fixed-lattice theorem for the compact action of [regulator (1)–(8)](regulator.md). It leads to a [four-space limit with paired matter](singlets.md). We do not add a holonomy penalty, change the Wilson weight or remove the flat links. Matter and its Yukawa mixing are present for every $g>0$. The regime of the theorem is $g\to0$ at **fixed** side $N$ and fixed $t>0$ for matter. It gives no uniform error at the logarithmic running of an interacting theory.

## 1. Statement

Let $G$ be any compact Lie group, possibly disconnected, $\mathfrak g$ its algebra with the metric of the faithful link representation, and let $d,c,l$ be its dimension, center dimension **of the algebra**, and number of $\mathfrak{su}(2)$ ideals. Use an even $N$, $V=N^4$, all four antiperiodic spin cuts, and divide each plaquette weight by its value at one. Use one bare coupling $g$. Allow the pure theory or any real matter block $W$ as in that regulator, $\mathcal W=0$, $y_\pm=g/\sqrt2$ and the full auxiliaries. Use principal Lie logarithms near the identity only. Extend these observables with a fixed smooth cutoff in a larger chart, or use the global projected anti-Hermitian parts. Write
$$
     F_g(p)=g^{-1}\log U_p,\qquad K_0=\ker(\mathrm{Ad}:G\longrightarrow O(\mathfrak g)).
$$
The dominant flat set $\mathcal F_*$ consists of the flat configurations $U_p=1$ whose four fundamental holonomies belong to $K_0$. Let $d\sigma$ be its induced volume in the metric on links. Take the parallel adjoint frame from a root on this set. Its value is path independent since all adjoint holonomies are one. Use the ordinary real coboundary $d_1$ from links to faces in this frame. Define $\mathcal Y=(\ker d_1)^\perp$ in link space, $P$ the orthogonal projection onto $\operatorname{im}d_1$ in face space. Use $\operatorname{vol}G$ for the full metric volume of the group.

**Theorem.** Put
$$
 \begin{aligned}
 b_N&=3(V-1)d+2(d-c),\qquad r_N=3(V-1)d,\\
 A_N&=\frac{V^{d-c}\,2^{-l}J_*}{(\operatorname{vol}G)^{4V}}\,
       \frac{(2\pi)^{r_N/2}}{\det(d_1^*d_1|_{\mathcal Y})^{1/2}},
 \end{aligned}                                                              \tag{1}
$$
where $J_*$ is [matrix (7)](matrix.md). For an unnormalized insertion $\mathcal I_g$ of the full finite theory,
$$
 \lim_{g\downarrow0}
  \frac{\mathcal I_g(O)}{g^{b_N}(\log(1/g))^l}
    =A_N\int_{\mathcal F_*}d\sigma(U^0)\
          \mathbb E_{G_P,K_*}\,
       \mathcal I^{\rm free}_{U^0}
                    \big[O(U^0,G_P+N^{-2}K_*,\phi,\lambda,\psi,X)\big].       \tag{2}
$$
Here $G_P$ is centered real Gaussian of covariance $P$, and $K_*$ is the independent random Lie-algebra two-form of [matrix section 4](matrix.md#4-curvature-distribution-for-all-factors), extended as a constant in the parallel frame. The second argument of $O$ is the limit of $F_g$. The functional $\mathcal I^{\rm free}_{U^0}$ is **unnormalized**. It keeps the exact spin shifts in the flat links, the original massless $D$ and algebraic $X$, the scalar kinetic term and $t\|\phi\|^2$. It deletes the Yukawa and D-term, which tend to zero here. All fixed polynomials in those fields and $F_g$, with continuous link coefficients on the support, are allowed, including covariant difference stencils and transports. Clover leaves give the corresponding transported averages. In (2) the gauge integral can also be taken alone or with continuous bounded tests of the indicated curvatures. Empty determinants in (1) equal one.

For the empty full insertion the right side is **strictly positive**, so division gives every normalized limit in the theorem. This assertion does not require positivity of the interacting SQCD Pfaffian. At fixed $N$, the limiting vacuum is a mixture over flat holonomies acting on matter, and the curvature law has a non-Gaussian harmonic component whenever $\mathfrak g$ has a nonabelian factor.

## 2. The possible saddles and the dimension count

Write $S(U_p)=2\operatorname{Re}\operatorname{tr}_L(1-U_p)$. It is nonnegative, vanishing only at the identity by faithfulness. The normalized Wilson factor is $\exp[-S/g^2]$ and $S(\exp Z)=\|Z\|^2/2+O(\|Z\|^4)$. The normalized collar is continuous, bounded by one and equals one at identity. On compact sets away from all flat links the suppression is exponential in $1/g^2$, even with any fixed powers of $g^{-1}$. After fermion integration every coefficient costs only a polynomial of $\phi$ at fixed $N$ and the factor $e^{-t\|\phi\|^2}$ dominates. The multiple gap in [regulator (3)](regulator.md) is sufficient, even at a zero of $D$.

At any flat $U^0$, tree transport reduces parallel sections to joint fixed vectors of the four commuting holonomies $h_\mu$. Their common infinitesimal centralizer $\mathfrak k$ has dimension $s$, center dimension $u$ and $l'$ simple three-dimensional ideals. The orthogonal tangent splitting on links is
$$
 \begin{array}{ll}
 \text{site gauge orbit} & Vd-s,\\
 \text{parallel harmonic links } X_\mu\in\mathfrak k & 4s,\\
 \text{orthogonal complement }Y & 3(Vd-s).
 \end{array}                                                               \tag{3}
$$
For a proof take the parallel frame on the universal lattice, with the four twisted boundary actions. Diagonalize the commuting unitary adjoint holonomies over the complex numbers. On each character the linearized face map is wedge by $q_\mu=e^{i(2\pi n_\mu+\theta_\mu)/N}-1$ in the corresponding Fourier mode. Its kernel at $q\ne0$ consists of the gauge gradients, and at $q=0$ of the four constant links. The gauge kernel has dimension $s$. Complexification preserves the rank count. In particular $d_{U^0,1}$ is injective on $Y$ and its image is perpendicular to all parallel two-forms from $\mathfrak k$.

Use an exponential chart on the links by $\exp(X+Y)U^0$ in the corresponding frames, followed by small site gauge transformations complementary to the stabilizer. Equation (3) and the inverse function theorem give a chart with bounded Jacobian. At $Y=0$ the transported plaquettes are the group commutators of $\exp X_\mu,\exp X_\nu$. Their logarithms are
$$
           [X_\mu,X_\nu]+O(\|X\|\,\|[X_\mu,X_\nu]\|).
$$
For instance conjugate $\exp X_\nu$ by $\exp X_\mu$. The change of its Lie argument is $\int_0^1 e^{t\operatorname{ad}X_\mu}[X_\mu,X_\nu]\,dt$. The derivative of $\log(\exp(X_\nu+\Delta)\exp(-X_\nu))$ in $\Delta$ differs from identity by $O(\|X_\nu\|+\|\Delta\|)$ in the chart. This proves the needed **relative** remainder even close to commuting pairs. Turning on $Y$ adds $d_{U^0,1}Y+O((\|X\|+\|Y\|)\|Y\|)$ by Taylor's theorem. The two leading terms are orthogonal. After shrinking the chart there are constants strictly between zero and infinity for which
$$
     c_1(\|Y\|^2+Q(X))\le\sum_p S(U_p)
              \le c_2(\|Y\|^2+Q(X)).                                        \tag{4}
$$
These chart constants can depend on $U^0,N$. $Q$ is the four-matrix form [matrix (1)](matrix.md). Norm factors counting the $V$ translates have been absorbed in (4).

For a bound on the contribution of this chart, absorb a fixed polynomial of $F_g$ by halving the positive exponent cost in (4). Integrate $Y$ at scale $g$ and put $X=\sqrt g B$. By [matrix (3)](matrix.md) the bound is
$$
          C\,g^{3(Vd-s)+2s-2u}(1+\log(1/g))^{l'} .                            \tag{5}
$$
The $2u$ loss is from the center volume, since the matrix cutoff is $O(g^{-1/2})$. By [matrix (2)](matrix.md) the power in (5) is at least $b_N$, with strict inequality or a **smaller logarithm** whenever $\mathfrak k\ne\mathfrak g$. This is why discarding all noncentral flat connections solely by a quadratic dimension count would be invalid for $SU(2)$.


## 3. Dominant tube and leading constant

$\mathcal F_*$ is a compact smooth submanifold, possibly with several components. Fix a tree and a root. Flat links consist of arbitrary tree transports and a commuting quadruple at the root. Indeed the face relations let a path be exchanged step by step to its coordinate-ordered representative in the universal lattice. The remaining winding numbers give the commuting generators of the torus. Conversely, insert the four generators on four seams and undo the tree transport. One can use a tree inside the open box to make these coordinates literal. The group $K_0$ centralizes $G^0$ and its identity component is the connected central torus of $G^0$. Its component group is finite. Thus commutation of a quadruple in $K_0$ is constant on each product of components, and the allowed tuples are a union of fourfold torus translates. The tangent of $\mathcal F_*$ in (3) consists of the orbit and the four **central** harmonic directions. A change of seam holonomy in the connected center is the sum of a gauge gradient and its constant harmonic part. At $\mathcal F_*$ the adjoint frame identifies all the other operations in (3) with the ordinary ones.

Use the small metric normal tube of this manifold, whose normal fiber is $Y$ and the four harmonic links valued in $[\mathfrak g,\mathfrak g]$. In the product bi-invariant metric the normal exponential gives the same link chart as before. The Jacobian relative to $d\sigma$ and orthonormal normal volume is smooth with value one on the zero section. All bounds for (4) are uniform on this tube at fixed $N$ by compactness and the common adjoint frame. On the complement of a smaller open tube the remaining flat set is compact and covered by finitely many charts of type (5) with proper $\mathfrak k$. The rest is exponentially suppressed. This avoids summing nonuniform chart constants over strata.

Rescale the normal variables by
$$
                 Y=g y,\qquad X_\mu=\sqrt g\, B_\mu/N .                       \tag{6}
$$
Here $X_\mu$ is the value **on each** parallel link. The orthonormal harmonic coordinate is $\sqrt V X_\mu$, so these variables contribute $g^{2(d-c)}V^{d-c}$ to the volume. The other normal Jacobian is $g^{r_N}$. The leading rescaled logarithm of each plaquette is
$$
                         d_1y+N^{-2}K(B).
$$
The two summands are orthogonal in the counting metric, so the leading density in the normal fiber is
$$
                  \exp[-\|d_1y\|^2/2-Q(B)/2] .                              \tag{7}
$$
This calculation includes the volume factor on the constant plaquette term. The exact $g$-dependent remainders in the rescaled logarithms are bounded by $C_N(\|X\|+\|Y\|)(\|K(B)\|+\|y\|)$.

To justify replacing by (7) in the presence of the logarithm, first restrict $\|y\|+\|K(B)\|$ to a large fixed bound. Uniformly after division by $(\log(1/g))^l$, the tails are small by (4) and (3) of [matrix](matrix.md), decreasing the coefficient in the dominating exponential. For every fixed $\epsilon>0$, the part with $\|X\|\ge\epsilon$ in the tube is negligible too. Indeed the $B$ radii there lie between two positive constants times $g^{-1/2}$. Subtract the two ball estimates with the same leading constant from [matrix section 4](matrix.md#4-curvature-distribution-for-all-factors), using the rescaled positive dominating exponential. This works also at $l=0$ and the purely central case has no such region. Thus $\|X\|+\|Y\|\to0$ in this finite-measure estimate. On the restricted sets the logarithm remainders, Wilson Taylor errors, Jacobian and all continuous coefficient changes therefore give $o(1)$ after the same division. For the scalar integral use the fixed Gaussian bound before removing the restriction. This proof covers insertions saturating a zero spin mode because continuity is required of **minors**, with no matrix inverse.

Finally the ball cutoff for $B$ is proportional to $g^{-1/2}$ on bounded $y$ sets, giving $2^{-l}J_*$ after logarithmic division. Integrating $y$ in (7) gives the determinant in (1) and the pushforward by $d_1$ is the standard Gaussian on its image. Normalizing the link metric volume gives the remaining factor of (1). This proves (2).

At $U^0$ with all four holonomies trivial the adjoint and matter overlap have the free spin gap at this fixed cutoff. The algebraic integrals equal one, the massless Pfaffians are positive there and nonnegative throughout by [regulator (4)](regulator.md). The scalar Gaussian at $t>0$ is positive. A relatively open neighborhood on $\mathcal F_*$ has positive induced volume, including the case of a discrete component. This proves the strict positivity assertion.

## 4. A finite-volume observable

At the root, average each $F_g(x)$ after transport along a fixed tree of paths. Write this two-form as $\bar F_g$. Its contractions with the invariant metric are gauge invariant. All exact two-cochains have zero mean. Thus for $d>c$ the **normalized moments** of $V\|\bar F_g\|^2/2$ tend to those of a unit-rate gamma variable of shape $d-c$, by [matrix (8)](matrix.md). This statement includes paired matter with fixed $t>0$. In the pure case the measures are positive, so there is also convergence in law. For example the limiting mean is $8$ for $SU(3)$, $3$ for $U(2)$ and $14$ for the compact simple $G_2$. The pure torus gives zero. For a group with a three-dimensional simple factor the matrix integral of that factor at infinite radius would have been divergent. Equation (5) of [matrix](matrix.md) and the actual common normalization are essential to this observable.
