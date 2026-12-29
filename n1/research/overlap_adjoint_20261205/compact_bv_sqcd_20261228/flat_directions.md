# Squark escape at fixed lattice spacing

Use (1)–(9) of [the finite regulator](regulator.md), $g>0$, $\mathcal W=0$, $y_+\ne0$, $y_-=\bar y_+$. Keep **all** auxiliary variables in the Pfaffian. Let $A$ be its complete skew matrix. Write $R^2=\sum_x\|\phi_x\|^2$ and $Z_{\rm abs}$ for the integral with $|\operatorname{Pf}A|$. Constants in this note may depend on the entire finite lattice and bare parameters. No continuum approximation is used.

## 1. A lower bound for any real color space

**Proposition.** For any nonempty $W$ the absolute unregulated integral is infinite. More precisely $Z_{\rm abs}(t)\ge c\,t^{-1/2}$ for small $t>0$. This includes arbitrary $N_c\ge2$, $N_f\ge1$ in SQCD, even when the gauge action on a generic squark is not free.

**Proof.** Fix a real unit vector $v\in W$, let $H$ be its stabilizer and $\mathfrak m=\mathfrak h^\perp$. Put $T=\mathfrak g v\subset W$, $k=\dim T$. Write $dW(X)v=Xv$ for short. The map $\mathfrak m\to T$ is an isomorphism. Make the following choices near a large number $s$, independently at each site and link:
$$
 \phi_x=W(g_x)\big(sv+a_x+i b_x+i c_x/s\big),\quad
 U_{xy}=g_x\exp(u_{xy}/s)h_{xy}g_y^{-1}.
$$
Here $a,b$ run over small fixed balls in $T^\perp$, $c$ in $T$, $u$ in $\mathfrak m$, $h$ in an identity patch of $H$, and $g_x$ in a small section of $G/H$. No field is gauge-fixed in the integral. Restricted local coordinates suffice. The real part of $\phi_x$ uses ordinary normal coordinates to the orbit of $sv$. Its Jacobian is comparable to $s^k$ because the orbit derivative divided by $s$ tends to $Xv$. The imaginary Jacobian is $s^{-k}$. The charts can be chosen injective with uniform constants by applying tubular coordinates on the unit orbit to $\operatorname{Re}\phi_x/s$. Haar volume per link is comparable to $s^{-k}$, independently of $g_x,g_y$. Thus the volume paid is at worst a constant times $s^{-4kV}$.

In these coordinates the kinetic term is bounded. $\mu_a$ has zero constant term at $sv$ and its order-$s$ term pairs $b_x$ with $T_a v$, hence is zero. The other terms are bounded. The gauge weight is bounded below by choosing the patches small. The mass factor is at least $e^{-tV(s+C)^2}$.

For the Pfaffian first remove the $g_x$ by covariance. Use $(\eta,L_\eta)$ in place of $(\eta,X_\eta)$, a triangular change with determinant one. Rescale **only** the $4kV$ entries of $L_\lambda$ in $\mathfrak m$ by $s^{-1}$, by congruence. This gives $s^{-4kV}\operatorname{Pf}A$. The matrices have continuous limits as $s^{-1}\to0$. The apparently large unscaled term is absent since $\mathfrak h v=0$. At zero offsets and identity residual links, every rescaled entry can pair only with $L_\psi$ in $T$. The cross block is invertible. In the two Weyl components its color matrix is the isomorphism $X\mapsto Xv$ times a nonzero complex scalar and its conjugate. The remaining original broken gluino and tangent matter coordinates have separate matrices $C(D-1)$, because fixing the corresponding $L$ to zero means $X_\eta=-\eta$. The remaining unbroken and normal pairs have the free $CD$ and $-C$ matrices in the original coordinates. Both $D$ and $1-D$ are invertible at flat links by the chosen spin structure. Thus the rescaled Pfaffian is nonzero there. By compact continuity after shrinking the patches it is bounded away from zero throughout for sufficiently large $s$.

The two powers of $s$ cancel. Taking $s$ on a sufficiently spaced arithmetic progression makes these regions disjoint by the norm at one site. Summing up to $t^{-1/2}$ proves the bound, and summing at $t=0$ proves divergence. This argument uses absolute values. It cannot decide cancellation between other regions. $\square$

## 2. The actual signed leading term for one flavor

**Theorem.** Take $SU(N)$ with $N\ge2$, one fundamental pair, and $H=SU(N-1)$ ($SU(1)$ is trivial). The result also holds for $U(1)$ and one pair of charges $\pm1$, with trivial $H$. Write $k=\dim G-\dim H$, so $n=k+1$ for $n=\dim_{\mathbb R} W$. For any smooth gauge-invariant link spectator $F$ define $Z_F$ by insertion in the original integral. There is a strictly positive constant $C_\Lambda$, independent of $F$, such that
$$
 Z_F(t)=\frac{C_\Lambda}{2t}\int_{H^{4V}}\!dh\,F(h) W(h)\,
             p_{\mathfrak h}(h)\,\tilde p_{\mathfrak m}(h)\,\tilde p_T(h)
          +O_F(t^{-1/2}),                                                       \tag{1}
$$
$$
 p_B=\operatorname{Pf}(CD_B),\qquad
 \tilde p_B=\operatorname{Pf}\big(C(1-D_B)\big).
$$
Use the restrictions of (2) of the regulator to the indicated **real** $H$-modules. A zero-dimensional Pfaffian is one. $W(h)$ is the original plaquette density evaluated on the subgroup. $C_\Lambda$ contains the free neutral matter Pfaffian, the squared chiral Yukawa determinants and transverse integrals specified below. In particular the reduced gauge law has two extra cutoff factors. Simply substituting the smaller pure gauge theory would miss them.

For $F=1$ the coefficient is strictly positive and is the same for $Z_{\rm abs}$. Therefore $Z(t)$ is nonzero for all sufficiently small $t$, $Z_{\rm abs}(t)/|Z(t)|\to1$, and
$$
 \langle(tR^2)^j F\rangle_t \ \longrightarrow\
      j!\,\frac{\int dh\,F(h) W(h)p_{\mathfrak h}\tilde p_{\mathfrak m}\tilde p_T}
                    {\int dh\,W(h)p_{\mathfrak h}\tilde p_{\mathfrak m}\tilde p_T}
 \quad(j=0,1,\ldots).                                                          \tag{2}
$$
For $SU(2)$ all gauge-invariant link tests thus tend to their **trivial-link** readings. The mean squared scalar radius diverges as $1/t$. A finite massless scalar vacuum functional with these moments cannot be obtained by this fixed-volume removal.

### Geometry of the integral

Put $\phi=R z$, $\sum_x\|z_x\|^2=1$. Write the kinetic and D terms as $R^2K(z,U)$ and $R^4M(z)$, including $g^2/2$ in $M$. At one site with nonzero scalar, zero moment is equivalent to
$$
 QQ^\dagger-\widetilde Q^\dagger\widetilde Q=c I
 \quad\Longrightarrow\quad c=0 .
$$
Indeed on a vector perpendicular to $Q$ the left side is nonpositive, and on a vector perpendicular to $\widetilde Q^\dagger$ it is nonnegative. So the two rank-one outer products coincide. In the realification basis this is precisely a vector $r e^{i\theta}v'$ with $v'$ real unit, $r>0$. For the abelian example equality of the squared lengths gives the same description. $G$ is transitive on these real unit vectors, with stabilizer $H$. The identification $(\theta,v')\sim(\theta+\pi,-v')$ is discrete.

If also $K=0$, parallel transport equates the lengths on the connected lattice. Hence all $r_x=1/\sqrt V$. All phases agree modulo $\pi$. Absorb the signs into $v'_x$ and write $v'_x=W(g_x)v$. The links have the form $g_x h_{xy}g_y^{-1}$, $h_{xy}\in H$. This describes the whole joint zero set $C_0$, compact and smooth. In particular no zero site occurs there. Outside any fixed tube of $C_0$, $K+M$ has a strictly positive minimum and every polynomial in $R$ loses to the resulting Gaussian.

Near $C_0$ the locus $M=0$ in the sphere has codimension $kV$. The derivative of $\mu$ on $iT$ in a site frame is, up to a sign, $2r_x$ times the transpose of $X\mapsto Xv$. Thus $M$ has a strictly positive transverse Hessian. Use normal coordinates $w$ here, for instance adding $i e^{i\theta_x}W(g_x)w_x$, $w_x\in T$, to the corresponding real radial directions and adjusting the total radius. These are smooth coordinates for small $w$. On $w=0$ take local link coordinates $g_x\exp(u_e)h_e g_y^{-1}$, $u_e\in\mathfrak m$. Then
$$
 K=\sum_{e=xy}\left[(r_x-r_y)^2+2r_xr_y
       \{1-\cos(\theta_x-\theta_y)\langle v,W(\exp u_e)v\rangle\}\right].           \tag{3}
$$
This is independent of $h_e$. Its transverse quadratic form is the sum of squared differences of the radii and $V^{-1}$ times the sum of squared phase differences and $\|u_e v\|^2$. The common radius is fixed by the sphere and the common phase remains on $C_0$. The number of these normal coordinates $b$ **within** $M=0$ is
$$
 \ell=2(V-1)+4kV .
$$
All transverse lower bounds are uniform on the finite compact set of charts. More explicitly $M\ge c|w|^2$ and $K\ge c'|b|^2-C|w|^2$ by writing $K$ as a squared norm and comparing with (3). For large $R$ these bounds dominate the integrand after the substitutions $w=\omega/R^2$, $b=\beta/R$ by a Gaussian in $\omega,\beta$ times any fixed polynomial. Here $\beta$ denotes a normal variable only.

### Leading Pfaffian and sign

Work in the moving site frames of (3), before rescaling $L_\lambda$ in $\mathfrak m$ by $R^{-1}$. On the entire $M=0$ locus the unbroken $Y$ columns are zero, so their scaled contribution away from that locus is $O(|\omega|/R)$. The other entries are uniformly bounded by a polynomial in the rescaled variables. At the limit each broken $L_\lambda$ entry must be used in the Yukawa block. All $4kV$ entries of $L_\psi$ in $T$ are then exhausted. The cross Pfaffian is
$$
 (-1)^{(4kV)(4kV-1)/2}\det B_Y
    =\left[|y_+|^{4k}V^{-2k}|\det(X\mapsto Xv)|^4\right]^V>0 ,
$$
where the determinant inside brackets uses orthonormal bases of $\mathfrak m$ and $T$. The two Weyl determinants are conjugates, the two $2\times2$ charge blocks have determinant one, and the common phase cancels. Reordering whole four-spin sets and separating colors has positive sign. The remaining blocks are:

* the original unbroken gluino with its normalized auxiliary, giving $p_{\mathfrak h}$,
* the original gluino in $\mathfrak m$ and matter in $T$ with $L$ exhausted, giving $\tilde p_{\mathfrak m}\tilde p_T$, since changing $D-1$ to $1-D$ costs $(-1)^{2kV}=1$ per block,
* the singlet along $v$, giving $p_{\mathbf1}(1)>0$.

These are restrictions on the original weighted support. The overlap splits there because $H$ preserves the orthogonal decompositions. At zeros of $W(h)$ all formulas use smooth zero extension. Each factor is nonnegative by the same interpolation as in (4) of the regulator, using the unitary $-\Gamma\,\mathrm{sign}(H_{\rm Wilson})$ for $1-D$. All are strictly positive on a neighborhood of flat links. This establishes the sign without estimating a phase by its value at a single saddle.

### Integration and error

Include the spherical measure, both normal Jacobians and the Pfaffian. The radial power is
$$
 R^{\,2nV-1-2kV-\ell+4kV}=R .
$$
To specify the constant unambiguously, take the product of $p_{\mathbf1}(1)\det B_Y$ and the following integral in the coordinates above. Use the Jacobian density of $\pi^{-nV}d\Omega\,dU$ at $w=b=0$ with respect to $dw\,db$, the common phase, the $V$ orbit variables and normalized $dh$. Integrate this density over the phase and orbit variables and against
$\exp[-M_2(\omega)-K_2(\beta)]\,d\omega\,d\beta$,
where the subscript denotes the quadratic Taylor term. Count the discrete identification once. This is $C_\Lambda$. Equivalently use a partition of unity on the zero set. Haar disintegration in $\exp u\,h$ is a density in $u$ times $dh$, and the scalar and orbit coordinates are independent of $h$, so this constant is independent of the remaining links. It is finite and positive.

For an error bound use compactly supported chart cutoffs. With $s=R^{-1}$, the functions $s^{-4}M(s^2\omega,s\beta)$ and $s^{-2}K(s^2\omega,s\beta)$ extend smoothly at $s=0$ by Taylor's integral formula, since $M$ vanishes quadratically in $w$ and $K$ quadratically in the joint normals. Their first $s$ derivatives are bounded by a fixed polynomial in the rescaled variables on a small chart. The same holds for the entries of the rescaled matrix on the kernel-gap neighborhood, including the unbroken entries by the factor $w$ proved above. Multiply by the smooth gauge weight, and extend by zero. Gaussian domination and the mean value theorem now give an integrated $O(1/R)$ error **inside** the radial factor $R$. Taking absolute values of the weighted Pfaffian costs the same error by the triangle inequality. Shrinking charts or completing the Gaussian ranges costs an exponentially small tail. Integrating $R e^{-tR^2}$ gives $1/(2t)$ and integrating $O(1)e^{-tR^2}$ gives $O(t^{-1/2})$. The same estimates after insertion of $(tR^2)^j$ give (2). This proves (1)–(2).

The argument also covers a **supersymmetric bare mass deformation** $\mathcal W=m\phi^T\phi/2$ as $m\to0$ with $t_{\rm eff}=t+|m|^2\downarrow0$, $t\ge0$. Use $t_{\rm eff}$ in the radial factor. The extra constant Hessian terms in the rescaled Pfaffian are bounded by $O(|m|)$ times a polynomial in the normal variables, so they add at most $O(t_{\rm eff}^{-1/2})$. This concerns the specified bare mass multiplet. It does not presume exact lattice SUSY.

The exponents rely on four dimensions, the complete chiral columns in (8), and the charged pair. With several flavors there are additional rank strata and the one-flavor angular proof does not apply. The result identifies a specific obstruction to promoting the finite integral to a vacuum by first removing the scalar regulator. It leaves other orders of limits and selection of a point on moduli space open.

## 3. A finite interval with a guaranteed denominator

The discreteness conclusion of the [regulator](regulator.md) can be made quantitative without a sign hypothesis. For fixed masses and couplings let $0<a<b$ and $p=nV$. Use any strictly positive lower bound $L$ for $Z_\infty$ from the trivial-link ball, and upper bounds $D_0,M_0$ such that
$$
 |T^p Z(T)-Z_\infty|\le D_0/\sqrt T\quad(T\ge1),\qquad
 \sup_{\operatorname{Re}t\ge a/2}|Z(t)|\le M_0 .
$$
Here is one construction of the constants. Bound $|\operatorname{Pf}A|$ by the sum over matchings replacing each entry by the sum of the absolute coefficient bounds at radius $\|\phi\|$. A $2l$-matrix with entries bounded by $b_0+b_1\|\phi\|$ costs at most
$P(u)=(2l-1)!!(b_0+b_1u)^l$.
Use $\|D\|\le1$, finite generator and Hessian norms for the entry bounds. Integrate $P$ against $e^{-a u^2/2}$ on $\mathbb C^p$ with the stated normalized Lebesgue measure and multiply by $\sup W$ for $M_0$. The latter can be bounded by $\exp(12V\dim L/g^2)$ from (1) of the regulator. For $D_0$ use the rescaled variable $z$, $u=\|z\|$. Replacing the Pfaffian by its constant term costs at most $(P(u)-P(0))/\sqrt T$. Choose a nonnegative polynomial $B(u)$ bounding the kinetic, D and F terms at $\phi=z/\sqrt T$ by $B(u)/T$ using unitarity, the triangle inequality and the absence of a constant in $\mathcal W'$. Then $|1-e^{-x}|\le x$ for $x\ge0$ gives $D_0$ by integrating $P(u)-P(0)+P(0)B(u)$ against $e^{-u^2}$ and multiplying by the same gauge bound. Every radial moment is a gamma integral.

Take $T>\max\{1,b,(2D_0/L)^2\}$. Then $|Z(T)|\ge A_0=L/(2T^p)$. The disk coordinate $z=(t-T)/(t+T-a)$ sends this point to zero, and $[a,b]$ to a subinterval of $[-r,0)$, $r=1-a/T<1$. Choose $N$ distinct nodes $z_j$ there with $M_0 r^N<A_0/2$, and put
$$
 B_N(z)=\prod_{j=1}^N\frac{z-z_j}{1-z_j z},\qquad
 L_N=\sum_j\left|\frac{B_N(0)}{z_j B_N'(z_j)}\right|.
$$
**At least one** corresponding $t_j$ has $|Z(t_j)|\ge A_0/(2L_N)$. Indeed integrate $Z(t(z))/(z B_N(z))$ on circles tending to the unit circle. Its boundary average with the Cauchy factor is bounded by $M_0$ in the limit since $|B_N|=1$ there. The residues at zero and the nodes give $A_0\le M_0r^N+L_N\max_j|Z(t_j)|$. This is a finite alternative to searching a continuum of masses. It permits keeping one regulator for the complete source hierarchy. The cost can be very poor in $V$ and $1/a$. It supplies no uniform continuum margin.
