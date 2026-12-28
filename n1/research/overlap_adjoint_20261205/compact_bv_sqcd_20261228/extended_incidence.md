# Many auxiliary spinors sharing one supersymmetry ghost

At a finite lattice size take $m$ auxiliary columns $a_i$ in [the constrained source](extended_wick.md) with the **same** commuting spinor $z$. Color and site labels, or Fourier and color labels, can be enumerated in $i$. Use an orthonormal basis for their bilinear covariance. Antiperiodic signs on a global ghost may be transported to a common box. The covariance then has blocks $M(z)$ and no contractions between distinct labels. This does not make the radical over variable ghosts a product of the single-column point sets.

## 1. A finite test for the radical

Write $S=\mathbb C^{16}$, $T(s)_A=s^T\sigma_A$ and $A=[\,a_1\ \cdots\ a_m\,]$. Consider the matrix of ten columns
$$
          D(z,A)=
          \begin{pmatrix}
            T(z)^T\\ T(a_1)^T\\ \vdots\\ T(a_m)^T
          \end{pmatrix}.
$$
For a polynomial in $z,A$ take the pairing against **all** auxiliary spectators by [Wick (5)](extended_wick.md). The outputs are polynomials in $z$. Then its radical consists exactly of the polynomials vanishing on
$$
        \boxed{\quad T(z)A=0,\qquad
                   \operatorname{rank} A\le7,\qquad
                   \operatorname{rank} D(z,A)\le9 .\quad}           \tag{1}
$$
Thus one can use the radical of the ideal of these quadratic entries and the minors of sizes eight and ten respectively. A missing minor size gives no condition. The variety is irreducible of dimension $16+7m$. This is a set-theoretic result and a test for the **radical**. We do not assume that the displayed generators alone give a prime ideal.

By section 4 of Wick the pairing tests substitution $a_i=M(z)u_i$ with independent $u_i$. The algebraic closure of the resulting tuples is the closure of the ones with $V(z)\ne0$, since a polynomial substitution vanishing there is identically zero. At such a $z$, $a_i$ range over $\ker T(z)$ of dimension seven. Hence the first two conditions of (1). By [Wick (2)](extended_wick.md) the nonzero null vector $V(z)$ lies in the kernel of $D$, proving the last. All three are closed conditions.

Conversely the last inequality in (1) means that a common $v\ne0$ annihilates all the spinors, $\sigma(v)z=\sigma(v)a_i=0$. Any such $v$ is null if some spinor is nonzero, by Clifford multiplication. If all vanish choose any null line. Use the frame of [Ghost planes (4)](extended_planes.md) for this $v$. The common eight-space $K_v=\ker\sigma(v)$ is the first half. For two vectors in this half the ten tests $s^T\sigma_A t$ are fixed multiples of their single bilinear dot product, by inspection of that formula. Non-pure spinors there are precisely the non-null ones for this dot product.

If $z\ne0$ put $p=z$. Otherwise choose $0\ne p\in K_v$ perpendicular to all $a_i$, possible by the middle inequality of (1). In both cases the first condition gives $p\cdot a_i=0$ in this eight-space. Choose $b\in K_v$ with $p\cdot b\ne0$. Set
$$
 p_t=p+t b,\qquad a_i(t)=a_i-b\frac{p_t\cdot a_i}{p_t\cdot b},
       \qquad
 z(t)=\begin{cases}
        p_t& z\ne0,\\
        t p_t& z=0 .
       \end{cases}                                                   \tag{2}
$$
All denominators are nonzero near zero. For generic small $t\ne0$, $p_t$ is non-null, since the linear coefficient of its square is nonzero. Thus $V(z(t))\ne0$ and $a_i(t)\in\ker T(z(t))=\operatorname{im}M(z(t))$. This gives a simultaneous approximation by a **single** perturbed ghost. It proves sufficiency. The open set is a vector bundle of rank $7m$ over the non-pure spinors, which gives the dimension and irreducibility. The assertion about polynomials follows by the complex Nullstellensatz.

## 2. Keeping the degenerating seven directions

There is a smooth resolution of the variety (1) with an elementary geometric description. A point in the base chooses a projective null vector line $[v]$ and a line $[p]\in\mathbb P(K_v)$. The base is smooth and projective of dimension $8+7=15$, since the first quadric is smooth and the kernels have constant rank eight. On $K_v$ the ten spin bilinears take values along a single vector line after raising indices. A change of coordinates changes the chosen dot product by just a nonzero scalar. Thus $p^\perp\subset K_v$ is a well-defined rank-seven subbundle, including for null $p$. Equivalently it is defined by $p^T\sigma_A a=0$ on $K_v$.

Use over this base the vector bundle
$$
                z\in\mathbb C p,\qquad a_i\in p^\perp\subset K_v
                                            \quad(1\le i\le m).     \tag{3}
$$
Its total space is smooth. Forgetting the choices of lines is proper since (3) is cut out by closed incidence conditions inside the product of the projective base with the affine tuples. Section 1 proves surjectivity. Over $V(z)\ne0$ the inverse is regular and unique, $[v]=[V(z)]$ by [Clifford (5)](extended_clifford.md) and $[p]=[z]$. Hence the projection is birational, giving the resolution. This uses no choice of seven everywhere orthonormal linear spinor polynomials.

The covariance $M(z)$ lands in this seven-plane at every point of (3). Off the pure locus this is the full plane. For pure $z\ne0$, $p$ is null in $K_v$ and $M=zz^T$ lands in $\mathbb C p\subset p^\perp$. At $z=0$ it vanishes. One may thus keep track of a limiting common seven-plane while evaluating every coefficient by the same polynomial Wick formula. Integrating independent unit Gaussians in a frame on the boundary without transforming their covariance would in general give the wrong moments.

## 3. Why the rank tests enter

* At $z=0$, choose any null $v$ and let the first eight $a_i$ form a basis of $K_v$. Then $T(z)A=0$ and $D$ has a kernel, but $\operatorname{rank} A=8$. There cannot be a limiting seven-plane containing all of them.
* At a nonzero pure $z$, choose independent null lines $v_1,v_2$ in the five-dimensional annihilator of $z$ from Clifford (5). For each choose a non-null $a_i$ in the perpendicular of $z$ in $K_{v_i}$, possible since these eight-spaces have a nondegenerate form and $z$ is null there. Then $T(z)a_i=0$, $\operatorname{rank} A=2$, but each $a_i$ has just its own annihilating line. Hence $D$ has rank ten. The two columns separately occur in their one-index closures and fail the joint test. A lower-degree witness in this example is $\sigma(V(a_1))a_2$, zero on the non-pure joint family by its common line, nonzero here.

These are statements about polynomial spectators over a variable ghost. At a **fixed** ghost the radical uses just $\operatorname{im}M(z)$ per column. At several independent profile ghosts apply the common-ghost test separately to the columns with each independent indeterminate, with the usual further restriction if one later specializes profiles. [Finite checks](check_extended_wick.py) include both obstructions and the common perturbation.
