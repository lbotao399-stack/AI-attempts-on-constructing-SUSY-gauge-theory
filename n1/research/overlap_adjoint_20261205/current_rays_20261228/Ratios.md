# The two shears with an arbitrary nonzero curl coefficient

**Result.** Both (S2) and (S3) of [Shears](Shears.md) hold with $\mathcal I$ replaced by $I^\rho$ of [Incoming](Incoming.md), for **every** nonzero $\rho$. In particular when $j+3<c(r+1)$ the full product subspace in this summand can be deducted in (I2). No value of a relative shell normalization is needed. The argument concerns the evaluated lists. It gives no action of $D_\rho$ on an algebra defined by relations.

## 1. Two scalar families inside the one-form calculation

Keep $k_g$ from (S5), put $\lambda=\rho/2$, and write $L_g^\rho=D_\rho k_g+k_g D_\rho$ on lists. Use homogeneous $g$ of degree two or three and $X_g=g_1p_2-g_2p_1$. With $C=p_2J_1-p_1J_2$ the single-slot identities are
$$
 \begin{aligned}
   L_g^\rho S&=X_g S,& L_g^\rho B&=\lambda X_g B,\\
   L_g^\rho C&=\lambda X_g C,&
   L_g^\rho J_i&=p_i(g_1J_2-g_2J_1-g C)
                         +\rho(g_i C+g p_i C/2).                  \tag{R1}
 \end{aligned}
$$
Indeed $k_g C=X_g B/2$ and $D_\rho C=0$. For the last equation use $k_g(p_i S)=p_i(k_g S)$ as an identity of series, including the derivatives of $g$.

Filter each coefficient space of the one-form by its subspace of curls. At order $l$ the quotient map sends $J_i$ to $p_i y$ for a formal odd scalar $y$ with no constant. It is onto the coefficients of $y$ of order $l+1$. Its kernel consists exactly of the $l$ independent curl coefficients of order $l-1$. In fact each curl coefficient uses two slots that no other such coefficient uses, and $2(l+1)-(l+2)=l$. Formula (R1) respects the subspace and on the quotient is the rule $y\mapsto X_g y$. This rule is well defined even at the bottom since $X_g$ fixes the origin.

On lists filter by **at least** a given number of curl slots, multiplying the filtrations. It is finite at each of our counts. Splitting the single-slot vector spaces gives the associated graded free list algebra with the four independent families
$$
  S,\quad y\ \text{of positive order},\qquad B,\quad C .
$$
The last two have action $\lambda X_g$ and the first two have action $X_g$. The $y,C$ letters are odd. The index $A$ on $y_A$ contributes $(r,h,j)=(1,1,|A|)$ and that on $C_A$ contributes $(1,1,|A|+2)$. A cubic lowers $j$ by one in all four families. We use this filtration only before evaluation. There is no need for an induced splitting of first cohomology.

## 2. Span and the scalar bound

For the two cubics of Shears §2 the coefficient images of the associated graded span every product containing a positive-order coefficient of any of the four families. To see this, on a scalar family the dual equations $z_1^2p_2 f=z_2^2p_1 f=0$ force $f$ constant. The nonzero factor $\lambda$ changes no span. Mark a positive-order factor and realize it by images from order one higher. The terms where the operator hits a different factor have smaller total order on the other factors, so induction on this order finishes the construction on labeled slots. Graded multiplication transfers it to lists, including products with odd letters.

The remaining monomials could use only $S_0,B_0$ and at most one $C_0$. They have $j\le r+1$. But $c(r)\le j\le c(r+1)-3$ requires $r\ge5$ and $c(r)>r+1$. Below $c(r)$ the cohomology already vanishes. Thus in the entire range in question the two cubic maps together are onto on the associated graded of lists, and hence onto on lists by successively correcting the next filtration part. As in (S7),
$$
              [E L_g^\rho F]=[E D_\rho k_g F]+[K_g E D_\rho F].     \tag{R2}
$$
For $j+3<c(r+1)$ the last term vanishes by (Y1). This proves the first assertion.

At equality in the cubic bound, use the three quadratic $g$ first. The second term in (R2) is still zero for them. Their images on lists contain all nonscalar representations. Here are details since a multiple of the infinitesimal action need not be a Lie algebra action. On the associated graded write $A_X$ for the infinitesimal action on the first two families, $B_X$ for that on the last two. Use a common sign for the coefficient action. The operators are $A_X+\lambda B_X$ for all $X$ in $\mathfrak{sl}_2$. The span of their images contains the images of all their commutators. These give $A_X+\lambda^2 B_X$ since the Lie algebra is perfect and the two actions commute. For $\lambda=1$ the original operators already give the diagonal action. Otherwise these two combinations give $A_X+B_X$ since $\lambda\ne0$. This spans the nonscalar part. The family of images is stable under simultaneous rotations, the filtration is equivariant, and the associated graded of the image contains the images of the associated graded maps. By finite-dimensional complete reducibility the same conclusion holds on the original lists.

It remains to bound scalars. By cubic surjectivity and (R2) the entire quotient of the product space by $I^\rho$ is covered by the image of
$$
          W_3\otimes H^{r+1}_{h-1}(\delta;c(r+1))
                 \ \longrightarrow\ \mathcal P_{r,h,j}/I^\rho_{r,h,j},
          \qquad g\otimes [U]\longmapsto [K_g U]\bmod I^\rho .       \tag{R3}
$$
Here the image is taken in the ambient quotient of $H^r_h$ by $I^\rho$ if needed. In fact at the minimum every source class has a product lift by [Pencil](Pencil.md) and [Minimum](Minimum.md), and $K_g$ acts on such lifts by $k_g$, so the displayed target suffices. With $h=0$ the source is zero. Otherwise the scalar multiplicity of this tensor product is exactly the upper bound (S3) at even total parity and zero at odd total parity. This proves the second assertion.

## 3. Why use the filtration?

At $\rho=5/2$ the dual one-form $J_1=z_2,J_2=-z_1$ gives $C=2$. For any cubic $g$, (R1) on this form is $(-3-2+2\rho)p_i g=0$. Thus even **all** cubic images fail to span the raw one-form coefficients of order one at this ratio. The omitted order is harmless in the filtered product proof. The argument would fail at $\rho=0$, where, for example, the action on every $B$ jet would vanish.

[An integer check](ratios.py) works on polynomial covectors, independently evaluating the two parts of the last formula of (R1). It tests the curl and gradient identities through order 32, the two scalar images through order 64 and the exceptional one-form for each of four cubic monomials. The [output](ratios.txt) also tests the exclusion $j>r+1$ through the first eighty layers. No finite range is used in the proof.
