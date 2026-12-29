# Comparing a flat holonomy chart to the identity chart

This is the estimate for the [signed denominator](sqcd_stability.md) with a scalar scale of $1/g$. The issue is that some charged matter can be arbitrarily large in a fixed-point subspace. Mass bounds at scale $1/\sqrt g$ do not suffice here. The comparison pays for the loss of site gauge orbit directions by integrating transverse rotations and using four copies of each broken gauge direction.

## 1. The comparison on the Lie algebra

Use any compact Lie group $G$ with orthogonal real module $W$, complexification $E$ and invariant metrics as in [Regulator](regulator.md). Write $d=\dim G$, $n=\dim_\mathbb C E$. Set
$$
 \mathcal V=\mathfrak g^4\oplus E,\quad y=(B,z),\qquad
 \mathcal A(y)=\sum_{\nu<\rho}\|[B_\nu,B_\rho]\|^2
           +\sum_\nu\|B_\nu z\|^2+\tfrac12\|\mu(z)\|^2,              \tag{1}
$$
as a real Euclidean space with Lebesgue measure. Here $B_\nu z$ means the infinitesimal action. Take the fixed space $\mathcal F=\mathfrak k^4\oplus E_0$ of any closed subgroup of $G$ acting by the adjoint and the indicated matter representation. Put $s=\dim\mathfrak k$, $n_0=\dim_\mathbb C E_0$, $r=d-s$, $m=n-n_0$. Define
$$
       J_{\mathcal F}(g)=\int_{\mathcal F,\ |y|\le1}
                                  e^{-\mathcal A(y)/g^2}\,dy,\qquad
       J(g)=J_{\mathcal V}(g),\qquad 0<g\le1 .
$$
Fixed positive coefficients in the exponential and fixed positive ball radii give two-sided comparable quantities. Indeed by homogeneity of degree four a fixed contraction of the variables can put the larger ball in the smaller one while decreasing the exponent cost by any fixed factor. With a radius $R\ge1$ and exponent coefficient $\ge c R^{-b}$, dilation into the unit ball costs at most a fixed polynomial of $R$, by the same proof.

**Lemma.**
$$
                  g^{3r+2m} J_{\mathcal F}(g)\le C J(g).           \tag{2}
$$
This includes trivial modules, invisible ideals, and non-toral subgroups. The constant can depend on the subgroup. We use only a finite number at a time.

*Proof.* Let $\mathfrak r=\mathfrak k^\perp$ and let $P$ project onto $\mathcal F$. At $y\in\mathcal F$ the orbit differential
$$
       A_y:\mathfrak r\to\mathcal F^\perp,\quad
                 T\mapsto ([T,B_\nu]_\nu,Tz)
$$
takes values as indicated because projection to fixed vectors commutes with that equivariant differential. Denote its singular values by $\sigma_1,\ldots,\sigma_r$, including zeros. The connected group with Lie algebra $\mathfrak k$ inside the centralizer of the chosen subgroup preserves the splitting and the singular values. Define
$$
   W_g(y)=\det(1+g^{-1} A_y^*A_y)
                 =\prod_i(1+\sigma_i^2/g).
$$
For each $|y|\le1$ take in $\mathcal F^\perp$ the following symmetric set $\mathcal E_y$ of displacements $\delta=(D,\xi)$,
$$
  \|\xi\|\le g,\qquad
       \|(g+A_y^* A_y)^{1/2}D_\nu\|\le g\quad(1\le\nu\le4).
$$
It has volume $c\,g^{2m}\prod_i g^4/(g+\sigma_i^2)^2$. We have $\|\delta\|\le C\sqrt g$, $\|A_y^*\delta\|\le Cg$ and
$$
        \mathcal A(y+\delta)\le C(\mathcal A(y)+g^2).
$$
Indeed $\|[D_\nu,B_\rho]\|+\|D_\nu z\|\le 2g$, each quadratic error in $D$ is $O(g)$ and the change in the moment is $O(g)$ for bounded $z$. The estimate on $A_y^*\delta$ uses the same bracket bound, the invariance of the metric and the $g$ bound on the matter displacement.

Let $\mathcal T$ be the union of these fibers $y+\mathcal E_y$. They are disjoint in the $P$ coordinate. We claim the uniform multiplicity estimate
$$
      \int_G {\bf1}_{\mathcal T}(hv)\, W_g(P h v)\, dh\le C
                                     \qquad(v\in\mathcal V).        \tag{3}
$$
Here $h$ acts by the ordinary isometric representation. Cover $G$ by finitely many sets of sufficiently small diameter. For each patch meeting the indicated event choose a base point there with $v_0=h_0 v=y_0+\delta_0\in\mathcal T$. In relative coordinates $h h_0^{-1}=k\exp T$, $k$ in a fixed small patch of the connected centralizer and $T\in\mathfrak r$ small. These are smooth coordinates with bounded Jacobian by the inverse function theorem. Suppress $k$ by its invariance of the event and weight.

For every relevant $T$, $(1-P)\exp(T)y_0=O(\sqrt g)$ since the new and old displacements are both $O(\sqrt g)$. Its linear term is $A_{y_0}T$ and the remainder is bounded by $C\|T\|\|A_{y_0}T\|$ by the exponential series. Choose the patch small. Hence
$$
       \|A_{y_0}T\|\le C_0\sqrt g,\quad
       \|\exp(T)v_0-y_0\|\le C_1\sqrt g,\quad
         W_g(P\exp(T)v_0)\le C W_g(y_0).
$$
The last comparison follows from the singular value perturbation bound and linearity of the orbit differential. Moreover
$$
                 \|A_{y_0}^*\exp(T)v_0\|\le C_2 g .                \tag{4}
$$
Indeed the new displacement satisfies this with $A_{P\exp(T)v_0}^*$, the differential changes by $O(\sqrt g)$, and $A_{y_0}^*$ kills the entire fixed space.

Choose an orthonormal eigenbasis of $A_{y_0}^*A_{y_0}$ and let $I$ denote the directions with $\sigma_i>K\sqrt g$ for a sufficiently large fixed $K$. On the convex set $\|T\|\le\epsilon$, $\|A_{y_0}T\|\le C_0\sqrt g$, the middle estimate above continues to hold **without requiring the event**. Fix the other coordinates of $T$. In the $I$ coordinates consider
$$
       T_I\longmapsto
          \left(\sigma_i^{-2}(A_{y_0}^*\exp(T)v_0)_i\right)_{i\in I}.
$$
Its derivative differs from identity by at most $C\epsilon+C'/K$. To see this, the left infinitesimal action in the derivative of $\exp(T)$ has generator $(1+O(\epsilon))\,dT$. At $y_0$ the $\mathfrak k$ part acts within $\mathcal F$ and is killed. The other part gives $A_{y_0}^* A_{y_0}$ on $\mathfrak r$ before the row scaling. The change from $y_0$ to $\exp(T)v_0$ has operator norm $O(\sqrt g)$ as an orbit differential, and the norm of the row-scaled adjoint restricted to $I$ is at most $1/(K\sqrt g)$. This proves the derivative estimate. Make it less than $1/2$. On each convex slice the map is injective with Jacobian bounded below. By (4) its image on the event lies in the rectangle of half lengths $C_2g/\sigma_i^2$. Integrating first in these directions and then in the remaining bounded coordinates gives a volume at most
$$
            C\prod_{i\in I}\frac{g}{\sigma_i^2}\le C'/W_g(y_0).
$$
If $I$ is empty the same assertion follows from its definition. Summing over the fixed patches proves (3). No lower bound on a nonzero singular value has been assumed.

Integrate the left side of (3) against $e^{-\mathcal A(v)/g^2}$ on a fixed ball containing $\mathcal T$. Change variables by $h$, use the volume of $\mathcal E_y$ and the exponential comparison there. Up to fixed constants the lower bound is
$$
     g^{2m}\int_{\mathcal F,\ |y|\le1}
         e^{-C\mathcal A(y)/g^2}
                      \prod_i\frac{g^3}{g+\sigma_i^2}\,dy .
$$
Since $y$ is bounded this is at least $c g^{3r+2m}J_{\mathcal F}(g)$. The upper bound by (3) and the fixed dilation rule is $C J(g)$. This proves (2). In particular the estimate does not presume that all nontrivial holonomies are negligible.

## 2. Application to a finite set of lattice variables

Keep the actual finite box and the normalized plaquette weights of [Localization](localization.md). For $v=g\phi$ write
$$
 \mathcal S(U,v)=2\sum_p\operatorname{Re}\operatorname{tr}_L(1-U_p)
       +\|\mathcal D_U v\|^2+\tfrac12\sum_x\|\mu(v_x)\|^2,           \tag{5}
$$
where $\mathcal D_U$ is the nearest-neighbor covariant difference in (7) of Regulator. Let $W_c(U)$ denote the product of the collars divided by their identity values. For any continuous $P(v)$ with $P(v)\ge c\|v\|^4-C$, $c>0$, define the positive mass
$$
      B_g=\int W_c(U)e^{-\mathcal S(U,v)/g^2-P(v)}\,dU\,dv .
$$
The scalar measure here uses the scaled coordinates $v$, before restoring the constant Jacobian $g^{-2nV}$. Let $V$ be the number of sites. We claim
$$
          B_g\asymp g^{(V-1)(3d+2n)} J(g).                         \tag{6}
$$
Moreover a fixed neighborhood of the identity links and zero scaled scalar, however small, contributes at least its own positive constant times the right side. The upper bound remains valid with any polynomial in $\|v\|$ and fixed positive coefficients multiplying the three terms of (5). Restricting to $\|v\|\ge R\ge1$ gives an additional $C e^{-c'R^4}$ after reducing the decay constant. All constants here can depend on $N$ and the chosen group, representation and potential.

*Proof.* At a flat link $U^0$ use the chart of [Localization (3)–(4)](localization.md#2-the-possible-saddles-and-the-dimension-count), including the site orbit variables. Let the subgroup in section 1 be the closure of the group generated by its four holonomies. Use the same flat frames for the scaled matter. The coordinates are

* the site orbit variables on a bounded local chart, removed from the matter by isometry,
* the harmonic links $B\in\mathfrak k^4$ and the transverse links $Y$ of dimension $3(Vd-s)$,
* a parallel scalar $z\in E_0$ and the perpendicular modes $\xi$ of real dimension $2(Vn-n_0)$.

All Jacobians are bounded above and below on a sufficiently small chart. In particular $B,z$ are values per site in the chosen parallel frames. The gauge price controls $\|Y\|^2+\sum\|[B_\nu,B_\rho]\|^2$ in both directions. By [Coupled box (5)](coupled_box.md#2-suppression-of-every-other-flat-stratum),
$$
   \|\xi\|+\|Bz\|\le C\big(\|\mathcal D_U v\|+\|Y\|\|z\|\big).
$$
Indeed the leading terms $d_{U^0}\xi$ and $Bz$ are orthogonal, the first has a positive smallest singular value on its perpendicular domain, and terms with the small link radius times these two norms can be absorbed. This holds without a restriction on $z$. On $\|v\|\le R$, the difference between the parallel moment and the actual moments costs at most $C R\|\xi\|$ in norm. The moment of the parallel scalar belongs to $\mathfrak k$ by equivariance. Thus on $R\ge1$
$$
    \|Y\|^2+\|\xi\|^2+\mathcal A(B,z)
                       \le C(1+R)^4\,\mathcal S(U,v).               \tag{7}
$$
On a bounded box the reverse estimate also holds with a fixed constant by the same expansions. The orientation of the chosen parallel frames does not affect these inequalities.

Gaussian integration of the two perpendicular spaces, dilation on the remaining fixed subspace and (2) give an upper bound on the chart with $\|v\|\le R$, before $e^{-P}$, of
$$
      C(1+R)^a g^{3(Vd-s)+2(Vn-n_0)} J_{\mathcal F}(g)
      \le C'(1+R)^a g^{(V-1)(3d+2n)} J(g)
$$
for some finite $a$. Take a finite cover of the compact flat set. Away from it the gauge price gives an exponential $e^{-c/g^2}$, negligible even compared to the lower bound $J(g)\ge c' g^{2d+n}$ from the ball of radius $\sqrt g$. Sum annuli using the hypothesized quartic tail, retaining a fraction of it for the extra tail assertion. Finally restrict to a small identity chart, with bounded scaled scalar in a small ball, and use the upper estimate on the action. The collar is bounded below there. Restrict $Y,\xi$ to small radius proportional to $g$, and use the fixed dilation rule in $B,z$. Since $s=d,n_0=n$ here, this gives exactly the lower bound in (6).

In contrast with the regime of [Coupled box](coupled_box.md), the factor $J(g)$ still contains a simultaneous noncompact matrix and D-flat problem after rescaling. The comparison is sufficient for division and for some uniform fixed-box moment estimates without first evaluating this factor.
