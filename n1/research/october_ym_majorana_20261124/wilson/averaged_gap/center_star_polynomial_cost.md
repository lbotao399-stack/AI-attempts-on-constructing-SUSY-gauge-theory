# Polynomial cost of resolving a physical face in the Ward contraction

Issue 149, Wilson–Majorana B08, continuing the [interacting point-propagator calculation](point_propagator_center_stars.md) on `b591a887ac5741c673c4fed0bc8a63ef9850f7c1`. In its notation the two scalar traces of the actual clover contraction $T=\chi(y)B_{yx}\bar\chi(x)$ obey, at every real mass and $\beta\ge1$,
$$
 \int\|(\operatorname{tr}T,\operatorname{tr}(\gamma_0 T))\|\,dW
 \ \ge\ \frac{c}{\beta(1+\beta)^{10}}\int\|B_{yx}\|_{\rm HS}\,dW.       \tag{1}
$$
Here $dW$ is the original unnormalized Wilson weight with product Haar, $B_{yx}$ the undivided two-gluino cofactor, and the time distance between $x,y$ is at least three in both directions. For the full spatially summed fixed-source two-history numerator or determinant $K$ at $t=N/3$, $N\ge36$, the coherent contribution $K_{\rm faces}$ of a specified physical source leaf and sink face on each history obeys
$$
              \int |K_{\rm faces}|\,dW_1dW_2
              \le C(1+\beta)^{30}\int |K|\,dW_1dW_2.                    \tag{2}
$$
All sink corners of the selected face and their corresponding propagators remain in that coefficient.

**A single antipodal change.** At fixed exterior the varied fundamental link $U$ has Wilson weight $w(U)=\exp[t\langle q,U\rangle]$ against probability Haar, apart from a constant, with $t\le6\beta$ and $q$ a unit quaternion. Let $f$ be the scalar or vector polynomial to be measured, of trigonometric degree at most $D$ on every great circle of that link. Use the radius $R=1/(8\sqrt{1+\beta})$ and the hemisphere of [the one-link interpolation](signed_six_clover_sheet.md). On the geodesic $U(s)=U\cos s+v\sin s$, in the half of unit tangent directions with $\langle q,v\rangle\ge0$, one has $w(U(s))\ge e^{-2tR^2}w(U)$ for $R\le s\le 2R$. Evaluate $e^{iDs}f(U(s))$ at $s=\pi$ using its $2D+1$ interpolation nodes in that interval. At the evaluation point all numerator chords are at most two, whereas each denominator chord is at least $c_D R$. The node-value averaging and radial Haar integration then give
$$
 w(U)\|f(-U)\|\le C_D R^{-3-2D}
       \int_{\operatorname{dist}(U,V)\le2R}w(V)\|f(V)\|\,dV .
$$
Integrate in $U$. Every ball of radius $2R$ has Haar mass at most $C R^3$, so
$$
 \int w(U)\|f(-U)\|\,dU
 \le C_D(1+\beta)^D\int w(U)\|f(U)\|\,dU.                             \tag{3}
$$
This works for real or complex vector outputs by scalar norming at the evaluation point. Successively apply (3) to $f$ with any of its other selected arguments already negated. The Wilson law used in each integration is the original one; sign substitution in the test preserves its degrees. No regularity of $D_m^{-1}$ in the link is required.

**Degree of the original integrands.** With both endpoint source slots retained, the undivided cofactor has a representative of degree at most four on each unit-quaternion link. In the original skew Grassmann matrix, its off-diagonal hopping block on that link is a rank-two spin matrix tensored with $\operatorname{Ad} U$. Fixed spin row and column operations reduce its nonzero part to two copies of that rotation. Coefficients of powers of the link bilinear are minors. A two-row minor of an $SO(3)$ rotation is a signed matrix entry and its determinant is one. Thus the product of one minor from each copy has quaternion degree at most four. This argument includes omitted rows and every mass and spin seam. [Original rank-two hopping calculation](../ward_ensemble/fine_ward_cubature_review.md)

A bond in either selected star meets at most one of the two endpoint clovers in each term. Every leaf uses that bond at most once and is linear in $U$ or its inverse, including after other signs are fixed. Hence (3) applies with $D=5$. In the two-history fit each history supplies one undivided row per ordered product. Summing positions, spin traces and neighboring times preserves the separate degree at the selected bonds.

**One private bond at a point, two incident bonds in a spatial sum.** A face through a selected vertex transforms by the product of the two signs on its incident bonds. The cofactor is fixed by every such flip. A face missing that vertex is constant there. For two chosen incident bonds $i,j$ of a face, let $f_i,f_j,f_{ij}$ be the original observable with exactly the indicated bonds negated. Then $(f-f_i-f_j+f_{ij})/4$ selects precisely that face's contribution. Indeed on a sign monomial this difference is one if it contains both $i$ and $j$, and zero otherwise, evaluated at all positive signs. No term at a given star uses a third sign. The two incident bonds specify a unique unoriented plaquette, so the spatially summed sink keeps every occurrence of that physical face.

At a fixed point the four leaves per plane have two outer bonds each. Either outer bond is private to that leaf among the 24 leaves at the point. Indeed the bond parallel to one axis is displaced from the point by one signed unit along the other axis. Those two axes, the displacement and the position of the parallel bond determine all four corners. Its one-bond difference $(f-f_i)/2$ therefore extracts that leaf. The [incidence replay](check_point_propagator_stars.py) checks both outer bonds of every leaf, including leaves wrapping the seam.

For (1) use one private bond at each point. Each coefficient vector can be bounded in mean norm by $C(1+\beta)^{10}$ times the original mean norm, since at most two bonds are negated. On the set where the twelve endpoint color matrices have least eigenvalue at least the fixed $s$ of [the point-propagator proof](point_propagator_center_stars.md), the sum of the norms of the 576 coefficient vectors bounds their root sum of squares, hence is at least $4s\|B_{yx}\|_{\rm HS}/\beta$. That set has at least half the cofactor's own absolute mass. Summing the individual bounds proves (1). At positive mass division by the single positive partition gives the same comparison for the propagator in the physical vacuum.

For (2), in each history take one private source bond and two incident sink bonds. The two sink differences retain the coherent sum over every corner of the selected physical face. At most six bonds are negated, giving $C(1+\beta)^{30}$. The two-sided signs of the integrated fit require a comparison of its positive and negative masses.
