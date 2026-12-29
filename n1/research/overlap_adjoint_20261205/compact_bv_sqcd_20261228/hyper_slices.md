# Local slices at the intersections of Coulomb and Higgs branches

At a zero of the [charged hypermultiplet potential](hyper_classical.md), the continuous stabilizer may change and new scalar directions can open. Here we prove a volume estimate at all such points. The proof works for arbitrary compact groups with orthogonal quaternionic representations. We apply it to full hypermultiplets, where we have the [specified spinor integral](hyper_lattice.md).

## 1. Root estimate

Let $K$ be compact with algebra $\mathfrak k$ and invariant metric, and let $E$ be Euclidean with an orthogonal quaternionic triple commuting with $K$. Use the infinitesimal action notation $x u$. Take the normalized quadratic moment map $\mu:E\to(\mathfrak k^*)^3$, whose three differentials at $u$, paired with $\xi\in\mathfrak k$, are $(I_j\xi u,\cdot)$ with the three complex structures $I_j$. Thus (4) of Hyper classical gives this convention up to ordering or signs. We identify duals by the metric. On
$$
    \mathcal V=\mathfrak k^2\oplus E,\qquad v=(x,y,u)
$$
use the map and differential
$$
    F(v)=([x,y],xu,yu,\mu(u)),\qquad D_v=dF_v,\qquad
    L_v:\xi\mapsto([\xi,x],[\xi,y],\xi u).
$$
For any linear map $A$ between Euclidean spaces put
$$
             B(A)=\prod_j(1+\sigma_j(A)),
$$
over the real singular values, zeros harmless. Set $Z=F^{-1}(0)$. The quotient is by the ordinary compact group. Call a zero **regular** here if locally $Z$ is a smooth manifold with tangent $\ker D_v$ throughout that neighborhood, the orbit rank is constant there on $Z$, and the stabilizer acts trivially on
$$
                         N_v=\ker D_v\ominus\operatorname{im}L_v.
$$
This definition allows different regular pieces of different dimensions. Write $m$ for the largest $\dim N_v$ on the regular parts. The following statements include existence of those parts.

1. The regular parts are relatively open and dense. $m$ is the dimension of $Z/K$, in the sense of the largest local dimension in its orbit-type description. If $\dim\mathcal V>0$, then $m>0$. For $\mathcal V=0$ use $m=0$.
2. There is a constant $C$ with
$$
                   \operatorname{dist}(v,Z)\le C |F(v)|^{1/2}.     \tag{1}
$$
3. For fixed $c>0$ and $s\ge1$, the measures
$$
 \boxed{\quad
      s^{-m}\exp(-c|F(v)|^2-c|v/s|^2)
                     \frac{B(D_v)}{B(L_v)}\,dv
                   \quad\text{read at }v/s\quad}                   \tag{2}
$$
are uniformly bounded and tight. The same is true after multiplication by a fixed polynomial weight in $|v/s|$ or $|F(v)|$. As $s\to\infty$ they can be exhausted up to arbitrarily small mass by neighborhoods of compact subsets of the regular pieces of quotient dimension $m$. More precisely every subsequential weak limit gives zero mass to the complement of those regular pieces.

Only the first-order normal equations enter the determinant ratio in (2). In particular, replacing $B(D_v)$ by the largest possible power of $1+|v|$ in a singular neighborhood does not give this estimate. The use of this ratio for the entire spin integral is proved in [the root bound](hyper_bound.md).

## 2. Why we allow perturbations of the moment map

Eliminating three sets of broken moment equations in a real slice need not leave the *quadratic* moment of the remaining hyper coordinates. We therefore use a slightly stronger local assertion. We only request the following data on a ball:
$$
   \mu'(0)=0,\qquad
   d\mu'_{j,\xi}(u)[b]=\omega'_j(u)(\xi u,b),                      \tag{3}
$$
where the maps are smooth and equivariant and the invariant alternating forms $\omega'_j$ are close in smooth topology to $(I_j\cdot,\cdot)$. We do not require the perturbed forms to define quaternionic complex structures at each point. The smallness needed below is a neighborhood of the constant triple on a fixed ball. The induction can equivalently be read for every sequence of perturbations tending smoothly to that triple. By (3) the moments then converge smoothly to the standard moment on smaller closed balls. At a point fixed by $\xi$, $\mu'_{j,\xi}$ is zero by integrating on the ray. In particular the map sent to a smaller stabilizer still vanishes at its new origin when the embedding takes that origin to a fixed point.

Here is the precise inductive form. Use an outer ball of radius four and an inner unit ball, allowing a harmless change of these radii by rescaling. Denote the map with $\mu'$ by $F'$. For some sufficiently small neighborhood as above, uniformly on this ball we claim:

* The distance estimate (1) holds to zeros of $F'$ in the enlarged ball. The largest regular quotient dimension on a neighborhood of the origin is the **same** number $m$ as for the standard data, and it is attained in every sufficiently small open ball about zero. Regular quotient dimensions on the inner ball are at most $m$.
* Put $N=\dim\mathcal V$. For $\lambda\ge1$ the integral on the inner ball of
$$
   \lambda^{N-m}\, e^{-c\lambda^4|F'(w)|^2}
          \frac{B(\lambda\,dF'_w)}{B(\lambda L_w)}\,dw              \tag{4}
$$
is bounded, for each fixed $c>0$. If the data tend smoothly to **any** data inside the chosen small neighborhood and $\lambda\to\infty$, every weak limit on the interior is carried by regular zeros of the limiting map of quotient dimension $m$. We use this version for families of translated and restricted forms.

The proofs will first ignore exceptional finite stabilizer actions, requiring the regularity definition just for the stabilizer algebra. Call this infinitesimal regularity. Density and the dimension statement need only this version in the inductive steps. At any infinitesimally regular zero there is a smooth orbit slice in $Z$ with tangent $N_v$. The connected stabilizer acts trivially on that slice near its center by the equivariant exponential for an invariant metric. The residual finite action is linear in these coordinates. Outside finitely many proper linear fixed spaces it acts with stabilizer the kernel of this action, giving the original regularity. The limits of (4) on infinitesimally regular charts have bounded densities on the zero manifold in the applications below. We will justify the same exclusion of exceptional finite actions there, including for the varying data.

The induction is on $N$. For $N=0$ the assertions are immediate. It uses the following elementary determinant observations. $B(A)$ is comparable in fixed dimensions to $\det(1+A^*A)^{1/2}$ and to the sum of the absolute minors of all orders, including the empty minor. Thus bounded invertible changes of frame on source and target cost bounded factors. Adding an error of norm $e$ to $A$ costs at most $(1+e)^C$ in either direction by singular value comparison. If $|Av|\ge c|Cv|$ on the whole input space then $B(A)\ge c' B(C)$. This follows from the minimax principle.

## 3. Removing fixed factors

Put $\mathfrak z_0=Z(\mathfrak k)\cap\ker(t_E)$ and $E_0=E^{K^0}$. The variables in $\mathfrak z_0^2\oplus E_0$ do not affect the infinitesimal orbit. At fixed $u_0\in E_0$ the moment on $E_0^\perp$ is of type (3), by restriction to $u_0+u'$, since $\xi u_0=0$ and its value at $u_0$ is zero. It has no component in $\mathfrak z_0$. The effective compact connected group is the quotient by the identity component of the kernel in the central torus, with algebra identified with $\mathfrak z_0^\perp$. All fixed directions have thereby been separated. The complementary hyper space is quaternionic. In estimates one can pass to the connected group now and restore finite actions at the end.

There is one derivative issue for $u_0$. The extra column for a fixed direction $e$ has entries $\omega'_j(u)(\xi u',e)$. These need not vanish. For the determinant upper bound, at a zero of the reduced equations the moment rows for $\xi$ in the stabilizer vanish to first order. The following more quantitative argument is used away from that zero.

In fact the proof below works with **additional parameter columns** in $dF'_w$ throughout (4). Take smooth parameters $p$ in a compact ball, with (3) smooth in those parameters and uniformly close with the required derivatives. The parameters do not act on the representation. The extra derivative columns are those of $(p,w)\mapsto F'_p(w)$, and only $dw$ is integrated. We claim (4) with this larger numerator, uniformly for each fixed $p$, with the same limiting assertion for convergent parameter sequences. There is no added $\lambda$ in the prefactor. This stronger formulation is used in the induction. When $N=0$ there are no equations with nonzero derivatives. For the reduction above simply add $u_0$ to the parameters. This treats the missing columns exactly, including in further slice changes. In applying the induction around a small parameter or variable ball, one may scale or translate parameter coordinates by fixed constants with the corresponding bounded changes of the determinant bound. The smooth neighborhoods can depend on the fixed number of parameters.

With $a=\dim(\mathfrak z_0^2\oplus E_0)$ (dimension of the displayed direct sum) and $m'$ the number for the reduced data, use $m=a+m'$. The prefactor in (4) is unchanged. The reduced bounds followed by integration of the fixed coordinates prove the bound and distance estimate. For clarity about the dimension and limiting support, the local construction below gives regular charts by eliminating independent equations and ending with a trivial infinitesimal action. On these charts the free coordinates, including parameters, are genuinely free, the eliminated ones are smooth functions of them, and *every* remaining equation vanishes when those independent equations hold. This property passes through the fixed-factor reduction. The weak limits are concentrated on these charts of the indicated dimension. In using the uniform estimates with a fixed-coordinate integration we use the disintegration argument of section 6.

If all variables were removed this finishes the induction. Otherwise, after this step it suffices to treat data for which neither fixed factor is present. We describe two reductions on an annulus about zero. They also establish the claimed regular chart property.

## 4. Two reductions on an annulus

Fix a nonzero standard zero $z=(x_*,y_*,u_*)$ of norm between $1/2$ and $1$. Each reduction gives a uniformly smooth chart with coordinates
$$
                   (\text{orbit angles},\, b,\, w),
              \qquad N=k+l+N',                                    \tag{5}
$$
with $k$ orbit angles, $l$ independent normal equations, and $w$ in a smaller system of dimension $N'$. All coordinates are local with bounded Jacobian and inverse. For the enlarged derivative keep the parameters as unchanged input coordinates. Up to rotation of the output, the equations in this chart have the form
$$
      F'_p=A(p,b,w)
                    \binom{b}{F''_p(w)},\qquad
      |F'_p|\asymp |b|+|F''_p(w)| ,                                \tag{6}
$$
with smooth bounded coefficients and derivatives. The orbit comparison is
$$
                  B(\lambda L)\ \ge\
                   c_0\lambda^k B(\lambda L'_w),\qquad\lambda\ge1.  \tag{7}
$$
Here $L'$ is the orbit map in the smaller system and $F''$ has form (3) there. The smaller compact group will be used through its Lie algebra. On $b=0$, the stabilizer algebra in the chosen frame is exactly that of $w$ in this algebra. The zero manifold and its regular charts thus lift by adding the orbit angles. We verify all assertions in each case.

### A. At least one vector scalar is nonzero

Put $\mathfrak h=Z_{\mathfrak k}(x_*,y_*)$ and $E'=\ker x_*\cap\ker y_*$. An orthogonal change on the two vector scalars arranges $\ker\operatorname{ad} x_*=\mathfrak h$ and $\ker x_*=E'$ on the two spaces. Indeed the skew operators from the commuting pair diagonalize simultaneously and only finitely many linear combinations must be avoided. The rotation preserves the equations up to an orthogonal change on the rows. Rotate by group coordinates in $\mathfrak h^\perp$ to the slice
$$
         x=x_*+X,\quad y=y_*+Y+y_\perp,\quad u=u'+u_\perp,\qquad
       X,Y\in\mathfrak h,\quad u'\in E'.
$$
Here and below a perpendicular component lies in the orthogonal complement of the specified subspace. The inverse function theorem applies because $\operatorname{ad}x_*$ is invertible on $\mathfrak h^\perp$. The group for the smaller system is the connected centralizer with algebra $\mathfrak h$. It preserves the quaternionic structure of $E'$. The two base vectors are central there and act trivially on $E'$. Use $w=(X,Y,u')$ and $b=(y_\perp,u_\perp)$. In particular $w$ need not be near zero. The count is
$$
          k=\dim\mathfrak h^\perp,\qquad l=k+\dim(E')^\perp.
$$
Here $k+l>0$ because otherwise the original pair would have been in a removed fixed factor.

The perpendicular parts of $[x,y]$ and $xu$ control $b$ linearly. At $b=0$ the residual rows are exactly those of $\mathfrak h,E'$ with restricted forms, because $\mu'(u')$ centralizes the original pair by equivariance. The difference at general $b$ is a smooth matrix times $b$ by Taylor integration. This gives (6). For $L$ split the parameter into $\xi+\eta$ with $\xi\in\mathfrak h$, $\eta\perp\mathfrak h$. The perpendicular change of $x$ controls $\eta$ uniformly. The projections of the other changes, and the $\mathfrak h$ change of $x$, then control $L'_w\xi$ since the $\xi$ action preserves both splittings. This proves (7) with the stated stabilizer at $b=0$.

### B. Only the hyper scalar is nonzero

Suppose now $x_*=y_*=0$. Let $\mathfrak h$ be the stabilizer algebra of $u_*$ and $\mathfrak b=\mathfrak h^\perp$. Put $P=\mathfrak b u_*$, $k=\dim P>0$. The four subspaces $P,I_1P,I_2P,I_3P$ are pairwise orthogonal. Indeed by equivariance at the standard zero, $d\mu_{j,\xi}(\eta u_*)=0$. Use the quaternion relations for the other pairings. Write
$$
        R=I_1P\oplus I_2P\oplus I_3P,\qquad
                E'=(P\oplus R)^\perp .
$$
All three subspaces $P,R,E'$ are invariant under the stabilizer and $E'$ is quaternionic. Use group angles in $\mathfrak b$ to put $u$ in $u_*+R+E'$, by the inverse function theorem. For the standard equations the three $\mathfrak b$ components of the moment have invertible differential on $R$, by (3) and the orthogonality just proved. Thus also for the perturbed equations there is a unique local function
$$
            u=\iota_p(v,a)=u_*+v+r_p(v,a),\qquad
     v\in E',\quad r_p\in R,\quad
                 \operatorname{pr}_{\mathfrak b}\mu'_p(u)=a .
$$
It is smooth and stabilizer-equivariant, using uniqueness on invariant balls. For the standard map $r(0,0)=0$ and $d_v r(0,0)=0$. For nearby maps the same entries are small. Define the reduced moment on $E'$ by
$$
                \mu''_p(v)=\operatorname{pr}_{\mathfrak h}
                                      \mu'_p(\iota_p(v,0)).
$$
It is zero at $v=0$ by the fixed-point observation after (3). Its differentials satisfy (3) with the **pullbacks** of the three forms along $\iota_p(\cdot,0)$, since $d\iota_p(\xi v)=\xi\iota_p(v,0)$ for $\xi\in\mathfrak h$. After rescaling a sufficiently small ball to fixed size the forms are as close to the standard restricted triple as required by induction. For the standard parent the value at the new origin is exactly the standard triple, and each positive-order spatial derivative acquires a small scale factor. Parameter derivatives of the difference can be made small by the initial smooth neighborhood choice, after this ball is fixed. This is where the perturbation clause is needed even for an initially linear representation.

In this frame write $x=X+\alpha,\ y=Y+\beta$ in $\mathfrak h+\mathfrak b$. Take $b=(a,\alpha,\beta)$, $l=5k$ and $w=(X,Y,v)$. For example $xu=Xu+\alpha u$ with $Xu$ orthogonal to $P$, and $\operatorname{pr}_P(\alpha u)$ bounded below in norm by $c_0|\alpha|$. This gives the $\alpha,\beta$ bounds, and $a$ is a subset of the moment rows. At $b=0$ the rows $Xu,Yu$ are the images of $Xv,Yv$ under $d_v\iota_p(v,0)$ with bounded left inverse. The remaining rows are $[X,Y]$ and $\mu''_p(v)$ with zeros in the discarded components. This proves (6) by the same Taylor argument. For (7), the $P$ component of a group variation controls $\eta\in\mathfrak b$ uniformly, and then its $E'$ component and the $\mathfrak h$ components of the two vector variations control $\xi v,[\xi,X],[\xi,Y]$. Here the $\xi$ action on $r_p(v,a)$ stays in $R$ even when $a\ne0$. At $b=0$, equivariance of $\iota_p(v,0)$ proves equality of the indicated stabilizer algebras.

## 5. Scale and dimension in the induction

Take a finite cover by smaller charts in section 4 of the standard zeros on the closed annulus. On the remaining compact set $|F'|$ is bounded below uniformly for sufficiently close data. Enlarged and smaller charts may be chosen with fixed positive margins. Apply the smaller-dimensional assertions to the finitely many reductions. In case A the residual variables may be in a bounded ball away from the new origin, so one uses the full smaller-dimensional ball assertion, enlarging its inner radius slightly. In case B the reduced variables lie in a small ball. In both cases, rescaling $w$ by a fixed factor $\delta$ uses $\delta^{-2}F''(\delta w)$, whose forms in (3) are evaluated at $\delta v$ without any extra multiplier. This permits the fixed radii convention and only changes estimate constants.

Use for $m$ the maximum of the smaller numbers $m'$ for the charts. No orbit angles are to be added because they disappear in the quotient. This number is attained on regular pieces arbitrarily close to zero for each admissible perturbation, as follows.

* For a case B chart use $w$ near the new origin and the lower assertion of induction. The locus $b=0$ over the resulting regular pieces gives actual zeros. On it (6) gives the rank increase $l$, since at a zero the differential bounds from (6) apply in every tangent direction. The orbit increase is $k$. Smoothness, equality of tangents with kernels, and the regular graph property lift.
* A case A chart need not contain the origin of its reduced variables. Use instead the **pure vector** standard zero $(x_*,y_*,0)$, normalizing its pair to a fixed annulus radius. Its centralizer, $E'$ and its restricted data are the same, and now $w$ ranges near zero. Apply the same lifting argument. We include these finitely many extra charts when choosing the allowed neighborhood. This argument is why taking the maximum over the chosen cover works even if one of the upper estimates used a bigger portion of the smaller system than a particular chart meets.
* To place the resulting zeros in every small ball, apply the proof on a smaller annulus after rescaling as above. The forms $\omega'_j(\delta u)$ stay in the same small neighborhood for $0<\delta\le1$ by taking this neighborhood in finitely many uniform derivative norms. The derivative of the linear orbit scales by $\delta$ in the sense $L_{\delta w}=\delta L_w$.

For the upper assertion and density, on each chart the zeros have exactly the stated product description, including their stabilizer dimensions. Applying induction on open subsets of the reduced zero locus yields a dense set of infinitesimally regular charts with dimension on the quotient at most $m$. This suffices also for any other regular chart since its dimension is locally constant. The origin lies in their closure. More explicitly the dimension bound for the whole quotient follows by repeating (5) on the residual variables, peeling off fixed factors, until reaching a trivial system or the residual origin. In this local description quotienting the group angles leaves just the smaller quotient locally, up to finite identifications. To verify this, the group angles in A parametrize the transverse directions to the centralizer and in B to the stabilizer. Two points of the chosen slice related by a group element near identity are related by the smaller connected group: decompose the element locally into these angles times a smaller group element and apply uniqueness of the slice. The stabilizer at the base has finitely many components; by compactness any additional identifications after shrinking come from these local group charts about the stabilizer. Equivalently one can count dimensions before quotienting, adding $k$ coordinates and subtracting the orbit rank increase $k$. The origin adds a stratum of quotient dimension zero. This gives the claimed dimension for the standard cone; the smooth graph and rank arguments suffice for the perturbed integral estimates.

If $N>0$ then $m>0$. With a nonzero fixed factor this is immediate. Otherwise $\mathfrak k\ne0$, and a generic vector pair in a Cartan with $u=0$ has centralizer algebra a maximal abelian algebra $\mathfrak t$, and $E'=\ker\mathfrak t$. The smaller action is trivial. This gives an open regular piece of dimension $2\dim\mathfrak t+\dim E'$, proving in particular positivity. The statements also include an abelian action with faithful differential. For the zero algebra every variable was a fixed factor.

On the unit annulus the distance estimate now follows from (6) and induction. When $F'$ is sufficiently small, set $b=0$ and replace $w$ by a smaller-system zero at distance $O(|F''|^{1/2})$. This stays in the enlarged chart and gives the required bound. On the rest use the origin as a zero. Rescaling every smaller annulus proves the inner ball assertion even for the perturbed forms, with the same constant. For the original quadratic system it proves (1) globally.

For the annulus mass estimate, differentiate (6) including the rotation and the parameter variables. In the numerator this gives the bound
$$
 B(\lambda\,dF')\le C\lambda^l
 B(\lambda\,dF'')\big(1+\lambda (|b|+|F''|)\big)^C .               \tag{8}
$$
Indeed the derivative of the coefficients is an error of norm at most $C(|b|+|F''|)$. The derivative of the stacked vector has an identity block on $b$ and the entire smaller differential including its parameter columns. The coordinate changes are uniformly bounded with bounded inverses also with the parameter columns retained. This proves (8) by the determinant observations of section 2. The last polynomial is absorbed into half the exponential by (6). Integrating the independent normal coordinates gives $C\lambda^{-2l}$. In conjunction with (7) the prefactor left is
$$
             \lambda^{N-m+l-k-2l}
               =\lambda^{N'-m'}\lambda^{m'-m}.                     \tag{9}
$$
Thus the smaller integral estimate proves the annulus bound. A strict drop $m'<m$ gives vanishing mass on that chart. For a rescaling on a fixed small ball the extra parameter derivatives acquire an extra factor $\delta$ relative to the spatial ones in the numerator of (8); they obey the same upper bound.

On a dyadic annulus of radius $\delta\le1$, change to the unit annulus. For $\lambda\delta\ge1$ use the calculation with $\lambda\delta$ in place of $\lambda$ and $\omega'_j(\delta u)$ in (3). The whole contribution is bounded by $C\delta^m$. For $\lambda\delta<1$ use boundedness of the determinant ratio there and $\lambda^{N-m}\delta^N\le\delta^m$. If $N>0$ this is summable, and there is no mass left at the origin. This proves the full bound including the parameter columns.

## 6. Concentration on the largest regular charts

We give details because an estimate only on nonsingular compact sets would not exclude a contribution on a wall. Use the strengthened statement that for the converging data of section 2 the limits are supported, up to measure zero, on the **constructed** regular charts of dimension $m$ on the quotient. These charts are smooth graphs, also for nearby parameters and nearby admissible maps via the same finite steps. Each weak limit there has locally bounded density in the free coordinates for the limiting graph. Prove this together with the estimates.

If all coordinates are fixed, (4) is ordinary Lebesgue measure, so the strengthened assertion holds. For a chart in section 4, work inside a fixed smaller coordinate box and first push to the residual variables. The estimates (7)–(9), including any further restrictions on the residual variables, dominate that marginal by a fixed multiple of the smaller measures in (4). Uniform integrability in the sense needed here follows by taking a convergent subsequence of the **dominating measures** on a compactly contained larger box and testing the domination on nonnegative continuous functions. The residual data converge smoothly there by the chart construction. Thus the limit is carried by regular smaller charts when $m'=m$. The normals $b$ are zero in the limit by (6) and the exponential bound. The estimate also retains ordinary bounded density factors in the orbit angles. The lifted graphs have the claimed property, with all equations solved there and the combined kernel tangent, by section 5. This gives local absolute continuity in their free variables. One can use relatively compact boxes and a countable union to cover these arguments.

Here are details about integrating a fixed factor $z_0$ from section 3. For a fixed $z_0$ we have the smaller estimate with $z_0$ included among the parameters. Consider the joint measures on a compact parameter box and a compact inner residual ball with slightly larger domains available. They are bounded by $C\,dz_0$ in the first marginal. The good graphs just constructed for the limiting family are relatively open in the joint zero set and persist locally in the parameters. In fact each graph came from a finite list of inverse function and slice steps, terminating with the vanishing of all remaining rows. A nonzero annulus used in one of these steps can be replaced by an open annulus with a margin. The fixed-coordinate induction applies even if the residual space has no fixed factors left. Denote the complement of these open graphs in the limiting zero set by $B$. On compact subsets it is closed. For each fixed $z_0$, no limiting residual measure gives mass to the fiber $B_{z_0}$ by induction.

For an explicit integration argument use continuous functions $0\le f_j\le1$ decreasing to the indicator of a compact subset of $B$ in the joint box. For each fixed $z_0$,
$$
  \lim_{j\to\infty}\limsup_{\lambda\to\infty}
                        \int f_j(z_0,w)\,d\mu_{\lambda,z_0}(w)=0 ,
$$
along the sequence under consideration, where $\mu_{\lambda,z_0}$ denotes the smaller bound with parameter columns. Otherwise compactness would give a limiting residual measure assigning positive mass to the forbidden fiber, by testing first at every fixed $j$. Apply reverse Fatou with the uniform mass bound in $z_0$ and then bounded convergence. This gives zero joint limiting mass on $B$. Absolute continuity on the good charts follows directly from (4) in graph coordinates. Indeed the parameter columns are included and the rank in those columns together with all spatial ones at a graph point equals the normal rank $l_{\rm tot}$ since the graph solves the equations also for nearby parameters. The dependent singular values are thus $O(\text{normal distance})$, uniformly on smaller boxes of those graphs for the converging data. The orbit contributes a denominator at least $c\lambda^{k_{\rm tot}}$. The normal Gaussian integral and $N=m+k_{\rm tot}+l_{\rm tot}$ give local bounded density in the joint free coordinates exactly as in (9).

This finishes the concentration induction with infinitesimal stabilizers. The finite fixed-space exceptions discussed in section 2 now have zero mass by local absolute continuity. Since the proof of the annulus bound and the concentration uses only finitely many chart families at each dimension, their smooth neighborhoods can all be chosen by shrinking the original neighborhood. Uniform bounds for fixed-factor parameters use compact parameter sets, with slightly larger interiors for their derivatives. For the limiting assertion one localizes to individual fixed annuli before removing the origin by the dyadic estimate. No analytic or polynomial dependence of the eliminated coordinates on parameters was assumed.

Finally (2) on a bounded ball in $v/s$ is exactly (4) for the original system after $v=sw$, $\lambda=s$ and the Gaussian weight in $w$. On larger annuli of radius $R$ it is bounded by $C R^m e^{-c'R^2}$ by the same rescaling, including any fixed polynomial weights by reducing $c'$. This proves tightness, exhaustion and all three statements of section 1.

One consequence of the proof is useful for interpreting the regular light fields. At any of the resulting regular graph points, the stabilizer algebra is abelian and the remaining linear system consists of a pair of adjoint coordinates for this algebra and a quaternionic space on which it acts trivially. Indeed the reduction stops exactly after the fixed directions, with no nontrivial residual system at its origin. In [the branch description](hyper_branches.md) we give this decomposition directly at any regular point of the original cone.
