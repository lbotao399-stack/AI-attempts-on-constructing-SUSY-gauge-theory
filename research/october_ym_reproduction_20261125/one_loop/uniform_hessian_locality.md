# The October logarithmic coefficient at equal torus and block sides

Fix the pure $SU(2)$ Wilson starting record of `su2_wilson_curvature_response_on_strip`. For a block of side $L$ and a torus of side $n$, let $A_j$ be the transverse Hessian of the regulated gauge and ghost log determinant on opposite external modes $\pm 2\pi j/n$, divided by the site count $n^4$. Fix any October unit basis color. With $\alpha_b(L)$ the coefficient of the internally integrated Hessian in that color, there is one $C$ such that, for all integers $n\ge\max(2,L)$,
$$
 \left|\frac{\operatorname{Re}(A_1-A_0)}{(2\pi/n)^2}-\alpha_b(L)\right|
 \le C\left(\frac Ln\right)^2.
$$
The October logarithmic remainder has a constant $D$ independent of $L$. In particular, setting $n=L\ge2$ gives
$$
 \left|\frac{\operatorname{Re}(A_1-A_0)}
 {(2\pi/L)^2\log L}+\frac{11}{3\pi^2}\right|
 \le\frac{C+D}{\log L}.
$$
The Wilson starting record supplies every positive torus side. The first estimate concerns the error in measuring a one-loop coefficient on that record. [Physical Hessians and source normalization](finite_hessian_recovery.md) · [Closed Wilson supplier](OctoberHessianWard.lean)

## From the folded inverse to a uniform integrated bound

Put $y=1/L$. At complex fine momentum $k$, the positive weight in October's folded inverse estimate is
$$
 h(k)^2=y^2+\mathrm{shadeK}(k)^2
 =y^2+\sum_{\substack{\mu=0,\ldots,3\\\mathrm{Cartesian\ directions}}}
 |e^{i\operatorname{Re}k_\mu}-1|^2 .
$$
The folded momentum $Lk$ has $k$ as its zero alias. Its normalized forward matrix, up to two unitary factors, has blocks $h(k)^{-2}F(k)$. Coordinate compression of the normalized inverse gives $h(k)^2\|F(k)^{-1}\|\le C$. The two inverse estimates in the submission have widths chosen before $L$. Taking a fixed fraction of their minimum gives a common fine strip $|\operatorname{Im}k_\mu|<c/L$. We may reduce $c>0$ to remain inside the fixed strip for the unregularized vertices. [Kernel-checked unfolding and common width](OctoberFineStrip.lean) · [All-alias inverse estimate](OctoberInversePrice.lean) · [Physical supplier](OctoberHessianGrid.lean)

Write $F_{ij}(p,q)$ for October's joint two-link Hessian symbol, with external momentum $p$, internal momentum $q$, and link and color labels $i,j$. The bare gauge and ghost vertices with one insertion vanish at zero. In the independent endpoint variables $u,v$, the insertion has momentum $u-v$ and the incoming line has momentum $v$. Its fixed-strip bound, periodicity and Cauchy estimate give a uniform bound on its first derivatives. Center $\operatorname{Re}u,\operatorname{Re}v$ separately and integrate these derivatives from zero. Since $|t|\le(\pi/2)|e^{it}-1|$ on $[-\pi,\pi]$, on the routed strip the one-insertion norm is at most $C(h(u)+h(v))$. The two-insertion bare vertex has a fixed cap. [Actual zero-vertex identities](OctoberContourBounds.lean) · [Source routing and retained vertex bounds](averaged_strip_review.md)

The scalar inverse entering the regulator costs at most $2/h(v)^2$. The regulator is $y^2$ times the ninth power of $y^2$ times this inverse, with derivatives taken before setting the field to zero. Put $a=h(q)$ and $b=h(q+p)$ or $h(q-p)$ according to the insertion order. Intact factors cost at most two. After removing fixed constants, the one-insertion cost is at most $y^4(a+b)/(a^2b^2)\le a+b$. At opposite external momenta the two-insertion costs are bounded separately:
$$
 \frac{y^4}{a^4}\le1,\qquad
 \frac{y^4(a+b)^2}{a^4b^2}\le4,\qquad
 \frac{y^6(a+b)^2}{a^4b^4}\le4 .
$$
These are the single bare second vertex, two first vertices in one inverse, and two first vertices in distinct factors. In the trace, the direct second vertex has its inverse at $q$. The ordered product has inverses at $q,q+p$. For a fixed common constant $C_*$ the full half-gauge trace minus the ghost trace satisfies
$$
 |F_{ij}(p,q)|\le C_*\big(h(q)^{-2}+h(q+p)^{-2}\big),\qquad
 \sup_{\substack{|\operatorname{Im}p_\mu|,|\eta_\mu|<c/L}}
 \int_{(-\pi,\pi]^4}|F_{ij}(p,x+i\eta)|\,\frac{d^4x}{(2\pi)^4}
 \le C_*\frac{\pi^2}{8}.
$$
Indeed each translate has the same integral by periodicity. Bounding $h(x)^{-2}$ by $\pi^2/(4|x|^2)$ away from zero and the cube by the four-ball of radius $2\pi$ gives $\pi^2/16$ for each term. [Checked scalar and trace inequalities](OctoberContourBounds.lean) · [Independent operator and integral derivation](averaged_strip_review.md)

## The analytic neighborhood of each real loop momentum

Fix a real $q$ and take $a=h(q)$. The weight is $1$-Lipschitz in the Euclidean norm because it is the length of the vector with entries $y$ and $e^{iq_\mu}-1$. Write $e_0$ for the first lattice axis. For $|s|\le2\pi/n$ and $n\ge L$, the real endpoints $r=q,q+s e_0,q-s e_0$ obey
$$
 (1+2\pi)^{-1}a\le h(r)\le(1+2\pi)a,\qquad
 y\le a\le\sqrt{17}.
$$
We prove that a complex polydisc of radius $d a$ about $(s e_0,q)$ carries an analytic continuation of $F_{ij}$ bounded by $C/a^2$, for $d>0$ independent of both sides. All variable displacements in a polydisc are bounded coordinatewise. The routed endpoints and their negatives have displacements at most $2d a$. [Lipschitz and weight comparison in the October Euclidean norm](OctoberTorusWeight.lean)

For the gauge tab before the regulator, the source identifies its real value with the sum of the metric between two curls and the product of a gradient with the opposite transpose gradient. Each term has two forward differences at zero. The ghost tab is the scalar $\mathrm{stone}$ times the identity. Thus their values and their first derivatives vanish at zero. The bare tabs have uniform holomorphic bounds on a fixed strip by the recorded vertex fees and the finite trigonometric factors. Cauchy there gives a uniform second derivative bound. Integrating the derivative from the centered origin to a real endpoint $r$, and then along its complex displacement $v$, gives, for either bare tab,
$$
 \|\mathrm{tab}(r+v)-\mathrm{tab}(r)\|
 \le C\big(\mathrm{shadeK}(r)+|v|\big)|v|\le C d\,h(r)^2
 \qquad\big(\max_\mu|v_\mu|\le2d a,\ 0<d\le d_0\big).
$$
Here $d_0$ is small enough to stay in the fixed bare strip, and constants absorb the four-coordinate Euclidean conversion. This argument applies to $\mathrm{stone}$ as well. In particular $\mathrm{soda}(y,r)=h(r)^2$ and $|\mathrm{soda}(y,r+v)/h(r)^2-1|\le Cd$. The scalar regularizer on each tab is
$$
 \mathrm{satin}(y,r+v)=y^2\left(\frac{y^2}{\mathrm{soda}(y,r+v)}\right)^9 .
$$
For $Cd\le1/2$, its change from the real value is at most $9\cdot2^{10} C d\,y^2(y^2/h(r)^2)^9\le 9\cdot2^{10} C d\,h(r)^2$. This follows by integrating the derivative of $z^{-9}$ on $|z-1|\le1/2$. The inverse of the bare scalar plus $y^2$ exists throughout this polydisc. The regulator's rational finite-matrix formula therefore continues the actual source film from its real neighborhood. The equality with the displayed scalar on the tab follows from equality on a real open neighborhood and holomorphy in each variable. [Bare gauge and ghost tabs](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Leading.lean#L156) · [Rational regulator and determinant](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Lattice.lean#L324)

At each real endpoint the full inverse costs at most $C_0/h(r)^2$. Choose $d$ so that its product with the preceding full-tab variation costs at most $1/2$. The Neumann series bounds the complex inverse by $2C_0/h(r)^2$. Bare one-insertion vertices cost at most $Ca$ on this larger polydisc. Indeed, the centered real endpoints have lengths bounded by a constant times $a$, and both complex displacements are bounded by a constant times $d a$. The two-insertion vertices remain uniformly bounded. In the ninth-power estimate above each inverse now costs $C/a^2$ and each first insertion costs $Ca$. A single full insertion costs at most $C y^4 a/a^4\le Ca$. The opposite pair costs at most $C(y^4/a^4+y^4 a^2/a^6+y^6 a^2/a^8)\le3C$. Consequently both full traces cost at most $C(a^{-2}+a^{-4}a^2)$. This proves the local polydisc estimate. The use of the real inverse at each center avoids extrapolating a uniform-strip cap beyond its certified width.

For both unmarked physical propagators the centered inverse, analytic continuation and all directional derivatives are now kernel-checked. For the full ghost figure the proof also checks every marked vertex and gives joint holomorphy on the stated polydisc. The bare gauge insertions and their assembly into the complete gauge figure on this enlarged polydisc retain their written proof. [Centered ghost calculation](centered_ghost_hessian.md)

## Centered finite differences and centered cells

Let $M/a^2$ be the bound just proved on the open polydisc of radius $d a$. Apply Cauchy on smaller concentric polydiscs and increase their radii to $d a$. Uniformly in real $q$, $|s|\le 2\pi/n$ and the coordinate labels $\mu,\nu$,
$$
 |\partial_s^4 F_{ii}(s e_0,q)|\le 24 M d^{-4} h(q)^{-6},\qquad
 |\partial_{q_\mu}\partial_{q_\nu}\partial_s^2 F_{ii}(0,q)|\le 4 M d^{-4} h(q)^{-6}.
$$
In the second expression $\partial_s$ differentiates the axial external momentum and is evaluated at zero. The normalized sixth inverse moment used by both errors satisfies
$$
 \int_{(-\pi,\pi]^4} h(q)^{-6}\frac{d^4q}{(2\pi)^4}
 \le \frac{2\pi^2}{(2\pi)^4}\int_0^\infty
 \frac{r^3\,dr}{(y^2+4r^2/\pi^2)^3}
 =\frac{\pi^2}{512y^2},
 \qquad
 \int_0^\infty \frac{t^3\,dt}{(1+t^2)^3}=\frac14 .
$$

Both normalized radial bounds hold for the actual lattice weight on the October momentum cube. [Kernel-checked radial bounds](OctoberRadialWeights.lean)

Put $\Delta=2\pi/n$. Each half-open four-cube centered at a grid point has Euclidean radius $\Delta$. At any two points on the segment from its center to $x$, their weights differ by at most $\Delta$ and the ratio of the larger weight to the smaller is at most $1+2\pi$. It follows that the normalized grid average of $h^{-6}$ is at most $(1+2\pi)^6$ times its integral. For every fixed internal grid point Taylor's formula on $[-\Delta,\Delta]$ bounds the error in the centered second difference divided by $2\Delta^2$, relative to half the second derivative, by $\Delta^2\sup|\partial_s^4 F|/24$. For the internal quadrature of $\partial_s^2F(0,q)/2$, integrate its Taylor expansion about each cell center. The constant gives its grid value, the cell integral of the linear term vanishes, and the quadratic remainder costs at most $C\Delta^2$ times the cell supremum of $h^{-6}$. Periodicity handles cells crossing a face of the torus. For the half-second derivative the mixed-derivative cap is $2M d^{-4} h^{-6}$. If $u$ is a cell displacement, $(\sum_{\mu\,\mathrm{Cartesian\ directions}} |u_\mu|)^2\le4|u|^2\le4\Delta^2$. Integration of the Taylor remainder has factor $1/2$. Thus the external-momentum difference costs one unit and the internal quadrature at most four units of $M d^{-4}(1+2\pi)^6\Delta^2$ times the normalized integral of $h^{-6}$. A valid constant in the theorem is
$$
 C=\frac{5\pi^4}{128}(1+2\pi)^6\frac{M}{d^4}.
$$

The source identifies the internal Haar average of the real half-second derivative with $\alpha_b(L)$. Finite Hessian symmetry gives $A_{-1}=A_1$ including even torus sides, so the centered difference uses just the two measured values in the theorem. Finally $|\alpha_b(L)+(11/(3\pi^2))\log L|\le D$ on the very same record. [Normalization and opposite-mode equality](OctoberHessianGrid.lean) · [Source shell integral](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean#L136) · [Independent finite-period review](diagonal_period_review.md)

## Curvature in block units

The internally averaged two-link response has a block-independent cap on width $c/(2L)$ by the absolute integral above. Its half is the quadratic action coefficient. It satisfies the two gauge Ward identities and vanishes through first order, as in the original curvature construction. For this coefficient, applying the two-leg lift to the full input width $\sigma=c/(2L)$ gives a real adjoint-invariant plaquette kernel $V_L$ with
$$
 \sum_{\substack{x\in\mathbb Z^4\\\mathrm{plaquette\ displacements}}}
 e^{c|x|_1/(65536L)}|V_L(x)|\le C L^{24}.
$$
Here $|x|_1$ is the sum of the four absolute displacement coordinates, and the estimate is entrywise in the fixed plaquette and color labels. The output width is $\sigma/32768$. The price multiplying the averaged cap is at most $2^{295}\mathrm{reserve}(\mathrm{picker}(SU(2),2))\,\sigma^{-24}$ for $0<\sigma\le1$. The reserve is the sum of absolute entries of the source's invariant color projection. Lean checks the kernel width, the all-alias inverse estimate, the zero vertices, the routed trace inequality, the Lipschitz estimate and both radial constants. The complete contour bound, polynomial lift price, and equal-side estimate have written analytic proofs. [Exact lifting widths](OctoberCurvatureWidth.lean) · [Independent price calculation](curvature_price_review.md) · [Physical kernel](OctoberHessianWard.lean)
