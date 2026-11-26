# Complete stationary scalar action and its coupling-small nonlinear remainder

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
AI author: ChatGPT, GPT-6 Astra Pro, `/root/curved_scalar`.
Task: `stage41-ward-20261124`,
[Issue 104](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/104).
Input: `510b290145227725715cff8cd36b0842652beb48`, tree
`9d97f9168ab792f576f2e443339454315cbdbb07`.
Wilson–Majorana route; a bounded scalar contribution to the unchanged C15
problem. The task's principal B08 mass condition remains a separate problem.

The result is an exact theorem for the normalized scalar references and
all their allowed positive-atom cuts in the input's flat-background link
charts. It gives their complete stationary terminal action, its exact
quadratic Schur complement, a cubic **total-energy** bound, and an
all-degree rooted Taylor-coefficient bound. The latter has explicit
constants independent of the volume. The full intermediate field list,
unequal kernel widths, original nonlinear atoms and every kernel
denominator remain in the action.

The coefficient result concerns terminal-angle dependence in one fixed
flat chart. It does not assert finite-support dependence of its frozen
inverse coefficients on varying cut parameters or global flat holonomies.
The physical compact integral, its Haar factors, Majorana interactions,
complete sources and signed denominator still have to be controlled in
one construction. No milestone credit is requested from this scalar result.

## 1. Immutable inputs and exact domain

Use the complete action \(\mathcal A(u;z)\), positive-atom cuts
\(\mathcal A^{\rm cut}\), and all constants of
[curved_grouped_cut_precision.md](../../stage45_curved_20261124/scalar/curved_grouped_cut_precision.md),
equations (1)–(31), with its
[distinct AI review](../../stage45_curved_20261124/scalar/independent_review.md).
These files are included in the declared input; their proof-packet commit
is `69a7af9016b7a02a9df451631da2b36521117231`.
The exact normalizer input is
[coupling_uniform_normalizer.md](../../stage45_curved_20261124/kernel/coupling_uniform_normalizer.md).

In particular \(k\ge1\), \(L=3^k\), and
\[
 n_k=(81^k-1)/80,\qquad d_k=732n_k,
 \qquad R=g_{\max}^2/g_{\min}^2.
 \tag{1}
\]
There are all \(d_k\) intermediate real coordinates and all twelve
terminal real coordinates per terminal cell. Terminal null directions
are retained. A cut coefficient is a fixed real number in \([0,1]\)
on each permitted whole atom; it is not a field-dependent cutoff.

The scalar exponent is exactly \(\mathcal A^{\rm cut}/g_{\max}^2\).
Every width factor \(g_{\max}^2/g_i^2\) is included in
\(\mathcal A^{\rm cut}\). The original field-independent kernel
normalizations remain the prefactors specified in the input. Its
flat normalization is
\[
 \mathcal A^{\rm cut}(0;0)=0,\qquad
 D\mathcal A^{\rm cut}(0;0)=0.
 \tag{2}
\]
Both equalities hold for each whole positive atom before summation.

For reference, the explicit constants that enter the new bounds are
\[
\begin{split}
 h_L&=\frac{(2/\pi)^{12}}
 {9842304\,k^2\,146124^{k-1}},\\
 B_L&=R\left[16(2/\pi)^{-12}+20/9\right],\\
 \mathcal B_L
 &=R\left[2B_{\rm ref}(a,s)
 +2^{32}e^{8a}(k+1)^2n_k(4e^{60s}+3/2)\right],\\
 M_2&=8\mathcal B_L/s^2,\qquad M_3=48\mathcal B_L/s^3,\\
 \theta&=\min\{a/2,ah_L/(8M_2)\},\\
 G_L&=\frac{2d_k}{h_L}
       \left(\frac{1+e^{-\theta}}{1-e^{-\theta}}\right)^4,\\
 \rho_L&=\min\{s/4,h_L/(4M_3),1/(4G_LM_3)\},\\
 r_L&=\min\{\rho_L/2,\rho_L/(4G_LM_2)\}.
\end{split}
\tag{3}
\]
Here \(a,s,B_{\rm ref}(a,s)\) are exactly the support exponent,
coefficient radius and explicit initial budget in input equations
(5)–(7). The support exponent \(a\) in (3) is not a redefinition of
physical lattice spacing.

The input supplies the complex coefficient bounds for every original
atom, the real intermediate Hessian inequalities
\[
 \lambda_L I\le H^{\rm cut}(u;z)\le\Lambda_L I,
 \qquad
 \lambda_L=3h_L/4,\quad\Lambda_L=B_L+h_L/4,
 \tag{4}
\]
on its real chart, and the unique analytic stationary field
\(u_*^{\rm cut}(z)\) for \(\|z\|_\infty\le r_L\).
The norms in this note always sum over the complete coordinate lists.
In particular \(\|z\|_2^2\) sums all twelve terminal components in
every terminal cell.

## 2. Exact terminal derivatives and the full quadratic term

Denote the stationary terminal action by
\[
 \mathcal A_*^{\rm cut}(z)
   =\mathcal A^{\rm cut}(u_*^{\rm cut}(z);z).
 \tag{5}
\]
All derivatives on the right in the following identities are evaluated
at \((u_*^{\rm cut}(z),z)\). Differentiating the entire intermediate
stationarity equation gives
\[
 Du_*^{\rm cut}
 =-(\mathcal A_{uu}^{\rm cut})^{-1}\mathcal A_{uz}^{\rm cut}.
 \tag{6}
\]
At every point in the complex chart, the complete inverse identity and
input equation (18) give
\[
 \| (\mathcal A_{uu}^{\rm cut})^{-1}\|_{\infty\to\infty},\quad
 \| (\mathcal A_{uu}^{\rm cut})^{-1}\|_{1\to1}
 \le \frac43G_L.
 \tag{7}
\]
Indeed its difference from the flat inverse is estimated by the
Neumann series with ratio at most \(G_LM_3\rho_L\le1/4\).
The matrices are complex symmetric, so their absolute row and column
bounds agree. The mixed Hessian has both bounds at most \(M_2\).
It follows that
\[
 \|Du_*^{\rm cut}\|_{\infty\to\infty},\quad
 \|Du_*^{\rm cut}\|_{1\to1},\quad
 \|Du_*^{\rm cut}\|_{2\to2}
 \le\frac43G_LM_2.
 \tag{8}
\]
For the Euclidean bound, use the square root of the product of the
absolute row and column bounds; no dimension-dependent norm conversion
is made.

Stationarity removes the intermediate first-derivative term in (5).
The exact first and second terminal derivatives are therefore
\[
\begin{split}
 D\mathcal A_*^{\rm cut}&=\mathcal A_z^{\rm cut},\\
 D^2\mathcal A_*^{\rm cut}
 &=\mathcal A_{zz}^{\rm cut}
   -\mathcal A_{zu}^{\rm cut}
       (\mathcal A_{uu}^{\rm cut})^{-1}\mathcal A_{uz}^{\rm cut}.
\end{split}
\tag{9}
\]
The second line is the full Schur complement. It includes the
terminal-only action and every mixed block. No terminal eigenmode is
removed, and no inverse of the terminal Schur complement is assumed.

For three terminal vectors, the third derivative is exactly
\[
\begin{split}
 D^3\mathcal A_*^{\rm cut}(z)[z_1,z_2,z_3]
 =D^3\mathcal A^{\rm cut}(u_*^{\rm cut}(z);z)
 [&(Du_*^{\rm cut}z_1,z_1),\,
   (Du_*^{\rm cut}z_2,z_2),\,
   (Du_*^{\rm cut}z_3,z_3)].
\end{split}
\tag{10}
\]
Here \(z_1,z_2,z_3\) are independent variations of the complete terminal
field. To verify the absence of any omitted second derivative of
\(u_*^{\rm cut}\), differentiate the stationarity equation once in a
terminal direction. For every intermediate vector \(v\), it gives
\[
 D^2\mathcal A^{\rm cut}
       [(v,0),(Du_*^{\rm cut}z_i,z_i)]=0.
 \tag{11}
\]
Every chain-rule term containing \(D^2u_*^{\rm cut}\) has exactly
this form. The remaining term containing \(D^3u_*^{\rm cut}\) is
multiplied by \(\mathcal A_u^{\rm cut}=0\). Thus (10) retains the
complete third derivative without replacing the stationary field by
its linear part.

## 3. Cubic remainder with its complete terminal energy

The input bounds the absolute third-derivative sum with one fixed
coordinate index by \(M_3\). Its symmetry consequently implies, for
every real full-coordinate vector \(v\),
\[
 |D^3\mathcal A^{\rm cut}[v,v,v]|
 \le M_3\|v\|_\infty\|v\|_2^2.
 \tag{12}
\]
For a direct proof, bound a summand by
\(|v_i v_j v_l|\le\|v\|_\infty(v_i^2+v_j^2)/2\).
The two resulting sums use the fixed-index bound in the first and
second slots respectively; both equal at most
\(M_3\|v\|_\infty\|v\|_2^2\) before their common factor one half.

Equations (8) and (10) bound the full lifted variation by
\(1+(4/3)G_LM_2\) in both its maximum and Euclidean norms.
Taylor's integral identity on the real segment from zero to \(z\)
then proves
\[
\boxed{\begin{split}
 &\left|\mathcal A_*^{\rm cut}(z)-\mathcal A_*^{\rm cut}(0)
    -\frac12 z^TD^2\mathcal A_*^{\rm cut}(0)z\right|\\
 &\qquad\le
 \frac{M_3}{6}\left(1+\frac43G_LM_2\right)^3
                 \|z\|_\infty\|z\|_2^2,
 \qquad \|z\|_\infty\le r_L.
\end{split}}
\tag{13}
\]
The complete quadratic expression is the one in (9) at zero.
The constant and first derivative in (2) have their literal values;
the field-independent physical kernel prefactors remain outside (5).

Write the physical terminal fluctuation as \(z=g_{\max}Z\), with all
components of \(Z\) retained. Dividing (13) by \(g_{\max}^2\) gives
\[
\boxed{\begin{split}
 &\frac{\left|\mathcal A_*^{\rm cut}(g_{\max}Z)
       -\mathcal A_*^{\rm cut}(0)
       -\frac{g_{\max}^2}{2}Z^TD^2\mathcal A_*^{\rm cut}(0)Z\right|}
       {g_{\max}^2}\\
 &\qquad\le
 \frac{g_{\max}M_3}{6}\left(1+\frac43G_LM_2\right)^3
                       \|Z\|_\infty\|Z\|_2^2 .
\end{split}}
\tag{14}
\]
This is a genuine coupling factor with bounded width ratio \(R\).
The energy \(\|Z\|_2^2\) is extensive for an extensive fluctuation;
it has not been replaced by a volume-independent cubic maximum norm.
The Hessian in (14) keeps its exact coupling dependence.

## 4. Complete coefficient composition with explicit locality

The statement in this section is stronger than a bound on real values.
It controls the sum of absolute values of all Taylor coefficients.
We specify its support convention before using the norm.

Freeze the complete cut, the chosen flat background and its arbitrary
compatible holonomies. Retain the original atom support labels on the
periodic terminal-cell geometry. In a composed series keep the entire
support of every original vertex. A use of a full flat inverse matrix
entry carries its two cell endpoints and a chosen shortest cell path
between them. Take the union of these labels under composition. Every
coefficient is the full entry of the original inverse; no entry,
periodic image or winding contribution is deleted. This convention
records geometric propagation in the fixed chart. It does not turn
the frozen inverse into a finite-support function of varying reference
or holonomy parameters.

For a series anchored at coordinate \(\xi\), let \(Y\) be one such
support label containing its anchor cell, and let \(\nu\) list the
nonnegative powers of all terminal variables in one monomial. Define
its anchored coefficient norm by
\[
 \|F_\xi\|_{\theta/2,r}
   =\sum_{Y,\nu}e^{(\theta/2)\operatorname{diam}_1Y}
                  |F_{\xi;Y,\nu}|r^{|\nu|}.
 \tag{15}
\]
All original labels and repeated monomials can be kept separately.
Combining equal monomials only decreases the bound.

If a vertex has support \(Y\), and a substituted coefficient with
support \(Y_i\) is attached to an input coordinate in \(Y\), then
\[
 \operatorname{diam}_1(Y\cup Y_1\cup\cdots\cup Y_q)
 \le\operatorname{diam}_1Y+
                  \sum_{i=1}^{q}\operatorname{diam}_1Y_i.
 \tag{16}
\]
Indeed a path between two points in the union can pass through their
two attachment points in \(Y\). This proves submultiplicativity of
the coefficient weights under the full composition. It also proves
that the original weighted atom budgets apply to substituted series,
because \(\theta/2\le a\).

The original complete inverse has the pointwise bound in input
equation (22). Therefore its absolute weighted row sum at exponent
\(\theta/2\) is bounded by the following explicit constant:
\[
 G_L^{\rm loc}
 =\frac{2d_k}{h_L}
   \left(\frac{1+e^{-\theta/2}}{1-e^{-\theta/2}}\right)^4.
 \tag{17}
\]
The chosen inverse path has diameter equal to the distance of its
endpoints. Summing over all \(d_k\) intermediate components per cell
proves (17). Periodic quotient sums are bounded by the complete
four-dimensional lattice sum displayed there.

Choose the smaller, explicit coefficient radii
\[
\begin{split}
 \rho_L^{\rm loc}
   &=\min\{\rho_L/2,1/(4G_L^{\rm loc}M_3)\},\\
 r_L^{\rm loc}
   &=\min\{r_L/2,
          \rho_L^{\rm loc}/[4(1+G_L^{\rm loc}M_2)]\}.
\end{split}
\tag{18}
\]
We now prove, rather than assume, a bound for the full composed
stationary field. Expand its intermediate gradient at zero as
\[
 \mathcal A_u^{\rm cut}(u,z)
 =H_0^{\rm cut}u+\mathcal A_{uz}^{\rm cut}(0,0)z
    +\bigl[\mathcal A_u^{\rm cut}(u,z)\bigr]_{\ge2}.
 \tag{19}
\]
The bracket denotes its entire series of degrees two and higher;
this notation removes no coefficient from the action or its equation.
All terms in (19) are retained in the following fixed-point map:
\[
 u\longmapsto
 -(H_0^{\rm cut})^{-1}\mathcal A_{uz}^{\rm cut}(0,0)z
 -(H_0^{\rm cut})^{-1}
                  \bigl[\mathcal A_u^{\rm cut}(u,z)\bigr]_{\ge2}.
 \tag{20}
\]
Use the supremum of (15) over its intermediate-coordinate anchors.
On the closed coefficient ball of radius \(\rho_L^{\rm loc}\),
with \(r\le r_L^{\rm loc}\), the full nonlinear gradient in (19)
has coefficient norm at most \(M_3(\rho_L^{\rm loc})^2/2\).
Its Lipschitz constant in the intermediate series is at most
\(M_3\rho_L^{\rm loc}\). These are the Taylor integral bounds
from the input's absolute third-derivative coefficients: (16) permits
each original factor to be replaced by its complete coefficient norm.
The product-space norm of the combined argument \((u,z)\) is the
maximum of the intermediate-series norm and the terminal-coordinate
radius, not their sum. Each individual input factor therefore has
norm at most \(\rho_L^{\rm loc}\). The third-derivative bound already
sums every ordered derivative index, including all mixed terms, so
no additional factor from \((\rho_L^{\rm loc}+r)^2\) is required.
They concern the sum of absolute coefficients, not merely a supremum
of the analytic function.

Consequently (20) has Lipschitz constant at most one quarter and maps
the ball into the ball of radius \(3\rho_L^{\rm loc}/8\): its
linear term is at most \(G_L^{\rm loc}M_2r\le\rho_L^{\rm loc}/4\),
and its nonlinear term is at most \(\rho_L^{\rm loc}/8\).
The complete weighted coefficient space is an absolute summation
space, hence complete. The coefficient contraction proves
\[
 \boxed{
 \sup_\xi\|(u_*^{\rm cut})_\xi\|_{\theta/2,r}
 \le\frac43G_L^{\rm loc}M_2r,
 \qquad 0<r\le r_L^{\rm loc}.}
 \tag{21}
\]
For its displayed bound use the value of (20) at zero, bounded by
\(G_L^{\rm loc}M_2r\) using the full mixed Hessian, and sum the
contraction series. Evaluation of this convergent coefficient series
solves the original stationary equation inside the input's uniqueness
ball. It is therefore the actual \(u_*^{\rm cut}\), with every
degree retained.

## 5. Rooted terminal action and its entire cubic-and-higher part

The exact first identity in (9), together with (16) and (21), gives
for each terminal-coordinate anchor
\[
 \|[\mathcal A_z^{\rm cut}(u_*^{\rm cut}(z),z)]_\xi
                                                \|_{\theta/2,r}
 \le M_2\left(1+\frac43G_L^{\rm loc}M_2\right)r.
 \tag{22}
\]
The identity
\[
 \mathcal A_*^{\rm cut}(z)
  =\sum_{\xi\ {\rm terminal}}
       z_\xi\int_0^1
       [\mathcal A_z^{\rm cut}(u_*^{\rm cut}(tz),tz)]_\xi\,dt
 \tag{23}
\]
retains the whole action; its constant is zero by (2).
It produces a decomposition anchored at terminal coordinates, keeping
the labels described before (15). Since each gradient term starts at
degree one, its integration factor is at most one half. The anchored
coefficient sum of each summand in (23) is at most
\[
 \frac{M_2}{2}
    \left(1+\frac43G_L^{\rm loc}M_2\right)r^2.
 \tag{24}
\]

Define the rooted norm of this decomposition by summing the absolute
coefficients of every summand whose complete label contains a fixed
terminal cell, with weight \(e^{(\theta/4)\operatorname{diam}_1Y}\),
and then taking the supremum over that cell. Denote it by
\(\|\,\cdot\,\|_{{\rm root},\theta/4,r}\).
This includes roots inside an original vertex or a propagation path,
even when that root is not an external monomial coordinate.

If \(X\in Y\) and \(\xi\) is its anchor, then
\[
 e^{(\theta/4)\operatorname{diam}_1Y}
 \le e^{(\theta/2)\operatorname{diam}_1Y}
          e^{-(\theta/4)\operatorname{dist}(X,X_\xi)}.
 \tag{25}
\]
There are twelve terminal anchors per cell. Summing (24) with (25)
therefore proves the complete rooted coefficient bound
\[
 \boxed{
 \|\mathcal A_*^{\rm cut}\|_{{\rm root},\theta/4,r}
 \le
 6\left(\frac{1+e^{-\theta/4}}{1-e^{-\theta/4}}\right)^4
 M_2\left(1+\frac43G_L^{\rm loc}M_2\right)r^2,
 \quad 0<r\le r_L^{\rm loc}.}
 \tag{26}
\]
The anchor sum is a full four-dimensional geometric sum, not a number
of cells. This is the step that prevents a volume loss in converting
the anchored composition bound into a rooted support bound.

Subtract the exact full quadratic action in (9) at zero, and keep
every remaining degree. For \(0<t\le r_L^{\rm loc}\), each retained
degree is at least three, so its coefficient weight at \(t\) is at
most \((t/r_L^{\rm loc})^3\) times its weight at
\(r_L^{\rm loc}\). Equation (26) gives
\[
\boxed{\begin{split}
 &\left\|\mathcal A_*^{\rm cut}(z)
       -\frac12z^TD^2\mathcal A_*^{\rm cut}(0)z
        \right\|_{{\rm root},\theta/4,t}\\
 &\quad\le
 \frac{6t^3}{r_L^{\rm loc}}
 \left(\frac{1+e^{-\theta/4}}{1-e^{-\theta/4}}\right)^4
 M_2\left(1+\frac43G_L^{\rm loc}M_2\right).
\end{split}}
\tag{27}
\]
The subtraction is an exact decomposition into a complete quadratic
reference and an entire higher-degree interaction. Its coefficients
are not discarded.

For a positive radius \(H\) of the complete fluctuation variable
\(Z\), suppose \(g_{\max}H\le r_L^{\rm loc}\). Substitution in
the coefficient series and division by the actual coupling square
give
\[
\boxed{\begin{split}
 &\left\|
 \frac{\mathcal A_*^{\rm cut}(g_{\max}Z)}{g_{\max}^2}
      -\frac12Z^TD^2\mathcal A_*^{\rm cut}(0)Z
      \right\|_{{\rm root},\theta/4,H}\\
 &\quad\le
 \frac{6g_{\max}H^3}{r_L^{\rm loc}}
 \left(\frac{1+e^{-\theta/4}}{1-e^{-\theta/4}}\right)^4
 M_2\left(1+\frac43G_L^{\rm loc}M_2\right).
\end{split}}
\tag{28}
\]
Every quantity in the right side is explicit and independent of a
common rescaling of the widths, apart from the displayed factor
\(g_{\max}\). The constants depend on the fixed group length and
bounded width ratio. They are uniform in volume, initial canonical
depth, cut geometry and the admitted flat holonomies.

For example, for a specified positive target norm \(\varepsilon\),
both the chart condition and the bound by \(\varepsilon\) follow
from the explicit condition
\[
 g_{\max}\le\min\left\{
 \frac{r_L^{\rm loc}}H,
 \frac{\varepsilon r_L^{\rm loc}}
 {6H^3M_2(1+\frac43G_L^{\rm loc}M_2)
  [(1+e^{-\theta/4})/(1-e^{-\theta/4})]^4}
 \right\}.
 \tag{29}
\]
This establishes smallness of the true classical higher-degree
interaction in the specified chart norm. Identification with a full
incoming physical compact/source norm is a further theorem.
Identification of the exact Schur complement with the prescribed
next scalar reference, including its retained relevant and marginal
coefficients, is also part of the remaining next-input verification.

## 6. Common-center cut value, force and nonlinear correction

The preceding subtraction must not erase the cut scalar value or the
cut force at the uncut stationary center. Let \(z\) be real in the
domain (18), put \(u_*=u_*(z)\), and evaluate
\[
 f=\mathcal A_u^{\rm cut}(u_*;z),\qquad
 H^{\rm cut}=\mathcal A_{uu}^{\rm cut}(u_*;z).
 \tag{30}
\]
These are precisely the common-center quantities in input equations
(29)–(31). Let \(w=u_*^{\rm cut}(z)-u_*(z)\) be the complete
intermediate displacement. Taylor's exact third-order remainder at
this common center is
\[
 \mathcal R^{\rm cut}(w;z)
 =\frac12\int_0^1(1-t)^2
       D_u^3\mathcal A^{\rm cut}(u_*+tw;z)[w,w,w]\,dt,
 \qquad
 |\mathcal R^{\rm cut}(w;z)|
 \le\frac{M_3}{6}\|w\|_\infty\|w\|_2^2.
 \tag{31}
\]
The entire segment is inside the real chart because both stationary
fields are in its smaller coefficient ball. Completing the quadratic
square algebraically, while keeping (31), yields
\[
\boxed{\begin{split}
 \mathcal A_*(z)-\mathcal A_*^{\rm cut}(z)
 ={}&[\mathcal A-\mathcal A^{\rm cut}](u_*;z)
        +\frac12 f^T(H^{\rm cut})^{-1}f\\
    &-\frac12[\,w+(H^{\rm cut})^{-1}f\,]^T
       H^{\rm cut}[\,w+(H^{\rm cut})^{-1}f\,]
       -\mathcal R^{\rm cut}(w;z).
\end{split}}
\tag{32}
\]
This identity retains the deleted scalar value, linear-force gain,
nonlinear displacement correction and entire cubic remainder.

The mean intermediate Hessian on the segment is at least
\(\lambda_L I\). The same inverse argument as (7) applies to its
average, so
\[
 \|w\|_2\le\lambda_L^{-1}\|f\|_2,
 \qquad
 \|w\|_\infty\le\frac43G_L\|f\|_\infty.
 \tag{33}
\]
The gradient remainder in the stationary equation also proves
\[
 \|w+(H^{\rm cut})^{-1}f\|_2
 \le\frac{M_3}{2\lambda_L}
                   \|w\|_\infty\|w\|_2.
 \tag{34}
\]
Combining (31), (32), (34) and the upper bound in (4) gives the
explicit total correction to the scalar value plus quadratic force:
\[
\begin{split}
 &\left|\mathcal A_*(z)-\mathcal A_*^{\rm cut}(z)
       -[\mathcal A-\mathcal A^{\rm cut}](u_*;z)
       -\frac12f^T(H^{\rm cut})^{-1}f\right|\\
 &\qquad\le
 \left[\frac{M_3}{6}
   +\frac{\Lambda_LM_3^2}{8\lambda_L^2}\|w\|_\infty\right]
                           \|w\|_\infty\|w\|_2^2.
\end{split}
\tag{35}
\]
If \(J\) is the full deleted-atom footprint, the force is supported
there and retains the input bound
\(\|f\|_2^2\le d_k|J|M_2^2\rho_L^2\).
The displacement need not be supported there. Thus (33) charges the
actual footprint without replacing the inverse response by a finite
support. For unlocalized long atoms \(J\) may be the whole volume.

For the exact complete quadratic integrals at the same center, the
input identity still reads
\[
 \frac{\displaystyle\int
 e^{-[\mathcal A^{\rm cut}(u_*;z)+f^Tv+
                      v^TH^{\rm cut}v/2]/g_{\max}^2}\,dv}
 {\displaystyle\int
 e^{-[\mathcal A(u_*;z)+v^THv/2]/g_{\max}^2}\,dv}
 =\left(\frac{\det H}{\det H^{\rm cut}}\right)^{1/2}
   \exp\!\left[
   \frac{\mathcal A-\mathcal A^{\rm cut}
         +f^T(H^{\rm cut})^{-1}f/2}{g_{\max}^2}\right].
 \tag{36}
\]
All determinants and scalar entries in (36) are at \(u_*\), not
at two different stationary fields. Their finite-rank comparison
remains exactly the common-center input theorem. Equations (32) and
(35) state the additional terms required when actual stationary
values are compared.

## 7. Scientific scope and verification

Equations (13)–(14) bound the complete real terminal energy.
Equations (15)–(29) prove an all-degree rooted composition theorem in
the stated fixed-chart coefficient norm. Equations (32)–(36) preserve
the cut scalar and force costs during recentering. The constants are
uniform in volume and initial canonical depth at fixed \(k\) and
bounded \(R\). None is asserted uniform in an unbounded group length.

The original scalar reference and every normalized kernel are the
ones in the input. Its allowed chart is a neighborhood of a chosen
flat link field, including non-Abelian curved variations. It is not
identified with the whole small-plaquette domain. The local stationary
action is not identified with the global compact minimum or with the
full integrated logarithm. Haar Jacobians, determinant factors,
higher Majorana interactions, physical source contacts, rough histories
and the signed physical normalization remain in the exact problem.

In particular (28) settles a coupling-small **classical scalar**
remainder in its explicit norm. It does not establish membership of
every actual interacting output in the next physical input class,
renormalized soft-mass tuning, or a common continuum hierarchy.

The accompanying finite verifier is a separate exact rational check
of the Schur complement, stationary chain rule and common-center
nonlinear cut accounting on a full compact SU(2) scalar example.
Its elementary example is not substituted for the 81-path grouped
reference in the analytic proof above.

The exact command executed successfully was

```sh
python3 -I -B n1/research/stage41_ward_20261124/scalar/verify_stationary_action.py
```

[verify_stationary_action.py](verify_stationary_action.py) uses only
Python's standard library and exact rational arithmetic. Its complete
output is [stationary_action_certificate.json](stationary_action_certificate.json).
It keeps four full SU(2) intermediate links and four full SU(2) terminal
links, with all three Pauli coordinates on each. The scalar example
has positive on-site atoms, complete intermediate-to-terminal distance
atoms and a full non-Abelian plaquette atom. Three different whole
plaquette cut coefficients and three terminal directions give nine
complete stationary calculations. All 648 intermediate stationarity
coefficients through degree five vanish exactly.

The exact action coefficients are checked through degree six. For the
first uncut example, the quadratic and cubic stationary coefficients
are respectively
\[
 \frac{29278}{46389},\qquad -\frac{286208}{6540849}.
 \tag{37}
\]
Replacing its entire stationary field by only its linear part changes
the quartic coefficient by the strictly positive amount
\[
 \frac{154946432}{19367453889}.
 \tag{38}
\]
This tests both the exact third-derivative cancellation and why it
does not authorize removal of the nonlinear stationary field.

Six complete common-center comparisons retain all 144 entries of
each intermediate Hessian. In the first half-cut comparison, the
deleted scalar and completed-force quadratic coefficients are
\[
 \frac{3740}{108241},\qquad \frac{1496}{108241},
 \tag{39}
\]
and the nonlinear completed-square correction in (32) has the nonzero
degree-six coefficient
\[
 \frac{119355926008}{262044072049906125}.
 \tag{40}
\]
Every term of (32) agrees through degree six. The verifier also checks
24 rational periodic geometric sums used in the anchor counting.
These finite checks are distinct from the all-volume coefficient
argument (15)–(29), and they do not certify physical source closure.
