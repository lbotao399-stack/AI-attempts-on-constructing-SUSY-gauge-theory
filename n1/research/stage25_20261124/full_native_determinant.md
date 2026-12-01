# The complete native fine-fermion determinant in a local coefficient norm

**24 November 2026. Analytic lemma with the dependencies listed below.**

This result treats the gapped fine-fermion factor of the actual native
regulator, including the first four link-Taylor degrees and the nonlinear
dependence of the covariant average. It uses the existing proper-time
subtraction, with no additional subtraction. Its output is suitable for a
local coefficient norm. It is not an integration theorem for the gauge
variables or for the ungapped site Pfaffian.

The source revision is
`f554a6aee0f0eb2e94b859e9d5c4d917a316ff73`. The main analytic inputs are
[the native uniform gap and heat prescription](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f554a6aee0f0eb2e94b859e9d5c4d917a316ff73/n1/fermion_refinement.md),
[local gapped heat comparison, Section 2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f554a6aee0f0eb2e94b859e9d5c4d917a316ff73/n1/local_sector_comparison.md),
and [the separated second-link response](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f554a6aee0f0eb2e94b859e9d5c4d917a316ff73/n1/gluino_gauge_response.md).

## 1. Fixed input, moving links and the constants

Work in gauge-lattice units, on any periodic four-dimensional lattice
whose periods are at least one. The native operator on full adjoint
spinors is

$$
L[U]=\not D[U]+2B[U]^\dagger B[U].                       \tag{1}
$$

Choose the fundamental plaquette threshold strictly inside the
reconstruction domain and small enough for the proved uniform bound
$\|L[U]^{-1}\|\le M$, with $M\ge1$. The gap input applies
to every admissible real background, not merely to the vacuum.
Keep the physical admissibility threshold $\delta$ from the
source construction fixed. Choose $\delta_+>\delta$ only inside
the larger **reconstruction** domain. No separate global gap theorem
is assumed on that larger domain. The inverse and heat gaps for the
nearby operators are derived by the bounded-perturbation argument
below around each original real background. This is an analytic
margin around the given integration domain, not a replacement or
shrinking of its measure.

In a local link chart, vary each original link by
$U_e(x)=\exp(x_e)U_e$, where $x_e$ is in its three-dimensional
Lie algebra. Use the native local bundle identification with the
unvaried background. The same prescription applies to the averaging
rows and their site fibers. It fixes the principal Dirac symbol, and
does not identify different topological components.

Every derivative below is an ordinary **commuting coordinate
derivative in this exponential link chart**. At a repeated link it
is not an ordered product of left-invariant Lie derivatives. This is
the derivative needed for the exact multivariable Taylor formula.
The chart's nonlinear dependence on the link matrices is retained.

The following constants are supplied by the local reconstruction:

- A complex chart radius $\rho_{\rm rec}>0$, uniform in the
  background and number of sites.
- A constant $c_{\rm op}$ bounding the changes of both $L$
  and the continued adjoint by
  $c_{\rm op}\sup_e\|x_e\|$.
- Bounds for all fixed finite numbers of spatial derivatives of local
  connection coefficients and smoothing kernels, in unit-radius bundle
  frames; and bounds for their link derivatives. Only finitely many
  spatial orders, through the heat remainder and local Sobolev estimates
  below, are required.
- A fixed support radius for a one-link variation and a constant $w$
  bounding its operator norm. Mixed derivatives of the local operator
  vanish when the links have no common reconstruction neighborhood.

These are ordinary coefficient and kernel bounds, not hypotheses about
the determinant. Their uniformity follows from the actual reconstruction:
bounded path lengths, bounded neighborhood size and overlap, a fixed
margin for the contour and inverse-square-root operations, and fixed
smooth spatial weights. Each local matrix operation is real analytic
in finitely many link entries. On the closure of an inner admissibility
domain its complex neighborhood can be chosen uniformly. The continued
polar normalization and local bundle comparison have the same property.
Bounded overlap converts local coefficient and kernel bounds to the
stated operator-norm bound, independently of volume.
[Craig, Appendix A, formulas (144)--(152)](https://arxiv.org/html/2610.09093v1#A1)
give the short transporter normalization, the fixed contour and the
normalized local frames used here. The spatial bump functions are
held fixed; no spatial analyticity of those functions is asserted or
needed.

Fix once

$$
0<\rho\le
\min\left\{\frac{\rho_{\rm rec}}4,
                 \frac1{16Mc_{\rm op}},
                 \frac{\delta_+-\delta}{8}\right\}.     \tag{2}
$$

All complex bounds are required on the larger radius $2\rho$.
Real chart centers and the real interpolation segments below are
restricted to radius $\rho/2$; the Cauchy discs of total radius
$\rho$ therefore retain a fixed margin. Reduce $\rho$ further
if necessary so both continued averaging
maps have norm at most two and the absolute row and column kernel
bounds of their product are at most four. This follows from their
unitary-real bounds and the same local analyticity.
For real parameters of supremum norm at most $2\rho$, the
change of a plaquette product has norm at most $8\rho$, by
telescoping its four unitary links and
$\|e^{x_e}-1\|\le\|x_e\|$. Equation (2) thus keeps all
these real operators in the larger reconstruction domain, uniformly
over every base background in the original domain. Their gap follows
from (4), not from an assumption about that larger domain. A Taylor
interpolation can use this analytic extension without changing any
physical integration domain.

Throughout, a mixed derivative is evaluated on link directions of norm
at most one. When $n$ parameter directions occur at one link, use
complex radii $\rho/n$ for each parameter; their sum stays in (2).
Thus repeated links and coincident insertions are included.

## 2. Holomorphic proper-time functional and its local comparison

For complex chart parameters $z$, write the continued squared
operator as

$$
K(z)=L(\bar z)^\dagger L(z).                             \tag{3}
$$

The notation means analytic continuation of the real adjoint family;
it is holomorphic in $z$. It is not the positive operator
$L(z)^\dagger L(z)$ at complex $z$. At real parameters the
two coincide.

Let $L_0=L(0)$. Each bounded difference in (3) has norm at most
$1/(8M)$. For a spinor in the form domain, direct expansion gives

$$
\begin{split}
\left|\langle u,[K(z)-L_0^\dagger L_0]u\rangle\right|
&\le\left(\frac14+\frac1{64}\right)\|L_0u\|^2,\\
\operatorname{Re}\langle u,K(z)u\rangle
&\ge\frac{47}{64}\|L_0u\|^2
 \ge\frac1{2M^2}\|u\|^2 .                              \tag{4}
\end{split}
$$

The strongly elliptic closed form therefore defines a uniformly
sectorial operator, and its heat semigroup obeys
$\|e^{-tK(z)}\|\le e^{-t/(2M^2)}$. The same estimate holds
for the adjoint semigroup. This is the replacement for self-adjoint
positivity in the small complex chart.

The smoothing part of (1) changes none of the three divergent heat
coefficients. In the normalization already used in the repository they
are

$$
a_0=\frac{12V}{(4\pi)^2},\qquad a_2=0,\qquad
a_4(z)=-\frac{2}{3(4\pi)^2}
  \int\operatorname{tr}_{\rm ad}
  [\Omega_{\mu\nu}(z)\Omega^{\mu\nu}(z)]\,\mathrm d^4y.
                                                               \tag{5}
$$

Here $V$ is the number of gauge cells, and $\Omega$ is the
reconstructed adjoint curvature. Define

$$
\begin{split}
\mathcal F(z)={}&-\frac14\int_0^1
 [\operatorname{Tr}e^{-tK(z)}-a_0t^{-2}-a_4(z)]\,
 \frac{\mathrm dt}{t}\\
&-\frac14\int_1^\infty\operatorname{Tr}e^{-tK(z)}
 \frac{\mathrm dt}{t}.
                                                               \tag{6}
\end{split}
$$

At real parameters this is exactly $\log\mathcal W(L[U(z)])$.
It is holomorphic on the chosen polydiscs by the estimates below.

### Local comparison lemma

If only $r$ original links change, there are constants $A,B$,
independent of their positions, the total volume, and $z$ in (2),
such that

$$
\begin{aligned}
|\operatorname{Tr}e^{-tK(z)}-\operatorname{Tr}e^{-tK(0)}
       -a_4(z)+a_4(0)|&\le Ar t,
                       &&0<t\le1,\\
|\operatorname{Tr}e^{-tK(z)}-\operatorname{Tr}e^{-tK(0)}|
&\le Br(1+t)e^{-\kappa t/2},
                       &&t\ge1,\qquad \kappa=\frac1{2M^2}.
                                                               \tag{7}
\end{aligned}
$$

Thus, with

$$
C_0=\frac A4+\frac{B}{\kappa}e^{-\kappa/2},
\qquad
|\mathcal F(z)-\mathcal F(0)|\le C_0r.                  \tag{8}
$$

The displayed $C_0$ follows from $(1+t)/t\le2$ for
$t\ge1$; no extensive absolute determinant bound is used.

**Proof of (7), including the complex extension.** The two local
coefficient systems coincide outside a fixed thickening of the changed
links. This region is covered by at most a fixed multiple of $r$
unit balls, with bounded overlap and uniformly bounded cutoff
derivatives. Its radius and all cover constants are fixed by the
reconstruction.

First omit the smoothing part of $K(z)$. The resulting differential
operator is $-\not D(z)^2$, with scalar positive principal symbol
and bounded complex lower coefficients. In each fixed bundle chart use
the ordinary Gaussian heat parametrix through coefficient two. Its
transport recursions and remainder estimates use absolute bounds on
these coefficients and finitely many derivatives. They do not require
the lower coefficients to be real. The residual is bounded by
$C t^2p_{ct}$, and the Volterra correction by its convolution with
the same Gaussian majorants gives a diagonal trace remainder $Ct$
and the bounds

$$
|H(t;x,y)|\le C p_{ct}(x,y),\qquad
|\nabla_xH(t;x,y)|\le Ct^{-1/2}p_{ct}(x,y),\quad0<t\le1.
                                                               \tag{9}
$$

Here $p_t$ is the scalar periodic heat kernel. All constants are
obtained from the fixed local coefficient bounds and a bounded-overlap
cover; the Gaussian convolution rule contains no volume factor.
Integrating the diagonal remainders in the thickened region costs
$Crt$.

Outside a further unit thickening, the local heat coefficients agree.
Duhamel's formula for the difference inserts a differential operator
of order at most one with coefficients supported in the changed
region. Apply (9) to its two adjacent kernels. If the exterior point
has distance $d\ge1$ from that region, the product of the two
Gaussians has the extra factor $e^{-d^2/(Ct)}$; the first-order
insertion contributes at most one integrable factor $s^{-1/2}$
or $(t-s)^{-1/2}$. Consequently its diagonal difference is bounded
by $Ct^{-2}e^{-d^2/(Ct)}$. Distance shells have total volume at
most $Cr(j+2)^4$ at distance between $j$ and $j+1$.
Their sum is bounded by $C'rt$ for $0<t\le1$. This proves
the short-time relative estimate for the differential part. In
particular no complex Brownian-transport assertion is needed.

Now write $K(z)=-\not D(z)^2+R(z)$. Explicitly, if the product
$B(\bar z)^\dagger B(z)$ is left written out, the additional
terms are its commutator with $2\not D(z)$ and four times its
square. They are smoothing kernels of fixed range. Their spatial
derivatives and maps from $L^2$ into every fixed Sobolev order are
uniformly bounded. A first-order differential operator against such a
kernel is again smoothing, by moving the derivative onto the kernel.

Interpolate linearly in this smoothing term. On the complex chart the
interpolating differential-plus-smoothing operators have uniformly
bounded-below real forms and uniformly elliptic graph norms. For
$0\le t\le1$, their heat semigroups have norm at most a fixed
constant. Applied to $R(z)$, they have uniform maps to every fixed
Sobolev order: commute elliptic graph powers through the semigroup
onto the smooth input kernel. A localized map into Sobolev order
$j>4$ has trace norm at most $C_jr$ times its operator norm,
by localization to fixed auxiliary tori and summation of the
four-dimensional Fourier inclusion singular values.

The relative trace argument in main's local heat comparison now works
verbatim with these bounded semigroup norms replacing contractions:
subtract the common exterior with a fixed cutoff, move that cutoff
through the heat operator by Duhamel, and put the resulting localized
first-order commutator on the adjacent smoothing factor. Every such
factor has trace norm bounded by $Cr$. The trace difference of
$R e^{-tK}$ is therefore bounded by $Cr$. Differentiation in
the smoothing interpolation gives $-t\operatorname{Tr}(R e^{-tK})$,
which adds at most $Crt$ and changes none of (5).

For completeness the complex long-time smoothing bound can be obtained
without a self-adjoint spectral argument. On the circle
$|\zeta-t|=t/4$, expansion (4) gives
$\operatorname{Re}\langle u,\zeta K(z)u\rangle
\ge31t\|L_0u\|^2/64$. The analytic semigroup and Cauchy's
formula in time therefore give

$$
\|K(z)^j e^{-tK(z)}\|
\le j!(4/t)^j e^{-31t/(64M^2)}
\le j!(4/t)^j e^{-\kappa t/2}.                          \tag{7a}
$$

Uniform elliptic graph estimates convert this to local Sobolev
smoothing. For $t\ge1$, use the full gapped operators and the same cutoff.
In each Duhamel integrand at least one time is at least $t/2$.
Put the localized first-order commutator or its adjoint on that factor.
Uniform elliptic regularity and the sectorial heat estimates from (4)
give arbitrarily high fixed local Sobolev smoothing. If the long time is
$s$, its factor has decay $e^{-\kappa s/2}$, while the short
factor has decay $e^{-\kappa(t-s)}$; their product is at most
$e^{-\kappa t/2}$. The local trace-norm estimate gives
$Cr e^{-\kappa t/2}$. The cutoff end terms have the same bound,
and integrating the Duhamel parameter gives the factor $1+t$.
This proves (7). The argument uses only the explicitly listed local
coefficient bounds, cover constants, smoothing bounds and the gap.

### Removal of the auxiliary heat cutoff at a differentiated vertex

Let $\mathcal F_h$ start the first integral in (6) at $h^2$.
Equation (7) gives the local holomorphic estimate

$$
|[\mathcal F_h(z)-\mathcal F_h(0)]
 -[\mathcal F(z)-\mathcal F(0)]|
\le\frac{Arh^2}{4}.                                    \tag{10}
$$

Cauchy's formula in $n$ unit directions, each of radius
$\rho/n$, therefore gives the coefficientwise bound

$$
|\partial_{e_1}\cdots\partial_{e_n}
       (\mathcal F_h-\mathcal F)|
\le\frac{An}{4}\left(\frac n\rho\right)^n h^2.
                                                               \tag{11}
$$

It is independent of total volume, includes repeated links, and needs
only the existing heat subtraction. The theorem below concerns the
fully renormalized limit $\mathcal F$; (11) is a coefficientwise
cutoff error, not a claimed rate in the spatially summed norm.

## 3. Exponential locality of every fixed low-order derivative

The complex inverse remains bounded by $2M$. Exponential
conjugation and the same local interior elliptic estimate used in the
separated-response proof give constants $H,\lambda>0$ and a
separation radius $R_*$, independent of volume and complex chart
parameters, such that

$$
\|\chi_e L(z)^{-1}\chi_f\|_{\rm HS}
\le H e^{-\lambda d(e,f)},\qquad d(e,f)>R_* .            \tag{12}
$$

The cutoffs cover the link-variation supports. A quantitative choice
of exponent is available: let $R$ bound the range of
$B^\dagger B$, enlarge it for the fixed cutoffs, and take
$\lambda=1/[128M(1+R)]$. The complex averaging bounds following
(2) make the conjugation change at most
$\lambda+8(e^{R\lambda}-1)$. Multiplication by $2M$
gives at most $1151/8128<1/2$, using
$e^x-1\le x/(1-x)$. The inverse after conjugation is therefore
bounded by $4M$. Away from its input support its Dirac equation
has a smooth averaging-kernel right-hand side. Interior regularity
gives three local square-integrable derivatives with a uniform
constant. The inclusion from Sobolev order three into $L^2$
on a fixed four-dimensional box is Hilbert--Schmidt, because
$\sum_{k\in\mathbb Z^4}(1+|k|^2)^{-3}<\infty$.
This proves (12), with $H$ equal to the product of those local
regularity, inclusion and conjugation constants. No mode restriction
is made in the physical operator.

When $d(e,f)>R_*$, the mixed local operator derivative and the
mixed derivative of the heat subtraction vanish. The existing exact
response formula is

$$
\partial_e\partial_f\mathcal F
=-\frac14\operatorname{Tr}
 \bigl[L^{-1}(\partial_eL)L^{-1}(\partial_fL)\bigr]
 -\frac14\operatorname{Tr}
 \bigl[(L^\dagger)^{-1}(\partial_eL^\dagger)
       (L^\dagger)^{-1}(\partial_fL^\dagger)\bigr].       \tag{13}
$$

At real parameters this is minus one half the real part of the first
trace. At complex parameters each adjoint means the continued
adjoint as in (3), so (13) is holomorphic. The real identity extends
to the complex polydisc by analyticity. Both traces are trace class
by (12). It follows that

$$
|\partial_e\partial_f\mathcal F(z)|
\le\frac{H^2w^2}{2}e^{-2\lambda d(e,f)}.                \tag{14}
$$

For $n\ge2$, choose a farthest pair among the $n$ derivative
links. If their distance exceeds $R_*$, apply Cauchy's formula
in the remaining $n-2$ parameters to (14). If not, apply it
directly to the local comparison (8). Let $\tau(e_1,\ldots,e_n)$
be the least total length of a tree joining these midpoints. Repeated
labels cause no difficulty. This length is at most $(n-1)$ times
the diameter. Hence

$$
\left|\partial_{e_1}\cdots\partial_{e_n}\mathcal F\right|
\le C_n\exp\left[-\frac{2\lambda}{n-1}
                       \tau(e_1,\ldots,e_n)\right],      \tag{15}
$$

where the following explicit dependence on the analytic inputs is
sufficient:

$$
C_1=\frac{C_0}{\rho},\qquad
C_n=\max\left\{
nC_0\left(\frac n\rho\right)^n e^{2\lambda R_*},\;
\frac{H^2w^2}{2}\left(\frac n\rho\right)^{n-2}
\right\},\quad n\ge2.                                 \tag{16}
$$

The constants $A,B,H,w,\rho$ are not assigned unsupported numerical
values. Equations (2), (4), (7), (8), (12) and (16) specify their
provenance and the quantitative dependence. Their independence of the
number of cells is proved above. In particular $A,B$ are obtained
from the local heat construction in Section 2, rather than assumed as
determinant derivative bounds.

## 4. A reusable rooted coefficient norm

For derivatives through order six set $\nu=\lambda/5$. All
six derivative orders in (15) have decay at least $e^{-2\nu\tau}$.
The sum of $e^{-\nu d(e,f)}$ over original-link midpoints is
bounded by

$$
D_\nu=\left(\frac{1+e^{-\nu/4}}{1-e^{-\nu/4}}\right)^4.
                                                               \tag{17}
$$

To see this, embed the midpoints in the half-integer lattice and use
the Euclidean norm bound by half the coordinate one-norm. Define
$A_1=C_1$ and, for $2\le n\le6$,

$$
A_n=C_n n^{n-2}D_\nu^{n-1}.                             \tag{18}
$$

Then

$$
\boxed{
\sup_{e_1}\sum_{e_2,\ldots,e_n}
e^{\nu\tau(e_1,\ldots,e_n)}
\|\partial_{e_1}\cdots\partial_{e_n}\mathcal F\|
\le A_n,
\quad1\le n\le6.}                                     \tag{19}
$$

Here the norm is the multilinear norm on unit link Lie-algebra
directions. For the proof, the exponential of minus the minimum tree
length is at most the sum of the corresponding exponentials over
all labeled trees. There are $n^{n-2}$ such trees. Root one at
$e_1$, then sum its leaves successively using (17). This gives
exactly (18). The estimate is a local coefficient norm, with no factor
of the total lattice volume.

## 5. The full fourth-degree Taylor part and a fifth-degree local remainder

Write $\mathcal F(x)$ for (6) in the fixed local link chart.
Take $x$ and $x+v$ in its inner domain and let
$h=\sup_e\|v_e\|$. Taylor's integral identity gives exactly

$$
\begin{split}
\mathcal F(x+v)-\mathcal F(x)
={}&\sum_{n=1}^{4}\frac1{n!}
 \sum_{e_1,\ldots,e_n}
 (\partial_{e_1}\cdots\partial_{e_n}\mathcal F)(x)
       [v_{e_1},\ldots,v_{e_n}]\\
&+\sum_e r_e(x;v),                                      \tag{20}\\
r_e(x;v)={}&\frac1{4!}\int_0^1(1-s)^4
 \sum_{e_2,\ldots,e_5}
 (\partial_e\partial_{e_2}\cdots\partial_{e_5}
       \mathcal F)(x+sv)
       [v_e,v_{e_2},\ldots,v_{e_5}]\,\mathrm ds.
                                                               \tag{21}
\end{split}
$$

The first four coefficients are defined by the differentiated version
of (6), including $\partial^n a_4$. They are finite in the
stated heat prescription and obey (19). The heat subtraction is the
single existing gauge-invariant curvature-squared functional. Its
dependence on original links is nonlinear and all of its derivatives
are retained.

Equations (19)--(21) imply

$$
\boxed{
\sup_e|r_e(x;v)|\le\frac{A_5}{120}h^5,
\qquad
\sup_e\sum_f e^{\nu d(e,f)}
          \|\partial_f r_e(x;v)\|
 \le\frac{A_6}{120}h^5.}                                \tag{22}
$$

For the second bound hold $v$ fixed in this chart and differentiate
(21). The sixth derivative is evaluated on the same native link
family. The tree spanning all its labels is at least $d(e,f)$,
so (19) controls the additional sum over $f$. The factor 120 is
$4!/(\int_0^1(1-s)^4\mathrm ds)=5!$.

Unlike an operator-degree-only truncation, (20) includes every
contribution from the nonlinear averaging map to the first four
**link** degrees and to the fifth-degree remainder. No omitted low
operator degree is silently dropped after substitution of $B[U]$.
The finite coefficients in (20) need not be point-supported local
counterterms: they are the quasilocal finite vertices of the gapped
factor. Their relevant and marginal extraction in a joint gauge
renormalization map is a further task.

## 6. Exact scope of the completed step

The output (19)--(22) completes a local coefficient estimate for the
**entire gapped native determinant**, with the existing normalization
and all original-link dependence. It can be paired with the exact
source-inclusive Gaussian block while keeping the massless coarse
Grassmann variables unevaluated. It does not divide by their
Pfaffian, and it does not assume their kinetic operator is invertible.

The theorem is uniform over real admissible backgrounds in the inner
domain. The finite changes in (20) must remain in a common controlled
chart. No path across topological components is asserted. To iterate
the actual physical gauge refinement one still needs the gauge
integration estimates, control of large fields, the resulting running
couplings and source interactions, and the near-zero coarse
fermion expectations. Those do not follow from this fine-factor
locality theorem.

## 7. Exact algebraic checks and what they test

`verify_full_native_determinant.py` retains the structural form
$L(s)=D(s)+2B(s)^T B(s)$ in finite rational examples, with a
nonlinear $B(s)$, skew Majorana matrix $CL(s)$, and zero modes
in the unblocked $D(s)$. The stabilized $L(0)$ is invertible.
A recursive Pfaffian polynomial gives the full logarithmic Taylor
coefficients independently of the trace-log expansion. Three models
agree at every degree from one through six: eighteen exact checks.

In every model the fifth link coefficient has a nonzero contribution
from operator degrees one through four. Keeping only the operator
degree-five trace therefore gives the wrong coefficient. A separate
curvature calculation gives the exact polynomial
$s^4+2s^5+s^6$ for the curvature-squared functional on a specified
nonlinear connection family. Its fifth coefficient tests why the
single heat counterterm must be differentiated as its full nonlinear
link functional. The program also checks $47/64$, $31/64$,
the conjugation bound and the Taylor factor $1/120$.

These finite checks establish neither uniform heat estimates nor a
continuum limit. They check the algebraic distinctions used in the
analytic theorem, whose proof is Sections 1--5.
