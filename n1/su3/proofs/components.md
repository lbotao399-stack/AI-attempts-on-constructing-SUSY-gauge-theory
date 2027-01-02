# The integrated expansion at fixed trial parameters

OpenAI Codex, 2027-01-01. Use the fine input (1) and multiplier
(3) of [startup](startup.md). The pure estimates are from
[local energy and windowed Gram §§1–5](../../research/overlap_november_uv_suppliers_20270102/local_energy_and_window_gram.md)
and [polymer regrouping and cluster bounds §§1–4](../../research/overlap_november_uv_suppliers_20270102/polymer_regrouping_and_cluster_bounds.md).
We adapt the
[integrand](../../research/overlap_adjoint_20261205/overlap_occupied_integrand_dec24.md)
and [component estimates](../../research/overlap_adjoint_20261205/overlap_occupied_components_dec24.md).
We use the local estimates leading to the Wilson step. The input
norm here is larger than the final regular norm in Theorem 7.1.

## 1. Bounds needed from one integral

Write $b=b_x$ and use the startup schedules, $A$ a prescribed
fixed output cover exponent and $p$ a member of a finite list
bounded by $C_{L,h,A}(1+b+S_y)^C$. Throughout,
$g^\epsilon p\to0$ for every fixed $\epsilon>0$. Take $n_s\ge
N_0 b$ for the finite list of hulls, including all margins.
Require
\[
 \|E\|_{\rm root}\le\eta\le16w(x),\quad\|K\|_{\rm hit}\le16w(x),
 \qquad y/2\le\Re\beta\le2y,\quad
 |\Im\beta|\le3y/(1+\log y)^{30},\quad |z|\le g.                     \tag{1}
\]
Here $\beta$ is the incoming gauge coefficient, $z$ the wave.
With the clipped base at $\beta$ outside, the regular connected
sum before the stationary subtractions has absolute hit $\le pg$.
The flagged output has hit $\le C_L e^{-c_L S_y^2}$, also after
the exclusion corrections. At $z=0$, the regular terms containing
$E$ except the isolated principal singleton cost $\le pg\eta$.
At $z=0,E=0$ the terms above the two local cumulant orders of
§5 cost $\le pg^3$. Regular bounds include the six derivatives
and slot moment of startup §1. They hold for holomorphic parameter
families on the interior, at the fixed side and fixed tests.

## 2. The measure and compulsory products

Select the disjoint incoming $K$ list on its **original**
supports. Retain the actual flag set on each and impose no
flags at all remaining sites by (11.1). Partition each physical
fine plaquette and predictor discrepancy by (10.10), using
the smooth small factor $\chi((r_p/(\delta_{\rm fine}t))^2)$
or $\chi((r(U_eQ_e^{-1})/(W_0t))^2)$ and its complement.
The plateau extends to 1 and the support ends at 4. Take
$\delta_{\rm fine}<1/2$ before $L$ and $W_0$ after $L$ as in
Lemma 10.3. Retain as seeds the two sorts of selected complements
and the actual output flags. Every assigned fine flag must see
a selected incident plaquette. Keep this incidence on deleting
defaults elsewhere. All nonunit predictor likelihoods are
confined to the one-$b$ halo on the intact sector, because the
other comparison patches are on the unique analytic branches
of stationary §1. Each likelihood retains its full patch and
reference tag. Use the two levels' actual cut rows of (10.9),
frozen links and affine squares of (10.15)–(10.17). The ratios
$t'/t$ and $b_y/b$ tend to one, and the real coupling in (1)
is within fixed comparability factors of $g$ as required in
[coupling bands §3](../../research/overlap_november_uv_suppliers_20270102/block_kernel_and_predictors.md). Use direction power two and order six. The unscaled
row data are exactly stationary §2.

Denote the affine system by $La+f$ in this paragraph, with $L$
the row matrix only here. Let $A_0=L^*L,\ j_0=L^*f$ with inactive
identity completion. Use the principal inverse columns on the
true midpoint windows of radius $b/20$ in output units in
(10.18), writing $\widetilde R$ for the zero-shift columns,
$C=(\widetilde R+\widetilde R^*)/2$, $\bar a=-\widetilde R^*j_0$.
These are principal compressions of the actual Gram including
boundary-crossing rows. Lemmas 10.5–10.6 give $c_L I\le C\le C_L I$,
exponential two-sided sums and an $O_L(e^{-c_L b})$ residual
$A_0 C-1$. The hypotheses here use the same active non-tree
positions, truncated stencils, protected frozen shell and actual
tags as the Wilson integral. The octet variables are inserted
**after** choosing the Gaussian. In particular there is no
fermion correction in this precision. Derivatives through six of
the mean, its linear residual and positive derivatives of $C$
cost respectively $C_Lt,C_L t e^{-c_L b},C_L t$ in the weighted
directions of (10.20).

Take $a=\bar a+gZ$ on the real chart with normalized complex
Gaussian covariance $y C/\beta$. The remaining affine exponent is
\[
 -\tfrac12\beta\|L\bar a+f\|^2-\beta g (A_0\bar a+j_0)^t Z
                +\tfrac12\beta g^2 Z^t(C^{-1}-A_0)Z .
\]
Let $j_H$ be the exponential Haar density, $s_\beta=(2\pi/\beta)^4
j_H(0)$, $Z_{\alpha\beta}$ the **one-bond** noise normalizer, and
$A^\flat$ the no-seed identity truncated Gram on the same tree.
Before the output scalar extraction the total prefactor is
\[
 e^{u+\log\lambda_0(1,1)} Z_{\alpha\beta}^{-4n_s^4}
    s_\beta^{(3L^4+1)n_s^4}(\det A^\flat)^{-1/2}.                  \tag{2}
\]
There are $4L^4-(L^4-1)$ non-tree links per cell and eight
Lie components per link. Changing trees shifts by root-fixed
gradients annihilated by the flat rows and has counting Jacobian
one by leaf elimination, so $\det A^\flat$ is tag independent.
For $a_0=\Re\beta$ the real noise normalizer is at least
$c_L a_0^{-4}$ and its unnormalized first price moment at most
$C_L a_0^{-5}$ by the eight-dimensional quadratic chart and
compact complement. The complex to real ratio differs from one
by at most $C_L|\Im\beta|/a_0$. Thus (2) has a consistent log
for large $y$. Keep inside the exponent $-|\mathcal F|\log s_\beta$
for frozen links $\mathcal F$, the Haar ratios at active links
and
\[
 -\tfrac12(\log\det A_0-\log\det A^\flat)
                         +\tfrac12\operatorname{Tr}\log(A_0 C).
\]
These terms follow by the exact Jacobian and determinant
factorization, also with no seeds. Use the paired local window
logarithms with common tree data and the ordered chains of
Proposition 10.7.

Join seeds by overlap of their $500b$ halos. In the distance
convention $H_j$ for the $jb$ halo retain all four compulsory
lists of [polymer regrouping §1](../../research/overlap_november_uv_suppliers_20270102/polymer_regrouping_and_cluster_bounds.md) once per physical label. These are the anchored
(10.9) differences after affine subtraction, mean squares and
paired local logarithms in $H_{200}$, frozen deficits and
$H_1$ likelihoods, both partition types and (11.1) through
$H_{300}$ including suppressed queries, and chart profiles and
regular Haar ratios through $H_{304}$. This contains every
prerequisite of (10.11) in $H_5$ of each underlying $20b$ seed
group, with identical fields and channel choices. All exterior
default deletions leave these factors intact. The $312b$ numerical
and additional $30b$ query bounds of [polymer regrouping §1](../../research/overlap_november_uv_suppliers_20270102/polymer_regrouping_and_cluster_bounds.md) leave room for every
fixed repair window after delay. Lemma 10.3 and Corollary 10.4
now give the product bound (11.5) with $m$ typed seeds,
$\exp(-c_L S_y^2m)$. Indeed the energy is at least $c_Lt^2m$
before multiplying by $\Re\beta$, the annular error per seed
is $C_L b^6|\beta|(t^3+t e^{-c_L b})=o(S_y^2)$ and the local
determinants, likelihoods and frozen deficits cost
$O_L((1+b)^4(1+\log y))$ per seed. The mean square is nonpositive
in real part. The same prerequisite intervals hold on derivatives
of partition profiles. This is one joint energy estimate for the
actual retained lists.

## 3. Additional factors and their supports

Assign all possible changes of repair §4 to the seed groups
including entire stencils and negative queries. The default
bounds put the other stencils strictly in the unchanged chart
after delay. Use the separated extensions of startup §3 and the
ordered rotations of changes §1. Each inspected group has one
priority law, including where a path meets other groups. Numerical
choices of endpoints of hybrid links are evaluations of a common
bounded function. They do not require a sum over orderings.
Use the scalar diagonal and graph first endpoint as roots in
startup (3). At zero wave subtract each flat scalar value, already
in (2). For an open matrix subtract its flat entry times one
common color path per lifted displacement and its spin character.
The combined free graph vanishes on the cover by bands §2 and
the stationary rows have curvature. Thus this subtraction sums
to zero. Grouping direct paths of products as in bands §3 keeps
their discrepancies individually zero at identity. The nonzero
wave difference costs $C_L|z|$ at a smaller rate by the uniform
analytic disk. Keep the exact masked compensation of startup §3.

Cut these extra kernels at connected length $c_L b$ after
including the argument paths. The long tail costs
$C_{L,h} e^{-c'_L b}$ by the length sums. For short terms use
one rectangular hull per root, bounded by $C b$ in output units
with $C$ fixed before $L$ by decreasing the cut constant.
Require the full $600b$ remoteness condition on the hull and
all tests. On failure the bounded term meets a compulsory
product. Assign it once by a local priority, including the full
query. There are at most $C_L(1+b)^4$ such roots per seed, so
their exponentials cost $e^{C_{L,h}(1+b)^4m}$. On success use
the profiled axial evaluation of (11.8) with external slots
rotated back along the actual axial paths. Keep hard protectors
where raw arguments are used. These insertions equal one on
the original broad charts. For the short germ the protected
logarithms are $O_L((1+b)^C t)$. Along their radial segments
and after extension by identity logs outside the rectangle the
two arrays still satisfy bands §3 and the clip is inactive.
This follows by a bounded number of group products per link
or straight segment at fixed $L$. The unscaled Taylor bounds
through eight cost $C_L(1+b)^C$ including all axial paths.
Each differentiated argument costs a polynomial times $t$
using (10.20) or the copied link at a held coordinate. Each
profile derivative costs the inverse chart radius paired with
a differentiated argument. Thus linear, quadratic and order
three Taylor remainder parts at zero wave cost $pg,pg^2,pg^3$
including the six derivatives. The wave difference costs
$p|z|$. This uses smooth Taylor remainder bounds only.

Expand $e^R$ with its exponential divisors. Use changes §3
on the entire list of incoming slots and comparison letters.
Make branch decisions on the full site tensors before estimating
the individual signed labels. For each remote $E$ use precisely
the linear split (11.6) into the smooth part multiplied by
$\chi_{\rm int}$ and the raw protected factor minus this part.
Extend the guard to the entire list of paths, sends and test
stencils, including every coordinate in the flag reads. Lemma
10.8 applies there with its strict plateau because $W_0$ is
chosen after $L$, $t'/t\to1$ and every input stencil in its
hypothesis is included. For old cover $\le L^{1/3}$ require
also the common hull of [polymer regrouping §2](../../research/overlap_november_uv_suppliers_20270102/polymer_regrouping_and_cluster_bounds.md). Use unions of neighborhoods on
long paths. A failed remoteness test retains the original
factor and meets a seed. The companion vanishes on the smaller
joint plateau, with its six derivatives. Keep $K$ only with
its original flags, which force incidence to a seed. No
incoming $K$ derivative is required.

For old cover $n$, input degree $d$ and added path length $D$
the projected cover is bounded by
\[
 C(1+n/L)+C d+C D/b.                                                \tag{3}
\]
Walk the doubled tree of old cover centers in projected units,
placing a new ball every $b$ steps and using a fixed padding
for smooth, query, comparison and covariance windows. Then
apply changes §3 to the attached paths and the empty path at
each slot. All fixed stencils fit after delay. Require $AC/L<1/2$.
The extra slot cost $e^{CA}$ still leaves $C_A L^{-3/2}<1/2$
on choosing $L,h$ in order. The path exponent pays $AC/b$.
Possible anchors of a hit lie within
$C_L((1+b)(1+n+d)+D)$, so use the spare exponents for their
count and any tail representative. Incoming hits therefore cost
$p\eta,p\|K\|$. For comparison generators use the factorial
sum in changes §2 with their stencils and paths at the very same
compulsory product. After placements, derivative losses of
fixed powers of $g^{-1}$ and cover costs the price is
\[
 \exp\{-c_L S_y^2m+
            C_{L,h,A}[(1+b)^C+1+\log y]m\}\le e^{-c'_L S_y^2m}.
\]
A distant hit on an attached path uses the spare length rate.
No change costs a second copy of the compulsory product.

## 4. One marginal on each connected component

For fixed frozen Haar values and tags the selected real
coordinates in $I$ have complex Gaussian marginal of covariance
$y C[I,I]/\beta$, by continuation from the real axis.
Its absolute density is
\[
 (|\beta|/\Re\beta)^{d_I/2}\, dN(0,y C[I,I]/\Re\beta),\qquad
 (|\beta|/\Re\beta)^{d_I/2}\le e^{9d_I/(1+\log y)^{60}}
\]
where $d_I$ counts real coordinates. The bound follows from
$\log(1+t^2)\le t^2$. It is applied once per joint marginal.
Since $d_I\le C_L(1+b)^4$ times total cover, this costs a
vanishing cover exponent, tending to one on bounded covers.
On disjoint enlarged supports the cross blocks vanish by the
midpoint windows and all Haar and tag restrictions are jointly
independent by the buffer in repair §1. Shared variables in
overlaps are integrated once.

For the selected linear and quadratic ratio exponents
$\phi_\gamma$ the envelopes $b_\gamma$ of (10.25) have
$\sum_{\rm hit}e^{A n_b}\sqrt{b_\gamma}\le
C_L(1+b+S_y)^C e^{-c_L b}$, including normalized derivatives.
The factors $\beta/y$ and fixed real covariance rescaling
change constants only. In (10.27) take each ordered label once.
Indeed $|e^{\phi_\gamma}-1|\le x_\gamma e^{C x_\gamma P_\gamma}$
for $x_\gamma=C_L\sqrt{b_\gamma}$ and $P_\gamma$ one plus
the sum of squared endpoint norms counting repetitions.
The total incident $x_\gamma$ is small at each coordinate, so
the Gaussian fourth moment costs at most $\prod C_L x_\gamma$
by diagonalization using $C[I,I]\le C_L I$ and the trace bound.
This argument allows coincident endpoints.

For a vanishing companion or default complement use the ordered
telescoping of one minus the product of narrower rare profiles
on the full guard list of [polymer regrouping §2](../../research/overlap_november_uv_suppliers_20270102/polymer_regrouping_and_cluster_bounds.md). Group by the first responsible
**physical** coordinate, retaining the separate $E$ weights and
bounded multiplicity of the background factors. At $q$ distinct
representatives simultaneous $\|Z_i\|\ge c_L S_y$ costs at most
$C_L^q e^{-c_L S_y^2 q}$ by exponential Markov on the restricted
covariance. Apply Hölder (12.5) with bounded factors in supremum,
the ratio product and event in fourth moments, and the remaining
density derivatives and Gaussian polynomials in second moment.
There is no product of marginal tail probabilities for repetitions.

For regular output put every possible hard non-tree argument
in $J_\Gamma$, including all predicates, repairs, incoming raw
and $K$ coefficients and the arguments of any comparison
selection or raw branch. Hold these physical links fixed also
where used by smooth factors. The chart protectors and one
slightly larger compact profile permit (12.6), replacing those
coordinates by Haar links with Jacobian
$g^{-8|J_\Gamma|}\prod_{e\in J_\Gamma}j_H(a_e)^{-1}$, with
$|J_\Gamma|$ counting links. Differentiate at fixed links, then
return to the original Gaussian positions at the evaluation
point. The velocity of $Z_e=(a_e-\bar a_e)/g$ has at worst
a polynomial cost by (10.20). The marginal inverse is uniformly
bounded, and log-density derivatives by (12.7) are polynomials
in the dimension, velocities, distance weights and $\|Z_I\|$,
since $\beta/y$ is bounded. The covariance derivatives are
controlled on every submatrix. Unheld smooth derivatives act on
the whole direction arrays. Hard decisions stay fixed. For
regular output the external repair is inactive at every required
read by including its window, otherwise keep only a flagged
value. Thus (12.9) applies with the additional weights of §3.
The joint polynomial cost occurs once per component, with at
most six differentiated factors, including the slot moment
by the cover diameter. This proves integrable domination also
at the fixed sharp tests.

## 5. Summation and grading

Include all geometry queries, including negative ones, before
forming intersections. A disjoint family reconstructs exactly
the selected components because a factor changing an eligibility,
recipient, suppression or grouping decision must hit the query.
The actual disjointness of the old $K$ list is retained as a
condition. Apply Lemma 11.1 with the even exterior coefficients
**after** forming the Wick pairings. The evaluation on the
single retained state follows the products. Disjoint even
components multiply, and the coefficient norm with $h$ per
slot is submultiplicative. Fixed position moments and density
polynomials are absorbed by spare cover and slot exponents.
The positive site sum is at most $pg$ including the pure
lists of §§11–12 (ratio and determinant tails use Proposition
10.7, short exponents the grades of §14, background complements
the preceding event bound). Apply the tree estimate of changes
§3, then the hard-core intersection logarithm (12.14) with its
tree majorant. Label factorials combine by the multinomial
formula, and repeated choices of a forbidden label only increase
the majorant. Both sums converge since $b^j pg\to0$ for all
fixed $j$. The same bounds applied to truncated arrays justify
the exact fixed-volume expansion and locally uniform convergence
in (1).

For fixed flagged components restore exclusions by the negative
of the regular logarithm clusters that meet their union. Expand
the correction exponential, joining all overlaps. Each new
component contains an original flagged one. Multiply the latter
by $e^{c_L S_y^2}$ before the tree sum, taking a smaller rate,
and remove the multiplier afterwards. This proves the flagged
bound. A finite sequence of mask moves $X\subset Y$ likewise
retains $(\mathbf1_{G_X}-\mathbf1_{G_Y})F$ on the original
chart. It meets a flag and the same argument works for any
enlarged hit beating fixed powers of $b^{-1}$ with the cover
reserves. Pass through unions for nonnested masks with agreement
on the overlap.

At $z=0$ rescale the $E$ weights by $\epsilon_*/\eta$ and the
other small weights by $\epsilon_*/g$ for a sufficiently small
inverse polynomial $\epsilon_*$ in $1+b+S_y$ at fixed $L,h$.
Omit absent families. Both tree sums still converge. Undoing
two factors gives $p g\eta$ except for an isolated principal
singleton, since $\eta\le16w(x)=o(g)$ and nonprincipal terms
meet a seed or tail group. For $E=z=0$ use the auxiliary grade
$\zeta$ of (14.1) in [bulk cumulants §3](../../research/overlap_november_uv_suppliers_20270102/inherited_contraction_and_cumulants.md) for the pure rows and the three
orders in §3. Keep one exponential per label, multiplying its
grade $j$ by $\zeta^j$. Multiply a component containing a seed,
tail, ratio, long kernel or other exception of (14.1) by
$\zeta^3$ once, with the exceptional exponential intact. The
bounds above converge on $|\zeta|\le\epsilon_*/g$ after decreasing
$\epsilon_*$ by a fixed polynomial. Cauchy on each label with
a slightly larger reserve gives $pg^3$ for orders at least three.
The remaining two terms of the **positive** logarithm are
\[
 \sum_\gamma\mathbb E(T_{1,\gamma}+T_{2,\gamma})
   +\tfrac12\sum_{\gamma,\gamma'}
                    \operatorname{Cov}(T_{1,\gamma},T_{1,\gamma'}). \tag{4}
\]
Here $T_j$ are signed exponent grades, with singleton masks and
union masks respectively, and expectation uses the same no-seed
marginal and tree tags. The covariance is bilinear. Repeated
labels have the exponential divisor and disjoint covariances
vanish. The remaining problem is to match (4), estimate the
principal singleton sharply and perform the two kinetic fits.
