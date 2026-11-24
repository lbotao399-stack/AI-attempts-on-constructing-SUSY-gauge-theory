# A uniform large-block contraction on every complete GOOD conditional family

**24 November 2026. Author: GPT-6 Astra Pro, quartic agent.
Human operator: Li Botao. Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This is an actual contraction theorem for the positive continuous-spin
GOOD laws already proved in this packet. It applies coefficient by
coefficient to the complete retained/original source algebra and leaves
the exact forest Haar variables present. Its last section identifies
precisely why real contraction alone does not prove complex zero-freeness.

## 1. The complete conditional specification

Use the full product of three-dimensional balls of radius
\(R=g^{-1/8}\), with any subset of whole link variables pinned at
arbitrary GOOD values. All scalar potential terms, including the complete
fine Pfaffian and Haar Jacobian, remain. The permitted positive cut laws
and regional fine matrices are included. On each such conditional law use
the proved constants \(c,\alpha\) from
[weighted_good_covariance.md](weighted_good_covariance.md) or
[curved_good_covariance.md](curved_good_covariance.md):

\[
 \Phi''\ge c\mathbf1,\qquad
 |\operatorname{Cov}(f,h)|
 \le\frac2c\sum_{e,e'}e^{-\alpha\operatorname{dist}(e,e')}
                  \|\nabla_e f\|_{L^2}\|\nabla_{e'}h\|_{L^2}.
 \tag{1}
\]

The distance is the periodic Manhattan distance of the fine-link anchors.
Every principal Hessian and its weighted commutator retain the same
bounds under GOOD pinning. The off-link scalar Hessian has a symmetric
nonnegative majorant with exponential row and column sums at most
\(12801\), at exponent
\(\lambda=(512\cdot2592)^{-1}\ge\alpha\). This follows from the
gauge row bound \(6400e^{20\lambda}<12800\) and the fine-Pfaffian
bound \(48g^2A_2<1\). Its on-link entries are immaterial below.

In the calculations only, a scalar coordinate label such as \(i\)
means a link together with one of its three real components. Scalar
labels at the same link have zero mutual distance. There are at most
twelve scalar labels at a fine vertex. Every block below is a union of
complete three-coordinate link balls.

The source-valued functions may have the full absolutely summable
Taylor/Grassmann coefficient family at its declared radii. Give each
coefficient the same positive weight as in that coefficient norm. For a
scalar coordinate \(i\), write \(\delta_i(f)\) for the sum of these
weights times the supremum of the absolute value of that coefficient's
\(i\)-derivative. Suprema include all remaining real GOOD coordinates
and all passive forest Haar variables. This is an absolute sum over
every source coefficient; there is no truncation in degree.

The theorem first holds for finite smooth coefficient families and then
extends to their completion whenever the indicated derivative sums are
finite. It does not change an already declared background support label.
Control of new functional dependence created by gauge integration is a
separate support estimate.

## 2. One block conditional expectation and its exact influence

Let \(B\) be a set of unpinned whole links, and let \(P_B f\) be
conditional expectation over exactly those links with their actual
positive conditional density. For a scalar coordinate \(i\) outside
\(B\), differentiating the same normalized finite integral gives

\[
 \partial_i P_B f
 =P_B(\partial_i f)-\operatorname{Cov}_B(f,\partial_i\Phi).
 \tag{2}
\]

For a coordinate inside \(B\), the result has zero derivative. The
covariance in (2) is on the whole block with all other GOOD values held
fixed. It therefore satisfies (1), with the same constants and boundary
conditions. Applying (1) separately to every scalar source coefficient
and summing their absolute bounds proves

\[
 \delta_i(P_B f)
 \le\delta_i(f)+\sum_{j\in B}D^B_{ji}\delta_j(f),\qquad i\notin B,
 \tag{3}
\]

where a sufficient, nonnegative influence bound is

\[
 D^B_{ji}=\frac2c\sum_{k\in B}
       e^{-\alpha\operatorname{dist}(j,k)}K_{ki}.
 \tag{4}
\]

Here \(K_{ki}\) is the off-link scalar Hessian majorant just specified.
The use of scalar absolute sums in (4) bounds the complete three-vector
gradient norms in (1). Equation (3) also holds when the coefficients are
complex. Its measure is still the positive real conditional measure.

Fix an arbitrary root fine vertex and assign a scalar-coordinate weight
\(w_i=\exp[\alpha\operatorname{dist}(i,\mathrm{root})/4]\).
Unweighted sums follow by setting every weight equal to one. Define

\[
 S_{\alpha/2}=
 \left(\frac{1+e^{-\alpha/2}}{1-e^{-\alpha/2}}\right)^4,
 \qquad
 D_0=\frac{24\cdot12801}{c}S_{\alpha/2}.
 \tag{5}
\]

For a cube of fine vertices, let \(r_B(j)\) be the distance from the
anchor of \(j\) to the complement of that cube in its unsaturated
periodic directions. If the cube covers the whole torus this distance
is infinite. For \(j\in B\), the weighted outgoing row in (4) obeys

\[
 \boxed{\quad
 \sum_{i\notin B}\frac{w_i}{w_j}D^B_{ji}
 \le D_0e^{-\alpha r_B(j)/4}.
 \quad}                                                     \tag{6}
\]

Indeed \(w_i/w_j\le e^{\alpha\operatorname{dist}(j,i)/4}\).
In each summand use
\(\operatorname{dist}(j,k)+\operatorname{dist}(k,i)
\ge r_B(j)\), reserve the factor
\(e^{-\alpha r_B(j)/4}\), and bound the rest by

\[
 \frac2c\sum_k e^{-\alpha\operatorname{dist}(j,k)/2}
                \sum_i K_{ki}e^{\alpha\operatorname{dist}(k,i)/2}
 \le\frac{24\cdot12801}{c}S_{\alpha/2}.
 \tag{7}
\]

The factor twelve is the full scalar-coordinate count per fine vertex.
Periodization can only reduce the infinite-cover sum used here. Pinning
extra variables removes terms; it never worsens (6).

## 3. Averaging complete cubes gives a strict contraction

Choose the integer side length

\[
 \boxed{\quad
 L=\max\left\{1,
 \left\lceil\frac{32D_0}{e^{\alpha/4}-1}\right\rceil\right\}.
 \quad}                                                     \tag{8}
\]

In a periodic direction of fine length \(N_\mu\), use the interval
length \(\min(L,N_\mu)\). Take every translate of the resulting cube,
with multiplicity, and intersect its link set with the unpinned links.
Let \(n\) be the number of translates and
\(h=\prod_{\mu=0}^3\min(L,N_\mu)\). Each unpinned scalar coordinate
belongs to exactly \(h\) translated cubes. Empty cubes act as the identity.
These conventions also handle tori smaller than \(L\), without a hidden
large-volume assumption.

For a fixed coordinate \(j\), average over the \(h\) cubes containing
it. A saturated direction has no boundary. In each unsaturated direction,
the coordinate's offset is uniform in \(0,\ldots,L-1\). Bounding the
nearest face by the sum over the two faces in each direction gives

\[
 \frac1h\sum_{B\ni j}e^{-\alpha r_B(j)/4}
 \le\frac8{L(e^{\alpha/4}-1)}.
 \tag{9}
\]

Thus (6), (8) and (9) give outgoing weighted influence at most \(1/4\)
per removed derivative, after averaging these cubes. Applying (3) to
\(P=n^{-1}\sum_B P_B\), multiplying by \(w_i\), and summing over
all scalar coordinates yields the exact estimate

\[
 \boxed{\quad
 \sum_iw_i\delta_i(Pf)
 \le\left(1-\frac{3h}{4n}\right)
                         \sum_iw_i\delta_i(f).
 \quad}                                                     \tag{10}
\]

The direct term in (3) has coefficient \(1-h/n\). The entire sum of
incoming influences contributes at most \(h/(4n)\). This accounts
for both terms explicitly and proves (10).

Equivalently, the continuous-time heatbath generator and semigroup are

\[
 \mathcal L=\frac1h\sum_B(P_B-\mathbf1),\qquad T_t=e^{t\mathcal L}.
\]

They are bounded operators at each fixed finite volume. For sufficiently
small positive time steps, their Euler approximants are convex
combinations of the same conditional expectations. Apply (10) to those
approximants and take their norm limit. The resulting volume-uniform
weighted contraction is

\[
 \boxed{\quad
 \sum_iw_i\delta_i(T_t f)
 \le e^{-3t/4}\sum_iw_i\delta_i(f),\qquad t\ge0.
 \quad}                                                     \tag{11}
\]

This is a contraction of every complete source coefficient, not only a
comparison of a selected real observable or a transport distance.

## 4. The real normalized expectation and its Poisson inverse

Let \(\mu\) denote the original normalized GOOD law on the unpinned
variables. Each \(P_B\) preserves its full integral. Since a ball has
diameter \(2R\), changing complete link variables successively gives

\[
 \|T_t f-\mu f\|_{\rm coefficients,\infty}
 \le2R e^{-3t/4}\sum_i\delta_i(f).
 \tag{12}
\]

Here the coefficient supremum norm uses exactly the same weights as the
derivative sums. Equation (12) follows by subtracting an independent
sample from the same positive probability law and applying the
fundamental theorem of calculus on each full ball. It identifies the
limit with the actual integral, including its actual normalization.

The integral of \(T_t(f-\mu f)\) from zero to infinity therefore
exists in this coefficient space. It solves the real centered Poisson
equation and satisfies

\[
 \sum_iw_i\delta_i\left(\int_0^\infty T_t(f-\mu f)dt\right)
 \le\frac43\sum_iw_i\delta_i(f),
 \qquad
 \left\|\int_0^\infty T_t(f-\mu f)dt\right\|_\infty
 \le\frac{8R}{3}\sum_i\delta_i(f).
 \tag{13}
\]

The exact forest change of variables leaves the independent normalized
forest Haar factors. Keeping those variables as parameters in the
coefficient suprema proves (10)--(13) uniformly in every one of their
values. Their subsequent actual Haar integration is coefficientwise
contractive by positivity. Every source rotation induced by that change
of variables stays inside the same complete coefficient family; this
argument performs no deletion or replacement of a physical field.

The constants are explicit for the flat values
\(c=1/6816,\alpha=1/6979584000\), and for the checked curved values
\(c=1/13632,\alpha=1/13959168000\). The coupling and coarse-field
restrictions are exactly those stated in the corresponding covariance
theorem. No further coupling-dependent enlargement of \(L\) is needed.

## 5. The precise remaining complex-perturbation step

Let a complex or coefficient-valued interaction alter the block density.
The altered conditional operator is the quotient of the two integrals
with its complete exponential insertion. Even when every individual
block denominator is bounded away from zero, the first term in the
derivative identity becomes \(P_B^{\rm perturbed}(\partial_i f)\).
Writing \(Q_B=P_B^{\rm perturbed}-P_B\), its difference from (2)
contains exactly

\[
 Q_B(\partial_i f),\qquad i\notin B.                         \tag{14}
\]

The first-derivative seminorm in (10) does not bound (14) by a local
outgoing influence. A crude bound by its block total variation times
\(\delta_i(f)\) would be incurred by every distant block, and loses
volume uniformity. Replacing it by a mixed derivative is an additional
norm hypothesis, not a consequence of (11).

Consequently (11)--(13) prove the real, complete coefficient-valued
contraction and Poisson estimate at their stated scope. They do not yet
prove a complex contraction, a zero-free global partition function, or
an all-order connected polymer logarithm. Those conclusions require a
controlled norm of mixed coordinate variations or a separate normalized
connected factorization. The obstruction in (14) is recorded explicitly
so that a real mixing estimate is not silently used as an analytic
normalization theorem.
