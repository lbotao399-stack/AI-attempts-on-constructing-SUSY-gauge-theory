# Gauge-background locality of the higher-degree Majorana determinant

**24 November 2026.** This proves a new estimate for the native gapped
gluino factor. Its inputs are the fifth singular-value and inverse bounds
in [PR #5, pinned at dd40dd2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/dd40dd2cf16359a2d37e3fa16a2da7d1ccc0a7a8/n1/research/ultraviolet_20261123),
and the local original-link dependence in the
[gauge-response construction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a906e910d2fc2071a1dd763c7529450d75d7cdbc/n1/gluino_gauge_response.md).
PR #5 was not merged into the main branch at the start of this work.

The earlier estimate controls the size of perturbation loop activities,
but their coefficients depend on the entire background through the inverse
Dirac block. Here their response to **all original gauge links** is shown
to be exponentially summable, including the variation of the covariant
average. This supplies a local density with a quantitative dependence on
distant gauge links. It does not control the ungapped massless site
Pfaffian, the four lower operator degrees, or the continuum gauge integral.

## 1. Precise operator hypotheses and their native origin

Use unit gauge cells and the periodic Euclidean distance. All spinor
operators act on the original four-component adjoint spinors. The native
fine operator and its inverse are

\[
L=\not D+2B^\dagger B,\qquad G=L^{-1}.
\]

For neighborhoods of fixed radius about lattice sites or link midpoints,
the prior proof gives both an exponentially decaying operator-norm bound
and an exponentially decaying fifth singular-value bound for the inverse
between two such neighborhoods. The fifth singular-value norm is the
fifth root of the sum of fifth powers of singular values. Enlarging the
single constant \(K\) to include the support radii, these imply the
following cyclic estimate. If the bounded operators \(V_j\) have both
arguments supported in the prescribed neighborhoods centered at \(x_j\),
then for every \(r\ge5\),

\[
\left|\operatorname{Tr}(G V_1\cdots G V_r)\right|
\le K^r\prod_{j=1}^r\|V_j\|
\exp\!\left[-\lambda\sum_{j=1}^r d(x_j,x_{j+1})\right],
\qquad x_{r+1}=x_1.                                      \tag{1}
\]

Five inverse factors are placed in the fifth singular-value ideal and
the others in operator norm. This is a trace-ideal inequality on the full
spinor operator. No truncation of spinor modes enters the proof.

Decompose the actual local operator change into its site contributions,

\[
V=\sum_i V_i,
\qquad
V_i=\rho_i(\not D_{A+a}-\not D_A)
 +2\bigl[B_i(A+a)^\dagger B_i(A+a)-B_i(A)^\dagger B_i(A)\bigr],
\qquad \|V_i\|\le h.                                    \tag{2}
\]

Here \(\rho_i\) and \(B_i\) are the existing smooth weights and averaging
rows. The connection difference \(a\) is compared in the same local bundle
identification. For an original link \(e\), let \(\partial_e\) be any
unit-norm left-invariant link derivative. Its action on the base operator
and on the perturbation obeys

\[
W_e=\partial_eL,\qquad \|W_e\|\le w,\qquad
\|\partial_eV_i\|\le b h,\qquad
d(e,i)>R_0\ \Longrightarrow\ \partial_eV_i=0 .           \tag{3}
\]

The kernel of \(W_e\) has both arguments in a fixed neighborhood of the
link midpoint. The kernel of \(\partial_eV_i\) retains the support of
\(V_i\). All constants in (1)--(3) are independent of the periods and the
auxiliary fermion cutoff.

For the native operator, (3) has a direct local justification. The
reconstruction and averaging row involve finitely many original links in
a uniformly bounded neighborhood. Their first two derivatives are
uniformly bounded on a fixed inner admissibility domain: path products
have bounded length, radial transport derivatives are their differentiated
ordered integrals, and the spectral contours and inverse square roots
stay a fixed distance from singularity. After the local unitary bundle
identification, the principal differential symbol is fixed, so derivatives
of \(\not D\) are bounded multiplication operators. Differentiating an
averaging row gives a smooth kernel with the same bounded support.

To make the last estimate in (3) explicit as a logical step, vary the
background links while keeping the link perturbation parameters fixed,
and use the same two-parameter local bundle identification for the two
families. At zero perturbation, \(V_i=0\) identically as a function of
the base links; thus \(\partial_eV_i=0\) there. Integrating the bounded
mixed derivative along the link-perturbation segment gives a constant
times its supremum size. There are only a bounded number of pertinent
links. Choosing \(h\) as a fixed constant times that size gives (3).
This argument **differentiates both averaging maps** in (2).

For more general decompositions, (1)--(3) can simply be taken as the
precise hypotheses of the theorem below. In particular the theorem never
asserts that an arbitrary small operator has local background dependence.

## 2. Loop activities and the spatial summation constants

Assume \(\|GV\|<1\). The degree-at-least-five relative logarithm of the
Majorana determinant is

\[
\mathcal R_5
=\frac12\sum_{r=5}^{\infty}\frac{(-1)^{r+1}}r
 \sum_{i_1,\ldots,i_r}
 \operatorname{Tr}(G V_{i_1}\cdots G V_{i_r}).             \tag{4}
\]

For the physical positive modulus take the real part throughout.
Group the summands by the finite, nonempty set \(I\) of visited sites,
retaining the exact coefficient in (4); the resulting sum is \(w(I)\).
Repeated visits are included. Let \(\tau(I)\) be the least total length
of a tree joining the sites of \(I\), with \(\tau(\{i\})=0\).

The union of site centers and positively oriented link midpoints is a
subset of the periodic half-integer lattice. Therefore the following
constant bounds the sum over either sort of label, uniformly in its
starting point and the periods:

\[
D=\left(\frac{1+e^{-\lambda/8}}{1-e^{-\lambda/8}}\right)^4,
\qquad
\sum_y e^{-\lambda d(x,y)/2}\le D.                       \tag{5}
\]

Indeed choose shortest representatives on the half-integer covering
lattice, use \(|z|_2\ge|z|_1/2\) in four dimensions, and sum the four
integer geometric series. Choosing one representative at a tie does not
increase the infinite-lattice bound.

Let \(n_0\) bound the number of original links within distance \(R_0\)
of one site. One possible bound is

\[
n_0=4\bigl(2\lceil R_0+1\rceil+1\bigr)^4.
\]

Set \(t=KDh\) and require \(t<1\). The earlier root-marking argument,
now with (5), gives

\[
\sum_{I\ni i}e^{\lambda\tau(I)/2}|w(I)|
\le\frac{t^5}{2D(1-t)}.                                 \tag{6}
\]

The point of (6) is absolute convergence. It justifies grouping the
original trace series without selecting a special gauge configuration.

## 3. The new background derivative bound

**Theorem.** Under (1)--(3), for every fixed site \(i\),

\[
\boxed{
\sum_{I\ni i}\sum_e
 e^{\lambda\tau(I\cup\{e\})/2}
 |\partial_e w(I)|
\le
\left(\frac{Kw}{2}
 +\frac{n_0 b e^{\lambda R_0/2}}{2D}\right)
\frac{t^5(5-4t)}{(1-t)^2}.}
                                                               \tag{7}
\]

In the tree length, \(e\) denotes its link midpoint. The first term
on the right comes from differentiating the full inverse. The second
comes from differentiating the actual perturbation, including its
averaging maps. Neither is discarded.

**Proof.** The exact inverse derivative is

\[
\partial_eG=-G W_eG.                                    \tag{8}
\]

There are \(r\) inverse factors in a summand of length \(r\).
Replacing one by (8) produces a cyclic trace with \(r+1\) local
insertions. By (1) its absolute value is at most
\(K^{r+1}w h^r\) times the decay for the cycle including \(e\).
Half that decay pays for the tree weight in (7). Mark a visit to the
fixed root \(i\); at most \(r\) marks cover every word containing it,
canceling the denominator \(r\) in (4). There remain \(r\) possible
differentiated inverse positions. Remove one closing edge and sum the
\(r-1\) other site labels and one link label in their order along the
remaining path. Each sum is at most \(D\). Thus the inverse part at
length \(r\) is bounded by

\[
\frac r2 K^{r+1} w h^r D^r=\frac{Kw}{2}\,r t^r.          \tag{9}
\]

If a perturbation factor is differentiated, (3) restricts \(e\) to
at most \(n_0\) links within \(R_0\) of the corresponding site.
Joining that link to the original tree costs at most \(R_0\), hence
at most \(e^{\lambda R_0/2}\) in the tree weight. Root marking and
the \(r\) differentiated positions give the same factor \(r/2\).
There are \(r-1\) free site labels. This contribution is at most

\[
\frac r2 n_0 b e^{\lambda R_0/2}K^r h^rD^{r-1}
=\frac{n_0 b e^{\lambda R_0/2}}{2D}\,r t^r.              \tag{10}
\]

Finally the exact geometric-series derivative gives

\[
\sum_{r=5}^{\infty}r t^r
=t\frac{\mathrm d}{\mathrm dt}\frac{t^5}{1-t}
=\frac{t^5(5-4t)}{(1-t)^2}.                              \tag{11}
\]

Equations (9)--(11) prove (7). They also supply a summable majorant
on every closed subinterval of \(t<1\), justifying differentiation
of (4), rearrangement into the sets \(I\), and the sum over all links.

## 4. A density with exponentially small distant-link response

Distribute each activity equally among its visited sites:

\[
r_i=\sum_{I\ni i}\frac{w(I)}{|I|},\qquad
\mathcal R_5=\sum_i r_i.                                \tag{12}
\]

Equations (6)--(7) bound the value and derivative of this density
independently of volume. If \(B(h)\) denotes the full right-hand side
of (7), then for every distance \(R\ge0\),

\[
\boxed{
\sum_{e:\,d(i,e)\ge R}|\partial_e r_i|
\le e^{-\lambda R/2}B(h).}                              \tag{13}
\]

Every tree containing \(i\) and \(e\) has length at least
\(d(i,e)\), so (13) follows directly from (7), with
\(1/|I|\le1\). The conclusion permits the base inverse to depend
on the whole gauge field. It controls that dependence quantitatively.

Along any admissible link path changing only links outside radius
\(R\), with each link's tangent generator norm at most one and with
uniform constants in (1)--(3), the change in \(r_i\) over parameter
length \(s\) is at most

\[
s e^{-\lambda R/2}B(h).                                 \tag{14}
\]

This follows by integrating (13). No claim is made that arbitrary
admissible backgrounds can be joined by such a path.

## 5. Physical scaling and the unresolved part

At physical block length \(\ell\), rescale to unit cells. For this
corollary assume a family satisfying (1)--(3) after rescaling with
\(h\le c\ell v\), where \(c,v,K,w,b,D\) are independent of
\(\ell\). In particular this includes native link-perturbation
parameters bounded by a fixed constant times \(\ell v\), in the
uniformly controlled local charts of Section 1. It is stronger than
merely bounding the total physical operator change by \(v\): small
operator norm alone does **not** imply the mixed background derivative
bound in (3). The latter is a separate hypothesis, verified by the native
local mixed-derivative argument for the specified families.

Choose a fixed \(q<1\) and suppose \(t\le q\). The exact
denominator estimate is

\[
\frac{t^5(5-4t)}{(1-t)^2}
\le\frac{5t^5}{(1-q)^2}.                                \tag{15}
\]

There are \(\operatorname{Vol}/\ell^4\) cells, so summing the
local derivative bound over roots has the scale factor

\[
\frac{\operatorname{Vol}}{\ell^4}(c\ell v)^5
=c^5\operatorname{Vol}\,\ell v^5.                       \tag{16}
\]

Consequently this response bound has the same summable physical-scale
power as the prior higher-degree remainder. For
\(\ell_j=\ell_J3^{-(j-J)}\),

\[
\sum_{j=J}^{\infty}\ell_j=\frac32\ell_J.                \tag{17}
\]

There is also a different, purely local scale consequence which does
not require bounded physical perturbations. Suppose the dimensionless
operator changes on the successive unit-rescaled lattices obey the
specified envelope

\[
h_j\le\frac{H}{\sqrt{j+j_0}},\qquad
\frac{KDH}{\sqrt{J+j_0}}\le q<1,\qquad j\ge J,
                                                               \tag{18}
\]

with \(j_0>0\) and the same constants in (1)--(3). This is a
deterministic small-field hypothesis, not a probabilistic assertion
about the gauge measure. Since

\[
\frac{\mathrm d}{\mathrm dt}\frac{5-4t}{(1-t)^2}
=\frac{6-4t}{(1-t)^3}>0\quad(0\le t<1),
\]

equation (7) has the scale tail

\[
\begin{aligned}
\sum_{j=J}^{\infty}B(h_j)
&\le
\left(\frac{Kw}{2}
 +\frac{n_0b e^{\lambda R_0/2}}{2D}\right)
(KDH)^5\frac{5-4q}{(1-q)^2}
\sum_{j=J}^{\infty}(j+j_0)^{-5/2}\\
&\le
\left(\frac{Kw}{2}
 +\frac{n_0b e^{\lambda R_0/2}}{2D}\right)
(KDH)^5\frac{5-4q}{(1-q)^2}
\left[(J+j_0)^{-5/2}+\frac23(J+j_0)^{-3/2}\right].
                                                               \tag{19}
\end{aligned}
\]

The last line integrates the decreasing positive function after retaining
its first term. For \(q=1/2\), the rational factor in front is exactly
\(12\). Equation (19) controls the rooted local value-and-response norm
under a dimensionless inverse-square-root scale envelope, the size
suggested by a logarithmically decreasing running coupling. It does not
sum the integrated physical action on that envelope: the number of
cells in a fixed physical volume grows by \(3^4\) at each refinement.

Neither the bounded physical-perturbation premise of (16) nor the
dimensionless small-field premise of (18) has been established for the
full dynamical gauge integral. Also (4) is an expansion in the **operator change**; because the
averaging map is nonlinear, removing its first four operator degrees
does not remove every low-degree gauge contribution. None of (7),
(13), or (16) replaces the necessary lower-degree counterterm analysis,
the massless site-Pfaffian estimates, or the comparison of renormalized
correlations at successive physical spacings.

## 6. Independent exact algebraic checks

`verify_background_locality.py` computes the Pfaffian of a varying
six-dimensional antisymmetric matrix recursively, differentiates that
polynomial, and formally divides it by the unvaried Pfaffian. This route
does not use the trace-log identity. At operator degrees five through
eight, for three distinct noncommuting rational examples, it matches
the two terms obtained by differentiating the trace series:

\[
\frac{(-1)^r}{2}
 \operatorname{Tr}\bigl[(GV)^rGW\bigr]
+\frac{(-1)^{r+1}}2
 \operatorname{Tr}\bigl[(GV)^{r-1}G\,\partial V\bigr].    \tag{20}
\]

All twelve checks have both terms nonzero, and deleting either term
gives the wrong exact answer. The program also checks (11), (16),
(17), and the integral and rational constants in (19). These checks validate the derivative signs, the Majorana factor,
the varying-perturbation contribution, and the summation algebra. The
all-volume and locality assertions are proved in Sections 1--4, not
inferred from the finite examples.
