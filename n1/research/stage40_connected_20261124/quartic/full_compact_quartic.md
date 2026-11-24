# The complete finite-coupling compact quartic on the actual curved coarse domain

**24 November 2026. Author: GPT-6 Astra Pro, quartic agent.
Human operator: Li Botao. Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).
Route: Wilson--Majorana. Unchanged milestone: C07.**

This is a first-step theorem for the complete compact conditional density
at positive coupling. It retains the actual normalized 81-path gauge
kernel, all 244 nonforest links per cell, all forest Haar variables, every
retained spinor/color coordinate, and every original source coefficient.
The bound is uniform in finite volume on the specified real coarse-field
domain. It follows from the now matched full compact activity expansion,
not from deleting the complement of the GOOD balls.

## 1. Explicit physical domain and the proved integration input

Use the original periodic gauge prescription and antiperiodic temporal
Majorana prescription on every compatible finite lattice. Keep
\[
                         |m|\le1/2592 .
 \tag{1}
\]
The actual coarse links obey the intrinsic real curvature condition in
[shifted_compact_coercivity.md](../curved/shifted_compact_coercivity.md),
equation (13):
\[
 \sup_{\bar p}\|1-\bar U_{\bar p}\|\le\delta,\qquad
 \delta\le\min\left\{\delta_*,\frac1{1920BF},
 \frac1{3408\pi^2(112000000001152BF+144)}\right\}.
 \tag{2}
\]
The \(B,F,\delta_*\) in (2) are exactly the constants of that stationary
field theorem. They are fixed before the volume. The domain has positive
radius and includes its arbitrary allowed holonomies. Its actual
stationary field \(U_*\), including its complete nonlinear reconstruction,
is the reference used below.

Take the complete matrix constants, coefficient radius \(s\), and
support parameter \(a\) from
[complete_overlap_and_first_step.md](../compact/complete_overlap_and_first_step.md),
equations (1)--(3). In particular its support reserve is
\[
 16a\le\min\{1/64,\log(4/3)/V_N,\log2/18\},\quad
 a\le1/324,\quad a/81<1/3489792000 .
 \tag{3}
\]
The exact \(N,V_N\), all inverse constants and the complete source bound
are constructed in
[global_compact_majorana_atoms.md](../extraction/global_compact_majorana_atoms.md),
equations (3)--(12), with its support parameter set to \(4a\).
Their definition uses convergent scalar series and a least integer
satisfying a displayed strict contraction inequality; no unproved
physical inverse or running coupling is an input.

Use the target \(\epsilon_0\), positive original-source bound, and
coupling restrictions in equations (22), (24)--(27) of the actual matching
theorem. In particular the universal original source list has the common
strictly positive radius
\[
                  r_\eta=\frac{N_\eta e^{-144a}}{2916}>0 .
 \tag{4}
\]
Retained radius is exactly two. All original sources remain; extraction
of any specified original coefficient costs the inverse product of the
radii (4).

For clarity, the coupling domain means the intersection of every
explicit upper bound in those equations with the earlier stationary
and curved positive-cut restrictions, with \(g\le1/81\),
\(g^{7/8}\le s\), and \(g^{7/8}\le1/1920\). Every upper bound is a
specified positive number, independent of volume. The matching theorem
proves this intersection is nonempty and verifies its complete scalar,
source and rough-region activity hypotheses.

Let \(\epsilon_{\rm primitive}(g)\) be the full displayed right-hand side
of the matching theorem's equation (19), including its actual compact
rough term, the nonlinear gauge and Haar terms, the complete fine-density
term, the tilted hard-cutoff term and the central original-source term.
Use its explicit covariance budgets
\(\mathcal B,\mathcal B_{\rm root}\) at fine support parameter \(a/81\).
Define solely for the bound in this note
\[
 E(g)=\epsilon_{\rm primitive}(g)
            +\mathcal B_{\rm root}\epsilon_{\rm primitive}(g)^2 .
 \tag{5}
\]
The verified parameter restrictions give
\[
 48\mathcal B\epsilon_{\rm primitive}(g)\le\frac{a}{162},
                  \qquad E(g)\le\frac{a}{162}.
 \tag{6}
\]

The matched Gaussian theorem proves an absolutely convergent connected
logarithm of the **entire** compact first-step integral, at fine
support weight \(a/162\), with complete canonical coefficient norm at
most \(E(g)\). The reference retained Gaussian is retained separately.
All original-source reference terms carrying forest variables were
integrated inside the activities before that logarithm. The exact
source-free normalizer is the scalar body of this same compact integral.

The Gaussian theorem and the actual matching have separately attributed
AI reviews in the current packet. They establish the integration input
used here; it is no longer a hypothesis of separated covariance on an
unknown compact law.

## 2. The actual lifted law and its complete source polynomial

On the full original fine field space keep
\[
 L(U)=D_W(m;U)+Q(U)^\dagger Q(U),\qquad
 G(U)=L(U)^{-1},\qquad
 D'(U)=3\mathbf1-3Q(U)G(U)Q(U)^\dagger .
 \tag{7}
\]
Here \(Q\) is the actual 81-site forest coisometry. All matrices have
their original full spinor and adjoint color indices. The complete
stabilized fine gap makes the oriented fine Pfaffian strictly positive
throughout (1) on every real compact gauge field.

Write \(K(\bar U_{\bar e}\mid U)\) for the actual normalized averaged
kernel, including its Haar denominator. The probability measure used
for the conditional coarse coefficient is exactly
\[
 d\mu_{\rm avg}(U\mid\bar U)=
 \frac{
 e^{-S_W(U)/g^2}\prod_{\bar e}K(\bar U_{\bar e}\mid U)\,
                 \operatorname{Pf}(CL(U))/\operatorname{Pf}C}
 {\displaystyle
  \int dH(U)\,e^{-S_W(U)/g^2}\prod_{\bar e}K(\bar U_{\bar e}\mid U)\,
                 \operatorname{Pf}(CL(U))/\operatorname{Pf}C}
 \,dH(U).
 \tag{8}
\]
Its numerator and denominator integrate every compact configuration.
The exact forest change leaves 244 nonforest links and eighty
independent forest Haar matrices per cell. All of those Haar factors
are integrated with their original unit normalization.

With the complete original odd source list \(\eta\) and its full
forest-frame row map \(F\), exact finite Majorana integration gives
\[
 \begin{aligned}
 \frac{\rho(\bar U,\chi,\eta)}{\rho(\bar U,0,0)}
 =\mathbb E_{\rm avg}\exp\Big[
 &-\frac12\chi^TCD'(U)\chi
 +\sqrt3\,\eta^TFG(U)Q(U)^\dagger\chi\\
 &-\frac12\eta^TFG(U)C^{-1}F^T\eta
                         \Big].
 \end{aligned}                                             \tag{9}
\]
The scalar \(3^{-6V_c}\) remains in the unnormalized density and cancels
only in the displayed ratio. The original-source contact on the second
line, every mixed coefficient and all saturation coefficients remain.

## 3. Every fourth-degree density coefficient and every connected pairing

Let \(v_1,\ldots,v_4\) be arbitrary complete retained spinor/color rows,
with independently specified position arguments. Evaluate the coefficient
of four ordered odd test symbols by setting
\(\chi=\sum_{j=1}^4v_j\xi_j\) in the unchanged full polynomial.
This coefficient evaluation does not replace its field space.

At \(\eta=0\), the exact fourth coefficient of the normalized density is
\[
 \begin{aligned}
 [\xi_1\xi_2\xi_3\xi_4]\frac{\rho}{\rho(\bar U,0,0)}
 =\mathbb E_{\rm avg}\Big[
 &(v_1^TCD'v_2)(v_3^TCD'v_4)
 -(v_1^TCD'v_3)(v_2^TCD'v_4)\\
 &+(v_1^TCD'v_4)(v_2^TCD'v_3)\Big].
 \end{aligned}                                             \tag{10}
\]
All three pairings and their exact alternating signs are present.

The corresponding coefficient of the negative logarithm, which is the
generated four-gluino interaction, is
\[
 \boxed{\begin{aligned}
 [\xi_1\xi_2\xi_3\xi_4]\left(-\log\frac{\rho}{\rho(\bar U,0,0)}\right)
 ={}&
 -\operatorname{Cov}_{\rm avg}
       (v_1^TCD'v_2,v_3^TCD'v_4)\\
 &+\operatorname{Cov}_{\rm avg}
       (v_1^TCD'v_3,v_2^TCD'v_4)\\
 &-\operatorname{Cov}_{\rm avg}
       (v_1^TCD'v_4,v_2^TCD'v_3).
 \end{aligned}}                                            \tag{11}
\]
The covariance is bilinear; it contains no complex conjugation.
It is taken under the same complete compact normalized law (8).

To verify the distinction between (10) and (11), write the complete
quadratic and quartic parts of the negative logarithm as \(S_2,S_4\).
Its normalized density through degree four is exactly
\[
          1-S_2+\frac12S_2^2-S_4,\qquad
          S_2=\frac12\chi^TC\,\mathbb E_{\rm avg}D'\,\chi .
 \tag{12}
\]
Thus (10) retains the full disconnected Gaussian pair products as well
as the generated interaction \(-S_4\). Those disconnected products
need not decay between the two pair locations. The local vertex
estimate below applies to the complete connected kernel (11), with
the complete raw density recovered by (10) or (12).

## 4. The canonical rooted bound after the full compact integration

The matched logarithm has a convergent family of connected fine-site
supports containing all its external endpoints. Expand its complete
fourth retained degree in increasing canonical Majorana labels.
For each support, sum the absolute value of **every** such coefficient;
the labels include positions and all four spinor and three color entries.
The canonical rooted norm is the supremum over a fine root of that
coefficient sum over all supports containing the root, with weight
\(e^{a|Y|/162}\).

The retained reference factor is a complete Gaussian, whose negative
logarithm has only degree two. Subtracting the scalar normalizer also
has no fourth degree. Consequently the entire fourth degree comes from
the matched logarithm bounded in (5). Every degree-four monomial has
exact retained-radius weight \(2^4=16\). It follows that
\[
 \boxed{\qquad
 \|S_4\|_{\rm canonical\ rooted,\;a/162}
                         \le\frac{E(g)}{16}
                         \le\frac{a}{2592}.
 \qquad}                                                  \tag{13}
\]
This coefficient norm is stronger than one trace or a selected tensor
contraction. No component, field direction or Grassmann coefficient is
discarded when extracting it.

For the ordered tensor convention
\[
 S_4(\chi)=\frac1{4!}
       \sum_{i_1,i_2,i_3,i_4}
             \Gamma_{i_1i_2i_3i_4}
                           \chi_{i_1}\chi_{i_2}\chi_{i_3}\chi_{i_4},
 \tag{14}
\]
define \(\Gamma\) by the alternating extension of the increasing
canonical coefficient. Equal complete labels give zero by the
original Grassmann algebra. The complete spinor and color tensor is
retained.

Fixing one complete coordinate \(i_1\), a canonical monomial containing
it has exactly \(3!\) orderings of the other three entries. Therefore
the corresponding ordered rooted row norm obeys
\[
                   \|\Gamma\|_{\rm fixed\ coordinate}
                         \le6\,\frac{E(g)}{16}
                         =\frac{3E(g)}8 .
 \tag{15}
\]

Alternatively fix only its first external position and take the
four-linear operator norm on arbitrary complete unit spinor/color
arguments. Summing absolute scalar entries bounds that operator norm.
A canonical monomial can contain at most four entries at the fixed
position, and each choice has \(3!\) remaining orderings. Thus the
conversion costs at most \(4!=24\), including all coincident-position
cases with distinct spinor/color labels.

Let \(\ell(x_1,x_2,x_3,x_4)\) be the minimum total fine-edge length of a
connected tree containing the four external roots. A connected
declared support \(Y\) containing those roots has
\(\ell\le|Y|-1\). Equations (13)--(15) therefore prove the complete
position-rooted four-linear bound
\[
 \boxed{\quad
 \sup_{x_1}\sum_{x_2,x_3,x_4}
 e^{(a/162)\ell(x_1,x_2,x_3,x_4)}
       \|\Gamma(x_1,x_2,x_3,x_4)\|_{\rm four\!-\!linear}
       \le\frac{3E(g)}2
       \le\frac{a}{108}.
 \quad}                                                   \tag{16}
\]

The distance and all support counts are in fine-lattice units, as in
the matching theorem. Coarse roots form a subset of those vertices.
The bounds apply on every compatible finite periodic volume, including
small periods and coincident positions. They are uniform over the
real coarse domain (2) and the signed mass interval (1).

In particular (11) now has the separation estimate needed for the
generated full vertex at fixed positive \(g\). It is the actual
complete compact covariance kernel, rather than a GOOD conditional
kernel with a separation-independent complement error.

## 5. The physical source-free Pfaffian is a different retained integral

Equation (8) is the lifted law appropriate to the coefficient of the
retained coarse density. The exact physical source-free identity before
the gauge integration is
\[
 \frac{\operatorname{Pf}(CD_W(m;U))}{\operatorname{Pf}C}
 =3^{-6V_c}
   \frac{\operatorname{Pf}(CL(U))}{\operatorname{Pf}C}
   \frac{\operatorname{Pf}(CD'(U))}{\operatorname{Pf}C}.
 \tag{17}
\]
The charge matrices and their Pfaffians in the two factors act on
their respective complete fine and retained spaces. This is the
oriented Berezin block identity; it is also valid at a zero of an
individual physical Pfaffian.

After the retained field is actually integrated, the physical
conditional functional of a gauge observable \(f\) is therefore
\[
 \frac{\mathbb E_{\rm avg}
        [f(U)\operatorname{Pf}(CD'(U))/\operatorname{Pf}C]}
      {\mathbb E_{\rm avg}
        [\operatorname{Pf}(CD'(U))/\operatorname{Pf}C]},
 \tag{18}
\]
where its displayed denominator is nonzero. In particular the already
proved physical Wilson positivity supplies a positive denominator for
the nonnegative-mass half-interval, including zero on the finite
thermal prescription. For the entire signed interval this note makes
no extra nonvanishing assertion about that later physical integral.

The multiplier in (18) has not been inserted into (11): doing so
would change the coefficient being computed. No physical retained
inverse is used anywhere in (9)--(18). All saturated coefficients
needed to perform that later retained integral are present in the
same complete source polynomial.

## 6. Exact completion scope

The complete density coefficient is (10), with its exact disconnected
and connected relation (12). The generated full spinor/color/position
vertex is (11), bounded under the actual compact normalized law by
(13) and (16). Equations (8), (17), (18) distinguish and retain the
lifted and physical source-free Pfaffians.

These statements meet the unchanged first-step C07 local-vertex
obligation on the explicit positive parameter domain above. A separate
criterion review is required before its route status is updated.
No all-scale interacting induction, continuum limit, critical-mass
trajectory, or analytic dependence on a globally varying coarse
background is inferred from this fixed-real-background theorem.
Those later obligations remain separate.
