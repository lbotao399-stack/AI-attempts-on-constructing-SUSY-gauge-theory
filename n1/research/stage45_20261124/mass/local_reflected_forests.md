# A local reflection-complete auxiliary block, with its full source identity

**24 November 2026. Author: GPT-6 Astra Pro, mass/extraction agent.
Human operator: Li Botao. [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).**

This constructs a different normalized auxiliary block for the same
original Wilson integral. It is not an assertion that the existing
single-forest C12 constants apply to the new map. The exact results
below are normalization, full source preservation, reflection symmetry,
a complete mixed-forest fine gap, and the C10 density contraction.
An interacting C11/C12 application still needs the mixed-forest scalar
and connected estimates specified in Section 6.

## 1. A root fixed by every coordinate reflection

Keep the original cells \(3X+\{0,1,2\}^4\). Choose their geometric
center \(3X+(1,1,1,1)\) as root. Start from the same **unrooted**
increasing-coordinate spanning tree used by the original construction,
and reroot this tree at the center. Every center-to-site path is at
most twelve edges: it is contained in the path from the center to the
old corner, of length four, followed by the old corner path, of length
at most eight. Cancellations can shorten this bound; none are needed.

In each cell independently give equal weight to its sixteen coordinate
reflections. A label records which reflected tree is used in that cell.
Duplicated trees, if some reflections preserve the unrooted tree, keep
their multiplicities. This is a probability on sixteen labels and does
not add a physical fermion or gauge field. The collection of labels is
denoted by \(\omega\); its prior weight is \(16^{-V_c}\).

The complete cell average \(Q_\omega\) transports all eighty-one fine
spinors to the center along their labelled tree paths, with coefficient
\(1/9\). It obeys, for every label configuration and every compact field,

\[
 Q_\omega Q_\omega^\dagger=I,
 \qquad Q_\omega C^{-1}Q_\omega^T=C^{-1},
 \qquad\|Q_\omega\|=1.
\tag{1}
\]

No field degree is removed. The complete original source rows are
unchanged; their ordinary gauge transports are evaluated on the original
fine fields.

## 2. Normalize the complete joint kernel before averaging labels

For a positive coarse edge \((X,\mu)\) and each of the eighty-one
offsets \(r\), follow the labelled tree from the center of \(X\) to
\(3X+r\), then three positive fine edges in direction \(\mu\), then
the reverse labelled tree to the center of \(X+\mu\). Denote its
fundamental transport by \(P_\omega(X,\mu,r;U)\). Its length is at
most twenty-seven, and it depends only on the trees in the two endpoint
cells and on the fine links in those cells. The exact normalized link
kernel is

\[
 \frac{\exp\left[
  \dfrac{4\kappa}{81g^2}\sum_r
   \dfrac12\operatorname{Tr}
       (\bar U_{X\mu}^{-1}P_\omega(X,\mu,r;U))\right]}
 {\displaystyle\int_{SU(2)}dV\,
  \exp\left[
  \dfrac{4\kappa}{81g^2}\sum_r
   \dfrac12\operatorname{Tr}
       (V^{-1}P_\omega(X,\mu,r;U))\right]}.
\tag{2}
\]

The denominator is kept at every compact configuration, including a
zero arithmetic path average. Let \(K_\omega(\bar U\mid U)\) be the
product of (2) over the complete coarse lattice. With the oriented
coarse Berezin measure, the full joint kernel is the finite average

\[
\begin{split}
 \mathcal K(\bar U,\chi\mid U,\lambda)
 =16^{-V_c}\sum_\omega K_\omega(\bar U\mid U)\,3^{-6V_c}
 \exp\left[-\frac32
  (\chi-Q_\omega\lambda/\sqrt3)^TC
  (\chi-Q_\omega\lambda/\sqrt3)\right].
\end{split}
\tag{3}
\]

For every original fine gauge and Majorana field,

\[
                   \int d\bar U\,d_C\chi\,\mathcal K=1.
\tag{4}
\]

Proof: each gauge factor integrates to one, and Grassmann translation
normalizes the complete Majorana factor for each \(\omega\). The
sixteen-to-the-cell-count weights then sum to one. The normalization
is performed before any original field integration.

Consequently for the full original source polynomial, including any
gauge spectator \(O(U)\),

\[
\begin{split}
 &\int dU\,d_C\lambda\,d\bar U\,d_C\chi\,
  O(U)\,e^{-S_W/g^2-\lambda^TCD_W(m;U)\lambda/2
                  +\eta^TF(U)\lambda}\,
                     \mathcal K(\bar U,\chi\mid U,\lambda)\\
 &\qquad=
 \int dU\,d_C\lambda\,
  O(U)\,e^{-S_W/g^2-\lambda^TCD_W(m;U)\lambda/2
                  +\eta^TF(U)\lambda}.
\end{split}
\tag{5}
\]

This is coefficientwise equality in every original source, at every
degree. All topology and every original compact configuration remain.
The empty coefficient is the same signed physical partition. If it is
positive by the existing thermal theorem, normalized source coefficients
also agree exactly. No physical Dirac inverse appears in (5).

## 3. The full reflection action and the five vanishing mass channels

Reflect fine coordinate \(i\) by \(n_i\mapsto2-n_i\). Its action on
the coarse coordinate is \(X_i\mapsto-X_i\), and it fixes the cell
center. Reflected fine links have the usual reversed orientation where
necessary. The reflection sends the label in each cell to its reflected
label in the reflected cell, a permutation of the product label measure.
It sends every path in (2) to the corresponding path, or to its inverse
for a reversed edge. The real fundamental trace and Haar denominator
are therefore preserved exactly.

Use the Euclidean chirality matrix already fixed by the model and the
full spinor reflection

\[
 R_i=i\gamma_5\gamma_i,
 \qquad R_i^2=I,
 \qquad R_i^TC R_i=C,
 \qquad
 R_i^{-1}\gamma_\mu R_i=(-1)^{\mathbf1_{\mu=i}}\gamma_\mu.
\tag{6}
\]

The factor \(i\) in (6) is necessary for the charge-form identity; the
matrix \(\gamma_5\gamma_i\) alone changes the sign of that form.
The four-spinor determinant is one. Site permutations and thermal seam
signs also have determinant one on the complete twelve-dimensional
site fiber. Thus the full oriented Berezin measure is preserved.
Different spin reflections can differ in their product by fermion
parity; the complete density is even in its combined Grassmann variables.

The tree covariance gives the exact intertwining of \(Q_\omega\) with
(6) and the reflected label field. On the thermal cover, the temporal
reflection preserves the antiperiodic character. Rewriting it in a
fundamental interval supplies its required seam signs on both fine and
coarse spinors. These signs are not omitted from (3).

At zero original sources the original Wilson action is invariant under
this transformation. After the complete integration and the label sum,
the output density is therefore invariant under every reflection (6).
Its source-dependent version transforms with the entire original source
word and satisfies (5); no symmetry restriction on the original source
family is imposed.

At identity coarse links let \(M(p)\) be the complete C13 quadratic
symbol, with its equal-weight shortest lifts and thermal winding
compensations. Reflection permutes that full lift family. Hence

\[
 M(p_0,\ldots,-p_i,\ldots,p_3)
       =R_i^{-1}M(p)R_i.
\tag{7}
\]

The equation is also true at the interpolation value \(p=0\); it
does not assert that zero is an allowed thermal momentum. Each of the
four three-gamma mass matrices and the four-gamma mass matrix changes
sign under at least one of (6). Its normalized full spin/color trace
against \(M(0)\) is consequently zero. Thus the six C13 mass tests give

\[
 \boxed{
 m_{\gamma_0\gamma_1\gamma_2}
 =m_{\gamma_0\gamma_1\gamma_3}
 =m_{\gamma_0\gamma_2\gamma_3}
 =m_{\gamma_1\gamma_2\gamma_3}
 =m_{\gamma_0\gamma_1\gamma_2\gamma_3}=0.}
\tag{8}
\]

The scalar mass coefficient remains to be tuned. Equations (7)--(8)
concern the complete summed physical output of this new auxiliary map;
they assume no atomwise covariance of chart-dependent expansions.
Every higher fermion coefficient, all source contacts and the full C13
remainder remain in that output. Reflection preservation is inductive
for this block if an actual previous full density is reflection invariant.
This algebraic statement is separate from its analytic input membership.

## 4. A mixed-forest fine gap and exact C10 contraction

The twelve-edge path bound and the same variance argument as in the
original fine-gap proof give, for **every** assignment of cell labels,

\[
 \|\psi\|^2
 \le972\sum_\mu\|(T_\mu-I)\psi\|^2
                     +\|Q_\omega\psi\|^2.
\tag{9}
\]

Indeed each path contributes at most twelve times its link-square sum
and any link can occur in at most eighty-one paths of its cell.
Unitarity of the entire adjoint transport is the only gauge assumption.
The original full Wilson Hermitian part then proves

\[
\begin{split}
 |m|\le1/3888
 &\quad\Longrightarrow\quad
 \operatorname{Re}(D_W(m;U)+Q_\omega^\dagger Q_\omega)
                         \ge1/3888,\\
 &\left\|(D_W(m;U)+Q_\omega^\dagger Q_\omega)^{-1}\right\|
                         \le3888.
\end{split}
\tag{10}
\]

This includes negative bare masses, all fine spinors and all momenta.
It is uniform in arbitrary mixed labels and compact gauge fields.
It is a conditional fine gap, not a physical mass gap.

For a complex Pauli-component link radius \(R\), the elementary
variation estimate is

\[
 \|L_\omega(z)-L_\omega(0)\|
       \le8(e^{3R}-1)+(e^{72R}-1)\le144R
                  \quad(0\le R\le1/288).
\tag{11}
\]

The bound follows from \(e^x-1\le x/(1-x)\): the two contributions
are at most \(24R/(1-3R)\) and \(72R/(1-72R)\).
Choose \(R=1/(1024\cdot3888)\); the Neumann parameter is at most
\(9/64\), and the complete inverse is below \(2\cdot3888\).
The geometric endpoint range of \(Q_\omega^\dagger Q_\omega\) is
still eight. The original weighted inverse argument therefore applies
with \(M=3888\) and \(\lambda=1/(512M)\). All constants are uniform
over the product label space.

The exact C10 argument also transfers without a new smallness assumption.
Given each label field, (1) maps the original contact reference to the
same coarse contact reference. The joint backward gauge/label law is
its positive normalized marginal, and need not factor. Its average of
the full conditional Gaussian has norm at most one, because
\(2/\sqrt3+1/\sqrt2<2\). The complete scalar reference is recursively
the actual marginal of (2)--(3); it is not replaced by product Haar.
This proves the same full-density contraction and exact source
normalization as C10 for the new map. It supplies no local connected
logarithm estimate by itself.

## 5. Why one common reflection label is not a local repair

Let \(B_x=\chi(x)^TC\Gamma\chi(x)/2\), where \(\Gamma\) is any
one of the complete reflection-odd mass matrices in (8). Consider the
two full local densities
\(\exp[\pm t\sum_x B_x]\), with a common real coefficient \(t\).
Their global average is exactly \(\cosh(t\sum_xB_x)\). Every
Grassmann degree in this polynomial is retained. Its connected
degree-four coefficient is exactly

\[
 \left[\log\cosh\left(t\sum_xB_x\right)\right]_{\deg4}
                       =\frac{t^2}{2}\left(\sum_xB_x\right)^2.
\tag{12}
\]

For distinct cells this includes \(t^2B_xB_y\), independently of their
distance. A connected support representing that coefficient must join
\(x\) and \(y\). At any strictly positive support exponent its rooted
sum is unbounded as the torus grows. Thus eliminating the odd quadratic
by a single global mixture can create a nonlocal higher-fermion term.
No higher term may be omitted to make that construction local.

Independent cell signs instead give exactly
\(\prod_x\cosh(tB_x)\), whose full logarithm is a sum of onsite
polynomials. This elementary distinction motivates the independent
labels in (3). It is not a proof that their interacting gauge integral
has a convergent local logarithm; that is the separate question below.

## 6. Explicit analytic interfaces still required

For this new map the following primitive bounds are already fixed:

| Primitive | Uniform mixed-label bound |
|---|---:|
| Labels per cell, with normalized counting measure | sixteen |
| Vertices per cell | eighty-one |
| Center-rooted tree path length | twelve |
| Path length in one gauge average | twenty-seven |
| Fine sites in one gauge-average support | at most one hundred sixty-two |
| Root-path incidence sum in one cell | at most nine hundred seventy-two |
| Fine inverse on the signed interval (10) | three thousand eight hundred eighty-eight |
| Common complex link radius in (11) | \(1/(1024\cdot3888)\) |

Each original exponential path estimate can therefore be replaced by
its twenty-seven-edge or twelve-edge bound, and every finite label sum
is a probability average before a coefficient norm. No factor
\(16^{V_c}\) is permitted in a proposed volume-uniform estimate.
In particular an adjoint transport along a gauge-average word has
complete analytic norm at most \(e^{81R}\), and a path in
\(Q_\omega^\sharp Q_\omega\) costs at most \(e^{72R}\).

What remains is **uniform in arbitrary spatially mixed labels**, not
merely the maximum over sixteen globally constant forests:

1. The complete curved positive-cut and relative scalar comparisons,
   with the actual normalized denominators. The full compact coercivity
   and the exact common free Gaussian for arbitrary mixed labels are
   now proved in [mixed_forest_scalar_reference.md](mixed_forest_scalar_reference.md).
2. The stationary mean and finite-collar Gaussian reference, or a
   different complete scalar integration theorem, on those mixed inputs.
3. The connected joint coefficient norm after integrating the local
   label variables, including all their induced higher-fermion terms.

Uniform bounds on isolated conditional fine inverses prove none of
these remaining nonlinear statements. Locality of primitive label
interactions alone also does not rule out a correlated label phase;
the companion note proves the stronger exact product-label Gaussian
reference before making any nonlinear estimate. The full physical
identity (5) and mass-channel result (8) are therefore accepted bounded
results for an explicitly changed auxiliary block. They do not replace
the currently assessed C12 map or establish B08.
