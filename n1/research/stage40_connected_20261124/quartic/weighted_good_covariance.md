# Weighted covariance on the complete physical good balls

**24 November 2026. Author: GPT-6 Astra Pro, quartic agent.
Human operator: Li Botao. Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This is a finite-positive-coupling theorem for the complete nonlinear
GOOD measure and every positive cut used in the compact comparison.
It retains the exact normalized averaged kernel, fine Majorana Pfaffian,
Haar Jacobian and cutoff boundary. The full compact conclusion additionally
requires the rough-region integration; that conclusion is not assumed here.

## 1. Covariance on products of complete three-dimensional balls

Let the field domain be a finite product of Euclidean three-dimensional
balls, one for each original nonforest link. Their centers and positive
radii may differ. Let the normalized density on this domain be
\(e^{-\Phi}/\int e^{-\Phi}\), with a real twice continuously
differentiable potential on a neighborhood of its closure. Distances
between links use the Manhattan distance between their initial fine
vertices, with the actual periodic distance on a torus. All three real
coordinates at a link have the same spatial weight.

Suppose the full Hermitian Hessian obeys

\[
 \Phi''\ge c\mathbf1,\qquad c>0,
 \tag{1}
\]

and, for some \(\alpha>0\), its complete scalar-coordinate row and
column sums obey

\[
 \sup_{\phi}\sup_{e,A}
 \sum_{e',B}\left(e^{\alpha\operatorname{dist}(e,e')}-1\right)
       |\Phi''_{eA,e'B}(\phi)|\le\frac c2.
 \tag{2}
\]

The column bound is identical because the Hessian is real symmetric.
The indices \(A,B\) run over all three Pauli coordinates. Then every
pair of complex observables with square-integrable first derivatives
satisfies the bilinear covariance estimate

\[
 \boxed{
 |\operatorname{Cov}(f,h)|
 \le\frac2c\sum_{e,e'}e^{-\alpha\operatorname{dist}(e,e')}
       \|\nabla_e f\|_{L^2}\,\|\nabla_{e'}h\|_{L^2}.}
 \tag{3}
\]

Each gradient norm contains the complete three-vector. The observables
need not satisfy a Neumann condition. That condition belongs to the
auxiliary Poisson solution below, not to the physical insertions.

### The boundary identity

The scalar weighted Neumann operator is
\(-\Delta+\nabla\Phi\cdot\nabla\). For a smooth one-form, written
as a complete coordinate vector (v), impose zero normal component on
each boundary face. The associated one-form quadratic form is exactly

\[
 \int\left[\sum_{i,j}|\partial_i v_j|^2
                   +v^*\Phi''v\right]d\mu
 +\sum_e\int_{\partial B_e\times\prod_{e'\ne e}B_{e'}}
                  \frac{|v_e|^2}{R_e}\,\frac{e^{-\Phi}}{\int e^{-\Phi}}
                                                        dS_e\,d\phi_{\ne e}.
 \tag{4}
\]

Here (R_e) is that ball's radius; its vector (v_e) is tangent on
the indicated face. Curvature is zero in the other coordinate directions.
Every boundary contribution in (4) is nonnegative. The identity follows
by integration by parts on each ball and then Fubini over the other
balls. The intersections of distinct faces have surface measure zero.

For completeness, the operator interpretation uses closure of the product
smooth absolute-boundary core in the one-form graph norm. On a single
ball the identity and its scalar/one-form intertwining are the weighted
forms of Dorian Le Peutrec, *On Witten Laplacians and Brascamp–Lieb's
inequality on manifolds with boundary*,
[arXiv:1607.08714v2](https://arxiv.org/pdf/1607.08714v2), Theorem 1.1
and equation (4.8). Tensor products of these ball cores give the product
domain. Multiplication by the smooth positive weight and its first
derivatives is a bounded graph-norm perturbation at each finite volume.
Thus the facewise identity extends to the closed weighted forms; no
smooth-boundary theorem is silently applied to a rounded product domain.

The scalar operator has constants as its kernel. Its intertwining with
the one-form operator gives, for the centered Neumann Poisson solution,

\[
 \operatorname{Cov}(f,h)
 =\left\langle\nabla\overline f,
 \left[(-\Delta+\nabla\Phi\cdot\nabla)\mathbf1+\Phi''\right]^{-1}
                          \nabla h\right\rangle_{L^2(\mu)}.
 \tag{5}
\]

The inverse in (5) has the absolute one-form boundary conditions encoded
by (4). Equation (1) makes its norm at most (1/c). One can verify
(5) first on the product core, using the closed gradient and weighted
divergence, then extend by the form norm to all the observables in (3).
For complex observables the bar in the first Hilbert-space argument
produces the required bilinear covariance without changing its norm.

### Spatial weights preserve the whole boundary condition

Fix one link (e_0). Multiply the entire vector at (e) by
\(e^{\alpha\operatorname{dist}(e,e_0)}\). This multiplier is constant
in field space. It preserves zero normal components, the tangential
curvature term on every ball, and the normal derivative condition for
all other vector blocks. It therefore commutes with the differential
and boundary parts of the one-form operator. Its only commutator has
matrix entries

\[
 \left(e^{\alpha[\operatorname{dist}(e,e_0)
                         -\operatorname{dist}(e',e_0)]}-1\right)
                                  \Phi''_{eA,e'B}.
 \tag{6}
\]

The triangle inequality and (2) bound its row and column sums by (c/2).
The Schur estimate and the full inverse Neumann series therefore bound
the conjugated inverse by (2/c). Taking an arbitrary input supported
in the complete three-vector at (e_0) and an arbitrary output block
at (e) gives

\[
 \left\|\left[(-\Delta+\nabla\Phi\cdot\nabla)\mathbf1+\Phi''
                    \right]^{-1}_{e,e_0}\right\|_{L^2\to L^2}
       \le\frac2c e^{-\alpha\operatorname{dist}(e,e_0)}.
 \tag{7}
\]

All coordinate blocks remain in this inverse. Summing the complete
gradient blocks in (5) proves (3). No field-independent term from a
cutoff boundary is dropped.

## 2. Checked hypotheses for the actual nonlinear cut-good family

Use the complete positive action decomposition and the exact nonlinear
potential from
[nonlinear_cut_partition.md](../../stage40_20261124/compact/nonlinear_cut_partition.md),
equations (1)–(9). In particular

\[
 U_e=\exp(i g\phi_e\cdot\sigma/2),\qquad
 |\phi_e|\le g^{-1/8},\qquad |m|\le1/2592.
 \tag{8}
\]

Keep precisely that note's coupling conditions

\[
 0<g\le1/81,\qquad
 28\cdot10^6\cdot480^3g^{7/8}\le1/13632,
 \qquad g^2A_2\le1/13632,
 \tag{9}
\]

where (A_2) is the complete fine-Pfaffian Hessian constant in
[all_compact_pfaffian_hessian.md](../../stage35_followup_20261124/compact/all_compact_pfaffian_hessian.md),
equation (7). Every positive cut and interpolation, with its full fine
Pfaffian and exact Haar density, obeys

\[
 \Phi''\ge\frac1{6816}\mathbf1.
 \tag{10}
\]

The same proof applies when the matrix is the complete regional
Dirichlet matrix: zero extension retains the fine gap, decay, derivative
ranks, and the Hessian constant (A_2). Hence it covers the common
cut-good exterior measure needed for rough-region insertions.

### Gauge part: a local scalar row bound

Every summand of the positive action decomposition has coordinate
support of diameter at most one in coarse-cell maximum distance. Thus
a fixed scalar coordinate can interact with coordinates in at most
81 cells, containing (81\cdot732=59292\) scalar coordinates.
Their fine-anchor Manhattan separation is at most twenty.

At the vacuum the complete cut Hessian has operator norm at most

\[
 \frac{217}{9}<25.
\]

Its scalar row Euclidean norm is no larger. Cauchy–Schwarz, together
with (59292<244^2), bounds the absolute row sum by less than 6100.
The same is true of columns. At every field in (8), the exact nonlinear
Taylor remainder adds at most (1/13632), by (9) and equation (5)
of the nonlinear cut note. Consequently a convenient complete bound is

\[
 \sup_{e,A}\sum_{e',B}
       \left|\partial_{e,A}\partial_{e',B}
                         \frac{S_{g,t}(g\phi)}{g^2}\right|
                  \le6400.
 \tag{11}
\]

All the entries in (11) vanish at fine-anchor separation greater than
twenty. Removing positive summands has not been used to infer an
absolute-entry bound; the spectral bound and the actual finite support
give that bound explicitly.

### Fine Pfaffian part: a complete weighted row bound

Retain the earlier constants

\[
 M=2592,\qquad \lambda=(512\cdot2592)^{-1}.
 \tag{12}
\]

The full three-coordinate block Hessian of its logarithm is bounded by

\[
 48M\mathbf1_{e=e'}
   +3072M^2e^{4\lambda}e^{-2\lambda\operatorname{dist}(e,e')}.
 \tag{13}
\]

Multiplying by (e^{\lambda\operatorname{dist}}), summing all four
fine-link orientations, and then converting a complete three-by-three
block row to scalar absolute entries costs at most three. The geometric
sum at exponent (lambda) is at most sixteen times the sum at
exponent (2\lambda), because

\[
 \frac{1+e^{-\lambda}}{1-e^{-\lambda}}
 \le2\frac{1+e^{-2\lambda}}{1-e^{-2\lambda}}.
\]

It follows that the whole fine-Pfaffian contribution to (Phi'')
has the weighted scalar row and column bound

\[
 \sup_{e,A}\sum_{e',B}e^{\lambda\operatorname{dist}(e,e')}
            |g^2\partial_{e,A}\partial_{e',B}F(g\phi)|
                  \le48g^2A_2.
 \tag{14}
\]

Here the derivatives of (F) in (14) are with respect to its original
real logarithm argument. The factor (g^2) is the exact change from
that argument to (phi). No retained physical determinant enters it.
The Haar logarithm is on-site in link labels, so its contribution to
the commutator (2) is exactly zero.

### One explicit separation exponent

Take

\[
 \boxed{c=1/6816,\qquad
        \alpha=1/6979584000.}
 \tag{15}
\]

The exact denominator satisfies

\[
 6979584000=1024000\cdot6816,
 \qquad \alpha\le1/40,
 \qquad \alpha\le\lambda/192.
\]

For the gauge part, (e^{20\alpha}-1\le40\alpha), so (11)
contributes at most

\[
 6400\cdot40\alpha=\frac c4.
 \tag{16}
\]

For the Pfaffian part, for every nonnegative integer distance,

\[
 e^{\alpha d}-1\le\alpha d e^{\alpha d}
                   \le\frac{2\alpha}{\lambda}e^{\lambda d}.
\]

Equations (9), (14) and (15) bound its contribution by

\[
 \frac{96\alpha}{\lambda}g^2A_2
       \le48c\frac\alpha\lambda\le\frac c4.
 \tag{17}
\]

Thus (2) is checked, not assumed. Uniformly in the volume, cut shape
and positive interpolation parameters, the actual nonlinear good law obeys

\[
 \boxed{
 |\operatorname{Cov}_{\rm GOOD}(f,h)|
 \le13632\sum_{e,e'}
      e^{-\operatorname{dist}(e,e')/6979584000}
          \|\nabla_e f\|_{L^2}\|\nabla_{e'}h\|_{L^2}.}
 \tag{18}
\]

This theorem has a positive explicit radius and retains the original
physical product-ball boundary at every positive coupling in (9).

## 3. The complete finite-coupling quartic on GOOD

Use the complete matrix (D'=3-3QL^{-1}Q^\dagger) and the exact
three covariance terms in
[actual_compact_quartic.md](../../stage40_20261124/quartic/actual_compact_quartic.md),
equation (5). For arbitrary complete unit spinor-color rows at roots
(x,y), differentiation in the original logarithm coordinate gives

\[
 \|\partial_eD'(x,y)\|
 \le192M^2e^{20\lambda}
    e^{-\lambda[\operatorname{dist}(x,e)+\operatorname{dist}(y,e)]}.
 \tag{19}
\]

This is the earlier all-compact response estimate, with a harmless
additional factor (e^{2\lambda}) to use initial vertices instead
of link midpoints. It uses the full fine inverse and both hopping
endpoints; it holds throughout the signed mass interval. Passing to
the (phi) derivative costs exactly (g). The complete complex
three-component gradient is bounded by (sqrt3) times (19).

Choose (0<\nu<\min(\lambda,\alpha)). Use the same rooted
four-linear norm and geometric sum as the earlier packet, with

\[
 c_{\rm sum}=\min(\lambda,\alpha)-\nu,
 \qquad
 T_{c_{\rm sum}}=4e^{c_{\rm sum}}
       \left(\frac{1+e^{-c_{\rm sum}}}{1-e^{-c_{\rm sum}}}\right)^4.
 \tag{20}
\]

The five lengths joining the four external roots through two derivative
anchors form a connected network. Its length bounds the minimum
connecting-tree length in that rooted norm. After paying its weight,
sum successively over three external roots and the two derivative links;
each sum is bounded by (T_{c_{\rm sum}}). All three alternating
pairings and all three derivative directions are included. Consequently

\[
 \boxed{
 \|\text{complete logarithmic GOOD quartic}\|_{\mathrm{rooted},\nu}
 \le122688\,g^2(192M^2e^{20\lambda})^2T_{c_{\rm sum}}^5,
 \qquad122688=18\cdot6816.}
 \tag{21}
\]

No weak-coupling limit or formal Gaussian replacement was used in (21).
It is a bound on the complete finite-coupling coefficient after the
nonlinear good gauge integration. Spinor and color arguments remain
arbitrary complete vectors, not selected contractions.

The corresponding fourth coefficient of the density itself also contains
its exact disconnected quadratic products, as specified in the source
dictionary. Integrating the retained variables subsequently inserts its
complete physical Pfaffian. Neither operation changes which normalized
GOOD law has been bounded in (18)–(21).

## 4. Exact interface still required for C07

The full compact fourth logarithmic coefficient uses the same covariance
formula under the full compact averaged law. Equation (21) by itself
does not bound the difference of those covariances: a bare marginal-tail
error has no response-pair separation. The compact agent's rough-region
bridge must retain the normalized cut-good measure, the complete local
insertion weights and their rare factors before using (18).

In particular (18) may be used for bounded smooth or quasilocal
insertions with their actual derivative norms, including polynomial
inverse-coupling losses. It must not be asserted for a rough exterior
whose own energy was omitted. The explicit rough-exterior obstruction
continues to apply. C07 remains partial until that full bridge and the
declared coarse-field-domain estimate are proved and reviewed.
