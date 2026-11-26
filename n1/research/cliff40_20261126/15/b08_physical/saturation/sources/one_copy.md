# The complete connected logarithm of the one-copy compact integral

**24 November 2026. Human operator: Li Botao. AI author: ChatGPT,
GPT-6 Astra Pro, hierarchical-source/extraction agent.**
Independent review is attributed separately.

The all-order argument is independently reviewed in
[one_copy_logarithm_independent_review.md](../compact/one_copy_logarithm_independent_review.md).
The exact actual parameter domain is given in
[one_copy_parameter_selection.md](../quartic/one_copy_parameter_selection.md)
with a separate
[parameter review](one_copy_parameter_independent_review.md).

This argument turns the actual integrated bad-block measures into an
all-degree connected logarithm. The retained Majorana radius is two;
every original source has a strictly positive radius. The complete
scalar normalization and the actual independent forest Haar variables
are retained.

The abstract statement also applies to a coefficient algebra of local
analytic background functions. Its actual specialization below is, at
present, uniform over **fixed real coarse backgrounds**. Dependence of
the whitening center and matrix on that background is not assigned a
finite support by this theorem. Section 8 records this remaining C13
interface precisely.

## 1. The coefficient algebra and the exact elementary objects

Use the whole coarse cells and exact product variables of
[one_copy_bad_block_bound.md](../quartic/one_copy_bad_block_bound.md):
732 real fluctuation coordinates and 80 independent normalized forest
Haar variables per cell. A declared support contains every integration
variable and every retained or original-source endpoint of its factor.
When necessary it also contains an actual connecting path. A variable
on that path may have trivial dependence; it is nevertheless included
in the good indicator and in all support counts.

Use the complete even exterior algebra, with its canonical coefficient
norm at retained radius two and at the specified positive original-source
radii. Commuting marks, if present, use their complete absolute power
series at their specified positive radii. Thus, for an even element,

\[
 \|F\|_{2,\rho}
   =\sum_{I,\alpha}|F_{I,\alpha}|\,2^{|I|}
                         \prod_l\rho_l^{\alpha_l},
 \qquad
 \|F_1F_2\|_{2,\rho}\le\|F_1\|_{2,\rho}\|F_2\|_{2,\rho}.
                                                               \tag{1}
\]

Here \(I\) specifies the distinct retained coordinates in a canonically
ordered monomial, and \(\alpha\) records every original mark. Odd
exponents are zero or one. The empty coefficient is included.
All factors have total even parity, so multiplication in this algebra
is commutative. The following proof uses only this fact, completeness,
and the displayed norm inequality.

There are two kinds of elementary objects.

1. A connected nonempty set \(B\) of bad centers carries its full collar
   \(\Gamma_B\) and the finite, coefficient-valued measure
   \(d\nu_B^{\rm decorated}\). Its total variation in (1) is at most
   \(\|\nu_B^{\rm decorated}\|\). Distinct such measures can occur
   together only when their collars are disjoint.
2. A labeled weak factor \(w_X\) has a finite connected declared support
   \(X\) and is bounded on all integration variables by
   \(\|w_X\|_{\infty,2,\rho}\). Multiple labels may have the same support;
   each original label occurs at most once in the product.

Outside all bad collars the reference is the normalized good-cell
Gaussian measure times its full normalized forest Haar measure. Both
references have mass one. The exact one-copy identity is

\[
\begin{split}
\Xi={}&
 \sum_{\substack{\{B_1,\ldots,B_k\}\\
                    \Gamma_{B_i}\ {\rm pairwise\ disjoint}}}
 \int\prod_{j=1}^k d\nu_{B_j}^{\rm decorated}
       \prod_{x\notin\cup_j\Gamma_{B_j}}
                          d\gamma_{r,x}\,dH(\Omega_x)
       \prod_X(1+w_X).
\end{split}                                                     \tag{2}
\]

The empty collection occurs. The relative physical integral includes
the exact factor \(p_r^{V_c}\) multiplying (2), as well as all previously
recorded Jacobians, classical constants, and fine Pfaffian constants.
These factors have not been set equal to one.

For \(b>0\), define the elementary rooted sum

\[
\begin{split}
\varepsilon={}&\sup_x\left[
 \sum_{B:\,x\in\Gamma_B}
       e^{3b|\Gamma_B|}\|\nu_B^{\rm decorated}\|
 +\sum_{X:\,x\in X}
       e^{3b|X|}\|w_X\|_{\infty,2,\rho}\right].
\end{split}                                                     \tag{3}
\]

The sums include every label, support, and coefficient degree.

## 2. Statement and exact grouping

If

\[
                         \varepsilon\le b/4,                 \tag{4}
\]

then the exact integral (2) has a connected representation

\[
 \Xi=\sum_{\{P_1,\ldots,P_k\}\ {\rm disjoint}}
                                  \prod_{j=1}^k z(P_j),
 \qquad
 \log\Xi=\sum_{P\ {\rm connected}}(\log\Xi)_P,                \tag{5}
\]

where the empty product equals one and

\[
\begin{split}
 \sup_x\sum_{P\ni x}e^{2b|P|}\|z(P)\|_{2,\rho}
       &\le\varepsilon,\\
 \boxed{\displaystyle
 \sup_x\sum_{P\ni x}e^{b|P|}\|(\log\Xi)_P\|_{2,\rho}
       \le\varepsilon.}
\end{split}                                                     \tag{6}
\]

The branch of the logarithm is the analytic branch starting at zero
when all elementary objects have zero weight. For the actual real
zero-source Wilson integral it is the ordinary real logarithm.
The estimates are uniform in the number of cells.

To obtain the first identity, expand the product in (2). For every term,
make a graph whose vertices are its bad-block objects and its chosen
weak labels. Join two vertices whenever their declared supports
intersect. A graph component has connected support, the union of its
vertex supports. Distinct components have disjoint supports. The
normalized product reference and the disjoint block measures therefore
factor exactly over graph components, including every forest Haar
variable. Define \(z(P)\) to be the sum of the integrals of the components
with union \(P\).

This regrouping introduces no additional independence assumption about
the original correlated gauge law. Independence is used only for the
explicit product reference and the disjoint elementary measures in
(2). All weak labels joining two bad collars remain in the graph.
All constraints that bad collars be disjoint and that weak labels not
repeat are retained in the exact definition of \(z(P)\).

## 3. First tree estimate: elementary objects to polymer activities

For this proof only, an elementary label has support \(Y\) and
nonnegative majorant \(w\), equal to the appropriate summand norm in
(3). The norm of a component integral is at most the product of these
majorants. Indeed, integrate each block using its coefficient total
variation, take the supremum of every weak factor, and integrate the
remaining probability measures. The coefficient norm (1) is
submultiplicative.

Every finite connected overlap graph contains a spanning tree. Dropping
the distinct-label and block-compatibility restrictions can only
increase this nonnegative tree majorant. For a specified root label,
the sum of rooted labeled trees with vertex weight
\(w e^{2b|Y|}\) is the increasing limit of

\[
\begin{split}
 T^{(0)}(Y)&=w e^{2b|Y|},\\
 T^{(n+1)}(Y)&=
 w e^{2b|Y|}
 \exp\!\left[\sum_{\substack{Y'\ {\rm with\ its\ label}\\
                              Y'\cap Y\ne\varnothing}}
                         T^{(n)}(Y')\right].
\end{split}                                                     \tag{7}
\]

The factorials in the exponential count unordered children of a rooted
tree. Equivalently, for \(k\) additional labeled vertices the standard
factor is \(1/k!\). Allowing coincident labels in this upper bound
includes, rather than omits, each original connected collection.

Induction gives

\[
                T^{(n)}(Y)\le w e^{3b|Y|}.                  \tag{8}
\]

For the induction step, the exponent in (7) is at most

\[
 \sum_{x\in Y}\sum_{Y'\ni x}w'e^{3b|Y'|}
       \le |Y|\varepsilon\le b|Y|.                           \tag{9}
\]

For a union containing a specified cell, choose any elementary label
whose support contains that cell. Summing over all choices is an upper
bound. Also \(e^{2b|\cup Y|}\le\prod_Y e^{2b|Y|}\). Thus (7)--(9) give
the first inequality in (6). The factor \(1/(k-1)!\) obtained after
choosing a root is exactly the rooted-tree counting factor; no
factorial depending on the fermion or source degree has been introduced.

## 4. Second tree estimate: the complete logarithm

The logarithm of the hard-core polymer sum in (5) has its usual
connected-graph coefficients. For a specified ordered collection of
polymers, the absolute value of that scalar coefficient is bounded by
the number of spanning trees of its intersection graph. This is the
hard-core Penrose bound, proved in Fernández--Procacci,
*Cluster expansion for abstract polymer models. New bounds from an old
approach*, [arXiv:math-ph/0605041](https://arxiv.org/pdf/math-ph/0605041),
Proposition 5 and equations (4.3)--(4.6). The primary paper was opened
and checked. Its Kotecký--Preiss formulation (2.15) gives the same
sufficient condition used here.

Apply the rooted-tree induction a second time, now with vertex weights
\(e^{b|P|}\|z(P)\|_{2,\rho}\). The proposed upper bound is
\(e^{2b|P|}\|z(P)\|_{2,\rho}\). For every root polymer,

\[
 \sum_{P':\,P'\cap P\ne\varnothing}
       e^{2b|P'|}\|z(P')\|_{2,\rho}
 \le |P|\varepsilon\le b|P|.                               \tag{10}
\]

The same induction therefore converges. Rooting a connected logarithm
cluster at any polymer containing the specified cell proves the second
inequality in (6). Its support is the union of the intersecting
polymers and is connected.

First perform these operations with finitely many elementary labels
and source degrees. Equations (8) and (10) are bounds for the complete
nonnegative absolute sums and are independent of those restrictions.
Their monotone limits establish absolute convergence in (1), allow
the restrictions to be removed, and justify all regroupings. The exact
identities follow by analytic continuation of their convergent series
from zero elementary weights. On the actual nonnegative zero-source
law, positivity fixes the same branch. No reciprocal physical partition
function has been assumed bounded in this argument.

## 5. All degrees, connected spatial bounds, and normalization

Equation (6) is a single bound on all degrees simultaneously:

\[
 \sup_x\sum_{P\ni x}e^{b|P|}
   \sum_{I,\alpha}|[(\log\Xi)_P]_{I,\alpha}|\,
                      2^{|I|}\prod_l\rho_l^{\alpha_l}
       \le\varepsilon.                                    \tag{11}
\]

For a specified nonempty monomial, every assigned support contains all
its endpoints. Let the smallest number of cells in a connected set
containing these endpoints be the integer used in the following
exponential. Equation (11) gives its complete coefficient bound

\[
 |[\log\Xi]_{I,\alpha}|
 \le \varepsilon\,2^{-|I|}
       \prod_l\rho_l^{-\alpha_l}
       \exp[-b\,(\text{smallest connected endpoint support size})].
                                                               \tag{12}
\]

The canonical coefficient convention in (1) is essential: the bound
does not replace a coefficient by a multilinear tensor with an
unrecorded factorial. Every induced fourth, sixth, and higher fermion
term, and every mixed original-source contact, occurs in (11).

For the actual real nonnegative zero-source law,

\[
 |\log\Xi(0,0)|\le V_c\varepsilon,\qquad
 e^{-V_c\varepsilon}\le\Xi(0,0)\le e^{V_c\varepsilon}.       \tag{13}
\]

The exponential dependence on volume in this scalar partition bound
is recorded. Its local logarithm is bounded by (11); it is not an
unbounded normalization ratio hidden in an activity.

Extract only the exact retained quadratic at the stationary field,
\(q_{\chi\chi}(U(v),\chi)\), as in the bad-block lemma. The normalized
complete source identity is then

\[
 \frac{\rho_{\rm out}(\bar U,\chi,\eta)}
      {\rho_{\rm out}(\bar U,0,0)}
 =\exp\!\left\{
      q_{\chi\chi}(U(v),\chi)
       +\log\Xi(\chi,\eta)-\log\Xi(0,0)\right\}.             \tag{14}
\]

This is an identity for the lifted zero-retained-field normalization.
The original physical normalization still requires the full retained
Majorana integral of this density. It is not replaced by the lifted
normalization. In the unnormalized identity, \(p_r^{V_c}\), every
Berezin factor, the full fine Pfaffian, the real coordinate determinant,
and all scalar constants remain as in the exact change of variables.
Subtracting the scalar logarithm in (14) retains every nonempty source
coefficient and every coincident contact.

## 6. Actual weak source factors and complete interacting inputs

The exact compact quadratic splits as

\[
 q_2(U,\Omega,\chi,\eta)-q_{\chi\chi}(U(v),\chi)
 =\big[q_{\chi\chi}(U,\chi)-q_{\chi\chi}(U(v),\chi)\big]
       +q_{\eta\chi}(U,\Omega)+q_{\eta\eta}(U,\Omega).
                                                               \tag{15}
\]

All terms, including the last contact term, are the actual ones in
[global_compact_sources_and_surgery.md](../compact/global_compact_sources_and_surgery.md).

For the retained quadratic difference, put every short atom touching
a bad center into that center component's decorated measure. A short
atom cannot touch two different bad components: its complete support
lies in both relevant collar balls, which would make those balls
overlap. Its cost is exactly the finite \(K\) in equations (13)--(14)
of the bad-block lemma, at retained radius two. The remaining short
atoms have good Mayer factors with the good indicator on their entire
declared support. Their complete norm is small by the actual compact
analytic difference estimate. Every long difference has its global
small tail and is a weak factor. All source endpoints are included in
the collars and support counts.

The two terms with original sources can instead be kept entirely in
the weak factors. They need not be included in a bad-block measure.
At any fixed initial positive original-source radius let their complete
compact rooted norm be \(J_\eta\). Multiplying each such radius by
\(0<\zeta\le1\) bounds this full norm by \(\zeta J_\eta\), since each
monomial has at least one original source. This changes no source
function or coefficient. The full canonical polynomial and every
actual forest Haar variable still occur in (2). In particular there
is no loss of the retained radius two.

The finite-range change enlarges an original support \(Y\) to the union
of the radius-\(R_N+2\) neighborhoods of its cells and endpoints.
With \(v_N=(2R_N+5)^4\), its cell count is at most \(v_N|Y|\), and a
fixed transformed cell can be charged to at most \(81v_N\) original
fine roots. Thus, whenever \(3bv_N\) is below the available original
support exponent, a complete compact rooted norm \(J\) gives the
transformed rooted bound

\[
                           81v_N J.                        \tag{16}
\]

This statement concerns the fluctuating variables and external
endpoints. It makes no support assertion about the fixed real center
or the coefficients of \(T_N\).

For an atom \(A\) in the even coefficient algebra,

\[
 \|e^A-1\|\le \|A\|e^{\|A\|}.
                                                               \tag{17}
\]

Consequently a transformed potential rooted sum at most \(1/2\)
gives a weak-factor rooted sum at most twice that potential sum.
For example the entire original-source family contributes at most
\(162v_N\zeta J_\eta\), provided \(81v_N\zeta J_\eta\le1/2\).
Any required positive fraction of the budget \(b/4\) is achieved by
an explicit strictly positive \(\zeta\).

There is also a complete nonempty interacting input family.
Let \(W\) be the full result of the non-Gaussian fine Majorana theorem
in [global_compact_interaction_algebra.md](global_compact_interaction_algebra.md),
including its scalar term and every higher fermion/source degree.
If its full compact rooted norm is \(\varepsilon_W\), its globally
weak factors \(e^{W_Y}-1\) contribute at most

\[
                      162v_N\varepsilon_W                 \tag{18}
\]

under the same support-exponent reserve and
\(81v_N\varepsilon_W\le1/2\). Hence the actual bare member \(W=0\)
and an explicit open ball of complete non-Gaussian interactions satisfy
the theorem. The exact scalar reference remains the actual bare lifted
law; any scalar part of \(W\) is retained as a weak factor. A large
scalar change of reference is not included in (18) without a separate
stability proof.

## 7. Integrated bad weights and a noncircular one-step choice

At the support exponent \(3b\), equations (15)--(16) of the bad-block
lemma give a sufficient condition for the bad contribution in (3)
to be at most \(b/8\):

\[
\begin{split}
 r^2&\ge2928,\qquad \epsilon_{\rm s}+\epsilon_{\rm l}\le1,\\
 \frac{\alpha r^2}{2}
 &\ge H_N+K+n[\log2+1+366\log(1/\alpha)]+3bn
                  +\log(2\Delta^2+16n/b).
\end{split}                                                     \tag{19}
\]

Here every symbol on the right is the explicit actual collar constant
of that lemma. In particular the cost is proportional to the entire
collar volume \(n\), not only its logarithm. The positive \(r\) in
(19) is fixed before the lattice volume.

Choose the finite inverse-square-root degree, short support cutoff,
and \(b>0\) so that the complete residual quadratic and both long
scalar/retained-source tails use less than the remaining weak budget.
Then choose \(r\) by (19), and choose the strictly positive coupling
interval, original-source radii, and \(\varepsilon_W\) so that the
complete weak contribution is at most \(b/8\). These last restrictions
are explicit inequalities on the full coefficient norms, not
restrictions to a fixed fermion degree.

For existence without circular choice, take the short support cutoff
to grow linearly with the trial integer \(N\), choose
\(b\le\min\{a/(12v_N),1/(12n)\}\), and define \(r\) by the right
side of (19). All collar and radius costs then grow at most
polynomially in \(N\), with logarithmic factors. The complete
whitening error and the original compact atom tails decrease
exponentially in \(N\). The residual quadratic can therefore be
made small after its connected-path weight and \(r^2\) cost have
both been included. One finally fixes the least integer satisfying
all displayed residual/tail inequalities, and only then restricts
\(g>0\), \(\zeta>0\), and \(\varepsilon_W>0\). The detailed constants
for this actual specialization are supplied in
[one_copy_parameter_selection.md](../quartic/one_copy_parameter_selection.md)
and checked in
[one_copy_parameter_independent_review.md](one_copy_parameter_independent_review.md).
No estimate is taken at a volume-dependent cutoff.

This proves a genuine whole compact, all-degree connected estimate
once those finite explicit inequalities are met. The proof does not
use two-copy covariance bounds to infer higher cumulants.

## 8. What is established, and the remaining joint-background gate

For every admissible fixed real coarse field, the exact compact
one-copy integral has the all-degree logarithm (11), a volume-uniform
connected spatial norm, retained radius two, strictly positive
original-source radii, and the explicit complete interacting input
ball (18). The exact scalar and physical-normalization identities
are (13)--(14). This is stronger than the complete coefficient-wise
cumulant formula already published in
[full_compact_cumulants.md](../../stage40_20261124/extraction/full_compact_cumulants.md):
the new bound sums all degrees and connected supports at once.

The full C13 joint norm additionally requires local analytic dependence
on the actual coarse background. In the present variables \(v(\bar U)\)
and \(T_N(\bar U)\) depend on that background. A coefficient may be
spatially small between its external endpoints while depending on
distant coarse links. Equations (6) and (16) do not remove that
dependence.

The abstract proof above applies unchanged if each elementary
coefficient and block measure has a complete positive-radius
coarse Taylor expansion with its **actual connected background
support**, and the same bound (3) holds in that enlarged coefficient
norm. Establishing these hypotheses for the actual moving center,
finite whitening map, and hard compact domain is a remaining theorem.
Freezing a real center, obtaining a numerical bound uniform over
centers, or taking a Cauchy estimate in an unspecified neighborhood
does not establish it.

The published operator classification and exact forest-symmetry
insertions remain
[forest_symmetry_and_channels.md](../../stage40_20261124/extraction/forest_symmetry_and_channels.md).
No symmetry is added by the regrouping (5). Repeated-scale
invariance of the complete input family and construction of the
critical trajectory remain C15 and the later milestones. No
physical source uniform-integrability result required by C14 is
inferred from the positive bookkeeping radii used in (1).

The proved extension to all coarse Taylor responses on each fixed
patch is
[original_variable_coarse_response.md](original_variable_coarse_response.md).
Its positive analytic radius and complete mixed bound do not remove
the actual base-support condition just stated; the
[independent scope review](../compact/coarse_response_scope_review.md)
checks this distinction against the pinned C10/C11 definitions.
