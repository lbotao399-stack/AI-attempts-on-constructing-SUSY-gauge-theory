# A complete compact interaction algebra for the fine Majorana integral

**24 November 2026. Human operator: Li Botao. AI author: ChatGPT,
GPT-6 Astra Pro, hierarchical-source/extraction agent.**

Separately attributed AI reviews:
[root-agent review](../integration/compact_interaction_independent_review.md)
and
[compact-covariance-agent review](../compact/global_interaction_independent_review.md).
Both apply at the before-gauge-integration scope stated here.

This is a theorem about the full compact domain before the remaining gauge
average. It retains non-Gaussian interactions and every source coefficient.
It does not assert a connected bound after that correlated gauge average.

The actual specialization uses the complete Wilson lifted operator
`L=D_W(m)+Q^dagger Q`, `G=L^{-1}`, `|m|<=1/2592`, and all 244 nonforest
links per cell. The complete compact inverse/support construction is
[`global_compact_inverse_logarithm.md`](../compact/global_compact_inverse_logarithm.md).
The tree and coefficient-Gram inputs are the reviewed
[`non_gaussian_majorana_interface.md`](../../stage35_followup_20261124/gauge/non_gaussian_majorana_interface.md)
and
[`analytic_majorana_gram.md`](../../stage35_followup_20261124/gauge/analytic_majorana_gram.md).

## 1. Global coefficients with their actual finite supports

Work in the exact forest coordinates. All nonroot forest orbit matrices
are still compact variables; root frames are fixed parameters. A connected
support `Y` contains every link, orbit variable, field endpoint and source
anchor on which its coefficient depends. A link is assigned both endpoints.
All connecting paths in a coefficient are included. Winding occurrences
retain their complete paths before periodic sites are identified.

For a coefficient depending on these variables, use the supremum over
**every real compact center**, followed by the complete absolute Taylor
coefficient sum at the fixed positive component radius `s` of the compact
inverse theorem. The variable at a center is continued by its full matrix
exponential; inverse words are continued by inverse words. For orbit
variables the same convention applies, with a possibly smaller fixed
radius. Write this coefficient norm as `||f_Y||_s`. The radius-zero version
is the ordinary compact supremum, but the theorem below uses a positive
radius. No compact center is excluded.

For the complete canonical exterior polynomial

\[
 V_Y(U,\lambda,\eta)
 =\sum_{I,\alpha}v_{Y,I,\alpha}(U)\lambda_I\eta^\alpha,
 \qquad
 \|V_Y\|_{h,s,\rho}
 =\sum_{I,\alpha}\|v_{Y,I,\alpha}\|_s
                    h^{|I|}\prod_l\rho_l^{\alpha_l},             \tag{1}
\]

`I` is the full set of distinct fine Majorana coordinates in an ordered
monomial. `alpha` lists all external marks; odd powers are zero or one,
and bosonic source powers are unrestricted nonnegative integers. Every
mark radius `rho_l` is strictly positive. The sum includes the empty
coefficient and all mixed retained/source parities compatible with total
evenness.

Submultiplicativity holds before and after the compact supremum:

\[
 \|V_YW_Z\|_{h,s,\rho}
 \le\|V_Y\|_{h,s,\rho}\|W_Z\|_{h,s,\rho},\qquad
 e^{b|Y\cup Z|}\le e^{b|Y|}e^{b|Z|}.                            \tag{2}
\]

For disjoint supports their union need not be connected. They are assigned
to that disconnected union until a covariance or another actual connecting
support joins them; a connected-support assertion is made only after the
tree construction below. This prevents multiplication from silently
inventing a connection.

The rooted representation norm used below is

\[
 \|V\|_{b,h,s,\rho}^{\rm rooted}
 =\sup_x\sum_{Y\ni x}e^{b|Y|}\|V_Y\|_{h,s,\rho}.
                                                                    \tag{3}
\]

One may take the infimum over exact support representations. Uniformly
convergent sums of local coefficient functions complete this space. The
full even coefficient algebra is commutative. No assertion is made that
the canonical coefficient norm is invariant under an arbitrary unitary
field change: the supremum over all actual compact frames is part of its
definition.

## 2. The actual compact covariance meets the hypotheses

The compact inverse theorem supplies finite connected coefficient atoms
for the actual `G`, its covariance `GC^{-1}`, and the entire scalar
`log(Pf(CL)/Pf C)`, on the signed bare-mass interval above. Its radius and
support exponent are strictly positive and independent of volume. Choose
`a>0` so that `1024a` lies below that proved support exponent, and use the
same or a smaller positive radius.

Let `Lambda>=1` bound the resulting complete scalar-entry row and column
norms of `G` and `GC^{-1}` at support exponent `128a`; increase it to
include their rooted norms if necessary. These are sums of compact
suprema of actual local coefficients, not a supremum of a sum of
pointwise matrix entries. Thus

\[
 \sup_i\sum_{j,Y}e^{128a|Y|}
                \|(GC^{-1})_{ij;Y}\|_s\le\Lambda.              \tag{4}
\]

The complete constant forest average has coefficient `1/9` at each of its
81 sites. Assign the actual path of length at most eight to each endpoint
pair. Its row and column coefficient bound is

\[
 Q_{\rm row}=9e^{1152a}.                                      \tag{5}
\]

This use of the existing constant does not identify two different forest
orders. The original increasing-coordinate forest remains the one being
integrated.

For the original source list, write `eta_* = F(U,Omega) eta`, including
all exact orbit dependence. Require its complete row, column and rooted
marked coefficient bounds at exponent `128a` to be at most a number
`r<=1`. This is a norm-radius condition on the stated source algebra.
It changes no source polynomial and removes no coefficient. A finite
source family whose unweighted bounds are finite always has strictly
positive radii satisfying it. A uniform family requires a uniform bound
on the actual full map `F`; no physical source-normalization theorem is
inferred from choosing radii.

For example the complete original site-source family has local orbit
matrix `Ad(Omega_x)` in its source map. Each row and column has entry sum
at most `sqrt(3)` on the real compact domain. All 81 site paths in one
cell, with all twelve rows, have finite connected supports of at most
nine sites. Their complex exponential coefficient majorants are finite
at the stated radius. Hence this complete family has a uniform positive
radius; an extensive Hilbert sum of all site rows is not required.

## 3. Why the coefficient Gram estimate survives the global compact norm

The proof of the reviewed analytic Gram lemma uses a sum of coefficient
vector norms and submultiplicativity, rather than the location of a
particular chart center. It therefore applies to (1)–(4). Explicitly, in
its auxiliary Hilbert factorization use the complete covariance rows
divided by `sqrt(Lambda)`, together with the constant endpoint vectors
of norm `sqrt(Lambda)`. The skew bilinear matrix in that factorization
has norm `1/2`. The sum of norms of all support/Taylor coefficient vectors
in one complete row is at most `2 sqrt(Lambda)`.

Expand those vectors one row at a time, before applying the ordinary
scalar Gram determinant inequality. Multilinearity of the Pfaffian then
gives, for a residual Wick coefficient with `n` fields,

\[
 \|\operatorname{Wick}_n(GC^{-1})\|_{\rm attachment}
 \le (2\Lambda)^{n/2}.                                       \tag{6}
\]

The endpoint supports are already charged to the original fields.
Every additional coefficient support is connected and contains the
endpoint to which it attaches. Compact suprema can be taken termwise
in this calculation. One does not infer (6) by taking a square root of
a Banach-algebra determinant estimate.

The positive tree interpolation has a positive semidefinite replica
matrix with diagonal one. Tensoring each coefficient vector with its
unit replica vector leaves the bound unchanged for every number of
vertices. This is the precise import from Salmhofer–Wieczerkowski,
[arXiv:math-ph/9909002](https://arxiv.org/pdf/math-ph/9909002), Theorem 3.
Their scalar-free effective-action seminorm is not used to discard the
vacuum term. The rooted scalar part is handled by anchoring an interaction
support, as in the reviewed full Majorana proof.

## 4. Complete non-Gaussian integration on the entire compact domain

Keep an arbitrary real scalar gauge energy separate and exact. It may
include a scalar part of a previous interaction of any size. In the
remaining complete even activity `V`, allow all quadratic, fourth,
sixth and higher fermion degrees, all marks, and its scalar term if that
term is to be treated perturbatively. Assume

\[
 \epsilon=\|V\|_{1024a,h,s,\rho}^{\rm rooted},\qquad
 h=1+2\sqrt\Lambda+\Lambda(2\sqrt3 Q_{\rm row}+1).              \tag{7}
\]

The retained field radius is two. The exact mean and residual Gram
radius satisfy

\[
 \|\sqrt3GQ^\dagger\chi-GC^{-1}\eta_*\|_{
       \rm coefficient,row}
       \le\Lambda(2\sqrt3Q_{\rm row}+r),\qquad
 \sqrt{2\Lambda}<2\sqrt\Lambda.                               \tag{8}
\]

Use the following explicit constants, with their existing support
budgets unchanged:

\[
\begin{aligned}
 C_{\rm sub}
 &=2^{20}(1+a^{-1})^2e^{16a}
       \left(\frac{1+e^{-a}}{1-e^{-a}}\right)^8,\\
 B_f&=\frac{18\Lambda}{(8a)^2h^2},\\
 C_F&=C_{\rm sub}^2
   \left[32e^{16a}
       \left(\frac{1+e^{-8a}}{1-e^{-8a}}\right)^4\right]
   \left[\frac{16}{a}e^{4a}
       \left(\frac{1+e^{-2a}}{1-e^{-2a}}\right)^4\right]\\
 &\hspace{8mm}\cdot
   \left[1024(1+a^{-1})e^{4a}
       \left(\frac{1+e^{-a}}{1-e^{-a}}\right)^4\right].          \tag{9}
\end{aligned}
\]

These are the constants of the reviewed curved operator's equations
(8), (12), now with the actual global compact coefficient bound (4).
There is no stationary-mean or whitening substitution in this theorem,
so its additional bosonic substitution factors are conservative reserves.
The base tree lemma at parameter `8a` spends `64a` of the input support
weight. The remaining weight pays source attachments and residual
background rooting exactly as in the coefficient Gram lemma. No
small-curvature domain is used in these steps.

If `16 B_f epsilon <= 1`, the exact complete fine Gaussian logarithm

\[
 W(U,\chi,\eta)=
 \log\int d\mu_{GC^{-1}}(\xi)
  \exp V\left(U,\xi+\sqrt3GQ^\dagger\chi-GC^{-1}\eta_*,\eta\right)
                                                                    \tag{10}
\]

has an absolutely convergent connected representation satisfying

\[
 \boxed{
 \|W\|_{4a,2,s,\rho}^{\rm rooted}
 \le\frac{C_F\epsilon}{1-8B_f\epsilon}
 \le2C_F\epsilon .}                                         \tag{11}
\]

Here the logarithm is the branch continued from `V=0`, including its
entire scalar coefficient. The proof is the positive tree identity,
(6)–(8), and the tree-incidence sum

\[
 \sum_{T\ \mathrm{labelled\ tree}}\prod_{v=1}^p d_v!
 =(p-2)!\binom{3p-3}{p-2}\le(p-2)!8^{p-1}.                    \tag{12}
\]

Every tree covariance and residual coefficient carries its actual
connected background support. Their unions are connected after the
tree is attached. Rooting an extra piece uses the endpoint count
`12|Y|`, the inequality `12|Y|e^{-a|Y|}<=12/a`, and the position sum
appearing in (9). These are the same counts as in the reviewed proof;
taking the additional supremum over compact centers does not change
them. Equations (6) and (12) prevent a factorial loss in arbitrarily
high fermion degree.

The complete, unnormalized fine Berezin identity is

\[
\begin{aligned}
 &\int d_C\lambda\,K_Q(\chi,\lambda)
      e^{-\lambda^TCD_W(m;U)\lambda/2+
                         \eta_*^T\lambda+V(U,\lambda,\eta)}\\
 &=3^{-6V_c}\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}C}
   \exp\left[
     -\frac12\chi^TCD'\chi
     +\sqrt3\eta_*^TGQ^\dagger\chi
     -\frac12\eta_*^TGC^{-1}\eta_*+W(U,\chi,\eta)\right],\\
 &D'=3\mathbf1-3QGQ^\dagger .                                \tag{13}
\end{aligned}
\]

The minus sign of the last mean in (10) and of the contact in (13)
uses the original convention with `eta` on the left. The full fine
Pfaffian is positive on the signed mass interval and remains in the
subsequent compact law. Nothing in (10)–(13) uses an inverse of the
physical retained `D'`; all its possible zero modes remain.

For every fixed retained degree and every fixed source multi-index,
(11) gives its complete coefficient bound by division by the
corresponding positive radii. At any retained radius `h_chi<=2`, the
sum of all retained degrees at least `n` is at most

\[
 (h_\chi/2)^n\frac{C_F\epsilon}{1-8B_f\epsilon}.               \tag{14}
\]

The scalar, quadratic, fourth and all higher parts are all retained in
(13). Equation (14) is a coefficient bound, not a replacement of the
effective density by a finite collection of degrees.

## 5. Actual membership and the precise stability statement

For the first physical Wilson step, use the full scalar Wilson action
as the exact gauge energy and the actual `D_W(m)` as the quadratic
reference. Then `V=0` belongs to (7) for every complete compact field
and `W=0`. The reference Pfaffian, `D'(U)`, source cross term and
contact in (13) are nevertheless nonconstant functions of the compact
fine links; none is replaced by its mean.

For a nonzero input satisfying the global norm, (11) is a uniform map
from that complete activity to another complete compact activity. It
has an explicit input/output radius loss and does not assert that the
output obeys the original stronger input norm again. The theorem's
actual Wilson specialization is the first lifted block. At later
depths the current curved reference has only a small-curvature gap;
an all-compact gap and support estimate there cannot be obtained by
renaming the depth-zero operator.

The remaining full compact gauge integral is addressed in the companion
[`full_compact_density_and_reference_change.md`](full_compact_density_and_reference_change.md).
Its density bound and its missing connected-logarithm estimate are kept
separate. This is a new complete input class for C12/C13; it is not
post-gauge C13 completion or C15 induction.
