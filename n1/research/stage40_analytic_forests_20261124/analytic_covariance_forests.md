# Analytic background attachments in a normalized Gaussian forest

24 November 2026. Human operator: Li Botao (lbotao399-stack).
AI author: ChatGPT (GPT-6.2). Wilson–Majorana route; task stage40-wilson,
[Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27),
C12/C13. Scientific input: canonical commit
3a1ef24ce9aa14136449c3935b159c9be1332f9c, and the exact first-step real
Gaussian theorem at b43e1d592b5721c401579274741b8564e5778a1b (PR 35).
Branch work/27-analytic-covariance-forests; new file scope
n1/research/stage40_analytic_forests_20261124/. First missing estimate:
actual analytic covariance-support attachments in a Gaussian forest,
including the covariance in the expectation, not just its explicitly
marked tree edges. Author proof; independent scope review pending.
No milestone is credited by this lemma alone.

## 1. Hypotheses and norms

Use the complete real gauge-coordinate spaces of the existing side-three
block. There are at most d_0=732 scalar coordinates per coarse cell.
The full even coefficient algebra has retained radius two and every
specified strictly positive original-source radius. The coefficient
norm always includes its scalar body. For analytic coarse background
coefficients, use an envelope for each Taylor/Grassmann coefficient
separately, uniform over the allowed real centers, then sum these
envelopes at the declared radii. All support weights below are on
the nearest-neighbor coarse-cell graph. A fine-site version uses the
81-site lift and the corresponding exponent reserve.

Suppose the complete real symmetric covariance is C=H^(-1), where
the complete Hessian H satisfies

\[
             h\mathbf1\le H\le M\mathbf1,\qquad 0<h<M.
\tag{1}
\]

Assume H is finite range R_0, including the actual background support
of each of its atoms. More precisely each scalar entry only depends
on the background in the connected R_0-neighborhood of its starting
cell and vanishes if its endpoints are more than R_0 apart. Assume
its analytic finite-range coefficient envelopes hold uniformly on
a positive coarse component radius, also uniformly in any step or
coupling parameter for which the conclusion is desired. Shrinking
this radius to rho>0 gives ||H(z)-H(0)|| <= h/2 throughout that
polydisc, uniformly in volume. This follows directly from the
coefficient row and column bounds. (A complex conjugate of a
coordinate is not inserted in the analytic continuation.)

Let the *exact* finite-volume expression be an expectation under the
normalized Gaussian C of a compatible gas of even activities F_i.
The original supports Y_i are finite connected sets, containing all
their integration variables, source locations and actual coarse
background arguments. For compatible activities the actual
integrated-coordinate sets are disjoint, and every incompatible pair
has intersecting original declared supports. Normalized independent
Haar variables can first be integrated inside their overlap components;
this is a coefficientwise contraction. Added covariance support paths
are not additional exclusions.

For every real center assume the coefficientwise activity bound

\[
 |[\,\zeta\,]F_i(x_i)|
 \le b_{i,\zeta}\exp(x_i^T V_i^+ x_i/2)
             \prod_{D\in{\cal D}_i}\mathbf1_D(x_i).
\tag{2}
\]

Here [zeta] means an actual canonical coarse Taylor and source coefficient;
b_i is the sum of its coefficient envelopes with all specified powers
of radii. V_i is the actual real positive cut matrix on its collar
Gamma_i, and V_i^+=V_i+(h^2/(4M))1_{Gamma_i} for rough activities.
For other activities use V_i^+=V_i=0. For every compatible family
require disjoint original collar blocks and

\[
 0\le V=\sum_i V_i,\qquad H-V\ge h\mathbf1 .
\tag{3}
\]

The cut-test indicators are on distinct complete real coordinate
blocks of dimension d_D. Every bad test implies squared norm >R^2
for a common R. These indicators, and any compact domains integrated
inside F_i, are fixed in the real integration coordinates; they
are not differentiated in the coarse variables. A rare compact
integral already inside b_i is separate from these test indicators.

The coefficientwise hypothesis (2) is important: a pointwise norm of
a whole polynomial without envelopes is not a substitute. The
extra diagonal in V_i^+ is a reserve for the coarse dependence of the
positive cut, not a change of the original physical density.

## 2. A finite core with a genuinely local covariance tail

Put S=1-H/M, q_0=1-h/(2M), and for an integer N>=1 set

\[
 T_N=M^{-1}\sum_{j=0}^{N-1}S^j,\qquad
 C=T_N+\sum_{k\ge1}T_N(S^N)^k .
\tag{4}
\]

The geometric identity is exact. On the real domain
1/M <= T_N <= C <= 1/h, as full matrix inequalities, since
0<=S<=1-h/M. Throughout the complex polydisc ||S||<=q_0<1.
For the finite powers S^j do not first expand every path and lose
the spectral cancellation. Assign an entire fixed connected box
around the initial cell to each matrix entry. Both its dependence
box and endpoint range have size bounded by (2jR_0+1)^4 with
the R_0 enlargement understood for the local H supports. We use the
larger number

\[
 v_N=(4NR_0+9)^4
\tag{5}
\]

for either row or column dependence and for the union of core
background arguments per active cell. There are at most 12v_N
coarse Pauli coordinates in such a box. Periodic identification
only decreases counts. Choose s_N<=rho/(48v_N) and
a_N<=log(2)/v_N. Cauchy's coefficient formula bounds the sum of
individual coefficient suprema of any scalar S^j entry at radius
s_N by 2 q_0^j: indeed (1-s_N/rho)^(-12v_N)<2. Its support weight
at a_N costs at most two. The same argument applies to columns.
For j=0 the identity has its on-site support. In particular an
explicit sufficient bound for the weighted row and column sums is

\[
 B_*={4d_0\over M}\sum_{j=0}^{\infty}
                (2jR_0+1)^4 q_0^j,\qquad
 r_N=4d_0(2NR_0+1)^4q_0^N
\tag{6}
\]

for T_N and S^N respectively. Enlarge R_0 at the outset if necessary
to include the background neighborhoods; (6) counts scalar
coordinates at endpoints, not just nonzero blocks. The convergent
series for B_* is a fixed finite constant (each summand a degree-four
polynomial times q_0^j). Multiplication of entries joins their
supports at the intermediate endpoint. Thus the entire tail of (4)
has actual connected background atoms with coefficientwise weighted
row and column bound

\[
                      B_* r_N/(1-r_N).
\tag{7}
\]

This argument proves actual supports of coefficient functions. It
does not infer those supports from a distance bound on a matrix entry.
The matrix is symmetric, including its analytic continuation. If
individual atom labels are oriented, keep all orientations in the
ordered sums; no symmetry of each separate label is needed.

## 3. Uniform positive Gaussian stability, including smoothing

Write kappa=h/M. Pick an even integer q>=4/kappa, p=q/(q-1),
c_0=1/(2M), and K=qe/c_0. Use a covariance forest interpolation
matrix: its diagonal is one, its off-diagonal between vertices is
the minimum edge parameter on the forest path (zero if not joined).
Schur multiplication by this matrix of block multipliers preserves
positive inequalities and the identity. Indeed it is the average
over threshold partitions of the operation that sets cross-block
entries to zero. For the restricted active coordinates of any
compatible family denote the interpolated core by T_{N,F}. It
satisfies 1/M <= T_{N,F} <=1/h.

Since T_N<=C and C^(1/2)V C^(1/2)<= (1-kappa)1, the same
positive-cut argument as in the pinned
[positive-cut theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b43e1d592b5721c401579274741b8564e5778a1b/n1/research/stage40_connected_20261124/curved/positive_cut_gaussian_stability.md)
gives

\[
  \|V^{1/2}T_{N,F}V^{1/2}\|\le1-\kappa .
\tag{8}
\]

Restriction to active coordinates does not change this statement
because V is supported there. The square root V^(1/2) is block
diagonal in the compatible partition. The diagonal reserve in (2)
has norm at most h kappa/4, so T_{N,F}^(1/2) V^+ T_{N,F}^(1/2)
is at most (1-3kappa/4)1. Our choice of q implies
1-p(1-3kappa/4)>=kappa/2. Consequently the tilted Gaussian has
precision >=h kappa/2 and its determinant ratio is at most
(2/kappa)^(rank V^+/2). The rank is at most d_0 times the
number of actual collar cells, not the number of attached
background or source sites.

For all simultaneous bad tests, use exponential Markov at
h kappa/8 on the union of their distinct coordinates. The tilted
covariance is at most 2/(h kappa), so its exponential moment
costs at most 2^(sum_D d_D/2). Define

\[
 w_i=b_i(2/\kappa)^{d_0|\Gamma_i|/(2p)}
              \prod_{D\in{\cal D}_i}
           2^{d_D/(2p)}e^{-h\kappa R^2/(8p)} .
\tag{9}
\]

Set Gamma_i empty for a bounded weak activity. All these inequalities
remain valid for arbitrary forest parameters. No factor proportional
to the exterior lattice volume occurs.

Split the core Gaussian into independent xi of covariance c_0 1
and psi of covariance T_{N,F}-c_0 1. For any multi-index mu
differentiate the convolution in xi, not the hard indicators in
F_i. The generating function exp(zx-z^2/2) gives the Gaussian
Hermite polynomial H_n. For even q its L^q standard normal bound
is (qe)^(n/2) sqrt(n!), by the pairing count on qn slots and
n^n<=e^n n!. Independence gives the product of the individual
coordinate factorials. Applying Hölder with p,q once to the
whole compatible product, using (8)-(9), proves for any derivative
multiplicities mu_a at the scalar coordinates a,

\[
 \left|\mathbb E\prod_i\partial^{\mu_i}
                 \widetilde F_i(\psi_i)\right|
 \le K^{|\mu|/2}\prod_a\sqrt{\mu_a!}\prod_i w_i .
\tag{10}
\]

Here the inequality is interpreted coefficient by coefficient
before the sum with radii, and the envelopes of the other factors
are multiplied. This is the same smoothing calculation as
sections 1-2 of the pinned
[Gaussian activity theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b43e1d592b5721c401579274741b8564e5778a1b/n1/research/stage40_connected_20261124/quartic/gaussian_activity_convergence.md).
We use the core, not the full covariance, for the actual integrals
in (10).

## 4. The additional covariance edges inside the expectation

The usual Gaussian forest formula inserts one covariance factor
C_{ab} and one derivative at each endpoint of each forest edge.
Previously the dependence of the remaining normalized Gaussian
expectation on the background was not assigned to actual supports.
The following Taylor expansion supplies it.

For a fixed finite compatible family and fixed forest parameters,
use the *exact* core T_N, not a pointwise numerical replacement,
as the covariance in the expectation. Expand the covariance tail
inside it with the normalized Gaussian heat identity

\[
 \mathbb E_{D+R} f
 =\sum_{m=0}^{\infty}{1\over 2^m m!}
    \sum_{a_1,b_1,\ldots,a_m,b_m}
       \prod_{j=1}^m R_{a_jb_j}\,
       \mathbb E_D\partial_{a_1}\partial_{b_1}
                    \cdots\partial_{a_m}\partial_{b_m} f .
\tag{11}
\]

Here D=T_{N,F}-c_0 1, R=(C-T_N)_F, and f is the product of
the differentiated convolutions. The sums are over ordered
scalar pairs, including diagonal pairs. The factor 1/2 is
essential. The identity differentiates the *normalized* Gaussian
density; the determinant is included. For a positive definite
covariance the heat identity follows by differentiating its
Fourier transform, or integrating its differentiated density by
parts. The convolution makes the derivatives legitimate even
for the original hard domains. For the complex continuation,
the finite-dimensional normalized Gaussian density with the
determinant branch through the real core is holomorphic and
integrable for a sufficiently small covariance perturbation.
The explicit margin below permits the Taylor series all the way
to the actual tail.

For locality, expand each entry of R in its true atoms (7).
The integral of each term is a function of the core background
within the enlarged support of the active cells, of the input
activity arguments, and of the actual attached tail atoms.
No unassigned background dependence remains. In taking its
coarse Taylor coefficients at a real center, the exact core
covariance itself varies. Apply (11) a second time to the
nonconstant series T_N(z)-T_N(0), with the same forest
multipliers. These additional core edges have support already
in the enlarged core boxes, while every genuine tail edge
retains its own support. Both kinds can be bounded by a common
nonnegative matrix of absolute coefficient weights W_ab.
To be explicit: assign to each tail atom its full weight
exp(4b |support|), and do the same to each nonconstant core atom
as an overcount. If the row and column sums of W are <=d_tail,
then all coefficients, including all arbitrary products of both
kinds, have the bound below. This is a coefficientwise expansion
of actual analytic functions, not an attempt to treat a moving
reference Gaussian as constant.

Let nu_a be the derivative count from the forest edges and mu_a
the derivative count from these additional pairs. From (10),

\[
 \sqrt{(\nu_a+\mu_a)!}
   \le 2^{(\nu_a+\mu_a)/2}
                     \sqrt{\nu_a!}\sqrt{\mu_a!}.
\tag{12}
\]

Each forest edge thus has factor 2K in place of K. The factors
2^m from (12) on the added pairs cancel exactly the 2^m in
(11). The remaining entire majorant for the additional edges is

\[
 \sum_{m\ge0}{K^m\over m!}
   \sum_{a_1,b_1,\ldots,a_m,b_m}
        \prod_{j=1}^m W_{a_jb_j}\prod_a\sqrt{\mu_a!}.
\tag{13}
\]

A dimension-independent summation of (13) is the central step.
For a standard one-dimensional real normal Z,

\[
       \sqrt{n!}\le2^n\mathbb E|Z|^n,\quad n\ge0 .
\tag{14}
\]

For n=0,1 this is immediate; the induction from n to n+2 uses
E|Z|^(n+2)=(n+1)E|Z|^n and
sqrt((n+1)(n+2))<=4(n+1). Use independent such Z_a on the
actual active scalar coordinates. Since sum_a mu_a=2m, (13)
is at most

\[
 \begin{split}
 \mathbb E\exp[4K\sum_{a,b}W_{ab}|Z_a Z_b|]
 &\le \mathbb E\exp[4K d_{\rm tail}\sum_a Z_a^2]\\
 &=(1-8K d_{\rm tail})^{-d/2}.
 \end{split}
\tag{15}
\]

Here d is the number of active scalar coordinates; the first
inequality uses 2|Z_a Z_b|<=Z_a^2+Z_b^2 and both row and column
bounds. This sum includes loops, repeated pairs and all
additional covariance derivative orders. Each term was bounded
with its coefficient-specific envelope before summing; the
independent Z_a give a *numerical majorant*, not a replacement
for the original correlated gauge law. In particular (15)
avoids a single total factorial that would destroy the support
norm for arbitrarily large activities.

Choose any fixed input support exponent 0<A<=1. Define

\[
 d_*=\min\{(32K)^{-1}, A/(64K d_0),
                   h\kappa/(128M^2), (16M)^{-1}\}.
\tag{16}
\]

Choose N once such that r_N<1/2 and (7)<=d_*/2.
With 0<4b<=a_N and 4b v_N<=A/4, shrink the common analytic
radius further to s<=s_N min(1,d_*/(2B_*)). Since the
nonconstant terms of T_N at radius s cost at most s/s_N times
its radius-s_N bound, their weighted row sum is <=d_*/2.
Thus d_tail<=d_* for every allowed real center. Formula (15)
is at most exp(8K d_* d)<=exp(A sum_i |Y_i|/8).
Every choice here is uniform in volume; N is fixed before g
is decreased. For a finite-range family with uniform H
hypotheses, these choices are also uniform in the step label.

For completeness the analytic Gaussian margin asserted in (11)
follows from the same choices. On the joint independent
(xi,psi) space the real precision after tilting by p V^+ on
xi+psi is at least h kappa/2; the argument is the equality of
the nonzero spectra of the two orders of the covariance square
root times the tilt. The covariance of psi has eigenvalues
>=c_0. A perturbation of its covariance by norm <=2d_* changes
its inverse by at most
8 M^2 d_* /(1-4 M d_*)<=16 M^2 d_*<=h kappa/8.
The determinant is nonzero by the Neumann bound. Hence the
density with complex covariance is analytic in a parameter
disc strictly containing the unit disc for the stated tail
and core perturbations. Integrable domination follows from the
remaining joint Gaussian margin. Taylor differentiation of the
normalized density gives (11), and the bound (15) proves its
absolute convergence after support and coefficient weights.
For infinitely many tail labels start with finite label sums,
then use these uniform majorants and dominated convergence.
No derivative acts on a moving domain.

## 5. Rooting the entire forest including background-only attachments

Let the elementary rooted input be

\[
 \epsilon=\sup_x\sum_{i:x\in Y_i}w_i e^{A|Y_i|}.
\tag{17}
\]

The exact Gaussian forest expansion is the forest formula of the
pinned Gaussian activity theorem, applied first to finite families.
After (11) its coefficients are supported on the union of original
activities, their core boxes, every forest-edge atom, and every
additional tail-edge atom. This union is connected for a connected
forest: every new atom meets an endpoint in an original activity
and contains a connected path of its own. An added pair joins two
already active coordinates, so it adds no integration coordinate.

Use exponent 4b on these unions. Core boxes cost at most
exp(4b v_N sum_i |Y_i|)<=exp(A sum_i |Y_i|/4).
The internal additional-edge sum (15) costs another
exp(A sum_i |Y_i|/8). Forest edges have row coefficient sum
at most B_f=4K B_* by (4), (7), (12) and r_N<=1/2.
To see the all-order remaining tree sum explicitly, root a tree
at one original activity with a marked incoming scalar coordinate.
If child messages per coordinate are bounded by epsilon,
the argument t at each coordinate is <=B_f epsilon.
The unordered child-list factorial distributes into coordinate
factorials, giving the two scalar series

\[
 \sum_{n\ge0}t^n/\sqrt{n!}\le e^{2t},\qquad
 \sum_{n\ge0}t^n\sqrt{(n+1)!}/n!\le e^{4t},
                    \quad 0\le t\le1/2 .
\tag{18}
\]

These follow from comparison to (1-t)^(-1) and (1-t)^(-2).
The full tree message from activity i is thus bounded by

\[
 w_i\exp[(3A/8+4d_0B_f\epsilon)|Y_i|].
\tag{19}
\]

Impose B_f epsilon<=1/2 and 4d_0 B_f epsilon<=A/2.
Equation (19) is then at most w_i exp(A|Y_i|), which proves the
depth induction and its monotone all-order limit using (17).
For a root without an incoming edge the first series in (18)
only improves the result. In this induction allowing repeated
or incompatible children only increases the nonnegative majorant;
the actual expansion retains every original compatibility rule.

We have so far bounded a connected forest with a root in one
of its *original* supports. A root at a distant coarse background
link must not be missed. Assign each connected forest term a
deterministic anchor z in one of its original supports (e.g. the
first cell in a fixed ordering). The sum with anchor z and
weight exp(4b|P|) is bounded by epsilon by (19). If x belongs
to its final connected support P, including all added paths,
then |P|>=dist(x,z)+1. Reserve two exponents to obtain

\[
 \boxed{\displaystyle
  \sup_x\sum_{P\ni x}e^{2b|P|}\|z_P\|
    \le S_{2b}\epsilon,\qquad
  S_{2b}=\left({1+e^{-2b}\over1-e^{-2b}}\right)^4 .}
\tag{20}
\]

The shortest periodic distance sum is bounded by the displayed
cover sum. This root conversion is applied after the full tail
sum; it does not presume endpoint decay of background-dependent
integrals.

In the forest formula different forest components have zero
covariance between them. Both the core and the tail interpolation
also have zero entries between them. Thus the expansion (11)
factors exactly across forest components, with their original
compatibility relation and independent Haar variables. It is
an exact gas of the Gaussian connected activities. New attachment
supports may intersect without creating a new exclusion.
If two such components are originally incompatible, they share
an original anchor and their new supports therefore intersect.
Impose S_{2b} epsilon<=b. The ordinary hard-core rooted-tree
induction of the pinned theorem, reserving exponent b for the
output and b for the child sum, yields

\[
 \boxed{\displaystyle Z=\exp W,\qquad
 \sup_x\sum_{P\ni x}e^{b|P|}
                     \|W_P\|_{2,s,\rho_l}
                  \le S_{2b}\epsilon.}
\tag{21}
\]

The branch is the connected logarithm from zero activities. All
scalar normalizations of the Gaussian expectations were kept in
(11); the explicit external Gaussian determinant in the physical
density remains an external reference and is not erased by
(21). Absolute convergence justifies the forest and hard-core
logarithm identities in the complete even algebra.

## 6. Rare contributions and limits of the result

Every original rough activity may be multiplied by an auxiliary
commuting mark. If epsilon_rough bounds the elementary sum of
activities carrying that mark, use radius epsilon_allowed/(2
epsilon_rough) with an available strict margin epsilon_allowed
in (17)-(21). More generally one can mark each primitive bad
component before its overlap grouping, using the corresponding
decorated-component majorant. The series with at least one
mark then has the extra small factor inverse to this radius.
This is an all-degree bound including source saturation, not
a statement about a mean action.

The additional-edge proof above is a new integration interface.
It addresses the actual background-support problem even for the
covariance inside a forest expectation, which is not covered by
merely adding supports to the explicit forest edges. It assumes
(2)-(3), the finite-range analytic Hessian, and the actual
compatible-gas identity. The accompanying Wilson application
uses the local staircase comparison, with its own coupled
curvature/coupling restriction. The lemma does not prove the
global compact stability of later interacting scalar references,
nor does it make the radius of an arbitrary rough kernel
uniform in the coupling. Those distinctions are needed for
full C12/C13 acceptance. No independent review is claimed here.
