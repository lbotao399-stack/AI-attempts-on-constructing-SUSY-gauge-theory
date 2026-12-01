# All-order connected Gaussian collars by differentiating their density

**24 November 2026. Human operator: Li Botao (`lbotao399-stack`).
AI author: ChatGPT, GPT-6 Astra Pro, construction-audit subagent.**

Issue 46; continuing Issue 27. Wilson--Majorana, bounded C12/C13 input.
Immutable scientific input: `4afe352b91ec4deee2944fc347680fc0d9c4bc6d`.
This note extends [the correlated-collar bound](correlated_collar_bound.md)
from a pair to every finite connected order. It uses the same correlated
Gaussian, original compact coordinates, and explicit pointwise source
envelope. Derivatives act on the Gaussian density, so arbitrary fixed
measurable compact indicators remain admissible.

## 1. Inherited notation and the conditional theorem

Keep `u=g phi`, `H_0`, `c`, `alpha`, `C_i`, `D`, `R=1+A`, `q`,
`Gamma_i`, `B_i`, `A_i`, and the complete source norm of equations
(1)--(4) in the companion note. In particular,

\[
 \alpha=\frac1{981504\pi^2},\qquad
 c=32\alpha,\qquad
 2c\mathbf1\le H_0\le32\mathbf1,\qquad
 d_i=732|\Gamma_i|,\quad d=\sum_i d_i.
 \tag{1}
\]

Retain every inherited coupling and curvature restriction, including
`|m|<=1/2592` and `0<=delta<=min{g^2,1/(13250304 pi^2)}`.
The real coarse background is fixed throughout this theorem.
`C_i` is the actual principal covariance block on `Gamma_i`; `D`
is their block diagonal matrix. No physical field normalization or
compact integration domain is changed.

Consider `n>=2` disjoint whole-cell collars. Require

\[
 \|A\|\le q\le\frac\alpha{256},\qquad A_{ii}=0,
 \tag{2}
\]

and the exact pointwise, complete-source envelope

\[
 \begin{split}
 \|F_i(\phi_i)\|_{2,\rho}
 &\le \exp\left[A_i+\frac12\phi_i^TC_i^{-1}\phi_i
                             -\frac\alpha2|\phi_i|^2\right]
                    \mathbf1_{E_i}(\phi_i),\\
 \phi_i\in E_i&\quad\Longrightarrow\quad
                       |\phi_i|^2\ge r^2|B_i|.
 \end{split}                                                   \tag{3}
\]

Each `F_i` depends only on its own bosonic collar variables, with any
exterior parameters held fixed. It is **even** in the complete retained
and original Grassmann sources. Thus the coefficient algebra in the
partition identity below is commutative. Evenness refers to total
Grassmann parity; every original odd source generator and every
source-degree sector of the complete even vertex is retained.
The original compact hard
domain, Haar factors, local soft factors, and complete source
decorations may be included in `F_i`; they must satisfy (3) together.
An integrated first-moment source estimate does not imply (3).

Use the ordinary finite partition definition of the Gaussian cumulant:

\[
 \kappa_{H_0^{-1}}(F_1,\ldots,F_n)
 =\sum_{\pi\ {\rm partition\ of}\ \{1,\ldots,n\}}
       (-1)^{|\pi|-1}(|\pi|-1)!
       \prod_{B\in\pi}
           \mathbb E_{H_0^{-1}}\prod_{i\in B}F_i.
 \tag{4}
\]

Here `T` below is a labeled spanning tree on the collar list, and
`deg_T(i)` is its degree at vertex `i`. This degree is distinct from the
coordinate dimension `d_i` in (1). All covariance block norms below
are Euclidean operator norms. Then

\[
\boxed{\begin{split}
 \|\kappa_{H_0^{-1}}(F_1,\ldots,F_n)\|_{2,\rho}
 \le{}&
 \exp\Bigg\{\sum_i A_i
       +\left[366\log\frac{96}{\alpha}
          +\frac{183(q+\alpha/256)^2}{1-q-\alpha/256}\right]
                                        \sum_i|\Gamma_i|
       -\frac{\alpha r^2}{6}\sum_i|B_i|\Bigg\}\\
 &\quad\times\left(\frac{256}{\alpha}\right)^{n-1}
       \sum_{T\ {\rm spanning\ tree}}
          \prod_{\{i,j\}\in T}\|A_{ij}\|
          \prod_{i=1}^n
                 \deg_T(i)^{\deg_T(i)/2}.
\end{split}}                                                  \tag{5}
\]

Every source coefficient is included. The constants charge only the
declared collars and bad centers, with no exterior-volume factor.
There is no division by a source polynomial's scalar coefficient and
no assumption that the original collar variables are independent.

## 2. The forest interpolation uses a restricted covariance domain

For symmetric parameters `s_ij=s_ji`, `s_ii=1`, form `R(s)` by retaining
its identity diagonal blocks and replacing each off-diagonal block
`A_ij` by `s_ij A_ij`. For a partition of the collar list, take `s_ij=1`
inside a partition block and zero between blocks. Then `R(s)-1` is a
pinching of `A`: it is the direct sum of principal compressions of
`A`. Each compression has norm at most `q`. Convex combinations of
these partition matrices therefore satisfy

\[
 \|R(s)-\mathbf1\|\le q,\qquad
 (1-q)\mathbf1\le R(s)\le(1+q)\mathbf1,
 \qquad \operatorname{Tr}(R(s)-\mathbf1)=0.
 \tag{6}
\]

Only this convex hull, and a sufficiently small complex neighborhood,
will be used. Arbitrary independent weakening of every pair in the full
unit cube is not asserted to preserve (6).

For a forest `F` and edge parameters `0<=t_e<=1`, set `s_ij^F` equal to
the minimum edge parameter along the forest path from `i` to `j`, and
zero if no such path exists. Its diagonal is one. The exact formula

\[
 s_{ij}^F
 =\int_0^1
    \mathbf1_{\{i,j\ \text{belong to the same component of}
                       \ \{e\in F:t_e\ge v\}\}}\,dv
 \tag{7}
\]

expresses every evaluation point as a convex combination of partition
matrices. Consequently (6) applies at every forest evaluation point.

With `D` held fixed, define the moment function only on this covariance
domain and its analytic neighborhood by its complete normalized density:

\[
\begin{split}
 f(s)={}&(2\pi)^{-d/2}(\det D)^{-1/2}
       \exp\left[-\frac12\operatorname{Tr}\log R(s)\right]\\
 &\quad\times\int_{\mathbb R^d}
       \exp\left[-\frac12\phi^TD^{-1/2}R(s)^{-1}D^{-1/2}\phi\right]
       \prod_iF_i(\phi_i)\,d\phi.
\end{split}                                                   \tag{8}
\]

The logarithm branch and an integrable uniform majorant are given in
section 3. In particular `f` is smooth on a neighborhood of the compact
partition-convex domain, and `f(1)` is the actual joint Gaussian moment.
The expectation of any subcollection in (4) is its corresponding exact
marginal, with the same `C_i` and covariance subblocks.

The external finite-dimensional identity used here is Theorem 1 of
A. Abdesselam's
[*Notes on the Brydges--Kennedy--Abdesselam--Rivasseau forest interpolation formula*](https://mabdesselam.github.io/BKAR.pdf),
pages 1--2. That formulation is explicitly on the convex hull of
partition vectors. Applied coefficientwise to (8), it gives

\[
 f(1)=\sum_{F\ {\rm forest}}\int_{[0,1]^F}
          \prod_{e\in F}dt_e\;
          \left(\prod_{\{i,j\}\in F}\partial_{s_{ij}}\right)
                                      f(s^F).
 \tag{9}
\]

At a forest evaluation point the covariance is block diagonal between
forest components. In (9), the differentiated edges all lie within
these components. Both the complete determinant and the integral
factor into their component expressions. Collecting forests according
to their components expresses every moment as a sum over partitions
of products of tree contributions. The unique partition inversion
(4) therefore yields the exact connected identity

\[
 \kappa_{H_0^{-1}}(F_1,\ldots,F_n)
 =\sum_{T\ {\rm spanning\ tree}}\int_{[0,1]^T}
       \prod_{e\in T}dt_e\;
       \left(\prod_{\{i,j\}\in T}\partial_{s_{ij}}\right)f(s^T).
 \tag{10}
\]

No derivative in (9) or (10) acts on `F_i` or its hard domain.

## 3. Complex density bounds preserve a strong Gaussian reserve

First consider any complex symmetric covariance obtained by perturbing
a point of the domain (6), with

\[
 \|R(s)-\mathbf1\|\le q+\frac\alpha{256}
                         \le\frac\alpha{128}<1,
 \qquad \operatorname{Tr}(R(s)-\mathbf1)=0.
 \tag{11}
\]

Its Hermitian part is at least `(1-q-alpha/256) I`, so it is strictly
accretive and invertible. Define, without a branch ambiguity,

\[
 \log R(s)=\sum_{k=1}^{\infty}
          \frac{(-1)^{k+1}}k(R(s)-\mathbf1)^k,
 \qquad
 (\det R(s))^{-1/2}
      =\exp\left[-\frac12\operatorname{Tr}\log R(s)\right].
 \tag{12}
\]

This convergent power series agrees with the positive Gaussian
normalization on real positive covariance matrices. The normalization
of the complex Gaussian also follows by analytic continuation of its
absolutely convergent integral from the real domain.
Since the first trace in (12) vanishes,

\[
\begin{split}
 \left|\operatorname{Tr}\log R(s)\right|
 &\le d\sum_{k=2}^{\infty}\frac{(q+\alpha/256)^k}{k}
  \le\frac{d(q+\alpha/256)^2}{2(1-q-\alpha/256)},\\
 \left|(\det R(s))^{-1/2}\right|
 &\le\exp\left[\frac{d(q+\alpha/256)^2}
                            {4(1-q-\alpha/256)}\right],\\
 \|R(s)^{-1}-\mathbf1\|
 &\le\frac{q+\alpha/256}{1-q-\alpha/256}.
\end{split}                                                   \tag{13}
\]

The physical covariance inequalities in (1) imply
`C_i^{-1}<=32 I` and `det D^(-1/2)<=32^(d/2)`.
Combining the exponent in the density (8) with (3) gives the real
upper bound

\[
\begin{split}
 &-\frac12\operatorname{Re}
       \bigl[\phi^TD^{-1/2}R(s)^{-1}D^{-1/2}\phi\bigr]
       +\frac12\phi^TD^{-1}\phi-\frac\alpha2|\phi|^2\\
 &\hspace{1cm}\le
 -\frac12\left[\alpha-
            \frac{32(q+\alpha/256)}{1-q-\alpha/256}\right]|\phi|^2.
\end{split}                                                   \tag{14}
\]

Here the factor `32` remains in the original `phi` coordinates.
Using `0<alpha<1` and (2), the bracket in (14) obeys

\[
 \alpha-\frac{32(q+\alpha/256)}{1-q-\alpha/256}
 \ge\alpha-\frac{32\alpha}{128-\alpha}
 \ge\frac{95\alpha}{127}
 \ge\frac{2\alpha}{3}>0.
 \tag{15}
\]

There is consequently a strictly positive Gaussian reserve even
though the factors (3) can almost cancel their marginal densities.
Use half of `exp(-alpha |phi|^2/3)` for the event in (3), and integrate
the remaining half over all of `R^d`. Direct Gaussian integration gives

\[
\begin{split}
 \|f(s)\|_{2,\rho}
 &\le
  e^{\sum_i A_i}
  \exp\left[\frac{d(q+\alpha/256)^2}{4(1-q-\alpha/256)}\right]
  e^{-\alpha r^2\sum_i|B_i|/6}
  (2\pi)^{-d/2}32^{d/2}
       \int_{\mathbb R^d}e^{-\alpha|\phi|^2/6}\,d\phi\\
 &=
  e^{\sum_i A_i}
  \exp\left[\frac{d(q+\alpha/256)^2}{4(1-q-\alpha/256)}\right]
  \left(\frac{96}{\alpha}\right)^{d/2}
  e^{-\alpha r^2\sum_i|B_i|/6}.
\end{split}                                                   \tag{16}
\]

This integrable majorant justifies holomorphy of every source
coefficient under the integral. It also supplies smoothness on a
neighborhood of the entire domain used in (9), by taking a smaller
unrestricted neighborhood if necessary. Indicators have not been
differentiated or continued in the weakening parameters.

## 4. Tree-dependent Cauchy radii avoid a loss growing with the order

Fix a tree `T` and a real evaluation point `s^T`. If an edge block
`A_ij` is zero, the corresponding derivative in (10) vanishes and
that tree can be omitted. Otherwise allow only its tree variables to
vary on the complex polydisc

\[
 |s_{ij}-s_{ij}^T|
 \le\frac{\alpha}
           {256\sqrt{\deg_T(i)\deg_T(j)}\,\|A_{ij}\|},
                       \qquad\{i,j\}\in T.
 \tag{17}
\]

All non-tree parameters remain at their real evaluation values.
The block norm of the resulting perturbation is dominated by
`alpha/256` times the scalar normalized adjacency matrix of `T`,
whose `ij` entry is
`1/sqrt(deg_T(i) deg_T(j))` on an edge and zero otherwise.
The norm of this scalar matrix is at most one. Indeed, for any real
vector with components `b_i`, the two exact nonnegative quadratic forms

\[
 \sum_{\{i,j\}\in T}
    \left(\frac{b_i}{\sqrt{\deg_T(i)}}
          \mp\frac{b_j}{\sqrt{\deg_T(j)}}\right)^2
 =\sum_i b_i^2
    \mp2\sum_{\{i,j\}\in T}
          \frac{b_ib_j}{\sqrt{\deg_T(i)\deg_T(j)}}
 \tag{18}
\]

bound its eigenvalues between `-1` and `1`. Applied to the vector of
Euclidean block norms, the same scalar domination bounds the complex
matrix perturbation by `alpha/256`. Thus every point of (17) satisfies
(11). This degree weighting is necessary: an unweighted row bound on
a star would grow with the number of its leaves.

Apply Cauchy's estimate once in each distinct tree variable to (16).
Each derivative has order one, so there is no additional derivative
factorial. The product of inverse radii is exactly

\[
 \prod_{\{i,j\}\in T}
        \frac{256\sqrt{\deg_T(i)\deg_T(j)}\,\|A_{ij}\|}{\alpha}
 =\left(\frac{256}{\alpha}\right)^{n-1}
       \prod_{\{i,j\}\in T}\|A_{ij}\|
       \prod_i\deg_T(i)^{\deg_T(i)/2}.
 \tag{19}
\]

For a fully closed Cauchy contour, one can first shrink all the radii
by a common factor below one, apply the estimate, and let that factor
increase to one. The majorant (16) is uniform throughout. Integrate
the resulting bound over the unit edge cube in (10), substitute
`d=732 sum_i |Gamma_i|`, and obtain (5), including the factors `366`
and `183` displayed there.

## 5. Exact degree count and spatial edge decay

For an integer `k>=1`, pairing the factors in `k!` gives

\[
 j(k+1-j)-k=(j-1)(k-j)\ge0
            \quad(1\le j\le\lfloor k/2\rfloor).
\]

If `k` is odd, its central factor satisfies `(k+1)/2>=sqrt(k)`.
Consequently `k^{k/2}<=k!`, with no exponential loss.
The Prüfer sequence count for labeled trees now gives

\[
\begin{split}
 \sum_T\prod_i\deg_T(i)^{\deg_T(i)/2}
 &\le\sum_T\prod_i\deg_T(i)!\\
 &=(n-2)!\sum_{\substack{k_1,\ldots,k_n\ge0\\
                              \sum_i k_i=n-2}}\prod_i(k_i+1)\\
 &=(n-2)![z^{n-2}](1-z)^{-2n}\\
 &=(n-2)!\binom{3n-3}{n-2}
 \le(n-2)!\,8^{n-1}.
\end{split}                                                   \tag{20}
\]

In the second line, a degree list has `deg_T(i)=k_i+1` and occurs
`(n-2)!/prod_i k_i!` times. Thus the numerator `prod_i(k_i+1)!`
leaves exactly the displayed `prod_i(k_i+1)`.
Since `||A_ij||<=q`, (5) also holds with its entire tree factor replaced
by

\[
 \left(\frac{256q}{\alpha}\right)^{n-1}
                  (n-2)!\binom{3n-3}{n-2}.
 \tag{21}
\]

For spatial information retain the individual edge norms in (5).
Equations (15)--(18) of the companion note use
`mu=-log(1-c/16)/40`. The same matrix-kernel and Schur estimates applied
to a pair of collars give

\[
 \|A_{ij}\|
 \le\frac{16}{c}
       \left(\frac{1+e^{-\mu/2}}{1-e^{-\mu/2}}\right)^4
       e^{-\mu\operatorname{dist}(\Gamma_i,\Gamma_j)/2}.
 \tag{22}
\]

The exact separation in that note gives (2) uniformly in the number
of disjoint collars and the exterior volume. Formula (22) retains one
decaying covariance factor on every connecting tree edge. Overlapping
or insufficiently separated proposed collars must first be grouped
or estimated by another argument; disjointness alone does not imply
(2).

## 6. Real soft bad weights give the same connected bound with a tail

A soft bad label does not impose the hard event in (3). Nevertheless
the exact real weights of
[the analytic soft partition](../../stage40_locality_20261124/background/analytic_soft_partition.md)
can be used directly in the absolute density estimate.
The soft-weight reductions in this section were proposed by the
literature-audit subagent; their application to the density estimate
is given explicitly here.
For this corollary only, write the collar factor as its complete even
unweighted factor times the prescribed scalar soft weights. Require
the unweighted factor to satisfy the first line of (3) **without** the
indicator. All cells of `B_i` belong to `Gamma_i`, and every marked cell
is assigned once. Retain the original compact coordinates, and set

\[
 k=\left\lfloor\frac{t_0r^2}{2}\right\rfloor\ge1,
 \qquad t_0=\frac1{122688\pi^2}=8\alpha,
 \qquad r^2\ge\frac2{t_0}.
 \tag{23}
\]

For each real cell field, the operator chord inequality gives

\[
 \frac{\sum_{e\in x}\|\mathbf1-e^{ig\phi_e\cdot\sigma/2}\|^2}
                  {g^2r^2}
 \le\frac{\sum_{e\in x}|\phi_e|^2}{4r^2}.
 \tag{24}
\]

If the cell square norm is below `r^2`, the argument in (24) is at most
`1/4`. Since `0<=1-e^{-a}<=min{1,a}` for real `a>=0`, the **actual**
soft bad weight satisfies

\[
 0\le w_x^{\rm bad}
 \le4^{-k}
       +\mathbf1_{\{\sum_{e\in x}|\phi_e|^2\ge r^2\}}.
 \tag{25}
\]

Insert (25) into the absolute integrand majorant used in (16), before
taking any Cauchy derivative. Expand the product of its nonnegative
right-hand sides. For a chosen subset `S` of marked cells, the
indicator product implies
`|phi|^2>=r^2|S|`, since distinct cells have disjoint coordinates.
The Gaussian split in (16) gives precisely
`exp(-alpha r^2|S|/6)` for that term, with its other source,
normalization, and volume factors unchanged. Hence the marked-cell
part of the majorant sums exactly to

\[
 \sum_{S\subseteq\cup_iB_i}
       4^{-k(\sum_i|B_i|-|S|)}e^{-\alpha r^2|S|/6}
 =\left(4^{-k}+e^{-\alpha r^2/6}\right)^{\sum_i|B_i|}.
 \tag{26}
\]

The complex weakening changes only the density. The real scalar
weights (25) and their fine variables remain fixed on its entire
Cauchy polydisc. The same proof of (19) therefore yields

\[
\boxed{\begin{split}
 \|\kappa_{H_0^{-1}}(F_1,\ldots,F_n)\|_{2,\rho}
 \le{}&
 \exp\Bigg\{\sum_i A_i
       +\left[366\log\frac{96}{\alpha}
          +\frac{183(q+\alpha/256)^2}{1-q-\alpha/256}\right]
                                       \sum_i|\Gamma_i|\Bigg\}\\
 &\quad\times
       \left(4^{-k}+e^{-\alpha r^2/6}\right)^{\sum_i|B_i|}
       \left(\frac{256}{\alpha}\right)^{n-1}
       \sum_{T\ {\rm spanning\ tree}}
          \prod_{\{i,j\}\in T}\|A_{ij}\|
          \prod_i\deg_T(i)^{\deg_T(i)/2}.
\end{split}}                                                   \tag{27}
\]

This argument uses positivity of a scalar majorant, not monotonicity
of cumulants. In particular it does not replace the soft label by a
hard constraint in the original integral.

For completeness, the two terms in (26) retain one common explicit
tail rate. The elementary inequality `floor(a)>=a/2` for `a>=1`
and (23) give `k>=t_0r^2/4=2alpha r^2`. Also
`log 4=2 integral_1^2 dt/t>=1`. Thus

\[
 4^{-k}\le e^{-2(\log4)\alpha r^2}
             \le e^{-\alpha r^2/6},\qquad
 \left(4^{-k}+e^{-\alpha r^2/6}\right)^{\sum_i|B_i|}
 \le2^{\sum_i|B_i|}e^{-\alpha r^2\sum_i|B_i|/6}.
 \tag{28}
\]

The norm in (27) keeps every Grassmann source coefficient. In this
corollary the soft weights are real scalar functions at the fixed
real coarse background. Equation (25) is not asserted for their
complete coarse Taylor coefficient norm; those derivatives and the
changing Gaussian law require their separate analytic estimates.

### 6.1 Complete coarse coefficients of the integrand, with the law frozen

There is a separate coefficient version using the inherited half
Cauchy radius

\[
 \sigma=\frac13\log\left(1+\frac{g^2}{432t_0}\right)>0.
 \tag{29}
\]

First extract coarse Taylor coefficients at **fixed physical fine
links** `U`, exactly as in the cited soft-partition theorem. Only
after that extraction pull back at the fixed real center `bar U_0`
with the unchanged Pauli convention:

\[
 U_e=E_e(\bar U_0)\exp\left(\frac{i g\,\phi_e\cdot\sigma}{2}\right).
\]

Keep `H_0`, `C_i`, `D`, `A`, and every Gaussian normalization factor
frozen at that center. Suppose the unweighted collar factors obey
the envelope used for (27) in their complete inherited coefficient
norm, including all original sources and the same coarse radius
`sigma`, in this fixed-`U` convention.

The argument of the soft weight varies by at most
`1/(2t_0r^2)<=1/(4k)<=1/4` on the outer polydisc of radius `2sigma`.
On a cell with square norm at most `r^2`, (24) bounds its real
argument by `1/4`, so the input complex bad-weight estimate gives
an outer supremum at most `e 2^{-k}`. Its global outer supremum is
at most `1+e`. The complete twelve-variable sum at the half radius
therefore satisfies the pointwise inequality

\[
 \left\|w_x^{\rm bad}\right\|_{
                         \sigma,\mathrm{all\ coarse\ coefficients}}
 \le2^{12}\left[
      e\,2^{-k}+(1+e)
         \mathbf1_{\{\sum_{e\in x}|\phi_e|^2>r^2\}}
            \right].
 \tag{30}
\]

The boundary `|phi_x|^2=r^2` belongs to the first case; it causes no
loss or boundary differentiation. This coefficient norm and its
canonical Taylor factorials are the existing ones in the input
soft-partition proof; no extra norm or new radius is being chosen.

Apply (30) inside the absolute density integral, just as in (26).
Bound (27) then holds for the complete **integrand** coefficient
norm with its marked-cell factor replaced by

\[
 \left\{2^{12}\left[e\,2^{-k}
                   +(1+e)e^{-\alpha r^2/6}\right]\right\}^{
                                                     \sum_i|B_i|}.
 \tag{31}
\]

The remaining factors and tree constants are unchanged. Since
`k>=2alpha r^2` and `log2=integral_1^2 dt/t>=1/2`, one also has

\[
 2^{-k}\le e^{-\alpha r^2}\le e^{-\alpha r^2/6},\qquad
 (31)\le\left[2^{12}(1+2e)\right]^{\sum_i|B_i|}
                         e^{-\alpha r^2\sum_i|B_i|/6}.
 \tag{32}
\]

Thus the complete coarse coefficient cost of these selected bad
weights is a fixed cost per marked cell while preserving the displayed
tail rate. This is a statement about the coefficient-valued integrand
averaged against a frozen real reference law. It does not differentiate
the reference covariance, its determinant, the physical gauge density,
or any normalization depending on the coarse background. A complete
local envelope for the remaining coefficient factors is still required
in precisely the same variable convention.

## 7. What this settles and what the physical joining still requires

This proves an all-order connected estimate for the same correlated
Gaussian as the product theorem. It does not replace that Gaussian by
independent collar laws. The complete normalization determinant is
retained, and the prescribed hard compact domains never acquire
boundary derivatives.

For the physical gauge--Majorana construction the input (3) remains
an explicit obligation for the actual locally supported factors,
including the full source and scalar multipliers. A global stability
bound for their product or separate integrated collar bounds do not
establish it. The Gaussian theorem cannot be multiplied by a separate
conditional fermionic cumulant theorem to obtain the physical
connected logarithm; the conditional-then-unconditional cumulants and
the complete reference ratio must still be joined exactly.

Also, the marginal blocks `C_i` and the normalized cross blocks `A_ij`
can depend on the coarse background outside their displayed collars.
The spatial bound (22) does not by itself supply the required analytic
decomposition into intrinsic coarse supports. This theorem is at a
fixed real coarse background; it does not differentiate its changing
Gaussian normalizer or prove the needed complete background
coefficient estimate for those global covariance objects.

The factorial bound (20) controls the finite-order tree combinatorics.
It does not prove convergence after summing every possible collar
family, nor the later-depth scalar compensation. These remaining
steps keep C12, C13, and all physical continuum claims open.

The exact replay in
[verify_connected_cumulants.py](verify_connected_cumulants.py) checks a
nonzero three-collar cumulant, its complete tree integral, and the
degree count for finite labeled tree families. Those finite checks are
controls on the calculation, not substitutes for the analytic proof
or its stated source-envelope hypothesis.
