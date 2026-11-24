# A complete analytic measure norm for an actual compact local reference

**24 November 2026. Human operator: Li Botao. AI author: ChatGPT,
GPT-6 Astra Pro, background-locality agent. Task: Issue 27.**
Input: `3a1ef24ce9aa14136449c3935b159c9be1332f9c`.

This result fills the measure-valued normalization gate explicitly left
open in the earlier
[weighted product theorem](../../stage40_locality_20261124/background/weighted_product_contraction.md).
It constructs an actual positive compact cell reference, with a fixed
original Haar domain and a complete analytic coarse coefficient norm.
Its product is a legitimate exact reference for the full density.
The strong cross-cell Wilson compensator is retained; its smallness
does not follow from this theorem.

## 1. The local reference, including its full normalizer

Use the local staircase `E(bar U)` and its exact forest coordinates.
Each cell contains all 244 nonforest compact links. The 80 independent
forest Haar variables are retained as a separate normalized product;
they remain in every original source factor in which they occur.
There are 136 internal nonforest links with `E_e=1` and 108 boundary
nonforest links, carrying the four outgoing coarse links at 27 offsets.
These are the counts of the pinned
[staircase theorem](../../stage35_followup_20261124/compact/staircase_reconstruction.md).

For `0<g<=1` put `h=g^(-2)`. The normalized one-link Haar integral is

\[
 Z(h)=\int_{SU(2)}e^{h\operatorname{Tr}W/2}\,dH(W)>0.
 \tag{1}
\]

Define the actual cell probability

\[
 d\mu_{h,\bar U,x}(U)=Z(h)^{-244}
    \exp\left[\frac h2\sum_{e\in x}
                   \operatorname{Tr}(E_e(\bar U)^{-1}U_e)\right]
                         \prod_{e\in x}dH(U_e).
 \tag{2}
\]

Every link is integrated over the complete compact group. For an integer
`k>=1` and `r>0`, use the earlier analytic chordal good weight

\[
 G_x(U,\bar U)=\exp\left[-\left(
 \frac{\sum_{e\in x}[2-\operatorname{Tr}(E_e(\bar U)^{-1}U_e)]}
                          {g^2r^2}\right)^k\right].
 \tag{3}
\]

For real compact fields `0<G_x<=1`. Its entire continuation uses the
displayed trace polynomial, not a conjugate coarse variable or a
principal logarithm. Set

\[
 p=\int G_x\,d\mu_{h,\bar U,x},\qquad
 d\nu_{\bar U,x}=p^{-1}G_x\,d\mu_{h,\bar U,x}.
 \tag{4}
\]

The change `U_e=E_e(bar U) W_e` in each of the 244 separate Haar
integrals proves that **both `Z(h)^(244)` and `p` are exactly independent
of every coarse background link**. The sharing of one coarse link by
27 fine links does not affect this conclusion: the fine Haar variables
are separate integration variables.

The integral in (4) is strictly positive and finite. For complex coarse
increments, its integrand is entire and its domain remains the same
compact product. Its Taylor series can be integrated termwise on every
compact increment polydisc. Since its integral is constant for an open
set of real increments, all nonconstant Taylor coefficients of the
integral vanish. Thus the same exact normalizer is valid throughout
the complex increment domain. No moving-domain or contour assertion is
needed.

All actual coarse arguments of (2)–(4) are its four outgoing links.
Declare their endpoint cells as part of the support. This enlarges one
cell to a connected set of at most five coarse cells. Reference factors
do not depend on a global stationary solution.

## 2. Exact Haar moment bounds, with no asymptotic estimate

For `y=1-cos(theta)` on SU(2), the normalized Haar density of this class
coordinate is `(2/pi) sqrt(y(2-y)) dy` on `[0,2]`. Hence

\[
 e^{-h}Z(h)=\frac2\pi\int_0^2\sqrt{y(2-y)}e^{-hy}\,dy.
 \tag{5}
\]

The upper bound `sqrt(y(2-y)) <= sqrt(2y)` gives, for `h>0`,

\[
 e^{-h}Z(h)\le\sqrt{\frac2\pi}\,h^{-3/2}.
 \tag{6}
\]

For `h>=1`, integrate (5) only over `[0,1/h]`. On that interval
`sqrt(y(2-y)) >= sqrt(y)` and `exp(-hy)>=exp(-1)`, so

\[
 e^{-h}Z(h)\ge\frac4{3\pi e}\,h^{-3/2}.
 \tag{7}
\]

The one-link chord is `2y`. The exact normalized exponential moment
and (6)–(7) therefore give

\[
 \begin{split}
 \int e^{h[2-\operatorname{Tr}W]/4}
                  \frac{e^{h\operatorname{Tr}W/2}}{Z(h)}dH(W)
 &=\frac{e^{-h/2}Z(h/2)}{e^{-h}Z(h)}\\
 &\le3e\sqrt\pi.
 \end{split}                                                   \tag{8}
\]

Multiplying the 244 independent one-link integrals proves

\[
 \int\exp\left[\frac1{4g^2}
       \sum_{e\in x}[2-\operatorname{Tr}(E_e^{-1}U_e)]\right]
                        d\mu_{h,\bar U,x}
                   \le(3e\sqrt\pi)^{244}.
 \tag{9}
\]

Using `1-e^(-t)<=t`, then `t^k<=k! e^t`, (9) implies

\[
 \begin{split}
 1-p
 &\le(3e\sqrt\pi)^{244}k!\left(\frac4{r^2}\right)^k\\
 &\le(3e\sqrt\pi)^{244}4^{-k},
                       \qquad r^2\ge16k.
 \end{split}                                                   \tag{10}
\]

Fix any positive local budget `nu`. An explicit nonempty choice is

\[
 \boxed{\quad
 k\ge\max\left\{1,
  \left\lceil
   \frac{244\log(3e\sqrt\pi)-\log(1-e^{-\nu})}{\log4}
  \right\rceil\right\},\qquad r^2\ge16k.
 \quad}                                                       \tag{11}
\]

It follows that

\[
 p\ge e^{-\nu},\qquad
 \int G_x^{-1/2}\,d\nu_{\bar U,x}
       =\frac{\int G_x^{1/2}\,d\mu_{h,\bar U,x}}p
                                \le e^\nu.
 \tag{12}
\]

This includes the scalar normalization and the unused half-good-weight
needed for weighted contraction. The constants are uniform in `g` on
`0<g<=1`, in volume, and in all real coarse backgrounds. No curvature
restriction is needed for this **reference** theorem.

## 3. A weighted complex bound for the full good density

The needed scalar estimate is stronger than an unweighted complex
supremum. Let `x>=0` be real and `z=x+delta`, with
`|delta|<=epsilon<=1/(4k+1)`. Then

\[
 \boxed{\quad
       |e^{-z^k}|\le e^{3/2}e^{-x^k/2}.
 \quad}                                                       \tag{13}
\]

If `x>=4k epsilon`, the binomial majorant gives

\[
 \begin{split}
 |z^k-x^k|&\le(x+\epsilon)^k-x^k\\
 &\le(e^{1/4}-1)x^k\le\tfrac13x^k.
 \end{split}
\]

Here `e^(1/4)<=1/(1-1/4)=4/3`, by termwise comparison of its exponential
and geometric series. Thus `Re(z^k)>=2x^k/3`. If `x<4k epsilon`,
then `|z|<=1` and `x<=1`, so `Re(z^k)>=-1>=x^k/2-3/2`.
Both cases give (13).

Freeze a real coarse center and perturb each of the four outgoing links
by its full three Pauli-coordinate exponential. Use `rho` for the
outer Cauchy radius in this note. On its full complex polydisc,

\[
 \left\|\Delta\sum_{e\in x}[2-\operatorname{Tr}(E_e^{-1}U_e)]
             \right\|\le216(e^{3\rho/2}-1).
 \tag{14}
\]

This is `108` boundary links, trace norm factor two, and the complete
three-coordinate exponential coefficient majorant. Choose

\[
 \rho=\frac23\log\left(1+
                         \frac{g^2}{216(4k+1)}\right).
 \tag{15}
\]

The change of the argument of the `k`th power in (3) is then at most
`1/[r^2(4k+1)] <= 1/(4k+1)`. In addition, the complete reference
exponent change in (2) is at most

\[
 108h(e^{3\rho/2}-1)=\frac1{2(4k+1)}\le\frac1{10}.
 \tag{16}
\]

Write `G_x(0)` for the real good weight at the chosen center, and keep
the original Haar coordinates fixed. Combining (12)–(16) gives the
pointwise complex domination of measures

\[
 \int G_x(0)^{-1/2}\,
             \sup_{|a|\le\rho}|d\nu_{\bar U(a),x}|
                    \le e^{8/5+\nu}.
 \tag{17}
\]

The supremum in (17) means the supremum of the density relative to the
fixed product Haar measure. No complex probability measure is presumed
positive. The denominator remains the exact constant from (4).

## 4. Every coefficient of the normalized changing measure

Expand the finite cell measure in its twelve coarse increments,
`d nu(a)=sum_alpha a^alpha d nu_alpha`. Define its weighted complete
measure norm by the sum of the total variations of **all** coefficients,
integrated with the fixed real weight `G_x(0)^(-1/2)`.

The constant coefficient has norm at most `e^nu` by (12). Cauchy's
inequality and (17) bound every other coefficient by
`e^(8/5+nu) rho^(-|alpha|)`. Hence, at any `0<sigma<rho`,

\[
 \sum_\alpha\sigma^{|\alpha|}
       \int G_x(0)^{-1/2}\,d|\nu_\alpha|
 \le e^\nu+e^{8/5+\nu}
                 \left[(1-\sigma/\rho)^{-12}-1\right].
 \tag{18}
\]

The following radius is explicit, positive, and independent of volume:

\[
 \boxed{\quad
 \sigma=\frac23\log\left(1+
                 \frac{g^2}{216(4k+1)}\right)
    \left[1-
       \{1+e^{-8/5}(e^\nu-1)\}^{-1/12}\right].
 \quad}                                                       \tag{19}
\]

Substitution in (18) proves the complete normalized-measure theorem

\[
 \boxed{\quad
 \sum_\alpha\sigma^{|\alpha|}
       \int G_x(0)^{-1/2}\,d|\nu_\alpha|
                          \le e^{2\nu}.
 \quad}                                                       \tag{20}
\]

Every nonconstant coefficient has total mass zero, because the exact
normalizer is independent of the background. Its total variation need
not vanish; (20) retains it. This is precisely the derivative-of-the-law
contribution that cannot be dropped from a normalized expectation.

The radius (19) is coupling-dependent. It does not supply a fixed
positive ultraviolet radius as `g` tends to zero.

## 5. Exact application to the weighted product contraction

Use a product of the actual cell references (4), with their forest
Haar measures. Let every interaction label retain its entire fine,
coarse-background and source support. Suppose at most `M` short labels
meet a cell and define their complete weighted norm by

\[
 m_A=\sup_U\left(
       \|e^{V_A(a,U)}-1\|_{\sigma;2,\rho_\eta}
                    \prod_{x\in A}G_x(0,U)^{1/(2M)}\right).
 \tag{21}
\]

The coefficient norm includes all twelve local coarse increments and
all other coarse arguments of that label, every retained Majorana
degree at radius two, and all specified original-source marks.
There is no source dependence in the reference measure itself.

For any selected set of distinct labels, each cell is charged at most
one half of its real good weight. Applying (20), coefficient
submultiplicativity, and the exact product measure gives

\[
 \left\|\int\prod_xd\nu_{\bar U(a),x}
                         \prod_{A\ \mathrm{selected}}
                                  (e^{V_A}-1)\right\|
 \le e^{2\nu|\cup A|}\prod_{A\ \mathrm{selected}}m_A.
 \tag{22}
\]

Shared coarse variables cause ordinary coefficient convolution; its
submultiplicative bound is already used in (22). Only the fine cell
integration variables are independent. Each reference's four outgoing
coarse links and their endpoints belong to the declared supports.

Replacing the normalization cost `nu` by `2nu` in the preceding
weighted-product proof therefore gives the exact connected bound if

\[
 \sup_x\sum_{A\ni x}e^{(3b+2\nu)|A|}m_A\le b/4.
 \tag{23}
\]

All declared support enlargements are included in `|A|` here. The
resulting logarithm has complete norm at most `b/4` at spatial exponent
`b`. Every singleton normalizer and the factor `Z(h)^(244)` from the
original Haar-to-reference conversion are retained exactly.

Equation (22) is a theorem with the changing normalized measure fully
included. It extends the earlier theorem's mark-independent reference
case at an explicit actual compact reference, not by assuming that
changing-law derivatives are zero.

## 6. Exact physical factorization and the unproved smallness condition

The reference densities (2)–(4) are strictly positive on the entire
real compact domain. The actual Wilson–Majorana density can therefore
be factored by their product exactly, with the complete compensating
scalar interaction and every original fermion/source factor retained.
No physical measure is modified by this operation.

However, its cross-cell Wilson quadratic is a strong part of that
compensator. The reference has cell-product integration and hence
cannot absorb such a cross-cell quadratic automatically. The companion
[two-link obstruction](cross_cell_compensator_obstruction.md) gives an
actual finite-coupling lower bound ruling out its placement in the small
all-weak ball (23). It must be resummed or included in a valid strong
block construction with a separately proved connected estimate.

The theorem also does not bound the analytic physical retained-Pfaffian
normalizer or an actual later-depth renormalization trajectory. The
reference is an exact computational choice, not a new regulator route.
No C12/C13 completion points follow before those stated application
conditions are verified.
