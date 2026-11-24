# Connected contractions of complete strong Majorana factors

**24 November 2026. Human operator: Li Botao. AI author: ChatGPT,
GPT-6 Astra Pro, `operator_extraction` research agent. Wilson–Majorana;
Issue 27, task `stage40-wilson`; bounded C12/C13 input.**

Input: `3a1ef24ce9aa14136449c3935b159c9be1332f9c`, remote tree
`286c9e9deab9fda28e2d3d507287665524003d3e`. This note changes no physical
field, source convention, regulator, milestone criterion, or scalar
normalization. Its connectedness is first the connectedness of the fine
Gaussian contractions. Section 7 specifies exactly what survives a
subsequent positive compact integration and what remains unproved.

The first missing estimate addressed here was the connected contraction
of several strong compensators under their **one shared fine Gaussian**.
The counterexample in equation (10) of
[the complete strong-source bound](../../stage40_locality_20261124/compensator/complete_strong_source_bound.md)
already excludes a product of single-collar integrals.

## 1. The complete reference, factors, and norm

Use the corrected `L_j`, its inverse `G_j`, the charge-conjugation matrix
`C`, and the full original source `eta_*` of the cited strong-source
bound. In particular, the fine covariance and the unchanged completion
of the square are

\[
 G_jC^{-1},\qquad
 \lambda=\xi+\sqrt3G_jQ_3^\dagger\chi-G_jC^{-1}\eta_*.
 \tag{1}
\]

All spinor and adjoint-color spaces remain in these matrices. All fine
Pfaffian, blocking, retained Gaussian, source cross, and source-contact
factors in the exact completion remain outside the conditional Gaussian
expectation, in their original locations in the gauge integral.
In the same source convention their entire factor is

\[
\begin{split}
 &3^{-6V_c}\frac{\operatorname{Pf}(CL_j)}{\operatorname{Pf}C}\\
 &\quad\times\exp\left[
 -\frac32\chi^TC\chi
 +\frac32\chi^TCQ_3G_jQ_3^\dagger\chi
 +\sqrt3\eta_*^TG_jQ_3^\dagger\chi
 -\frac12\eta_*^TG_jC^{-1}\eta_*\right].
\end{split}
\tag{1a}
\]

The bounds below are bounds on the conditional factors relative to this
exact reference factor. Formula (1a) is not set to one or removed after
gauge-dependent source substitution.

The label `B` specifies a complete fine-site collar `Gamma_B` and a
connected base support `Y_B`. The latter contains the collar, the local
bad marks assigned to it, and every plaquette and joining path in
equation (5) of
[the all-compact reference theorem](../../stage40_locality_20261124/review/all_compact_curvature_gap.md).
Continue to write that already fixed multiplier as `(5)(x)`. In this
note `F_B` denotes the **entire** even factor

\[
 F_B(\lambda)=
 \exp\left[\frac12\sum_{x\in\Gamma_B}(5)(x)
                          \lambda(x)^TC\lambda(x)\right].
 \tag{2}
\]

It is the exact finite exterior polynomial of degree at most
`12|Gamma_B|`. No nonzero degree is omitted. The theorem also applies to
an arbitrary complete even polynomial in these fine fields and in the
already declared source algebra; equation (2) gives the explicit cost
used below.

Use the canonical exterior coefficient norm, the full bosonic Taylor
coefficient norm at the common positive radius `s`, and compact suprema
specified in
[the complete interaction algebra](../../stage40_followup_20261124/extraction/global_compact_interaction_algebra.md).
Every field endpoint has its actual fine-site support. All original
source rows have their actual marked norm at most one; the retained
field radius is two. A different source-row norm must be paid by its
exact substitution, as in that source theorem.

Choose `a>0` and the common radius so that the actual, convergent
connected covariance atoms obey the scalar-entry row and column bound
`Lambda>=1` at support exponent `128a`. This is the hypothesis of
[the full coefficient Gram bound](../../stage35_followup_20261124/gauge/analytic_majorana_gram.md),
not a pointwise inverse-decay hypothesis. Every atom contains both of
its endpoints and its actual background-link dependence. Keep

\[
 Q_{\rm row}=9e^{1152a},\qquad
 h=1+2\sqrt\Lambda+\Lambda(2\sqrt3Q_{\rm row}+1).
 \tag{3}
\]

The full shift in (1), expanded with its actual support atoms, has
coefficient radius at most `Lambda(2 sqrt(3) Q_row+1)`. The residual
coefficient Gram radius is `sqrt(2 Lambda)`. Consequently

\[
 \sqrt{2\Lambda}+\Lambda(2\sqrt3Q_{\rm row}+1)\le h-1.
 \tag{4}
\]

This existing unit of radius is the derivative reserve. It is available
at every number of vertices. None of the estimates introduces a smaller
degree cutoff or increases the previously chosen `h`.

## 2. Exact connected identity, without scalar division

For fixed labels `B_1,...,B_n`, the connected Gaussian expectation is
defined by the ordinary finite partition formula

\[
\begin{split}
 &\kappa(F_{B_1},\ldots,F_{B_n})\\
 &\quad=\sum_{\pi\,\text{partition of }\{1,\ldots,n\}}
 (-1)^{|\pi|-1}(|\pi|-1)!
 \prod_{A\in\pi}
 \int d\mu_{G_jC^{-1}}(\xi)
       \prod_{i\in A}F_{B_i}
       (\xi+\sqrt3G_jQ_3^\dagger\chi-G_jC^{-1}\eta_*).
\end{split}
\tag{5}
\]

Here `pi` runs over every set partition, including singleton blocks.
Every factor in (5) is an even element of the complete source algebra.
Formula (5) is a polynomial expression in Gaussian moments. It neither
uses a logarithm of an individual moment nor divides by its scalar part.

Introduce one auxiliary copy `xi^(i)` of the fine integration variables
per vertex. These copies occur only in the interpolation identity. The
external shift in (1) is held fixed during this interpolation, including
its full `G_j` and its gauge dependence.

For a real symmetric matrix `t` with diagonal one, the replicated
covariance between copies `i` and `k` is
`t_ik G_j C^{-1}`. Its derivative in the off-diagonal variable `t_ik`,
for `i<k`, inserts the full matrix contraction

\[
 \mathcal D_{ik}=
 -\bigl(\partial_{\xi^{(i)}}\bigr)^T
               (G_jC^{-1})\partial_{\xi^{(k)}}.
 \tag{6}
\]

Both derivatives are left Grassmann derivatives; the rightmost acts
first. Thus on one ordered field from copy `i` followed by one from copy
`k`, (6) returns exactly their covariance. The two off-diagonal blocks
cancel the `1/2` in the Gaussian differential generator. There is no
additional factor two per edge. Equation (6) contracts complete spinors;
it does not replace their matrices by selected entries. The even
operators (6) commute.

For a labelled tree `T` and one real number `u_e` in `[0,1]` per edge,
define the interpolation matrix `t^T(u)` to have diagonal one and
off-diagonal entry equal to the minimum `u_e` on the unique tree path
between its two vertices. For a forest, entries between different
components are zero. Then

\[
\boxed{
\begin{split}
 \kappa(F_{B_1},\ldots,F_{B_n})
 &=\sum_{T\,\text{tree on }\{1,\ldots,n\}}
 \int_{[0,1]^{n-1}}\prod_{e\in T}du_e\\
 &\quad\times\int d\mu_{t^T(u)\otimes G_jC^{-1}}(\xi)
 \left(\prod_{\{i,k\}\in T}\mathcal D_{ik}\right)
 \prod_{i=1}^{n}F_{B_i}
 (\xi^{(i)}+\sqrt3G_jQ_3^\dagger\chi-G_jC^{-1}\eta_*).
\end{split}}
\tag{7}
\]

For `n=1`, the empty tree gives the one Gaussian moment. Formula (7)
holds for every scalar and source coefficient, including a singular
uncompensated physical operator.

### A finite proof of the forest identity used in (7)

At fixed coefficients the replicated expectation is a finite polynomial
in its off-diagonal covariance parameters. It suffices to prove the
forest interpolation identity on one monomial. Regard a monomial
`prod_e t_e^(m_e)` as a finite multigraph with `m_e` copies of edge `e`.
Give each copy an independent uniform number in `[0,1]`, and run the
descending-edge spanning-forest algorithm. Ties have measure zero.

For a prescribed resulting forest, the selected edge copies have values
`u_e`; every unselected copy must have value at most the minimum on its
forest path. The number of choices of selected copies is
`prod_(e in T) m_e`. Integrating the remaining copies therefore gives
exactly the differentiated monomial evaluated at the minimum-on-path
interpolation. Summing over the possible spanning forests gives total
probability one, which is the monomial at all covariance parameters
equal to one. The constant monomial uses the empty forest. Linearity
proves the identity for the entire polynomial.

At a forest interpolation the Gaussian has no covariance between
different components. The total expression belonging to each component
is even, including its edge derivatives and external source variables.
It therefore factors over the forest components without an additional
Grassmann sign. Grouping all forests by their components gives the
moment-partition identity. Finite partition inversion is exactly (5),
and selects the connected trees in (7). This proves (7) without assuming
factorization of the original collars.

## 3. Uniformity of the residual coefficient Gram bound

For every forest interpolation,

\[
 t^T_{ik}(u)=\int_0^1
 \mathbf 1\{i,k\text{ belong to the same component of }
                    \{e\in T:u_e\ge r\}\}\,dr.
 \tag{8}
\]

At each `r`, the indicator matrix is positive semidefinite: each
component contributes the outer product of its indicator vector with
itself. Hence `t^T(u)` is positive semidefinite and has diagonal one.
Choose unit Gram vectors for it. Tensoring the covariance coefficient
Gram vectors with these unit vectors leaves every row-vector norm
unchanged. The already proved complete coefficient bound is therefore

\[
 \|\operatorname{Wick}_{2m}
     (t^T(u)\otimes G_jC^{-1})\|_{\rm attachment,\,2a,s}
                        \le(2\Lambda)^m
 \tag{9}
\]

for every `m`, every number of vertices, and every interpolation point.
All odd residual moments vanish. No row sum over replica labels is used.
That row sum could grow with `n` and would not prove (9).

Coefficient expansion is performed in the Gram row vectors before the
scalar Gram inequality, exactly as in the cited proof. In particular,
(9) does not infer an absolute coefficient bound on a Pfaffian from an
absolute coefficient bound on its square. Residual covariance and shift
atoms attach to existing field endpoints and carry their complete
background supports.

## 4. Every derivative degree, with its exact factorial

For a polynomial of fine-field degree `N`, the sum of the norms of all
ordered `d` left derivatives of one monomial is its original absolute
coefficient times `(N)_d (h-1)^(N-d)`. Repeated derivatives of the same
generator vanish. The binomial theorem gives

\[
 (N)_d(h-1)^{N-d}
 =d!\binom Nd(h-1)^{N-d}\le d!h^N,
 \qquad 0\le d\le N.
 \tag{10}
\]

For `d>N` the derivative is zero. Summing the complete exterior and
bosonic coefficients proves

\[
 \sum_{\text{all ordered }d\text{ fine derivatives}}
       \|\partial\cdots\partial F_B\|_{h-1,s}
                    \le d!\|F_B\|_{h,s}.
 \tag{11}
\]

The coefficient norm of the complete strong factor (2) satisfies the
previously proved estimate

\[
 \|F_B\|_{h,s}\le
 \exp\left[12h^2\sum_{x\in\Gamma_B}\|(5)(x)\|_s\right]
 \le
 \exp\left[
 576h^2e^{12s}M_fR^2[72S_1(e^{-\sigma})+288]^2
                      (12R+1)^4|\Gamma_B|\right].
 \tag{12}
\]

Here `sigma`, `M_f`, `R`, and `S_1` are precisely the fixed constants of
the all-compact reference theorem. The coefficient `576` is unchanged.
For a complete side-three cell, `|Gamma_B|=81`, so it becomes `46656`.
The reserve in (4) pays (11) without changing this collar cost.

## 5. Connected support and fixed-collar bounds

In each term of (7), retain the chosen actual covariance atom on every
tree edge. Its support connects its two original fine-field endpoints.
Add the original `Y_B`, all residual coefficient-Gram supports, and every
source-shift support. Their union is connected. All winding offsets and
their multiplicities are retained before any periodic quotient. No
support is declared to stop at the original collar boundary.

At output support exponent `2a`, a tree atom joining collars `Gamma_B`
and `Gamma_(B')` has coefficient majorant at most

\[
 \Lambda\exp[-2a\,\operatorname{dist}(\Gamma_B,\Gamma_{B'})].
 \tag{13}
\]

Indeed its connected support contains a path between the two endpoints;
spending `2a` of its available `4a` support weight gives (13). The
available hypothesis is at `128a`, so this expenditure leaves the
claimed reserves intact. Before taking a scalar majorant, the actual
atom is kept. The distance factor alone is not assigned as its support.

Let `d_i(T)` be the number of tree edges meeting vertex `i`. Applying
(9), (11), and the submultiplicativity of the full coefficient norm to
(7) gives the following bound on the sum over **all** its actual support
atoms:

\[
\boxed{
\begin{split}
 &\sum_Z e^{2a|Z|}
   \|\kappa(F_{B_1},\ldots,F_{B_n})_Z\|_{2,s}\\
 &\quad\le
 \prod_{i=1}^{n}\bigl[e^{2a|Y_{B_i}|}\|F_{B_i}\|_{h,s}\bigr]
 \sum_T\left[\prod_{i=1}^{n}d_i(T)!\right]
 \prod_{\{i,k\}\in T}
       \Lambda e^{-2a\operatorname{dist}(\Gamma_{B_i},\Gamma_{B_k})}.
\end{split}}
\tag{14}
\]

The subscript `2` is the unchanged retained-field radius. All original
source radii and every scalar coefficient remain in the displayed norm.
The sum over `Z` is a particular convergent support representation; an
infimum over exact representations can only improve its bound.

There is no hidden incidence factorial in (14). For `n>=2`, the complete
sum over labelled trees is

\[
\begin{split}
 \sum_T\prod_{i=1}^{n}d_i(T)!
 &=(n-2)!\,[z^{n-2}](1-z)^{-2n}\\
 &=(n-2)!\binom{3n-3}{n-2}
 \le(n-2)!\,8^{n-1}.
\end{split}
\tag{15}
\]

For a prescribed positive degree list, the tree count is
`(n-2)!/prod_i(d_i-1)!`. Multiplication by `prod_i d_i!` leaves
`(n-2)! prod_i d_i`, whose degree-generating series is exactly the
one in (15). The inequality follows by bounding one binomial coefficient
by the full sum of its row. In particular the factorial after summing
tree degrees is fully explicit.

Dropping the distance factors in (14) gives the simpler bound

\[
 \prod_{i=1}^{n}\bigl[e^{2a|Y_{B_i}|}\|F_{B_i}\|_{h,s}\bigr]
 \Lambda^{n-1}(n-2)!\binom{3n-3}{n-2}.
 \tag{16}
\]

The spatial sum below uses the full covariance row/column bound, rather
than discarding it in favor of (16).

## 6. Rooted tree summation with rare local measures

This section is an explicit sufficient hypothesis for joining. It does
not replace the positive compact law by a product law.

Fix one real compact probability law `mu`. It is independent of the
formal coefficient marks whose derivatives will be estimated. Suppose
each allowed label `B` has a scalar local weight `w_B`, with support in
`Y_B`, and a nonnegative scalar `beta_B`. Assume that for every family
of disjoint bad-center sets,

\[
 \int d\mu\,\prod_{i=1}^{n}\|w_{B_i}\|_s
                       \le\prod_{i=1}^{n}\beta_{B_i}.
 \tag{17}
\]

The collars and their background supports may overlap. Only the
bad-center sets are required to be disjoint in (17). All covariance and
strong-factor coefficient majorants used in sections 1–5 must be
uniform over this same real integration domain.

Define the rare-vertex intensity by the already used rooted support
norm:

\[
 \epsilon=\sup_x\sum_{B:\,x\in Y_B}
          e^{2a|Y_B|}\beta_B\|F_B\|_{h,s}.
 \tag{18}
\]

For each connected Gaussian block retain the entire atom integrand in
(7), multiply by its actual local `w_B`, and integrate only after taking
the required coefficient majorants. The sum of these integrated atom
majorants, over disjoint label sets, with the exact unordered-family
factor `1/n!`, obeys

\[
\boxed{
 \sup_x\sum_{n\ge1}\frac1{n!}
  \sum_{\substack{(B_1,\ldots,B_n)\\
                   \text{disjoint bad centers}}}
  \sum_{Z\ni x}e^{a|Z|}
  \left\|\int d\mu\,
      \prod_{i=1}^{n}w_{B_i}\,
      \kappa(F_{B_1},\ldots,F_{B_n})_Z\right\|_{2,s}
 \le
 \left(\frac{1+e^{-a}}{1-e^{-a}}\right)^4
              \frac{\epsilon}{1-8\Lambda\epsilon},
 \quad 8\Lambda\epsilon<1.}
\tag{19}
\]

The support labels on the left are the supports of the actual
integrands. When `mu` is a frozen value of a background-dependent law,
(19) is an integrated atom majorant, not an assertion that the resulting
coefficient is intrinsically independent of the background outside `Z`.
Section 7 keeps that distinction explicit.

Here is the complete position and root count. For a fixed rooted tree,
sum from the leaves. At a child endpoint the sum over labels containing
that endpoint is bounded by (18); its fine-field derivatives, including
the fixed incoming endpoint, cost at most `d_i!` by (11). The covariance
row or column sum between parent and child is at most `Lambda`.
Iterating gives `epsilon^n Lambda^(n-1) prod_i d_i!` with the first
vertex anchored at a prescribed site. This argument uses the endpoint
sum before discarding the covariance atoms. It does not incur an extra
factor `|Gamma_B|` for each incident edge.

Choose one deterministic anchor in each `Y_B` and use the anchor of the
first ordered vertex. If the final declared root is `x` and this anchor
is `y`, every connected atom union `Z` containing both satisfies

\[
 e^{a|Z|}\mathbf1_{\{x\in Z\}}
      \le e^{2a|Z|}e^{-a\operatorname{dist}(x,y)}.
 \tag{20}
\]

The sum over anchor positions is bounded, including periodic images, by

\[
 \sum_{z\in\mathbb Z^4}e^{-a|z|_1}
             =\left(\frac{1+e^{-a}}{1-e^{-a}}\right)^4.
 \tag{21}
\]

Thus a root in a residual covariance or source path costs the same
finite factor, without selecting an additional incident field. The
`n=1` term costs this factor times `epsilon`. For `n>=2`, (15) and
`1/n!` give

\[
 \frac{\epsilon^n\Lambda^{n-1}}{n(n-1)}
                 \binom{3n-3}{n-2}
 \le\epsilon\frac{(8\Lambda\epsilon)^{n-1}}{n(n-1)}.
 \tag{22}
\]

The geometric bound in (19) follows. Summation over all tuples is only
used as a positive upper bound on the disjoint tuples. Equation (17)
is never asserted for repeated bad centers. In particular no false
extra rare-factor power is obtained by repeating a local bad weight.

### Explicit one-cell sufficient condition

The existing soft-partition theorem gives, on its coupled first-block
domain and for its actual fixed real positive law,

\[
 \int d\mu\prod_{x\in K}\|w_x^{\rm bad}\|_s
       \le\left[2^{12}e^2(eB)^{244}4^{-k}\right]^{|K|},
 \quad
 k=\left\lfloor\frac{t_0r^2}{2}\right\rfloor,
 \quad t_0=\frac1{122688\pi^2}.
 \tag{23}
\]

Here `B` is the fixed real moment constant in that theorem, not a bad
set. Use a radius `s` no larger than its displayed positive coarse
radius and the reference coefficient radius. The law, covariance and
exact scalar factors must be matched as stated in section 7.

For a concrete family, assign to each bad coarse cell its complete
81 fine sites in (2). The reference plaquette supports and the actual
outgoing coarse-link marks fit in the covering-space box
`[-6R,6R+3]^4` about that cell's fine root. Therefore a permissible
`Y_B` has at most `(12R+4)^4` fine sites; a fixed fine site belongs to
at most `(4R+2)^4` such translated supports. Equations (12), (18), and
(23) give the entirely explicit bound

\[
\begin{split}
 \epsilon\le{}&(4R+2)^4\,2^{12}e^2(eB)^{244}4^{-k}\\
 &\times\exp\left[
 2a(12R+4)^4+
 46656h^2e^{12s}M_fR^2[72S_1(e^{-\sigma})+288]^2
                         (12R+1)^4\right].
\end{split}
\tag{24}
\]

In particular, `8 Lambda epsilon <= 1/2` follows from the exact integer
condition

\[
\begin{split}
 k\log4\ge{}&\log(16\Lambda)+4\log(4R+2)+12\log2+2
              +244(1+\log B)+2a(12R+4)^4\\
 &+46656h^2e^{12s}M_fR^2[72S_1(e^{-\sigma})+288]^2
                         (12R+1)^4.
\end{split}
\tag{25}
\]

The constants are independent of exterior volume and reference depth
under the uniform reference hypotheses. A physical grouping that needs
larger collars must use those collars in (18); (24) is a complete-cell
application and does not remove any required larger collar.

### The matched corrected-reference specialization

The companion
[uniform full-reference moment theorem](../review/uniform_reference_moments_and_compensation.md),
equations (27)–(28) and section 6.1, supplies (17) for the **same**
positive reference that contains the complete corrected Pfaffian. Use
its moment constants `t_0=c_g/8` and `B_+`, and its displayed common
parameter domain. At its frozen real coarse center,

\[
 \mathbb E_j^+\exp\left[t_0\sum_{x\in K}|\phi_x|^2\right]
                  \le B_+^{|K|}.
 \tag{25a}
\]

This value of `t_0` replaces the earlier first-block value only in the
present specialization. The physical source convention and fields do
not change. For `r^2>=2/t_0` and `k=floor(t_0 r^2/2)`, choose a coefficient
radius no larger than

\[
 \frac13\log\left(1+\frac{g^2}{432t_0}\right).
 \tag{25b}
\]

The complete local soft-weight estimate in that section is

\[
 \|w_x^{\rm bad}\|_s
     \le 2^{12}e^2\,4^{-k}
                      e^{t_0|\phi_x|^2/2}.
 \tag{25c}
\]

For disjoint bad sets, (25a) therefore gives (17) with

\[
 \beta_B=\left[2^{12}e^2B_+4^{-k}\right]^{|B|}.
 \tag{25d}
\]

This removes the reference-law mismatch from this fixed-real-center
application. It does not differentiate the reference law with respect
to the marks in (25b). Equations (24)–(25) remain valid after replacing
`(eB)^244` by `B_+`, and `244(1+log B)` by `log B_+`, respectively.

An exact additional scalar factor can use the remaining half moment.
For a whole selected family, let `Gamma` be the union of its complete
collar cells. Require the **joint** scalar estimate of the companion
theorem on that union:

\[
 \|e^{b_\Gamma}\|_s
 \le\exp\left[A|\Gamma|
               +\frac{t_0}{2}\sum_{x\in\Gamma}|\phi_x|^2\right],
 \qquad A\ge0.
 \tag{25e}
\]

If `Gamma_(B_i)` in this paragraph is counted in complete cells, the
integrated joint majorant satisfies

\[
 \mathbb E_j^+\left[
       \|e^{b_\Gamma}\|_s\prod_{x\in\bigcup_iB_i}
                                     \|w_x^{\rm bad}\|_s\right]
 \le\prod_i
 \left\{e^{(A+\log B_+)|\Gamma_{B_i}|}
             [2^{12}e^2\,4^{-k}]^{|B_i|}\right\}.
 \tag{25f}
\]

One can use the right side as the family majorant in the proof of
(19); no factorization of `e^(b_Gamma)` is needed for that estimate.
Its actual support must be included in the assigned support union.
At sites belonging to several collars, the quadratic budget in (25e)
is paid once. Multiplying a separate half-moment estimate per collar
would not prove (25f). The physical scalar compensation still has to
satisfy (25e); the companion theorem identifies precisely this remaining
hypothesis.

## 7. Joining Gaussian blocks to the actual compact integral

The inverse of (5) is the exact full moment identity

\[
 \int d\mu_{G_jC^{-1}}\prod_{i=1}^{n}F_{B_i}
       (\xi+\sqrt3G_jQ_3^\dagger\chi-G_jC^{-1}\eta_*)
 =\sum_{\pi\,\text{partition of }\{1,\ldots,n\}}
                 \prod_{A\in\pi}\kappa((F_{B_i})_{i\in A}).
 \tag{26}
\]

Multiplication by all local soft bad weights and compact integration
are performed on the **whole** right side. For each partition, (17)
applies once to the union of its disjoint bad-center sets. Each block
receives its tree sum from (14). Thus the full joint majorant is

\[
\begin{split}
 &\left\|\int d\mu\,\prod_i w_{B_i}
               \prod_{A\in\pi}\kappa((F_{B_i})_{i\in A})\right\|_{2,s;
                       \,\mathrm{all\ atom\ attachments}}\\
 &\quad\le
 \prod_i\bigl[\beta_{B_i}\|F_{B_i}\|_{h,s}\bigr]
 \prod_{A\in\pi}
 \left\{\sum_{T\,\text{tree on }A}
    \prod_{i\in A}d_i(T)!
    \prod_{\{i,k\}\in T}
            \Lambda e^{-2a\operatorname{dist}(\Gamma_{B_i},\Gamma_{B_k})}
 \right\}.
\end{split}
\tag{27}
\]

The attachment norm in (27) charges added supports; multiplying by
`prod_i exp(2a|Y_(B_i)|)` gives the standalone support bound. A singleton
block has empty-tree value one. No gauge independence between different
blocks is used. A further bosonic joining theorem can now join these
Gaussian-connected blocks with their actual supports and weights.

The following hypotheses still matter for that physical application:

1. The positive law in (17) must be exactly the law accompanying the
   chosen `G_j` and its complete scalar Pfaffian and reference factors.
   Changing to the curvature-corrected reference changes that scalar
   weight. A tail bound for an earlier reference is not automatically a
   tail bound for the corrected reference. One must prove the new bound
   or retain the old reference when its full hypotheses are established.
2. If the compact law changes with the coarse Taylor marks, estimating
   only the marks and conditional integrands against its real value is
   insufficient. Its measure-valued analytic coefficients and inverse
   normalizer must be included. The Gaussian forest identity does not
   differentiate that measure for free.
3. The exact good and bad partition and every strong factor must appear
   in the same scalar identity. The good factors are not idempotent.
   Neither division by a good weight nor omission of any reference
   compensator is used in (17), (26), or (27).
4. A bosonic connected expansion must join the blocks in (26), retain
   the scalar normalization, and establish the admissible later-depth
   input family with its accumulated constants. A Gaussian-connected
   cumulant is not the cumulant of the full gauge-integrated theory.
5. The complete reference/source factor (1a) stays in the exact physical
   identity. A claimed full-output norm must include its required local
   coefficient bounds and its gauge dependence, or use exactly the
   previously declared reference-relative norm that already keeps it.
   The present conditional-factor bound is not a free bound on an
   omitted extensive source Gaussian.

An uncompensated Pfaffian can vanish throughout these formulas. The
full source-saturated coefficient remains; no inverse of that
Pfaffian, and no individual scalar logarithm, has been introduced.
Equations (7), (14), and (19) remove the multi-collar Gaussian
factorization gap. They do not by themselves complete C12 or C13.

## 8. Exact finite checks and their scope

The companion [verification program](verify_connected_strong_contractions.py)
uses rational arithmetic. It checks the signs and every source
coefficient in a three-site quadratic control, the covariance
derivative identity, the complete polynomial forest identity through
the maximal covariance degree of the 36-coordinate control, and the
exact tree-degree count. Its generated
[certificate](connected_strong_contractions_certificate.json) records
the executed counts and exact values.

The three-site control has all twelve Majorana coordinates per site.
Its special full charge form is the direct sum of six canonical
two-dimensional charge forms. The computation proves an exact tensor
identity in all six factors, with an independent source for every one
of the 36 coordinates. It does not enumerate `2^36` subsets individually;
the certificate states this explicitly. The tensor factorization is
between the six internal reference blocks. The covariance connects all
three sites inside every block, so no collar factorization is imposed.

Finite verification establishes those declared finite identities.
Uniform volume/depth bounds and the complete analytic changing-law
application require the proofs and hypotheses above.
