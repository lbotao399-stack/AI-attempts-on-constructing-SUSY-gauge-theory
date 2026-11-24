# Global compact Majorana atoms with coefficientwise envelopes

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
extraction agent. Actual first Wilson block; all original sources and all
retained fermion coordinates.**

This note constructs one fixed family of actual finite-support functions
on the complete compact fine-field domain. Their sum is the full fine
Pfaffian logarithm relative to the chosen reference, together with the
complete variation of the retained/source quadratic. The bounds sum
**individual coefficientwise compact suprema**. A supremum taken after
summing coefficients would not suffice for a later Gaussian tensor
estimate and is not used here.

The input is the actual finite-range matrix and complete forest chart of
[`connected_boundary_insertion.md`](../../stage40_20261124/extraction/connected_boundary_insertion.md).
The polynomial inverse construction follows
[`finite_support_inverse_logarithm.md`](../../stage35_followup_20261124/sources/finite_support_inverse_logarithm.md),
with the stronger endpoint count below. No matrix, field, color, spinor,
source coefficient, or nonlinear link term is removed.

## 1. Complete matrix, real compact domain, and coefficient envelopes

Fix a real reference configuration `U_*` in the actual forest chart and
all independent forest orbit variables. The forest links remain fixed;
every nonforest link is an independent compact variable. Keep the full
matrix

\[
 L(U)=D_W(m;U)+Q^\dagger Q,\qquad G(U)=L(U)^{-1},
 \qquad |m|\le\frac1{2592}.                                  \tag{1}
\]

Here `Q` is the actual 81-site forest average. It is independent of the
nonforest variables in this chart. Its entries retain their actual
root-path supports, of length at most eight; the corresponding supports
of `Q^dagger Q` have length at most sixteen.

Use the original coordinate source list: there is one source for every
original fine Majorana coordinate. Its forest-frame map `F` consists of
the full on-site adjoint rotation of the independent forest orbit
variable. It is independent of the nonforest link variables. All four
spinor coordinates and all three color coordinates are included. With a
common original-source radius, the sum of the compact suprema of the
scalar entries of `F`, with that radius included, is at most **36 times
that radius** at each fine endpoint. Indeed there are four identical
complete three-by-three adjoint blocks and every entry has modulus at
most one. Retain its original cell-forest root path in the declared
support, even though the transformed orbit variable itself is an
independent integration coordinate. A path has at most nine sites and
at most 81 such endpoint paths can meet a specified fine root. Thus a
concrete common row, column and rooted choice at the weight `4a` below
is

\[
 N_\eta=2916\,e^{36a}
              (\text{common original-source radius}),
 \qquad 2916=81\cdot36.
                                                               \tag{1a}
\]

Any positive target value of `N_eta` is obtained by taking the common
original-source radius to be `N_eta exp(-36a)/2916`. Every original
source still has that strictly positive radius. Thus this assumption
is explicit for the universal original source list;
it is not inferred from a pointwise row bound for an unspecified source
map. Other source substitutions must supply the same stronger norm.

For each nonforest link use relative real exponential coordinates

\[
 U_e=U_{*,e}\exp\bigl(i v_e\cdot\sigma/2\bigr),\qquad
 |v_e|\le2\pi,\qquad
 U_e(t)=U_{*,e}\exp\bigl(i t v_e\cdot\sigma/2\bigr),
 \quad 0\le t\le1.                                          \tag{2}
\]

Choose a measurable principal representative separately at each link.
At the antipode any fixed axis supplies a representative of length
`2 pi`. The identities below hold for every representative; individual
atoms can depend on that choice, while their complete sum has the
specified branch-independent endpoint value. No compact configuration
is omitted. The functions of the real coordinates in (2) have analytic
continuations about every such representative, including representatives
on the boundary of the coordinate ball.

A coefficientwise envelope means a nonnegative number for each canonical
Taylor/Grassmann coefficient, bounding its absolute value uniformly over
the stated real compact centers and the independent forest orbit
variables. Sum those numbers with the declared source radii, retained
radius two, analytic radii and support weights. This order of supremum
and summation is used throughout. Products use convolution of these
nonnegative envelopes and the exact Grassmann signs before absolute
values are taken. Canonical reordering and coincidences can only decrease
the resulting upper bound.

The cell-forest inequality gives `Re L>=1/2592` for every real compact
configuration. With

\[
 \rho=\frac1{128\cdot2592},\qquad c=\frac1{5184},\qquad
 H=32,\qquad \ell=16,                                       \tag{3}
\]

the common componentwise complex polydisc of radius `rho` about any real
center has `Re L>=c` and `||L||<=H`. This also holds along every path (2).
For example the complete hopping perturbation has operator norm at most
`8(exp(3 rho)-1)<=48 rho`. The same estimate holds for exponential
coordinates about a nonzero real vector: the Duhamel expansion inserts
the complex perturbation between unitary real evolution factors. There
is no factor exponential in the size of the real compact center.

## 2. A stronger fixed-support inverse construction

Keep the following explicit constants, chosen before the coupling and
the volume:

\[
\begin{split}
 \lambda&=2H^2/c,\qquad
 q=\sqrt{1-c^2/(4H^2)},\\
 B_{16}^{\rm sup}
   &=\frac{33^4}{\lambda}
          \frac{1+11q+11q^2+q^3}{(1-q)^5}.
\end{split}                                                    \tag{4}
\]

Let `N` be the least positive integer satisfying

\[
 (32N+1)^4q^N\le\frac1{32},\qquad
 V_N=(64N+3)^4.                                              \tag{5}
\]

It exists because `0<q<1`. Choose positive `s,a` such that

\[
\begin{split}
 s&\le\min\{\rho/(48V_N),\log2/12\},\\
 4a&\le\min\{1/64,\log(4/3)/V_N,\log2/18\}.
\end{split}                                                    \tag{6}
\]

The factor four reserves support-weight margins for later marking and
root counting. All inverse estimates in this section use weight `4a`.

Define the actual matrix polynomials

\[
 S(U)=\mathbf1-L(U)/\lambda,\qquad
 T_N(U)=\lambda^{-1}\sum_{n=0}^{N-1}S(U)^n.
                                                               \tag{7}
\]

The accretivity and norm bounds give `||S||<=q` throughout the complex
polydisc, uniformly over all real compact centers. Each full block
`S(U)^n(x,y)` therefore has norm at most `q^n`. It vanishes unless
the endpoint distance is at most `16n`. As one actual function it
depends only on a fixed connected box about `x` containing all paths of
at most `n` complete local atoms. The support includes both endpoints
and all their background arguments. For `n<=N`, the fixed boxes can be
chosen to have at most `V_N` sites. They depend on the lattice geometry
and endpoints, not on the numerical value of `U` or the chosen Taylor
center. Periodic identification can reduce their cardinality.

For a Taylor multi-index in at most `12V_N` link coordinates, Cauchy's
formula bounds the supremum of its individual full-block coefficient by
`q^n rho^(-degree)`. Summing these individual bounds at radius `s`
costs at most

\[
 (1-s/\rho)^{-12V_N}<2.                                     \tag{8}
\]

There are at most `(32n+1)^4` possible final endpoints in a row. In
particular the present argument does not interchange a supremum with
that endpoint sum. It first bounds each complete block separately and
then counts the endpoints. The support weight costs at most `4/3` by
(6). The identity

\[
 \sum_{n=0}^{\infty}(n+1)^4q^n
       =\frac{1+11q+11q^2+q^3}{(1-q)^5},\qquad
 (32n+1)^4\le33^4(n+1)^4                                  \tag{9}
\]

proves the coefficientwise-envelope row and column bounds

\[
 \operatorname{row}(T_N)\le\frac83 B_{16}^{\rm sup},\qquad
 \operatorname{row}(S^N)\le\frac1{12}.                      \tag{10}
\]

Here `row` denotes the larger of the complete block row and column
sums. Their rooted bounds are at most `V_N` times the corresponding
row bounds: a specified root in the fixed box about `x` permits at
most `V_N` possible initial endpoints. The same proof applies to a
column, using the larger fixed box already counted in `V_N`.

The exact identity

\[
 G(U)=T_N(U)\sum_{k=0}^{\infty}(S(U)^N)^k                    \tag{11}
\]

is absolutely convergent in this stronger envelope algebra. Expand only
the products of the fixed full blocks in (11). Within each such block
keep its complete polynomial value; this retains the cancellations
that gave `q^n`. Every resulting atom is an actual finite-support
function on the full compact domain. Adjacent blocks meet at their
summed endpoint, so their support union is connected. The complete
sum equals the full inverse without a polynomial or path truncation.

Multiplying complete blocks before passing to scalar entries costs at
most 144 for the final block. Summing the geometric series and its
root placements gives

\[
\begin{split}
 \Lambda_{\rm row}
   &=144\,\frac{12}{11}\frac83 B_{16}^{\rm sup},\\
 \Lambda_{\rm root}
   &=144\,\frac{144}{121}V_N\frac83 B_{16}^{\rm sup}.
\end{split}                                                    \tag{12}
\]

These are sums of individual scalar-coefficient envelopes, uniformly
over all compact values, all allowed real centers and the path parameter.
They are stronger constants than the pointwise-row constants in the old
boundary note. That note's smaller endpoint count cannot simply be
reused after moving the supremum inside the endpoint and coefficient
sums. Equations (4)–(12) make the required strengthening explicit.

## 3. Integrating the full logarithmic derivative

Write `L_t=L(U(t))`, `G_t=L_t^(-1)` and differentiate (2) in `t`.
Every atom of `dot L_t` is an actual local hopping atom with its full
generator factor. It vanishes when all `v_e=0`. At a real center,
the coefficient envelope of that factor at radius `s` is at most
`2 pi+3s`. The accompanying adjoint exponential is bounded by the
same `exp(3s)` majorant used in the old complete hopping count.
Consequently the scalar-entry row, column and rooted bounds are

\[
 \operatorname{row}(\dot L_t),\operatorname{root}(\dot L_t)
       \le4608(2\pi+3s)\le41472.                            \tag{13}
\]

The number 4608 counts all sixteen directed endpoint atoms meeting a
fine site, all 144 scalar entries of each complete block, and its
analytic/support weight at most two. The last inequality follows from
`2 pi<8` and `3s<1`. There is no small-field restriction in (13).

At the centered vacuum chart, on a componentwise radius `r<=s`, the
generator instead has coefficient norm at most `3r`. Thus the same
complete bounds improve to

\[
 \operatorname{row}(\dot L_t),\operatorname{root}(\dot L_t)
       \le13824r.                                           \tag{14}
\]

The positive oriented fine Pfaffian of (1) fixes its logarithm without
a field-dependent sign. Positivity and the mass interval are those of
[`determinant_local_norm.md`, section 1](../../stage30_20261124/wilson/fine/determinant_local_norm.md).
The exact scalar relative logarithm is

\[
 \log\frac{\operatorname{Pf}(CL(U))}{\operatorname{Pf}(CL(U_*))}
       =\frac12\int_0^1\operatorname{Tr}(G_t\dot L_t)\,dt.
                                                               \tag{15}
\]

The complete nonconstant retained/source quadratic is

\[
\begin{split}
 &-\frac12\chi^TC(D'(U)-D'(U_*))\chi
   +\sqrt3\,\eta^TF(G(U)-G(U_*))Q^\dagger\chi\\
 &\hspace{24mm}
   -\frac12\eta^TF(G(U)-G(U_*))C^{-1}F^T\eta\\
 &=-\int_0^1\left[
      \frac32\chi^TCQG_t\dot L_tG_tQ^\dagger\chi
      +\sqrt3\,\eta^TFG_t\dot L_tG_tQ^\dagger\chi
      -\frac12\eta^TFG_t\dot L_tG_tC^{-1}F^T\eta
                 \right]dt,
 \qquad D'(U)=3\mathbf1-3QG(U)Q^\dagger.
\end{split}                                                    \tag{16}
\]

The signs follow from `dot G_t=-G_t dot L_t G_t`. Formula (16) keeps
both the mixed source term and the complete source-contact term.

Insert (11) separately in every inverse factor of (15)–(16), retain
the full matrix blocks, and integrate each resulting coefficient in
`t`. Denote these labelled, connected-support functions by `b_Y`;
multiple labels may have the same support `Y`. The absolute convergence
proved above permits every sum and integral in this construction. Each
atom contains a differentiated hopping, and therefore

\[
 b_Y(0;\chi,\eta)=0
 \quad\hbox{for every label separately}.                    \tag{17}
\]

For scalar atoms, (17) is individual vacuum subtraction with no
unassigned extensive constant.

The scalar atoms are real at real compact fields. To check this without
taking a real part of the physical density, use the exact charge reality
identity from
[`positive_mass_contact.md`, equation (3)](../../stage35_20261124/currents/positive_mass_contact.md):
the fixed spin matrix `gamma_5 C` intertwines complex conjugation of
every gamma matrix with itself. Adjoint compact links and the temporal
spin signs are real. Each complete block in (7), each differentiated
hopping, and each product of these blocks consequently has this same
intertwining property. The trace of each closed full-block product in
(15) is real. Integration in `t` preserves this identity for each
scalar labelled atom. All spinor and color entries remain in those
closed products.

## 4. Complete rooted bounds, compact and GOOD

The complete scalar-entry row, column and rooted bounds for `Q,Q^dagger`
are at most 216 at (6), as in the previous boundary proof. Define the
following one explicit constant using the stronger inverse bounds (12):

\[
\boxed{\begin{split}
 B={}&2304(\Lambda_{\rm root}+\Lambda_{\rm row})\\
 &+4608(3\Lambda_{\rm row}^{\,2}
                     +2\Lambda_{\rm row}\Lambda_{\rm root})
       \left(6\cdot216^2+2\sqrt3\,216N_\eta
                                      +\frac12N_\eta^2\right).
\end{split}}                                                   \tag{18}
\]

The scalar factor one half and the two root placements in (15) give
the first line. In each quadratic chain of (16), the root has three
placements outside the inverse factors and two inside them. Their
sum is the factor `3 Lambda_row^2+2 Lambda_row Lambda_root`.
Retained radius two gives the exact complete coefficient budgets
`6*216^2`, `2 sqrt(3)*216 N_eta`, and `N_eta^2/2` for the three
terms. The charge matrix permutes scalar rows with unit phases.

Combining (13) or (14) with this count gives, for every fine root `x`,

\[
\boxed{\begin{split}
 \sum_{Y\ni x}e^{4a|Y|}
       \|b_Y\|_{\text{coefficientwise compact envelopes},s}
       &\le9B,\\
 \sum_{Y\ni x}e^{4a|Y|}
       \|b_Y\|_{\text{centered Taylor coefficients},r}
       &\le3rB,\qquad 0<r\le s.
\end{split}}                                                   \tag{19}
\]

The first line supplies individual scalar coefficient envelopes before
their sum. The second includes the complete Taylor coefficients at the
reference and all original marks, with the forest orbit supremum also
taken coefficientwise. For the actual GOOD domain `|v_e|<=g^(7/8)`,
it applies with `r=g^(7/8)` once `g^(7/8)<=s`.

Additional support markings have explicit cost. For example
`|Y| exp(-a|Y|)<=1/a` gives

\[
 \sup_x\sum_{Y\ni x}|Y|e^{3a|Y|}\|b_Y\|
       \le\frac{9B}{a},
 \qquad
 \sup_x\sum_{Y\ni x}|Y|e^{3a|Y|}\|b_Y\|_r
       \le\frac{3rB}{a}.                                    \tag{20}
\]

The bounds hold for any subfamily of the displayed labelled atoms.
At any real Taylor center, the complete sum over ordered derivatives
of total order `n` is at most `n! s^(-n) 9B` per fine root. These
derivatives are evaluated at that center; the statement is not a
same-radius Taylor norm for the differentiated function. In particular,
after `v=g phi`, any real scalar subfamily has weighted Hessian row
bound at most

\[
                    18B\,g^2/s^2                          \tag{21}
\]

at a support-distance weight paid from the reserved margins in (6).
One can therefore quantify the Hessian cost of retaining or deleting
any such scalar subfamily. This estimate does not by itself assert
convexity of the resulting gauge measure.

## 5. The exact reference and every original source

Relative to the original oriented retained measure, the full conditional
fine-integrated density is exactly

\[
\begin{split}
 &3^{-6V_c}\frac{\operatorname{Pf}(CL(U_*))}{\operatorname{Pf}C}
       \exp\left[-\frac12\chi^TCD'(U_*)\chi\right]\\
 &\quad\times
       \exp\left[
         \sqrt3\,\eta^TFG(U_*)Q^\dagger\chi
            -\frac12\eta^TFG(U_*)C^{-1}F^T\eta
            +\sum_Y b_Y(v;\chi,\eta)
           \right].
\end{split}                                                    \tag{22}
\]

The two original-source terms on the second line remain present at
the reference. Their connected-support coefficientwise envelope norm
is at most

\[
 (2\Lambda_{\rm row}+\Lambda_{\rm root})
           \left(432\sqrt3\,N_\eta+\frac12N_\eta^2\right).
                                                               \tag{23}
\]

This follows by the three root placements in `F G Q^dagger` and
`F G F^T`. A positive reduction of the original mark radii makes (23)
as small as required while keeping every coefficient of the complete
finite polynomial. The retained Gaussian and its scalar normalization
in the first line of (22) are explicitly retained.

The source terms in (22) depend on the independent forest orbit variables
through `F`. They stay inside their Haar integral. Coefficientwise
envelopes hold uniformly over those variables, so normalized product
Haar integration contracts each envelope. It does not justify moving
the reference source polynomial through that integral or replacing it
by its conditional mean. No source-dependent normalizer has been
introduced.

## 6. Bad-touching atoms and the Gaussian envelope interface

For a chosen set `D` of bad coarse cells, its fine-site set has exactly
`81|D|` sites. Assign to the bad insertion all labelled atoms whose
supports meet that fine-site set, and leave every other atom in the
GOOD factor. A discarded label in neither class does not occur: this
is an exact partition of the entire family in (22).

The first line of (19) gives the total weighted coefficientwise
envelope sum of the bad logarithm at most

\[
                       729B|D|.                             \tag{24}
\]

Exponentiate using exact ordered lists of labelled atoms with weight
`1/k!`. Submultiplicativity, coefficient convolution and the union
bound on support weights show that the complete exponential, with
all Grassmann degrees, has coefficientwise envelopes with weighted
sum at most `exp(729B|D|)`. This is an envelope for each source
coefficient separately, not a supremum of a summed polynomial.

If `D` is connected in the coarse adjacency used for rough components,
adjoin its one-cell fine collar once to the support of each full list.
Its cardinality is at most `6561|D|`. The union is connected and the
anchored envelope bound at exponent `a` is

\[
\boxed{\exp[(729B+6561a)|D|].}                              \tag{25}
\]

For disconnected `D`, keep the component labels. A selected atom
joining several components joins their full supports, and those
components must be integrated jointly after being combined. No
product of independently normalized component averages is substituted
for that integral. The unused support margins in (19) can be retained
for this connecting support.

Here is the precise interface with a scalar Gaussian bound. Suppose the
remaining scalar rough-region factor has already been bounded pointwise
by

\[
 K_D\exp\left[\tfrac12\phi^TV_D\phi\right]
                                                               \tag{26}
\]

with the exact scalar constant `K_D` and the actual positive quadratic
matrix `V_D` of that scalar comparison. Multiply the coefficientwise
envelopes constructed above by the same right-hand side of (26).
For each canonical marked coefficient, this gives a pointwise bound
with a nonnegative coefficient-specific constant; their weighted sum
is at most `K_D exp[(729B+6561a)|D|]`. Thus a scalar Gaussian tensor
estimate may be applied to each coefficient separately and then summed.
The common scalar Gaussian normalization in (26) remains the actual
one. This step uses neither `sup sum` in place of `sum sup` nor a
source-dependent replacement of that normalization.

The GOOD-only subfamily has the second bound in (19), independently
of the shape of `D`. Scalar and source parts, including the nonconstant
retained quadratic, are all covered by that bound.

## 7. Relation to boundary chains and remaining scope

The same stronger core construction applies to the complete cut
matrices and restored-hopping interpolations: their uniform complex
gap, finite range and norm budgets are the same as (3). Consequently
all exact algebraic identities in
[`multicut_marked_chains.md`](multicut_marked_chains.md) and
[`anchored_boundary_density.md`](anchored_boundary_density.md) admit
the coefficientwise-envelope version of their stated bounds after
using (12) and recomputing their displayed constant `B`. This is a
corollary of the stronger construction, not an inference from a
pointwise polynomial bound alone. It includes all source contacts,
all interpolation parameters and the original forest Haar variables.

For a fixed real coarse background, (15)–(25) give the requested global
compact atom decomposition and the full deterministic marked insertion.
For varying coarse analytic arguments, the actual stationary field
`U_*` and source forest transformation still require their complete
connected analytic substitution. A finite-support label at fixed
`U_*` is not asserted to make that coarse dependence finite range.
All such dependence remains in (22).

The remaining all-order normalized gauge cluster theorem must combine
these exact atoms with the actual scalar action, its Haar factors,
normalizers and rough-region domains. It must control the complete
connected logarithm after that integration. The present theorem is
an input to that task and does not replace it. **C13 remains partial
until that full marked integration and covariant extraction are closed.**
