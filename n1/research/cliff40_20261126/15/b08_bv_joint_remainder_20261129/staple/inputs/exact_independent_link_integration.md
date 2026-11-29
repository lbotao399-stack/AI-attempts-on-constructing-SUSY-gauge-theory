# Exact staple integration of a complete polynomial source

Author: ChatGPT, GPT-6 Astra Pro, `/root`, for Li Botao.
Scientific input: PR 228, `0325a3c896573496f97788d120467392999c42d0`.
Issue 149; original theta-zero Wilson–Majorana B08.3.

This is an exact integration identity at the original running coupling.
It integrates a specified set of original links without an action truncation.
The remaining integrated signed centers and the physical response determinant
are not evaluated. No completion increment or total computational speedup is
claimed. The exact Pfaffian polynomial, including every retained-kernel chart,
is the input, not a rational factor considered separately.

## 1. A set of original links that never share a plaquette

Retain `3|N`, `N>=36`, `t=N/3`, `|m|<=1/2592`,
`beta_N=4 log N`, and the original antiperiodic fermion seam. For this
calculation select the original temporal links whose starting spatial
coordinates obey

\[
x_1+x_2+x_3=0\pmod3.
\tag{1}
\]

Every link satisfying (1) is integrated; no gauge or fermion configuration is
removed. This is an order of integration. There are exactly `N^4/3` such
links. A temporal plaquette contains its two temporal edges at spatial
starting points differing by one lattice unit. Their residues in (1) differ
by one modulo three, also across a periodic seam because `3|N`. Thus no
plaquette contains two selected edges. A spatial plaquette contains none.

Each selected edge belongs to six distinct plaquettes. Therefore exactly
`2N^4` plaquettes meet the selected set, and exactly `4N^4` do not. At
`N=36` these counts are respectively

\[
559872\quad\hbox{links},\qquad
3359232\quad\hbox{incident plaquettes},\qquad
6718464\quad\hbox{remaining plaquettes}.
\tag{2}
\]

This eliminates one twelfth of the original `4N^4` integration variables
in one exact batch. Subsequent batches acquire the interactions displayed
below; independence of later batches is not assumed.

## 2. Entire one-link integral, including a zero staple

Use the quaternion coordinates already used in the pinned Haar theorem:
`U=q_0 I+i(q_1 sigma_1+q_2 sigma_2+q_3 sigma_3)`, with `|q|=1`.
For a selected edge, hold every other link fixed. Each incident original
plaquette trace `x_p=tr_2 U_p/2` is a real linear function of this
quaternion. Its four real coefficients have Euclidean length one: they
are the quaternion of the oriented product of the other three links,
with the corresponding inverse or conjugation when required.

For this paragraph, let `v` denote beta_N times the sum of these six real
coefficient vectors. This is the actual Wilson staple, not a new action.
The incident exponent is exactly `v dot q`, with

\[
|v|\le6\beta_N=24\log N.
\tag{3}
\]

The normalized Haar integral is

\[
\boxed{
\int_{SU(2)}dH(U)\,e^{v\cdot q}
=\sum_{k=0}^{\infty}\frac{|v|^{2k}}{4^k k!(k+1)!}
=\frac{2I_1(|v|)}{|v|}.}
\tag{4}
\]

Here `I_j` is the modified Bessel function defined by the convergent
positive series

\[
I_j(r)=\sum_{k=0}^{\infty}
\frac{(r/2)^{2k+j}}{k!(k+j)!},\qquad j=1,2,\ldots.
\tag{5}
\]

Every apparent quotient at `r=0` is evaluated by this entire series.
In particular the value of (4) at a zero staple is one. Formula (5)
agrees with [DLMF 10.25.2](https://dlmf.nist.gov/10.25.E2); no external
asymptotic estimate is used here.

To prove (4), rotate the real four-vector `v` by invariance of the uniform
unit-three-sphere measure. Odd moments vanish. The pinned normalized
Haar moment gives

\[
\int dH(U)\,(v\cdot q)^{2k}
=|v|^{2k}\frac{(2k)!}{4^k k!(k+1)!}.
\tag{6}
\]

The exponential series converges uniformly on the compact unit sphere
for every bounded `v`, so (6) integrates it term by term. The same
argument permits every finite derivative of (4), including at `v=0`.

For any complete polynomial in the selected link coordinates, replace
each coordinate by the derivative with respect to its corresponding
staple coordinate and apply it to (4). More explicitly, if `hat a`
is one of the six complete source polynomials of PR 228, then

\[
\int dH(U)\,\widehat a(q;U_{\rm rest},m)e^{v\cdot q}
=\widehat a(\partial_v;U_{\rm rest},m)
\sum_{k=0}^{\infty}\frac{|v|^{2k}}{4^k k!(k+1)!}.
\tag{7}
\]

The substitution in (7) acts only on gauge coordinates; it does not
select spinor entries or modify the original source. Both original
spinor readouts, all centered shifts and the original thermal signs are
inside `hat a`. Its coefficients include the full complementary
Pfaffian, not an inverse of a possibly singular retained matrix.

## 3. Finite tensor order and exact contractions before a bound

The pinned fine-pivot theorem gives degree at most thirteen per link for
each complete unweighted source readout and degree at most twenty-six
for each of the thirteen Haar bilinears. Therefore (7) uses at most
thirteen derivatives per selected link for a center, and twenty-six for
a bilinear. The full explicit breaking source has degree at most sixteen;
its two-copy bilinears use at most thirty-two. Mass derivatives insert
the full original scalar mass insertion and do not increase gauge degree.

For clarity, a tensor formula for every derivative can be stated without
expanding any spinor. In a derivative of order `r`, choose any collection
of disjoint pairs among its `r` derivative slots. If that collection has
`j` pairs, contract those slots with the Euclidean metric, put `v` in
each unpaired slot, and multiply by

\[
\frac{2I_{r-j+1}(|v|)}{|v|^{r-j+1}}
=\frac1{2^{r-j}}\sum_{k=0}^{\infty}
\frac{(|v|^2/4)^k}{k!(k+r-j+1)!}.
\tag{8}
\]

Sum once over all such disjoint-pair collections, including the empty
one. Equation (8) follows by repeatedly differentiating a function of
`|v|^2`: each new derivative either creates an unpaired vector or pairs
with one previous vector. An order-`r` term with `j` pairs has
`2^(r-j)` times the `(r-j)`th derivative with respect to `|v|^2`.
Differentiating the series in (4) gives exactly (8).

At a zero staple only completely paired tensors survive. The coefficient
for a derivative of even order `2j` is

\[
\frac1{2^j(j+1)!}.
\tag{9}
\]

Thus (8) includes the original exact Haar moments as its zero-staple
value, without a singular chart. The one-source calculation shares
fourteen scalar radial functions, and the thirteen bilinears share
twenty-seven. These are radial-function family counts, not counts of
all tensor entries, source terms, network bonds or arithmetic operations.

Complete signed coefficients are combined and contracted with (8)
before an absolute value is taken. For the thirteen unweighted Haar
bilinears the same operation uses `v=0` at every original edge. The
source tensor is generally coupled across edges; local integrals may be
shared, but no factorization of the global Pfaffian into link functions
has been asserted. The original two histories are integrated separately.
An auxiliary bilinear shares a gauge history between its two fermion
copies only for that norm calculation, exactly as in PR 228.

## 4. Exact batch formula at the original coupling

In the next display the product runs over all edges satisfying (1),
and the plaquette sum runs over plaquettes containing none of them.
The operator `hat a({partial_v};U_rest,m)` replaces the selected gauge
coordinates in the complete original polynomial simultaneously:

\[
\boxed{
\widehat a(m)=\int dU_{\rm rest}\,
e^{-6\beta_NN^4+\beta_N\sum_{p\,\rm remaining}x_p}
\left[
\widehat a(\{\partial_{v_e}\};U_{\rm rest},m)
\prod_{e\,\rm selected}\frac{2I_1(|v_e|)}{|v_e|}
\right]_{v_e=\,\text{actual staple of }e}.}
\tag{10}
\]

Every original plaquette weight occurs exactly once. The original
`6 beta_N N^4` scalar is retained; no conditional gauge partition is
divided out. This proves (10) by conditional Fubini integration of
bounded polynomial source coefficients on a compact domain. The fine
Pfaffian elimination is merely an exact way of obtaining those
coefficients, so the identity extends over all retained-kernel strata.

The Bessel factors in (10) couple the remaining gauge variables through
their staples. They are entire, rather than finite-degree polynomials
of those remaining variables. Applying the old degree-thirteen bound
to the resulting individual factors would be incorrect. This batch
does not supply a polynomial-size contraction or an evaluated physical
endpoint, and it does not close the remaining lattice integral.

## 5. All derivative contacts remain in the exact integral

Mass differentiation commutes with (10), because the gauge staples
have no mass dependence. It differentiates the full original polynomial
coefficient, so it retains the full two-, four- and six-fermion source
families. In the input convention,

\[
\partial_m\widehat\Phi=-\widehat{\Phi\Sigma},\qquad
\Sigma=\tfrac12\sum_x\lambda_x^TC\lambda_x,
\tag{11}
\]

with an additional explicit derivative for any source that explicitly
depends on mass. Neither a fine Pfaffian nor a retained source row is
held fixed when differentiating its factorized representation.

For an ordered original link derivative acting on a remaining variable,
differentiate (10) as a composition: first its coefficient functions,
then every staple argument, then the external gauge weight. The
chain-rule derivative of a factor in square brackets has exactly the
coefficient derivative of `hat a` and, for each selected edge, the
contraction of `X v_e` with one further `partial_(v_e)` derivative of
that same full expression. Repeating this ordered rule retains both
`X Y v_e` and the product of first staple derivatives in the second
contact. The derivatives do not commute when the original left-invariant
generators do not commute. All terms come from the entire formula (4),
including at `v_e=0`.

For a derivative acting on an integrated edge, the exact Haar identity
is instead

\[
0=\int dH(U_e)\,X_{e,a}
\left[\widehat\Phi(U)e^{v_e\cdot q_e}\right]
=\int dH(U_e)e^{v_e\cdot q_e}
\left[X_{e,a}\widehat\Phi+
\beta_N\widehat\Phi\sum_{p\ni e}X_{e,a}x_p\right].
\tag{12}
\]

The polynomial in (12) includes the exact source variation and the
complete Pfaffian derivative. It is not just a derivative of the vacuum
Bessel function. The original point-split cubic term, with coefficient
`1/beta_N`, remains in the breaking source before this integration by
parts. Its coefficient is not reconstructed by a finite Ward sum.

No truncated weight is used in (10) or (12), so this step has no
gauge-force boundary remainder. A later character truncation has the
boundary term in the companion character theorem, and must retain it.
Final normalized readouts keep the exact original `(Z_N c_2)^2`.
Differentiation therefore includes

\[
\partial_m\frac{P}{\widehat c_2^2}
=\frac{\partial_mP}{\widehat c_2^2}
-\frac{2P\,\partial_m\widehat c_2}{\widehat c_2^3},
\quad
\partial_m\frac{\widehat\delta}{\widehat c_2^2}
=\frac{\partial_m\widehat\delta}{\widehat c_2^2}
-\frac{2\widehat\delta\,\partial_m\widehat c_2}
{\widehat c_2^3}.
\tag{13}
\]

## 6. A finite radial evaluation check, and its precise limit

Positive series permit exact rational interval evaluation without a
large universal gauge cubature. For each radial coefficient (8), if
the sum through `k=K` is used, its omitted terms are at most

\[
\frac{1}{2^{r-j}}
\frac{(|v|^2/4)^{K+1}}{(K+1)!(K+r-j+2)!}
\left[1-\frac{|v|^2}{4(K+2)(K+r-j+3)}\right]^{-1},
\tag{14}
\]

provided the quantity subtracted from one is less than one. This
follows from the exact ratio of consecutive positive terms; that ratio
decreases along the omitted tail. All tensor contractions still carry
their signed source coefficients before interval errors are enclosed.

At `N=36`, exact rational logarithmic bounds give `24 log 36<87`.
With `K=192` the largest ratio in (14) is bounded by

\[
\frac{87^2}{4\cdot194\cdot195}=\frac{2523}{50440}<1.
\tag{15}
\]

The verifier proves with rational arithmetic that the right side of
(14), using `|v|=87` and `r-j=0`, is less than `2^-250`.
The same is then true for every higher radial order. This is a
certificate for a scalar radial-function evaluation, not an error
certificate for the complete source contraction. Summing all signed
source contractions, their interval errors and the remaining gauge
integration is still required before dividing by the original current
signal. The companion character theorem states that shared-current
test; it is not replaced here by the inherited universal current bound.

The verifier additionally checks the zero-staple tensors, exact
polynomial/exponential coefficient contractions, and the plaquette
independence of the selected link set on periodic fixtures. The proof
of (1) is valid for the entire prescribed family. None of these checks
computes the original `N=36` signed center, determinant margin or a
mass sequence satisfying `N|P/hat delta| -> 0`.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
