# Fractional inverse Wilson smoothing of the complete spatial density

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/actual_admissibility_4050`.
Task `cliff40-15`, Issue 149, original Wilson–Majorana B08.3.
Input commit `a539cdbd386742764ec36ba1e963eb8bededdca7`, tree
`b35ef6f10718326a06236506beaf14146032525e`.

**Bounded theorem, submitted for distinct internal AI review.** A small
negative fractional power of the complete original Wilson convolution
can act on the entire spatial density without the exponential price
from its pointwise reciprocal. Every link representation, every
plaquette, and every tensor-product channel remains. The theorem also
controls a complete finite link-polynomial multiplier with its explicit
coefficient norm retained. It does not supply the missing lower bound
for the original long-distance physical current.

The coordinating author `/root` proposed fractional interpolation as a
way to avoid the outer reciprocal spatial density, and subsequently
proposed extending the result to complete polynomial tests. This author
derived the dilation and complete-fusion bounds, the scalar-density
estimate and the polynomial extension below. A proposed shortcut that
the four-link plaquette function has Fourier-algebra norm equal to its
value at the identity is not used: it need not be positive definite as
a function of four independent link variables. The complete tensor
calculation below retains its full dimension price.

## 1. Original normalization and the claim

On a complete original spatial slice, there are `3N^3` links and
`3N^3` plaquettes. The original product Haar measure is normalized.
The unchanged convolution and spatial density are [1]

\[
\begin{aligned}
K(U,V)&=\prod_{e\ {
\rm spatial}}
\exp\!\left[-\beta\left(1-\tfrac12
\operatorname{tr}_{\mathbf2}(U_e^{-1}V_e)\right)\right],\\
v(U)&=\prod_{p\ {
\rm spatial}}
\exp\!\left[-\beta\left(1-\tfrac12
\operatorname{tr}_{\mathbf2}U_p\right)\right].
\end{aligned}
\tag{1}
\]

Here `beta=4/g^2>0`, `3|N`, `N>=36`, and all original physical
fields and temporal conditions are unchanged. The result for (1)
is a scalar gauge-coefficient estimate; the convolution acts as the
identity on every original fermionic state.

The existing highest-weight label `n=0,1,...` indexes the complete
SU(2) representation of dimension `n+1`. Its one-link convolution
eigenvalue is [2,3]

\[
\lambda_n(\beta)=\frac{2e^{-\beta}}\beta I_{n+1}(\beta),
\qquad
I_n(\beta)=\sum_{k=0}^{\infty}
\frac{(\beta/2)^{2k+n}}{k!(k+n)!}.
\tag{2}
\]

Thus `K/lambda_0(beta)^(3N^3)` is the complete positive injective
normalized convolution. A negative fractional power below is its
closed spectral operator, with every representation retained.

Let `eta>0` be the fixed real power of the original spatial density.
For every

\[
0<\epsilon\le\frac1{1280\max\{1,\eta\}},
\tag{3}
\]

the entire function `v^eta` belongs to its inverse-power domain and

\[
\boxed{
\left\|
\left(\frac K{\lambda_0(\beta)^{3N^3}}\right)^{-\epsilon}
v^\eta\right\|_{L^2(dU)}
\le
\left[(1+\eta\beta)^6+63772920\right]^{3N^3}.}
\tag{4}
\]

The number `63772920` is exactly `120*9^6`. The constants are chosen
for an elementary complete proof; optimality is not asserted.

## 2. Exact comparison between two coupling scales

The inherited complete adjacent-ratio estimates give, for every
integer `n>=0`,

\[
\sum_{k=1}^{n}\operatorname{arsinh}\frac{k}{\beta}
\le
-\log\frac{I_{n+1}(\beta)}{I_1(\beta)}
\le
\sum_{k=1}^{n}\operatorname{arsinh}\frac{k+1}{\beta}.
\tag{5}
\]

At `n=0` all three expressions are zero. These estimates follow by
multiplying the complete original adjacent ratios; no approximation
of the Wilson kernel by a heat kernel is made.

The inverse hyperbolic sine is increasing and concave on the
nonnegative real axis and vanishes at zero. Consequently, for
`eta>=1` and every positive integer k,

\[
\operatorname{arsinh}\frac{k+1}{\beta}
\le 2\operatorname{arsinh}\frac{k}{\beta}
\le 2\eta\operatorname{arsinh}\frac{k}{\eta\beta}.
\]

For `0<eta<=1`, each adjacent Bessel ratio increases with beta.
Indeed its exact integral expression is the expectation of the
integration variable on `(-1,1)` against its positive exponential
density [3]; its beta derivative is the strictly positive variance.
Its negative logarithm therefore decreases with beta. Together these
facts prove, at every positive eta,

\[
\boxed{
-\log\frac{I_{n+1}(\beta)}{I_1(\beta)}
\le 2\max\{1,\eta\}
\left[-\log\frac{I_{n+1}(\eta\beta)}{I_1(\eta\beta)}\right].}
\tag{6}
\]

This deliberately loose factor is important. The stronger assertion
with factor eta alone is not used.

## 3. All incident representation channels

Each spatial link belongs to exactly four original spatial plaquettes.
For a fixed choice of plaquette highest weights, every representation
on that link in the complete tensor product has highest weight no
larger than the sum of those four weights. Orienting a link inversely
uses its dual representation, which has the same SU(2) highest weight.
All resulting channels and multiplicities remain in the complete
unitary tensor product.

For at most four nonnegative integer labels `n_1,...,n_4`, monotonicity
of the Wilson eigenvalues and (5) imply

\[
\boxed{
-\log\frac{I_{n_1+\cdots+n_4+1}(\beta)}{I_1(\beta)}
\le80\sum_{j=1}^{4}
\left[-\log\frac{I_{n_j+1}(\beta)}{I_1(\beta)}\right].}
\tag{7}
\]

Here is the complete constant calculation. If all four labels vanish,
both sides vanish. Otherwise let `n_max` be their positive maximum.
The sum of the four labels is at most `4 n_max`. The upper bound
in (5) is therefore at most

\[
4n_{\max}\operatorname{arsinh}
\frac{4n_{\max}+1}{\beta}
\le40n_{\max}\operatorname{arsinh}
\frac{n_{\max}}{2\beta}.
\]

At least half of the `n_max` terms in the lower sum in (5) have
index at least `n_max/2`, so that sum is at least

\[
\frac{n_{\max}}2\operatorname{arsinh}
\frac{n_{\max}}{2\beta}.
\]

The ratio is 80. The largest label's logarithm is one of the
nonnegative terms on the right of (7), proving that equation.
The same argument for at most five labels gives the coefficient
`2*5*(5+1)=60` in the intermediate expression and final ratio
`4*5*(5+1)=120`; this version will be used in section 7.

## 4. Complete plaquette characters and the inverse-power norm

At the original positive parameter `eta beta`, the exact character
series on every plaquette is

\[
\exp\!\left[-\eta\beta
\left(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)\right]
=\sum_{n=0}^{\infty}(n+1)\lambda_n(\eta\beta)\chi_n(U_p).
\tag{8}
\]

The character is the trace of the complete product of the four
representation matrices on the ordered plaquette. Expanding the four
cyclic contractions gives exactly `(n+1)^4` complete matrix-coefficient
products. Every factor is a coefficient between unit vectors of a
unitary representation. Neither a magnetic label nor a representation
channel is discarded.

For any fixed set of plaquette labels, one such product is a matrix
coefficient of the complete tensor representation at every link.
The normalized inverse convolution acts on that entire tensor
representation. The norm of its action is bounded by the largest
inverse eigenvalue among all its channels. Its matrix coefficient
has absolute value, and hence its normalized Haar `L^2` norm, at most
that norm. Equation (7), summed over all links, bounds the exponent
by 80 times the sum over all incident labels. Every original plaquette
has four links. Thus the complete inverse weight for this tensor
coefficient is at most

\[
\exp\!\left\{
320\epsilon\sum_{p}
\left[-\log\frac{I_{n_p+1}(\beta)}{I_1(\beta)}\right]
\right\}.
\tag{9}
\]

Applying (6) and (3) makes each plaquette's exponent no larger than
half of its own negative logarithm at `eta beta`:

\[
320\epsilon\cdot2\max\{1,\eta\}\le\frac12.
\tag{10}
\]

Now retain every character coefficient in (8), every one of its
`(n+1)^4` contractions, and every plaquette. The triangle inequality
in the complete inverse-power graph domain yields

\[
\begin{aligned}
&\left\|
\left(\frac K{\lambda_0(\beta)^{3N^3}}\right)^{-\epsilon}
v^\eta\right\|_2\\
&\quad\le
\left[
\lambda_0(\eta\beta)
\sum_{n=0}^{\infty}(n+1)^5
\left(\frac{I_{n+1}(\eta\beta)}{I_1(\eta\beta)}\right)^{1/2}
\right]^{3N^3}.
\end{aligned}
\tag{11}
\]

This is an absolutely convergent infinite sum. Finite character
partial sums are used only to justify closure: their weighted sums
converge by the bounds below, and their unweighted sums converge to
the unchanged `v^eta`. The closed inverse power therefore has that
exact function in its domain. The theorem does not introduce a finite
representation regulator.

## 5. Entire representation tail and the explicit polynomial bound

The inherited full Wilson tail at `eta beta` is

\[
\left(\frac{I_{n+1}(\eta\beta)}{I_1(\eta\beta)}\right)^{1/2}
\le\exp\!\left[-\frac{n(n+1)}{4(\eta\beta+n)}\right].
\tag{12}
\]

For the labels `n<=eta beta`, each ratio is at most one and

\[
\sum_{0\le n\le\eta\beta}(n+1)^5\le(1+\eta\beta)^6.
\tag{13}
\]

For every remaining label `n>eta beta`, the exponent in (12) is
strictly larger than `(n+1)/8`. Since `exp(1/8)>=9/8`,

\[
\begin{aligned}
\sum_{n>\eta\beta}(n+1)^5
\exp\!\left[-\frac{n(n+1)}{4(\eta\beta+n)}\right]
&\le\sum_{n=0}^{\infty}(n+1)^5(8/9)^n\\
&\le5!\sum_{n=0}^{\infty}\binom{n+5}{5}(8/9)^n\\
&=\frac{120}{(1-8/9)^6}
=63772920.
\end{aligned}
\tag{14}
\]

The first inequality merely enlarges a positive tail. The second
uses `(n+1)^5 <= (n+1)(n+2)(n+3)(n+4)(n+5)`.
Finally `0<lambda_0(eta beta)<1`, so (11)–(14) prove (4).

On the original running family with fixed positive `K_0` and fixed
positive eta, the explicit bound has the exact rate

\[
\lim_{\substack{N\to\infty\\3\mid N}}
\frac{
3\log\!\left[(1+4\eta\log N/K_0)^6+63772920\right]
}{\log N}=0.
\tag{15}
\]

This is a proved rate for the logarithm of the upper bound in (4)
divided by `N^3 log N`. It is not a lower bound or decay rate for
the physical current. For the unnormalized convolution power, multiply
the right side of (4) by `lambda_0(beta)^(-3 epsilon N^3)`; the
normalization factor is not silently omitted.

## 6. Physical-space and complete-fermion scope

The density is gauge invariant. Every original central convolution
commutes with the independent endpoint gauge actions, so its fractional
power preserves gauge covariance and the original physical subspace.
This calculation can therefore be tensored with any complete Fock
coefficient. No gauge orbit or fermion occupation is removed.

For example, with the identity on the entire original
`2^(6N^3)`-dimensional Fock space, its full Hilbert–Schmidt-valued
norm is exactly `2^(3N^3)` times the scalar norm in (4). The four
physical spinor outputs are kept whenever a complete source coefficient
is supplied. A scalar density estimate does not by itself describe
those source coefficients.

In particular, this theorem does not divide the physical source by
its determinant, identify a positive event inside an arbitrary thermal
trace, or replace its long-distance denominator by a bare reference.
An actual short-source lower anchor and the conversion to the original
full current remain separate obligations.

## 7. Extension to a declared complete polynomial multiplier

Let `f(U)` be a given finite link-polynomial test, possibly valued in
operators on the entire original Fock space and all four spinor rows.
Specify an exact finite expansion

\[
f(U)=\sum_{\alpha}A_\alpha
\prod_{e}\langle u_{\alpha,e},
\pi_{n_{\alpha,e}}(U_e)v_{\alpha,e}\rangle,
\qquad n_{\alpha,e}\le r.
\tag{16}
\]

Here `pi_n` is the complete unitary representation of highest weight
n, `u` and `v` are its full coefficient vectors, and `A_alpha` is
the full scalar or operator coefficient. The nonnegative integer r
is a supplied per-link degree bound. Inverse orientations may be
included through the complete dual representation. Use the original
operator norm of `A_alpha`, or its complete Hilbert–Schmidt norm if
that is the desired coefficient-space norm. Retain the explicit sum

\[
\sum_\alpha\|A_\alpha\|
\prod_e\|u_{\alpha,e}\|\,\|v_{\alpha,e}\|.
\tag{17}
\]

No unproved estimate of (17) is inferred from r or from the number
of fermionic modes. In particular, the existence of a polynomial
description does not alone give a volume-uniform coefficient norm.

There are now at most five representation factors at each link:
the four plaquettes and one full polynomial factor. The complete
five-label version of (7) has coefficient 120. Its polynomial
contribution is at most

\[
120\epsilon(3N^3)
\left[-\log\frac{I_{r+1}(\beta)}{I_1(\beta)}\right],
\]

and its plaquette contribution is at most
`480 epsilon` times their complete sum of logarithms. Therefore,
for

\[
0<\epsilon\le\frac1{1920\max\{1,\eta\}},
\tag{18}
\]

the entire product obeys

\[
\boxed{\begin{aligned}
&\left\|
\left(\frac K{\lambda_0(\beta)^{3N^3}}\right)^{-\epsilon}
(v^\eta f)\right\|_{L^2(dU)}\\
&\quad\le
\left(\sum_\alpha\|A_\alpha\|
\prod_e\|u_{\alpha,e}\|\,\|v_{\alpha,e}\|\right)
\left(\frac{I_1(\beta)}{I_{r+1}(\beta)}\right)^{360\epsilon N^3}
\left[(1+\eta\beta)^6+63772920\right]^{3N^3}.
\end{aligned}}
\tag{19}
\]

For operator-valued f, the left norm uses the same full coefficient
norm chosen in (17), followed by its scalar `L^2` norm in the gauge
variables. The complete tensor argument and triangle inequality
remain valid. This is a bound for the displayed complete coefficient
function. Additional gauge dependence of an input vector must itself
be included in f and priced by (17). The composition of the inverse
convolution with multiplication by `v^eta f` on arbitrary square-integrable
gauge-dependent vectors is not bounded by this coefficient estimate.
All polynomial coefficients must be supplied; none is declared absent
by this theorem.

The extra logarithm has the explicit inherited bound

\[
-\log\frac{I_{r+1}(\beta)}{I_1(\beta)}
\le\sum_{k=1}^{r}\operatorname{arsinh}\frac{k+1}{\beta}
\le\frac{r(r+3)}{2\beta}.
\tag{20}
\]

Thus a fixed r adds no adverse cutoff rate beyond the supplied
coefficient sum. The degree and coefficient sum for a complete
canonical density, marked fermion source or their differentiated
versions must be verified from their actual full polynomial before
applying (19). No such physical-source coefficient calculation is
claimed by this extension.

## 8. Actual complete canonical density and original linear source rows

This subsection incorporates the coordinating author's proposed
canonical polynomial calculation. This author checked its coherent
rescaling, matrix coefficient counts and local Grassmann degree against
the full source definitions in [4,5]. A distinct analytic review of the
combined theorem is required before acceptance.

Keep the source theorem's original `q=6N^3` complex canonical modes,
all their occupations, its full coherent-variable convention, and the
original signed mass cap `|m|<=1/2592`.
Rescale both complete coherent variables in [4, equation (4)] by
`sqrt(2 kappa)`, with `kappa=1/[2(m+4)]`. The Berezin Jacobian is
`(2 kappa)^q`, and the exact canonical density becomes

\[
\begin{aligned}
F_m^{\rm can}(U)
={}&\int[d\bar\psi\,d\psi]\,
\exp\!\left[-\bar\psi B_m\psi
-\tfrac12\psi^T A_{\rm can}\psi
-\tfrac12\bar\psi A_{\rm can}^\dagger\bar\psi^T\right]
|\psi\rangle\langle\bar\psi|,\\
B_m&=B/(2\kappa),\qquad
A_{\rm can}=A/(2\kappa),\qquad
F_m^{\rm can}=(2\kappa)^{-q}F_\kappa.
\end{aligned}
\tag{21}
\]

The rescaled variables in (21) are the complete original canonical
Majorana rows, in the unchanged coherent convention. Signs from their
grading and all original matrix coefficients remain.

Each matrix coefficient of an adjoint link is a coefficient of the
complete unitary highest-weight-two representation between unit color
vectors. The row coefficient sum of `B_m` is bounded by

\[
|m+4|+6\cdot3\cdot\tfrac12<5+9=14.
\tag{22}
\]

This includes all six directed neighboring shifts and all three color
positions. Each original two-spinor matrix `epsilon sigma_i` has
exactly one unit-modulus entry in each row, so the row coefficient sum
of `A_can` is bounded by

\[
6\cdot3\cdot\tfrac12=9.
\tag{23}
\]

For this finite calculation, use the sum of the absolute scalar
coefficients of all Grassmann monomials, retaining their complete
gauge matrix-coefficient expansions. With operator coefficients from
the coherent outer product, use their full Fock operator norms.
This sum is submultiplicative: multiplying monomials either gives
another monomial with a sign of modulus one or gives zero.
No sign is changed in the polynomial; absolute values are used only
to bound this coefficient sum.

The mixed bilinear in (21) has coefficient sum at most `14q`.
Each of the two pairing bilinears has sum at most `9q/2`.
The full Gaussian exponent therefore has coefficient sum at most
`23q`. Its entire finite Grassmann exponential has sum at most
`exp(23q)`. The one-mode coherent outer product has four unit-norm
coefficient matrices, including the empty and fully occupied entries,
so its complete q-mode sum is at most `4^q`. Berezin integration
retains the top Grassmann coefficient and cannot increase that sum.
Consequently the complete canonical polynomial admits an expansion
of the form (16) whose coefficient sum obeys

\[
\sum_\alpha\|A_\alpha\|
\prod_e\|u_{\alpha,e}\|\,\|v_{\alpha,e}\|
\le4^q e^{23q}
\le e^{25q}=e^{150N^3}.
\tag{24}
\]

The middle inequality uses `log 4<2`. It is a bound for the full
operator on the full Fock space, without a dimension truncation.

Every occurrence of a given link in the exponent is one adjoint
hopping bilinear supported on that link's two endpoints. Those two
sites have exactly `24` original Grassmann positions together. A
surviving monomial can therefore contain at most `12` such bilinears.
Its full tensor highest weight on that link is at most `24`.
The coherent outer product has no link factor. Thus the complete
density has per-link maximum highest weight

\[
r=24.
\tag{25}
\]

Passing from a tensor representation to its complete unitary
irreducible decomposition does not increase the coefficient sum in
(24). For one matrix coefficient the sum of the norms of its two
coefficient-vector pieces, multiplied pairwise in the complete
decomposition, is bounded by the product of the original vector
norms by Cauchy–Schwarz. Every multiplicity is included. This
justifies using precisely the coefficient convention in (16), rather
than assuming a cost-free deletion of representation channels.

The complete canonical source map [4, equation (8)] gives, with its
original distinct orderings,

\[
F_m^{\rm can}[\lambda_{\rm annihilation}]
=cF_m^{\rm can},\qquad
F_m^{\rm can}[\lambda_{\rm creation}]
=F_m^{\rm can}c^\dagger.
\tag{26}
\]

Multiplication by a complete canonical creation or annihilation row
has operator norm one. Thus each original linear source row has
the same degree (25) and coefficient-sum bound (24). For a fixed
original site and color, collecting all four spinor rows as one
complete operator column gives the bound `2 exp(150N^3)`, since
each fixed gauge coefficient yields four operator rows of norm at most
its original coefficient norm, whose column norm is at most `sqrt(4)=2`
times that norm. No spinor output is omitted. A spatial or color sum
must retain its original additional coefficients.

Applying the proved polynomial estimate (19) with (24)–(25) yields

\[
\boxed{\begin{aligned}
&\left\|
\left(\frac K{\lambda_0(\beta)^{3N^3}}\right)^{-\epsilon}
(v^\eta F_m^{\rm can})\right\|_{L^2(dU;\,\mathrm{op})}\\
&\quad\le
e^{150N^3}
\left(\frac{I_1(\beta)}{I_{25}(\beta)}\right)^{360\epsilon N^3}
\left[(1+\eta\beta)^6+63772920\right]^{3N^3},
\qquad
0<\epsilon\le\frac1{1920\max\{1,\eta\}}.
\end{aligned}}
\tag{27}
\]

For each original linear source row the same bound holds. For its
complete four-spinor column multiply the right side by exactly two.
The norm in (27) is the gauge `L^2` norm of the operator norm on
the entire original Fock space; it is a coefficient bound in the
precise sense of section 7.

The additional fixed-degree logarithm obeys

\[
\log\frac{I_1(\beta)}{I_{25}(\beta)}
\le\frac{24\cdot27}{2\beta}=rac{324}{\beta}.
\tag{28}
\]

In particular, the logarithm of the full right side of (27), divided
by `N^3 log N`, tends to zero on every fixed positive `K_0` family.
This uses (15), `150/log N -> 0`, and
`116640 epsilon/(beta log N) -> 0`. It retains the complete density
and the original linear source rows; it still supplies no lower
bound for their long thermal correlation.

## 9. Verification and remaining problem

The adjacent verifier checks the exact elementary inequalities,
the full cubic-lattice incidence count, the entire geometric-tail
constant and the fraction/normalization arithmetic. These are finite
checks of those statements. The complete infinite representation
domain and arbitrary-volume inequalities are proved above.

No original physical numerator sign, common-zero exclusion, tuned
mass, full interacting `N=36` integral, or B08.3 completion is claimed.
The accepted score is not changed by this proof packet. Its intended
use is to price complete spatial-density factors inside a future
actual-source lower-anchor construction, without the previously
unhelpful worst-case reciprocal-density norm.

## Pinned source inputs

1. `n1/research/cliff40_20261126/15/b08_numerator_conditioning/conditioning/sources/absolute_original_determinant_anchor.md`, equations (14)–(15): original full K, v and spatial counts.
2. `n1/research/cliff40_20261126/15/b08_actual_admissibility_20261128/relative/weighted_wilson_source_transport.md`, sections 1–2 and (23a)–(23b): exact eigenvalues, ratios, complete tensor-channel calculus and Gaussian/linear tail.
3. `n1/research/cliff40_20261126/15/b08_physical_sign_search_20261128/ward_mass/complete_wilson_link_commutator.md`, equations (4)–(9): exact ratio integral, monotonicity, both adjacent-ratio bounds and full tail.
4. `n1/research/cliff40_20261126/15/b08_actual_admissibility_20261128/relative/sources/source_transfer_theorem.md`, sections 1 and 5: original complete Fock space and physical gauge action.
5. `n1/research/cliff40_20261126/15/b08_actual_admissibility_20261128/relative/sources/thermal_response.md`, equation (2): exact complete canonical density and mass normalization.

The source registry binds their actual bytes to the complete input tree.
