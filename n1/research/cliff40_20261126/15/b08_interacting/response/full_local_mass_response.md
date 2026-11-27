# Complete local mass marks in the interacting slice and physical thermal state

27 November 2026, Asia/Shanghai. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, /root/b08_response_comparison.  
Issue149 / original B08 under Issue104; scientific parent
85a71d868a5a6b88578bade39c07d9ea1f82cf40; inspected main
d752d60d42443378ada25f04e6d5d80e5b13b9bc.

**Result.** The complete canonical slice density, including its entire
coherent source matrix, has explicit relative local mass derivatives
without a smallest-Fock-eigenvalue loss. Its local constants do not depend
on spatial volume or gauge coupling. The actual fully integrated physical
thermal state then has explicit first and second local-static-mass response
bounds. No physical spectral gap or clustering theorem is assumed.

These estimates are local mass suppliers. They do not bound the complete
current first-mark Gram of the parent theorem uniformly at the B08 signal
scale. B08 remains open; accepted Wilson score remains 40.

## 1. Original canonical density with local scalar mass marks

Use the original canonical Fock space and coherent normalization of the
[physical response theorem](sources/physical_connected_first_response.md)
and [thermal-state mass theorem](sources/thermal_state_mass_response.md).
Give the original scalar mass a real spatial profile m(x), constant in
Euclidean time, with m(x)>-1 at every spatial site. This is the same
Wilson quadratic action with the local mass insertion

\[
\frac12\sum_{t,x}m(x)\lambda_{t,x}^TC\lambda_{t,x}.
\tag{1}
\]

The canonical slice matrix and full density are

\[
\begin{aligned}
B_m&=\operatorname{diag}_{x}(1+m(x))\otimes I_6+W_s,
\qquad 0\le W_s\le6I,\\
F_m^{\rm can}
&=e^{-c^TA_{\rm can}c/2}\,
\det B_m\,\Gamma(B_m^{-1})\,
e^{-c^\dagger A_{\rm can}^\dagger(c^\dagger)^T/2}.
\end{aligned}
\tag{2}
\]

There are six canonical complex modes, equivalently all twelve original
Majorana coordinates, at each spatial site. The operator Gamma contains
all occupation degrees. The pairing matrix A_can is independent of the
entire scalar mass profile. The full compact spatial link configuration
is arbitrary. In particular,

\[
B_m^{-1}\le
\operatorname{diag}_{x}\bigl((1+m(x))^{-1}\bigr)\otimes I_6.
\tag{3}
\]

For nonnegative integer multiplicities q(x), only finitely many nonzero,
the full local mass derivative satisfies

\[
\boxed{
0\le
\left[\prod_x\partial_{m(x)}^{q(x)}\right]F_m^{\rm can}
\le
\left[\prod_x
\frac{6!}{(6-q(x))!\,(1+m(x))^{q(x)}}\right]
F_m^{\rm can},
\quad 0\le q(x)\le6.
}
\tag{4}
\]

If any q(x)>6, the complete derivative is exactly zero. Equation (4)
retains all original Fock states and source degrees; it is an operator
inequality, not an estimate of the empty exterior coefficient.
This finite degree statement concerns one slice density. The N-slice
thermal product and its normalized state retain their entire higher
mass response; no thermal mass derivative is discarded.

For example, the full first and second local derivatives obey

\[
\begin{aligned}
0\le\partial_{m(x)}F_m^{\rm can}
&\le\frac6{1+m(x)}F_m^{\rm can},\\
0\le\partial_{m(x)}^2F_m^{\rm can}
&\le\frac{30}{(1+m(x))^2}F_m^{\rm can},\\
0\le\partial_{m(x)}\partial_{m(y)}F_m^{\rm can}
&\le\frac{36}{(1+m(x))(1+m(y))}F_m^{\rm can},\quad x\ne y.
\end{aligned}
\tag{5}
\]

On the original signed cap, every local factor 1/(1+m(x)) is at most
2592/2591. Thus (4)--(5) give explicit local constants throughout that
cap, independent of spatial volume, compact gauge field and beta.

## 2. Full determinant/exterior identity and proof of every local coefficient

The annihilator c(v) means the original canonical annihilator smeared
by a one-particle vector v, with
\(\{c(v),c(w)^\dagger\}=\langle v,w\rangle\).
No canonical mode is removed. For any finite collection of such vectors,
the complete exterior identity is

\[
\begin{aligned}
&\det\left(I+\sum_j z_jv_jv_j^\dagger\right)
\Gamma\!\left[\left(I+\sum_j z_jv_jv_j^\dagger\right)^{-1}\right]\\
&=\sum_{J}
\left(\prod_{j\in J}z_j\right)
c(v_{j_1})\cdots c(v_{j_r})
c(v_{j_r})^\dagger\cdots c(v_{j_1})^\dagger.
\end{aligned}
\tag{6}
\]

Here J ranges over every subset of the supplied vector labels, written
in increasing order; the empty term is the full identity operator.
Each coefficient is positive and has operator norm at most
\(\prod_{j\in J}\|v_j\|^2\).

To verify the identity in every occupation degree, let I and L be
arbitrary occupied subsets of equal size. Jacobi's complementary-minor
identity gives the corresponding matrix element of the left side as

\[
(-1)^{\sum I+\sum L}
\det\left(I+\sum_jz_jv_jv_j^\dagger\right)_{L^c,I^c}.
\tag{7}
\]

Expanding this complete minor by the determinant multilinearity and
Cauchy--Binet gives the same coefficient for each subset J as the full
ordered annihilation/creation word on the right of (6). Matrix elements
between different occupation degrees vanish on both sides. Thus every
matrix element agrees. The apparent inverse on the left cancels in
each complementary minor; (6) is a finite polynomial identity and does
not assume invertibility away from the expansion center.

For (2), use all vectors

\[
v_{x,a}=B_m^{-1/2}e_{x,a},\qquad a=1,\ldots,6,
\qquad \|v_{x,a}\|^2\le\frac1{1+m(x)},
\tag{8}
\]

where e_(x,a) is the full original canonical one-particle basis. At the
fixed expansion center, the exact factorization is

\[
\begin{aligned}
&\det(B_m+\operatorname{diag}_x(z(x))\otimes I_6)
\Gamma\bigl((B_m+\operatorname{diag}_x(z(x))\otimes I_6)^{-1}\bigr)\\
&=\det B_m\,\Gamma(B_m^{-1/2})\\
&\quad\times
\det\left(I+\sum_{x,a}z(x)v_{x,a}v_{x,a}^\dagger\right)
\Gamma\!\left[\left(I+\sum_{x,a}z(x)v_{x,a}v_{x,a}^\dagger\right)^{-1}\right]
\Gamma(B_m^{-1/2}).
\end{aligned}
\tag{9}
\]

The exterior pairing factors in (2) are fixed at this expansion center
and do not depend on z. Their complete congruence preserves positivity
and the relative bounds from (6). To obtain multiplicity q(x), choose
q(x) of the six distinct labels at each site, then multiply the coefficient
by q(x)!. The exact count is

\[
q(x)!\binom6{q(x)}=\frac{6!}{(6-q(x))!}.
\tag{10}
\]

This proves (4), including its exact vanishing beyond six marks at one
site. The argument does not require the local mass directions to commute
with B_m or with the original spatial gauge transport.

For nonnegative finite increments delta m(x), coefficient summation gives
the actual finite comparison

\[
\boxed{
F_m^{\rm can}\le F_{m+\delta m}^{\rm can}
\le
\prod_x\left(1+\frac{\delta m(x)}{1+m(x)}\right)^6F_m^{\rm can}.
}
\tag{11}
\]

Only sites on which the mass changes enter the product. This is an exact
finite-matrix comparison at the same arbitrary compact gauge field.

## 3. Every original coherent source coefficient is retained

Index rows and columns by every canonical ordered annihilation word,
including the empty word. Form the full block matrix whose entries are

\[
\left[
c_{i_1}\cdots c_{i_r}
F_m^{\rm can}
\bigl(c_{j_1}\cdots c_{j_s}\bigr)^\dagger
\right]_{(i_1,\ldots,i_r),(j_1,\ldots,j_s)}.
\tag{12}
\]

Every subset in every degree occurs. The original coherent source map
is exactly this collection of entries, with the original Grassmann
permutation sign for the chosen order of the barred source. In particular,
reversing the creation word costs its exact sign
\((-1)^{s(s-1)/2}\); no separately mapped field products replace the
complete source monomial.

The complete block matrix (12) is positive. For arbitrary full Fock
test vectors attached to every row, its quadratic form is the quadratic
form of F_m on the sum of all adjoint words acting on those vectors.
The same observation applies to every full mass derivative. Consequently
(4), (5), and (11) hold as relative operator inequalities for the entire
matrix (12), with exactly the same constants. They therefore include
all coincident coherent contacts and all original source coefficients.
Positivity concerns this complete block matrix, with its stated ordering
dictionary; it does not assert entrywise positivity of the original
Grassmann coefficients.

Multiplying by any fixed common operator and its adjoint, or integrating
the complete matrix against a positive mass-independent Haar weight,
preserves these inequalities. An arbitrary ordered product of different
transfer factors is not such a congruence. The estimate is not silently
extended to a fully integrated current Gram by a false order argument.

For completeness, operator monotonicity of the positive square root gives
at a single local mark

\[
0\le\partial_{m(x)}(vF_m^{\rm can})^{1/2}
\le\frac3{1+m(x)}(vF_m^{\rm can})^{1/2}.
\tag{13}
\]

It follows by taking square roots of the one-sided increment inequalities
and passing to the actual finite-matrix derivative. Thus the balanced
relative square-root derivative has bound 3/(1+m(x)); no estimate involving
the exponentially small minimum eigenvalue of the full Fock density is
needed. Equation (13) does not bound the unbalanced product of its
derivative with its inverse, nor derivatives of arbitrary transfer powers.

## 4. The actual physical transfer and bounded logarithmic mass score

Use the original kinetic-centered transfer on the fixed complete physical
Hilbert space,

\[
T_m=K^{1/2}vF_m^{\rm can}K^{1/2},\qquad
Z_N(m)=\operatorname{Tr}_{\rm physical}T_m^N,\qquad
\rho_m=T_m^N/Z_N(m).
\tag{14}
\]

The gauge kinetic kernel K, spatial Wilson factor v, full compact links,
all Fock states and antiperiodic temporal fermion convention are unchanged.
The two congruence factors are mass independent. Therefore all inequalities
(4)--(5) pass to T_m at arbitrary positive beta. In particular,

\[
0\le\partial_{m(x)}T_m\le\frac6{1+m(x)}T_m.
\tag{15}
\]

The transfer is injective and trace class, and all finite-regulator mass
derivatives exist in trace norm. There is no lower bound on its nonzero
eigenvalues. Its logarithmic derivative nevertheless has the bounded
self-adjoint extension

\[
\begin{aligned}
\partial_{m(x)}\log T_m
&=\int_0^\infty
(T_m+sI)^{-1}(\partial_{m(x)}T_m)(T_m+sI)^{-1}\,ds,\\
0\le\partial_{m(x)}\log T_m
&\le\frac6{1+m(x)}I.
\end{aligned}
\tag{16}
\]

The integral converges strongly. To see the upper bound on the full
space, use (15) under the resolvents and the spectral-calculus identity

\[
\int_0^\infty (T_m+sI)^{-1}T_m(T_m+sI)^{-1}\,ds=I.
\tag{17}
\]

Injectivity is enough for (17); the eigenvalues may approach zero.
The bounded logarithmic derivative also follows by taking logarithms
of the finite two-sided comparisons obtained from (15). No finite-state
spectral restriction is used.

The regularity facts used here have the same justification as in the
pinned thermal-state theorem: K to the half power is Hilbert--Schmidt,
the full slice density is bounded and strictly positive on compact gauge
links at each finite regulator, and the complementary minors make its
mass dependence a finite polynomial. The local profile changes the
positive diagonal part of B_m and preserves those facts. The strong
derivative (16) is uniformly bounded on any compact profile neighborhood;
strong convergence under the trace-ideal products suffices in (18).

## 5. Full connected first response, including every thermal slice

The full Kubo--Mori product formula and the derivative of the actual
physical normalization give

\[
\begin{aligned}
\partial_{m(x)}\rho_m
={}&N\int_0^1\rho_m^u
\Bigl[\partial_{m(x)}\log T_m
-\operatorname{Tr}(\rho_m\partial_{m(x)}\log T_m)I\Bigr]
\rho_m^{1-u}\,du.
\end{aligned}
\tag{18}
\]

This is an identity on the entire physical space. The bounded perturbation
in (16), Schatten Holder inequalities, and the trace-class exponential
justify differentiation and the trace-norm integral. The normalization
subtraction is the full connected subtraction, not a conditional vacuum
coefficient. All N thermal slices are included by the factor N.

For the centered self-adjoint bracket in (18), the complete Hilbert--Schmidt
and weighted arithmetic-geometric argument from the pinned thermal-state
proof gives

\[
\begin{aligned}
&\left\|\rho_m^u
\Bigl[\partial_{m(x)}\log T_m
-\operatorname{Tr}(\rho_m\partial_{m(x)}\log T_m)I\Bigr]
\rho_m^{1-u}\right\|_1\\
&\le
\left\{\operatorname{Tr}\rho_m
\Bigl[\partial_{m(x)}\log T_m
-\operatorname{Tr}(\rho_m\partial_{m(x)}\log T_m)I\Bigr]^2\right\}^{1/2}
\le\frac3{1+m(x)}.
\end{aligned}
\tag{19}
\]

The last inequality is the variance bound for a bounded self-adjoint
operator in the interval from zero to 6/(1+m(x)), using its midpoint
and retaining the subtracted mean square. Hence

\[
\boxed{\left\|\partial_{m(x)}\rho_m\right\|_1
\le\frac{3N}{1+m(x)}.}
\tag{20}
\]

This is a response to the complete static mass column at x: the original
local density at all N times. Its constant is independent of spatial
volume, arbitrary compact holonomy, and beta. A uniform mass change over
all N cubed spatial sites recovers the earlier 3 N to the fourth power
bound. Thus (20) is not a claim of a uniform global bare-mass response.

For two profiles with every mass greater than minus one, change the
coordinates successively and integrate (20). The complete physical states
obey

\[
\boxed{
\|\rho_{m'}-\rho_m\|_1
\le\min\left\{2,\,
3N\sum_x\left|\log\frac{1+m'(x)}{1+m(x)}\right|\right\}.
}
\tag{21}
\]

This finite comparison needs no small mass-displacement assumption.

## 6. Complete second response and the normalized contacts

For distinct sites x,y, the ordered second derivative of T_m to the
power N has N terms with both marks on one slice and N(N-1) terms
with marks on two different slices. Equations (5) and (15), together
with Schatten Holder on the full ordered products, give

\[
\frac{\|\partial_{m(x)}\partial_{m(y)}(T_m^N)\|_1}{Z_N(m)}
\le\frac{36N^2}{(1+m(x))(1+m(y))},\qquad x\ne y.
\tag{22}
\]

For x=y, the same-slice coefficient is 30, rather than 36, so

\[
\frac{\|\partial_{m(x)}^2(T_m^N)\|_1}{Z_N(m)}
\le\frac{36N^2-6N}{(1+m(x))^2}.
\tag{23}
\]

To justify the trace-ideal estimate without commuting any factors, write
each marked transfer as T_m to the half power, a bounded relative form,
and T_m to the half power. The resulting unmarked positive powers sum
to N. Holder with exponents N divided by those powers bounds the trace
norm by Z_N times the product of the relative-form norms. This argument
does not assert that taking a higher power preserves Loewner order.

Differentiate the exact equality T_m to the power N equals Z_N rho_m.
All normalized second-response terms are

\[
\begin{aligned}
\partial_{m(x)}\partial_{m(y)}\rho_m
={}&\frac{\partial_{m(x)}\partial_{m(y)}(T_m^N)}{Z_N}
-\frac{\partial_{m(x)}Z_N}{Z_N}\partial_{m(y)}\rho_m\\
&-\frac{\partial_{m(y)}Z_N}{Z_N}\partial_{m(x)}\rho_m
-\frac{\partial_{m(x)}\partial_{m(y)}Z_N}{Z_N}\rho_m.
\end{aligned}
\tag{24}
\]

The exact first partition derivative lies between zero and
6N/(1+m(x)). The absolute second derivative is bounded by the
corresponding trace norm in (22) or (23). Combining these facts with
(20), retaining all terms in (24), proves

\[
\boxed{
\left\|\partial_{m(x)}\partial_{m(y)}\rho_m\right\|_1
\le\frac{108N^2}{(1+m(x))(1+m(y))},\qquad x\ne y,
}
\tag{25}
\]

\[
\boxed{
\left\|\partial_{m(x)}^2\rho_m\right\|_1
\le\frac{108N^2-12N}{(1+m(x))^2}.
}
\tag{26}
\]

These are full physical normalized responses, including equal-site
contacts. Their constants have no spatial-volume factor. All dependence
on the complete interacting gauge law remains in the original transfer;
no identity-link or Gaussian substitution was made.

## 7. B08 interface and precise limitation

Equations (4), (12), and (13) quantify all original local mass marks in
the full slice/source map at arbitrary compact gauge fields. They remove
the minimum-Fock-eigenvalue cost used only for finite existence in the
parent physical response proof. Equations (20), (25), and (26) are actual
fully integrated state estimates, with their N and N squared thermal costs.

They control fixed bounded physical tests by trace duality. For a
parameter-dependent test, its complete derivative must still be included.
The original current kernels contain their full temporal clovers and
coherent factors; they have not been shown to be uniformly bounded tests
to which the state estimate alone supplies the B08 relative slope.
Likewise, arbitrary ordered thermal products do not preserve the local
source order (4). The actual first-mark current Gram and both complete
coarse integrations still require their quantitative comparison.

The canonical normalization and the common physical partition are
unchanged. The division by the existing positive Z_N in (18)--(26) uses
the exact physical state; no quantitative partition lower bound is a
new prerequisite. No coupling derivative is inferred from these mass-only
estimates. Original fixed-bare RC and fixed-output RC-prime remain distinct.
Critical-mass matching, endpoint signs and trajectory-domain control are
not claimed. B08 remains open; accepted Wilson score remains 40.

## 8. Exact verification

The accompanying verifier checks the complete rank-one exterior identity
in all occupation degrees, noncommuting local directions, the six-mode
local coefficient counts and all coherent source words with their original
creation-order signs. Complete finite thermal fixtures check ordered first
and second products and every normalized subtraction. They test all of
their states and coefficients; they do not replace the original gauge
Hilbert space. The full physical statements above are analytic.

Run python3 -I -B verify_full_local_mass_response.py --check.
The source registry pins every imported proof by commit, path, Git blob,
byte count and SHA256. A distinct internal AI review is required.
