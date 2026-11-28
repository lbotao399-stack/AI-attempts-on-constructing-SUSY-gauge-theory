# What the positive full-current thermal form does and does not normalize

28 November 2026 UTC. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/actual_signal_454`. Immutable input:
`db0a458c9ade46752a5707064ee9f1e0166d0bdb`.

**Result.** The actual complete current gives an exact relative Cauchy
inequality whose denominator is the actual `c_2`, including its entire
unknown decay. A positive source norm does not by itself turn original
gauge restrictions into a positive source probability law. Positive
relative order of the transfer derivative also does not give a relative
bound for a long marked correlation. Two exact finite thermal examples
below establish those limitations. They are auxiliary examples, not
Wilson gauge configurations. No actual endpoint sign, admissible mass,
running-coupling tuning theorem or new completion credit is established.

## 1. The actual denominator and the exact relative estimate

Use the original complete two-step marked columns `T_{chi_a}` and the
positive physical transfer `T`. The index `a` in this note is the free
original output spinor index. The source theorem gives exactly [1,2]

\[
c_2(t)=\frac1{N^3Z_N}\sum_a
\operatorname{Tr}_{\rm physical}
\left[T^{N-t-2}(T_{\chi_a})^\dagger
T^{t-2}T_{\chi_a}\right]>0.
\tag{1}
\]

For an operator, its Hilbert–Schmidt norm squared is the trace of its
adjoint times itself on the complete physical Hilbert space. Cyclicity
of the complete trace gives

\[
N^3Z_Nc_2(t)=\sum_a
\left\|T^{(t-2)/2}T_{\chi_a}
T^{(N-t-2)/2}\right\|_2^2.
\tag{2}
\]

All powers and all source marks in (2) are the interacting ones. In
particular no bare exponential or ordered weak-coupling coefficient
appears in its denominator.

The original currents occupy at most three time slices. The centered
difference and every term of the complete Ward defect occupy at most
five, as follows directly from the original clovers, covariant
differences and the two original link derivatives in its cubic term
[3]. Put such an insertion `Phi` in its complete four-step marked strip,
and use `T_{Phi_a}` for that strip in the next display. Padding the
original probe by one ordinary transfer on each side gives

\[
\begin{aligned}
N^3Z_Nc_2(t)
&=\sum_a\left\|
T^{(t-4)/2}(TT_{\chi_a}T)
T^{(N-t-4)/2}\right\|_2^2,\\
&\frac{\left|\sum_a\operatorname{Tr}_{\rm physical}
\left[T^{N-t-4}(TT_{\chi_a}T)^\dagger
T^{t-4}T_{\Phi_a}\right]\right|}{N^3Z_Nc_2(t)}\\
&\hspace{12pt}\le
\left[
\frac{\sum_a\left\|T^{(t-4)/2}T_{\Phi_a}
T^{(N-t-4)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}
\right]^{1/2}.
\end{aligned}
\tag{3}
\]

The equality is obtained by multiplying the two extra ordinary transfer
steps back into the two gaps. The inequality is Cauchy–Schwarz for the
direct sum of the four complete operator columns. At `t=N/3`, `N>=36`,
both gaps are positive. Bounded marked kernels and the inherited
trace-class estimates justify every trace. No finite spectral
restriction is used.

The four-step mark of the exact centered difference of a two-step
source is

\[
\frac12\left(T^2T_{\Phi_a}-T_{\Phi_a}T^2\right).
\tag{4}
\]

Indeed substitution of its first term into the numerator of (3) gives
the original separation `t+1`, whereas cyclicity takes its second term
to separation `t-1`. Thus (3) applies directly to the original centered
`tau_i` and `s_i`, with their full spinor matrices retained. It also
applies to the complete cubic Ward mark; it does not replace that mark
by its linear part. The bound concerns already integrated amplitudes.
Products of two such amplitudes still use two independent full
integrations, exactly as in the original determinant and numerator.

The ratio inside the square brackets in (3) is the missing relative
source estimate. If it is at most `1/1024`, the corresponding normalized
mixed readout has modulus at most `1/32`. For a derivative readout the
same assertion holds after dividing its full source by the specified
positive `sinh|log(1+m)|`. This is a possible sufficient input to the
existing endpoint certificate [4], not a proof that the input holds.

The full quadratic expression in (3) contains the actual common
propagation on both sides. An absolute upper bound for its numerator
and a bare-reference lower scale do not establish the displayed ratio.
The complete rough-field theorem [5] explicitly leaves this comparison
open.

## 2. Positive transfer response can give an unbounded negative relative source response

This section is an auxiliary finite thermal system. Its purpose is to
test the implication from relative transfer order to a relative source
bound. It is not a substitute regulator or a restriction of the Wilson
theory.

Use a two-dimensional factor and the complete exterior space of six
canonical complex modes: two spin positions for each of three color
labels. The full dimension is `2 times 2^6=128`. Write `c^j` for the
two-component canonical annihilation column of color `j`; all six
modes and every occupation state are retained. In the original Clifford
frame, put

\[
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
\gamma_0=\begin{pmatrix}0&I_2\\I_2&0\end{pmatrix},\qquad
C=\begin{pmatrix}J&0\\0&-J\end{pmatrix}.
\tag{5}
\]

The auxiliary parameter `r` is a real number in `(0,1/2]`; the
perturbation parameter is `u>-1`. At the required original separation
`t=N/3`, set

\[
\begin{aligned}
T_u&=\left[
\begin{pmatrix}1&0\\0&r^2\end{pmatrix}
 +\frac u2\begin{pmatrix}1&r\\r&r^2\end{pmatrix}
\right]\otimes I_{64},\\
A&=\begin{pmatrix}-r^t&1\\1&0\end{pmatrix},\\
\chi&=A\otimes\sum_{j=1}^3
\begin{pmatrix}c^j\\J((c^j)^\dagger)^T\end{pmatrix},
\qquad T_{\chi_a}=T_u\chi_aT_u.
\end{aligned}
\tag{6}
\]

Here `A` is just the displayed auxiliary source matrix, independent of
`u`. All four output sources are nonzero. The complete column satisfies
the original coherent adjoint

\[
(\chi_a)^\dagger=(-C\gamma_0)_{ab}\chi_b.
\tag{7}
\]

The ordinary thermal trace of this full finite system implements both
images of each odd source. Complete source exponentials can be retained;
none of their coefficients is discarded in the two-source calculation.

At `u=0`, the exact relative response is

\[
T_0^{-1/2}(\partial_uT_u)T_0^{-1/2}
=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}\otimes I_{64},
\qquad 0\le\partial_uT_u\le T_0.
\tag{8}
\]

The matrix on the right has eigenvalues zero and one. More generally
`T_u>0` for `u>-1`. Thus (8) is a genuine relative form bound; it has
no small eigenvalue loss. The source also obeys `||A||<=1+r^t<=2`.

Sum all four source outputs and all 64 occupation states. The sum of
their fermionic source-square traces is exactly `6 times 64`. The
thermal-normalized autocorrelation and partition are therefore

\[
\begin{aligned}
Z_N(0)&=64(1+r^{2N}),\\
c_2(t;0)&=\frac{6}{N^3}
\frac{2r^{2t}+r^{4t}}{1+r^{2N}}.
\end{aligned}
\tag{9}
\]

The terms `r^{2t}` and `r^{4t}` are the two distinct thermal
orientations at `N=3t`; the other `r^{2t}` is the diagonal source
contribution. In particular the backward image remains.

Differentiate every transfer factor. For any positive integer `k`,
the two-dimensional factor obeys exactly

\[
\left.\partial_uT_u^k\right|_{u=0}
=\begin{pmatrix}
k/2&\dfrac r2\dfrac{1-r^{2k}}{1-r^2}\\[4pt]
\dfrac r2\dfrac{1-r^{2k}}{1-r^2}&kr^{2k}/2
\end{pmatrix}.
\tag{10}
\]

This is the complete sum of the `k` ordered derivative placements.
For the two arcs of lengths `2t` and `t`, their raw numerator derivative
and the partition derivative give

\[
\begin{aligned}
&\left.\partial_u
\operatorname{Tr}_{2}(T_u^{2t}AT_u^tA)\right|_{u=0}\\
&\quad=\frac N2(2r^{2t}+r^{4t})
-\frac{r^{t+1}}{1-r^2}
\left(2-r^{2t}-r^{4t}\right),\\
&\left.\partial_u\log Z_N(u)\right|_{u=0}=\frac N2.
\end{aligned}
\tag{11}
\]

The second line is the full normalization subtraction, including all
128 states. The first term cancels it exactly. Consequently

\[
\boxed{
\left.\partial_u\log c_2(t;u)\right|_{u=0}
=-\frac{r^{1-t}(2-r^{2t}-r^{4t})}
{(1-r^2)(2+r^{2t})}
=-r^{1-t}\frac{1-r^{2t}}{1-r^2}.}
\tag{12}
\]

The last equality uses the exact factorization
`2-r^(2t)-r^(4t)=(1-r^(2t))(2+r^(2t))`.
The ratio `(1-r^(2t))/(1-r^2)` is greater than one for `t>=12`,
`0<r<=1/2`. It follows without a discarded image that

\[
\left.\partial_u\log c_2(t;u)\right|_{u=0}
<-r^{1-t},
\qquad
\lim_{r\downarrow0}
\left.\partial_u\log c_2(t;u)\right|_{u=0}=-\infty.
\tag{13}
\]

This holds at the first prescribed period `N=36`, `t=12` as well as
at every larger prescribed period. No finite bound depending only on
`N`, the constant in (8), and an absolute upper norm for the source can
bound this relative response. The original mass response theorem [6]
proves a relative form order for the actual transfer, but by itself
that form order cannot supply the missing source-normalized estimate.
This observation does not disprove any estimate using additional
Wilson-specific source identities.

The failure persists with a fixed source independent of every transfer
parameter and of `N`. Replace only the auxiliary source matrix in (6)
by

\[
A=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
u=r^{t-1}>0.
\tag{13a}
\]

Every source coefficient is now fixed, with `||A||=1`; the transfer
entries are polynomials of fixed degree in `r,u`. The full relative
order `0<=partial_u T_u<=T_u` still holds. At the displayed point,
its two-dimensional transfer has entries

\[
T_u=\begin{pmatrix}
1+r^{t-1}/2&r^t/2\\
r^t/2&r^2(1+r^{t-1}/2)
\end{pmatrix}.
\tag{13b}
\]

Every entry is nonnegative and at most `3/2`. In the complete matrix
product for `T_u^k`, an off-diagonal path contains at least one
off-diagonal factor; a path from the second state back to itself that
visits the first contains at least two. Counting every path therefore
gives the entrywise bounds

\[
(T_u^k)_{11}\le3^k,\qquad
(T_u^k)_{12}=(T_u^k)_{21}\le3^kr^t,\qquad
(T_u^k)_{22}\le3^k(r^{2k}+r^{2t}).
\tag{13c}
\]

The indices in (13c) refer only to the displayed auxiliary matrix;
the original four spinor outputs are still complete. Applying all
three bounds to the full trace gives

\[
0<\operatorname{Tr}_2(T_u^{2t}AT_u^tA)
\le6\cdot3^N r^{2t}.
\tag{13d}
\]

Before setting `u=r^{t-1}`, that trace is a polynomial in `u` with
nonnegative coefficients. Its complete expansion contains the term
`u^2 r^2/4`: use the constant first-state path on the long arc and
the path entering the first state immediately and returning at the
last step on the short arc. All other terms are retained and
nonnegative. Thus

\[
\partial_u\operatorname{Tr}_2(T_u^{2t}AT_u^tA)
\ge ur^2/2=r^{t+1}/2.
\tag{13e}
\]

Cyclicity gives
`partial_u Z_N=N Tr(T_u^{N-1} partial_u T_u)`.
The relative form order bounds this by `N Z_N`; it compares a single
positive trace and does not assert order of noncommuting powers.
All 128 states multiply both source traces by the same factors as
before. Equations (13d)–(13e) consequently prove

\[
\boxed{
\left.\partial_u\log c_2(t;u)\right|_{u=r^{t-1}}
\ge\frac{r^{1-t}}{12\cdot3^N}-N,
\qquad
\lim_{r\downarrow0}
\left.\partial_u\log c_2(t;u)\right|_{u=r^{t-1}}
=+\infty.}
\tag{13f}
\]

Fixed finite source degree and finite matrix bandwidth do not repair
the generic inference. This strengthened example still supplies no
counterexample to a Wilson-specific weighted theorem.

## 3. A positive inserted operator need not be a positive source event

Keep the complete 128-state construction and the four original-spinor
adjoints (5)–(7), but now take its two-dimensional transfer and source
matrices to be

\[
T=\begin{pmatrix}1&0\\0&1/2\end{pmatrix},\qquad
A=\begin{pmatrix}1&1\\1&2\end{pmatrix}.
\tag{14}
\]

For this section only, both matrices are tensored with the same full
64-state exterior factor as in (6). The inserted positive operator is

\[
V=\frac1{256}\begin{pmatrix}3&-16\\-16&129\end{pmatrix}
\otimes I_{64},\qquad 0<V<I.
\tag{15}
\]

The leading diagonal entries and determinants verifying the two strict
orders are

\[
\begin{aligned}
&3/256>0,\qquad \det(V|_{\mathbb C^2})=131/65536>0,\\
&253/256>0,\qquad
\det((I-V)|_{\mathbb C^2})=31875/65536>0.
\end{aligned}
\tag{16}
\]

Insert `V` one step from a source on the long arc. The ratio to the
positive uninserted correlation has the same sign as the complete
two-dimensional trace

\[
\begin{aligned}
&\operatorname{Tr}_{2}
\left(T^{2t-1}VTAT^tA\right)\\
&=\frac3{256}(1+2^{-t})
+\frac{129}{256}2^{-2t}(1+4\cdot2^{-t})\\
&\quad-\frac1{16}(1+2^{1-t})
\left(\frac12+2^{1-2t}\right).
\end{aligned}
\tag{17}
\]

For every `t>=12`, the two positive terms are less than `1/64`,
whereas the magnitude of the displayed negative term exceeds `1/32`.
For the first assertion, multiply by `256` and bound them by

\[
3(1+2^{-12})+129\cdot2^{-24}(1+2^{-10})<4.
\tag{18}
\]

Thus the trace in (17) is strictly less than `-1/64`. Its uninserted
denominator is exactly

\[
\operatorname{Tr}_{2}(T^{2t}AT^tA)
=1+2^{-t}+2^{-2t}(1+4\cdot2^{-t})>0.
\tag{19}
\]

All four spinor outputs and all 64 occupation states multiply numerator
and denominator by the same positive factor. Hence the normalized
functional obtained by this arbitrary-time positive insertion is not
a positive state, even though the uninserted current form is strictly
positive and the insertion satisfies `0<V<I`.

This does not identify `V` with an original Wilson plaquette indicator.
It establishes that a positive source norm alone does not justify that
identification. A separate actual-model representation of the desired
gauge restriction as a positive operator in the same source state is
needed. A reflection-symmetric placement can give another positive
quadratic form; it is not automatically the original restriction.

## 4. Fixed polynomial source degree does not remain a finite propagated bandwidth

The original clover and canonical fermion source polynomials have finite
degree before propagation. This fact alone does not give finite gauge
representation support for the column in (2). Here the gauge
representation support means the set of irreducible matrix coefficients
with nonzero coefficients in the Peter–Weyl expansion on all original
compact links. No such coefficients are removed in this argument.

Use the actual kinetic-centered transfer from [6],

\[
T_m=K^{1/2}vF_m^{\rm can}K^{1/2},\qquad
F_m^{\rm can}=
e^{-c^TA_{\rm can}c/2}\det B_m\,
\Gamma(B_m^{-1})
e^{-c^\dagger A_{\rm can}^\dagger(c^\dagger)^T/2}.
\tag{20}
\]

Every matrix coefficient of the complete `F_m^{can}` is a finite link
polynomial. The middle factor consists of complementary minors of
`B_m`; the two exterior exponentials terminate at the actual finite
occupation degree. This statement uses all occupations and does not
divide by a background Pfaffian.

Continue one spatial link to `diag(z,z^{-1})`, leaving every other
spatial link equal to the identity. There are exactly four adjacent
spatial plaquettes. Their original Wilson multiplication is

\[
v(U(z))=\exp\left[2\beta(z+z^{-1}-2)\right].
\tag{21}
\]

Every other spatial plaquette contributes one. The complete canonical
vacuum `Omega` is a physical constant section. The vector
`F_m^{can}(U(z)) Omega` has Laurent-polynomial coefficients, at least
one of which is nonzero: on real compact links the complete density is
strictly positive and hence injective. Multiplying a nonzero Laurent
polynomial by (21) cannot produce a Laurent polynomial for `beta>0`,
because the exponential has essential singularities at zero and
infinity. Thus `v F_m^{can} Omega` has infinite gauge representation
support. The complex family only tests a function identity; it changes
no integration contour or physical field domain.

The actual Wilson convolution has a strictly positive coefficient in
every irreducible representation [7]. Therefore applying `K^{1/2}`
does not change whether the representation support is finite: it
multiplies every coefficient by a nonzero number. The right
`K^{1/2}` sends the constant `Omega` to a positive scalar multiple of
it. It follows that the actual transfer (20) sends this physical
constant section to a section with infinite representation support
after one step. This disproves a general finite-degree propagation
inference. It does not independently prove that every particular
original current column has infinite support.

This excludes a hard finite-bandwidth argument for (3). It does not
exclude a weighted representation estimate. To obtain the latter one
must control the entire induced representation tail and the complete
fermionic density relative to the denominator in (2). The inherited
strictly positive convolution coefficients, local polynomial source
degree and absolute source bounds do not yet supply that ratio.

## 5. Remaining physical input

Equation (3) genuinely uses the actual signal and has no unexplained
common-exponential factor. What is missing is a proof that the complete
original error source has a small norm in that same weighted expression,
or a direct signed electric/magnetic comparison. The inherited sufficient
comparison [2] is

\[
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
\le-\partial_0^c\langle\chi^E,\chi^E\rangle_t,
\tag{22}
\]

which, if established at a candidate numerator zero, would give
`tau_1 <= (1/2) partial_0^c c_2 < 0` and hence exclude a common
numerator/denominator zero. Equation (22) remains unproved here.

The old absolute rough-field estimate, positive partition, strict
full-current Wronskian, strict real electric/magnetic derivative Gram,
relative transfer order and the conditional estimate (3) do not establish
the endpoint hypotheses or (22). This author has not obtained the
required admissible tuned masses or the `N mathfrak_m_N -> 0` limit for
any fixed positive `K0`, including `K0=1`.

The exact verifier checks the transfer and source algebra, the full
128-state trace, both thermal images, every ordered derivative placement,
the partition subtraction and the negative positive-insertion example.
It does not execute the original `N=36` compact Wilson integral or
certify any uniform Wilson tuning theorem. Source hashes are provenance
checks, not scientific completion checks.

## Source pins

`source_registry.json` records immutable input paths, Git blob identities
and SHA-256 digests. Source copies are byte-exact.

1. `sources/physical_current_discrete_wronskian.md`, complete coherent
   adjoint, normalized thermal form and original current identities.
2. `sources/original_electric_magnetic_derivative_gram.md`, complete
   current form, strict derivative Gram and the unresolved comparison.
3. `sources/current_and_ward.md`, every original clover, derivative,
   gauge-force term, Majorana source and cubic Ward term.
4. `sources/relative_current_endpoint_certificate.md`, actual-ratio
   endpoint certificate and admissibility distinction.
5. `sources/massive_rough_current_transport.md`, complete rough transport
   and the explicit unresolved actual-signal normalization.
6. `sources/thermal_response.md`, full physical transfer mass order and
   exact normalization response.
7. `sources/source_transfer_theorem.md`, the complete source map and
   strict positivity of every Wilson convolution coefficient.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/actual_signal_454`.
