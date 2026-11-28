# Complete negative-mass source norms and winding response

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `/root`.
The complete mass-response extension in (12)–(13) was contributed
and independently derived by `/root/acceptance_audit`; its distinct
nonauthor reviewer is recorded separately.
The sharper directional winding cutoff in Sections 3–4 was identified
by `/root/integrated_tuning` during independent exact-check design.
28 November 2026, America/Los_Angeles. Issue 149, task `cliff40-15`;
original Wilson–Majorana B08.3. Scientific input:
`e06af0b4708af246e463acf8083d2d8bc79492e5` and the companion
[full negative-mass gap](../ward_mass/negative_mass_complete_gap.md).

The complete raw-source norm and the polynomial winding argument are
existing methods. The new statement applies them on the original fixed
negative endpoint with the explicit full-shift gap, for every source
weight and for mass and original-link responses. It does not assert a
Pfaffian sign, a normalized signed-law comparison, or an endpoint sign.

## 1. Original domain and every raw source coefficient

Keep the original gauge field, every site, all four spinor outputs and
three adjoint colors. Assume

\[
3\mid N,\qquad N\ge36,\qquad m=-\frac1{2592},\qquad
\max_p\|I-U_p\|\le\frac1{311040}.                         \tag{1}
\]

The original spin signs are periodic in space and antiperiodic in time.
For comparison only, a subscript `sigma` denotes any of the sixteen
choices of signs on the same four torus seams. All sixteen operators
act on the same full `12N^4`-coordinate space. The complete oriented
Pfaffian is the original `w_m=Pf(CD_W)/Pf(C)`.

Use `t` for the raw-source weight from the upstream complete-source
norm theorem; the physical current separation remains `N/3`.
For every source subset `I`, `P_(m,I)` is its complete unnormalized
Berezin coefficient. The inherited identity is

\[
\|P_m(U)\|_t^2=\sum_I t^{|I|}|P_{m,I}(U)|^2
=\det\bigl(D_W(m)^\dagger D_W(m)+t^2I\bigr)^{1/2}.        \tag{2}
\]

The sum includes all subsets of all original `12N^4` tags. Odd-degree
coefficients vanish by the exact Gaussian parity; none is discarded by
an imposed restriction. The companion gap and the original hopping
norm give, for every comparison spin structure,

\[
\frac1{4320^2}I\le D_{W,\sigma}^\dagger D_{W,\sigma}
\le64I.                                                   \tag{3}
\]

All claims below refer to the original model at (1). Using other spin
structures inside a comparison does not change its physical definition.

## 2. Uniform conditioning of the complete source polynomial

Since `|w_m|=det(D_W^dagger D_W)^(1/4)`, (2) gives exactly

\[
\frac{\|P_{m,\sigma}(U)\|_t}{|w_{m,\sigma}(U)|}
=\det\left[I+t^2
 (D_{W,\sigma}^\dagger D_{W,\sigma})^{-1}\right]^{1/4}
\le(1+4320^2t^2)^{3N^4},\qquad t\ge0.                    \tag{4}
\]

This retains every source degree. In particular the original raw
source radius

\[
0\le t\le\frac1{4320N^2}
\quad\Longrightarrow\quad
\boxed{\|P_{m,\sigma}(U)\|_t\le e^3|w_{m,\sigma}(U)|.}    \tag{5}
\]

The inequality follows from `log(1+x)<=x`, including `t=0`.
Equation (5) is a raw-coordinate statement; physical source rows and
inverse-spacing factors retain their original weights. It does not
assign the same radius to a different renormalized source family.

## 3. Complete norm comparison between spin structures

For every `t>=0` the exact result is

\[
\boxed{\left|\log
\frac{\|P_{m,\sigma}(U)\|_t}
     {\|P_{m,\sigma'}(U)\|_t}\right|
\le207366N^3
 \left(\frac{34559}{34561}\right)^N.}                     \tag{6}
\]

At `t=0` this is the logarithm of the ratio of the two complete
Pfaffian magnitudes. Every source coefficient, including its original
weight in the norm, is covered when `t>0`. No statement about
individual coefficient phases is inferred from (6).

Here is the full polynomial argument. The Chebyshev polynomial `T_k`
has its usual definition `T_k(cos theta)=cos(k theta)` and satisfies
`||T_k(H)||<=1` for a Hermitian operator with spectrum in `[-1,1]`.
This polynomial index `k` is distinct from the direction index on the
original covariant shifts `T_mu`.
For the next calculation only, put

\[
a=\sqrt{4320^{-2}+t^2},\qquad b=\sqrt{64+t^2},\qquad
r=\frac{b-a}{b+a},\qquad
H_\sigma=\frac{2(D_{W,\sigma}^\dagger D_{W,\sigma}+t^2I)
 -(a^2+b^2)I}{b^2-a^2}.                                 \tag{7}
\]

These are auxiliary scalars and a full-space polynomial argument;
no physical matrix is replaced. Equation (3) ensures
`0<r<=34559/34561` and `||H_sigma||<=1`. For a scalar eigenvalue
`cos theta`, factor `1+2r cos theta+r^2` into its two conjugate
factors and expand their logarithms. Continuous functional calculus
then gives the absolutely norm-convergent full-operator identity

\[
\log(D_{W,\sigma}^\dagger D_{W,\sigma}+t^2I)
=2\log\frac{a+b}{2}\,I
 +2\sum_{k=1}^\infty\frac{(-1)^{k+1}r^k}{k}T_k(H_\sigma).
                                                               \tag{8}
\]

The scalar series is uniformly convergent on `[-1,1]`; every trace
may therefore be taken term by term. The full `D_W^dagger D_W`
has a stronger directional path restriction than total hopping
length two. The only proposed paths with two steps in the same
oriented direction have spin coefficients

\[
\tfrac14(I+\gamma_\mu)(I-\gamma_\mu)=0,
\qquad
\tfrac14(I-\gamma_\mu)(I+\gamma_\mu)=0.
\]

Their cancellation is exact before taking a gauge trace, including
all link and seam factors. Every remaining path in one factor has
signed displacement at most one in each individual direction.
Each `T_k(H_sigma)` is a polynomial of degree `k` in that full
matrix, so every path in it has absolute signed displacement at
most `k` in each direction. A term in the complete trace is a closed
path. Nonzero winding would require displacement at least `N` in
some direction. Consequently

\[
\operatorname{Tr}T_k(H_\sigma)
=\operatorname{Tr}T_k(H_{\sigma'})\qquad(k<N).             \tag{9}
\]

The original gauge parallel transports, temporal wraps, all spinor
matrices and all color factors remain inside each path. Equality (9)
does not require flatness, commuting holonomies, or a gauge choice.
The low-curvature assumption is used only for convergence via (3).

Use `log||P||_t=(1/4)Trlog(D_W^dagger D_W+t^2I)` and
`|Tr(T_k(H_sigma)-T_k(H_sigma'))|<=24N^4`. Then

\[
\begin{aligned}
\left|\log\frac{\|P_{m,\sigma}\|_t}{\|P_{m,\sigma'}\|_t}\right|
&\le12N^4\sum_{k=N}^{\infty}\frac{r^k}{k}\\
&\le\frac{12N^3}{1-r}r^N\\
&\le207366N^3\left(\frac{34559}{34561}\right)^N.
\end{aligned}                                                \tag{10}
\]

The coefficient is exact: `12/(1-34559/34561)=207366`.
This proves (6), uniformly for every source weight, all original
couplings, every gauge field in (1), and all sixteen seam choices.

## 4. Complete mass response and original link response

All derivatives here are of the displayed complete norm at the fixed
mass in (1); `t` is held fixed. Smoothness at a boundary point of the
plaquette inequality is sufficient, because the gap remains positive
in a neighborhood of that point. No integration-region indicator is
differentiated.

The second exact Chebyshev identity is

\[
(D_{W,\sigma}^\dagger D_{W,\sigma}+t^2I)^{-1}
=\frac1{ab}\left[I+2\sum_{k=1}^{\infty}
(-r)^kT_k(H_\sigma)\right].                               \tag{11}
\]

It follows by the convergent Poisson-kernel series for
`(1+2r cos theta+r^2)^{-1}`. Let the omitted tail start at degree `L`.
Its full norm is at most `2r^L/[ab(1-r)]`.
The exact mass derivative is

\[
\partial_m\log\|P_{m,\sigma}\|_t
=\frac12\operatorname{ReTr}
\left[(D_{W,\sigma}^\dagger D_{W,\sigma}+t^2I)^{-1}
D_{W,\sigma}\right].                                    \tag{12}
\]

The extra full `D_W` factor in (12) has signed displacement at most
one in each direction. Therefore a polynomial trace of degree `k`
cannot wind when `k+1<N`; the remaining tail starts at `N-1`.
Since `||D_W||<=8`, `ab>=8/4320` and the full trace dimension is
`12N^4`, the two tails give

\[
\boxed{\left|\partial_m\log
\frac{\|P_{m,\sigma}\|_t}{\|P_{m,\sigma'}\|_t}\right|
\le 1791642240\,N^4
 \left(\frac{34559}{34561}\right)^{N-1}.}                  \tag{13}
\]

The unreduced exact coefficient is `12*4320*34561`.
The mass derivative of each entire source norm is used; this is not
an estimate obtained by differentiating inequality (6).

For a positive original link `e` and generator `T_a=-i sigma_a/2`,
let `X_(e,a)` be the original left group derivative. The full Wilson
matrix derivative has norm at most one and rank at most eight,
as proved in the upstream full-link comparison. Its forward and
backward terms, including the seam sign if present, both remain.
The complete norm derivative is

\[
X_{(e,a)}\log\|P_{m,\sigma}\|_t
=\frac12\operatorname{ReTr}
\left[(D_{W,\sigma}^\dagger D_{W,\sigma}+t^2I)^{-1}
D_{W,\sigma}^\dagger X_{(e,a)}D_{W,\sigma}\right].         \tag{14}
\]

The proposed two-step paths of `D_W^dagger X_(e,a)D_W` in the same
oriented direction have the same zero spin factors displayed before
(9). A link derivative changes color coefficients and leaves those
spin factors unchanged. Every remaining insertion path again has
signed displacement at most one in each direction. Differentiating
a closed path does not change its seam-sign product. Thus the
low-degree traces agree for `k+1<N`, and the remaining tail starts
at `N-1`. Apply the nuclear-norm bound of eight to the actual
link derivative, the norm bound of eight to `D_W`, and (11) to
both structures. The result is

\[
\boxed{\left|X_{(e,a)}\log
\frac{\|P_{m,\sigma}\|_t}{\|P_{m,\sigma'}\|_t}\right|
\le1194428160
 \left(\frac{34559}{34561}\right)^{N-1}.}                  \tag{15}
\]

The unreduced exact coefficient is `8*4320*34561`. It has no volume
factor, because the differentiated original link matrix has rank
at most eight. The full inverse and source polynomial remain on all
`12N^4` coordinates.

## 5. Original signed normalization and currents

Let the subscript on an integral mean precisely restriction to (1),
with every original field integrated. Equation (5) implies

\[
\frac{\int_{\max_p\|I-U_p\|\le1/311040}
 e^{-S_W/g^2}\|P_{-1/2592}(U)\|_t\,dU}
 {Z_N(-1/2592,g,0)}
\le e^3\,
\frac{\int_{\max_p\|I-U_p\|\le1/311040}
 e^{-S_W/g^2}|w_{-1/2592}(U)|\,dU}
 {Z_N(-1/2592,g,0)}                                      \tag{16}
\]

at the radius (5). The right-hand side retains the exact signed
physical partition. The ratio following `e^3` is not set to one.
For two independent histories the corresponding statement has
`e^6` and the square of that actual ratio. No integration of a
pointwise mass quotient is substituted for the original numerator.

For the original complete current rows, the companion inverse bound
and the existing row estimates give on (1)

\[
\max_{i=1,2}\{|c_i(U)|,|s_i(U)|,|\tau_i(U)|\}
\le576N^{3/2}e\,(N/3-1+4320)
\left(\frac{4321}{4320}\right)^{1-N/3}.                  \tag{17}
\]

These are conditional full Berezin readouts at the gauge field, with
the original complete four-spinor trace. Every centered-difference
term and every clover leaf remain. Integrating (17) against the
absolute Pfaffian and dividing by the original signed partition
retains the same ratio as (16). Replacing `1/m` in a positive-law
argument by `4320` would not remove this ratio or establish positivity.

The original finite-source Ward identity is imposed only after its
full gauge integration. In particular no conditional replacement
`b_i=-s_i-mc_i` is made in (17). The cubic Ward insertion and its
three Wick pairings remain in the original problem.

## 6. What still prevents a tuning conclusion

Equations (6), (13) and (15) control the magnitudes and responses of
the complete source polynomials. They do not determine their phases.
At `t=0`, `w_m` can have a different fixed sign on distinct smooth
components; the gap alone does not identify these signs. The original
signed normalization and the complementary rough configurations must
be treated before a law comparison or a numerator sign follows.

The current numerator also needs its actual signed electric/magnetic
comparison and its actual signal scale after both independent gauge
integrations. No source norm, singular-value lower bound, or winding
estimate supplies those signs. No actual mass sequence with
`N mathfrak m_N -> 0` is produced by this theorem. The current score,
all criteria and weights therefore remain unchanged.

The adjacent exact verifier checks the scalar series identities,
all numerical coefficients and cutoffs, a full rational thermal
Wilson fixture supplied by the gap author, and a separate exact
full-spin trace comparison under seam changes. It never substitutes
an auxiliary fixture for the original N=36 integration. Analytic
uniformity follows from the complete arguments above. Distinct
internal AI review is required and is recorded separately.
