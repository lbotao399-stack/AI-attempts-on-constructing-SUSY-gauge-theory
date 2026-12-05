# Finite-order ultraviolet remainders for the complete overlap source

Issue #305, adjoint overlap, C14/C15 suppliers. Input main
`8d84ea810ff80fbbaeec1ecebd250e178dbc9832`. Human operator: Li Botao.
Derivation: OpenAI Codex, `/root/source_integrability`.

This note gives explicit remainders usable after a finite perturbative
subtraction. The fine matrix has all `12V` coordinates. The original block
rows, Gaussian contacts, thermal seam, gauge weight and unsquared `Z_0` are
retained. Constant positive masses use the original
`D_m=m+(1-m)D`, including its endpoint `m=0`.

The first-lift local logarithm and Schur matrix have cutoff-independent
Taylor remainders. After integration of an arbitrary original source word,
the bound displays its actual normalization factor. A two- or three-loop
calculation does not by itself bound that factor or the detected zero-mode
contribution. No milestone completion is claimed.

## 1. An explicit complete-matrix disk

At every positive link fix an adjoint Lie-algebra generator of operator
norm at most one. Continue the actual transport along its matrix
exponential with complex parameter `z`. Reverse hops and reverse block
paths use the algebraic inverse. Any number of links may vary
simultaneously. The base field is any real field in the original closed
gauge support. On the disk

\[
 |z|\le\frac1{2048},
\]

the eight-hop Wilson stencil and the real Wilson gap give

\[
 \|H(z)-H(0)\|
 \le8(e^{|z|}-1)\le\frac8{2047}<\frac1{128},
 \qquad H(0)^2\ge\frac12.
 \tag{1}
\]

These are operator bounds independent of the number of varied links:
each shift uses the maximum norm of its color blocks. The original
holomorphic sign is the continuation of the real sign. Subtracting its
real-axis resolvent formulas gives, with absolutely convergent integral,

\[
 D(z)-D(0)
 =-\frac{\mathrm{chir}}{2\pi}\int_{\mathbb R}
 (H(z)-it)^{-1}[H(z)-H(0)](H(0)-it)^{-1}\,dt.
\]

The resolvent identity bounds the first resolvent by
`(sqrt(t^2+1/2)-||H(z)-H(0)||)^{-1}` and the second by
`(t^2+1/2)^{-1/2}`. Thus

\[
 \|D(z)-D(0)\|
 \le\frac{\|H(z)-H(0)\|}{\sqrt2-2\|H(z)-H(0)\|}
 \le\|H(z)-H(0)\|
 \le\frac8{2047}<\frac1{255},
 \qquad \|D(z)\|\le\frac{256}{255}.
 \tag{2}
\]

The middle inequality uses (1) and
`sqrt(2)-1/64>1`. In particular the disk does not require an inverse of
the physical massless matrix. The charge-transpose identity continues
holomorphically from the real interval. For every real `0<=m<=1`, the
same assertions hold for `D_m`; its change is `(1-m)` times that of `D`.
[Original full-operator complex chart](marked_locality.md)

For every integer `n>=0`, Cauchy's exact remainder formula, applied to
`D_m(z)-D_m(0)`, yields

\[
 \left\|D_m(z)-\sum_{j=0}^{n}
       \frac{z^j}{j!}\partial_z^jD_m(0)\right\|
 \le\frac1{255}
       \frac{(2048|z|)^{n+1}}{1-2048|z|},
 \qquad |z|<\frac1{2048}.
 \tag{3}
\]

Indeed for a holomorphic matrix function `f` the remainder is exactly

\[
 \frac{z^{n+1}}{2\pi i}
 \int_{|w|=R}\frac{f(w)}{w^{n+1}(w-z)}\,dw,
 \qquad |z|<R,
 \tag{4}
\]

and the constant part of `f` contributes zero. Equation (3) uses the
uniform nonconstant bound `1/255`, not the larger full-matrix supremum.
The trace-norm bound for the same remainder is `12V` times (3).

## 2. The actual first-lift logarithm and complete Schur matrix

Use the existing physical width-three lift

\[
 L_m=D_m+Q_3^*Q_3,\qquad
 \operatorname{Re}L_m(0)\ge\frac1{156},\qquad
 \|L_m(0)^{-1}\|\le156.
\]

In a complex chart, the displayed star on a block transport means its
holomorphic reversed-path continuation, which equals its adjoint on the
real slice. Every width-three root path has length at most eight.
Consequently, on `|z|<=1/16384`,

\[
 \begin{aligned}
 \|Q_3(z)\|,\ \|Q_3^*(z)\|&\le e^{8|z|},\\
 \|Q_3^*(z)Q_3(z)-Q_3^*(0)Q_3(0)\|
   &\le e^{16|z|}-1,\\
 \|L_m(z)-L_m(0)\|
   &\le\frac8{16383}+\frac1{1023}
    =\frac{8189}{5586603}<\frac1{624},\\
 \operatorname{Re}L_m(z)&\ge\frac1{208},\qquad
 \|L_m(z)^{-1}\|\le208.
 \end{aligned}
 \tag{5}
\]

The path bounds follow by telescoping products and the disjoint block
supports. All path coefficients remain the original ones. The strict
rational margin in (5) is

\[
 \frac1{624}-\frac{8189}{5586603}
   =\frac{52963}{387337808}>0.
\]

The principal logarithms exist on this entire disk. The positive-real-axis
resolvent formula for their difference gives

\[
 \begin{aligned}
 \|\log L_m(z)-\log L_m(0)\|
 &\le\|L_m(z)-L_m(0)\|
       \int_0^\infty\frac{dt}{(t+1/208)(t+1/156)}\\
 &=624\log(4/3)\,\|L_m(z)-L_m(0)\|\\
 &\le\log(4/3).
 \end{aligned}
 \tag{6}
\]

Let `a_x` be the existing one-half spin-color trace of the diagonal
block of `log L_m`. This trace has twelve coordinates. On the real
slice it is real, since chiral Hermiticity is preserved by the principal
logarithm. Its complex trace is its holomorphic continuation. Therefore

\[
 \left|a_x(z)-\sum_{j=0}^{n}
          \frac{z^j}{j!}\partial_z^j a_x(0)\right|
 \le6\log(4/3)
       \frac{(16384|z|)^{n+1}}{1-16384|z|}.
 \tag{7}
\]

This is uniform in the fine site, the cutoff, the real admitted
background, and `0<=m<=1`. Summation over all sites introduces exactly
the factor `V`. On the original even thermal volume `Pf(C)=1`, so the
complete scalar remains `Pf(C L_m)=exp(sum_x a_x)` with its original
positive real orientation.
[Actual first-lift local action](first_lift_local_action.md)

The complete first Schur matrix is `1-Q_3 L_m^{-1}Q_3^*`. Its change
on the same disk is bounded by

\[
 \begin{aligned}
 &208(e^{16/16384}-1)
   +208\cdot156\,\|L_m(z)-L_m(0)\|\\
 &\hspace{20mm}\le\frac{208}{1023}+52<53.
 \end{aligned}
\]

Its degree-`n` Taylor remainder is consequently at most

\[
 53\frac{(16384|z|)^{n+1}}{1-16384|z|}.
 \tag{8}
\]

The physical coarse precision includes the unchanged factor `3C'`, so
its remainder has the additional factor three. Equations (7)--(8)
control the hard scalar and every full Schur/source matrix entry at this
step. They do not assert a gap for the remaining physical massless
matrix or for the next gauge-integrated output.

### Complete ordered scalar vertices through every finite degree

The preceding disk also certifies all ordered vertices, including those
needed through degree six. For each `j>=1`, the actual lift derivative is

\[
 \partial_z^j L_m(0)
 =(1-m)\partial_z^jD(0)
 +\sum_{h=0}^j\binom jh
    [\partial_z^h Q_3^*(0)]
    [\partial_z^{j-h}Q_3(0)].
 \tag{8a}
\]

Both root-path derivatives in every term are retained. For any
`n>=1`, the coefficient of `z^n` in the complete scalar logarithm is
exactly

\[
 \begin{aligned}
 &[z^n]\log\frac{\operatorname{Pf}(C L_m(z))}
                       {\operatorname{Pf}(C L_m(0))}\\
 &\quad=\frac12\sum_{p=1}^n\frac{(-1)^{p+1}}p
       \sum_{\substack{n_1+\cdots+n_p=n\\n_1,\ldots,n_p\ge1}}
       \operatorname{Tr}
       \left[
        \prod_{j=1}^{p}
        \left(L_m(0)^{-1}
              \frac{\partial_z^{n_j}L_m(0)}{n_j!}\right)
       \right].
 \end{aligned}
 \tag{8b}
\]

The matrix factors stay in their displayed order. The inner sum is
over every ordered positive composition of `n`; it has
`binom(n-1,p-1)` terms at length `p`. Cyclically identical traces may
be collected with their full multiplicities. Charge compatibility
supplies a further reversal identity:

\[
 \left(L_m(0)^{-1}\partial_z^jL_m(0)\right)^T C L_m(0)
 =C\partial_z^jL_m(0)
 =C L_m(0)\left(L_m(0)^{-1}\partial_z^jL_m(0)\right).
\]

Transposing a complete trace therefore reverses its ordered factors
without changing its value. This also preserves the multiplicities in
(8b). The explicit counts through degree six are

| Degree | Ordered words in (8b) | Cyclic classes | After charge-transpose reversal |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| 2 | 2 | 2 | 2 |
| 3 | 4 | 3 | 3 |
| 4 | 8 | 5 | 5 |
| 5 | 16 | 7 | 7 |
| 6 | 32 | 13 | 12 |

For example the degree-six cyclic classes `(1,2,3)` and `(1,3,2)`
have equal complete traces by this charge identity; all six ordered
words must still be counted in their combined coefficient. The
classes `(1,1,2,2)` and `(1,2,1,2)` are different and are not made
equal by that identity. Formula (8b) specifies all 63 ordered words
through degree six without a commutative-matrix substitution.

For the proof, (5) gives
`||L_m(0)^(-1)(L_m(z)-L_m(0))||<=1/4`. Expand the norm-convergent
matrix logarithm of `1+L_m(0)^(-1)(L_m(z)-L_m(0))` and extract its
coefficient. Multiplicativity of the determinant identifies its
complete trace with the logarithm in (8b), on the branch equal to
zero at `z=0`. This uses the full trace; the actual local density in
(7) continues to use the direct diagonal block of `log L_m`.
The exact remainder after degree `n` in (8b) is bounded by

\[
 6V\log(4/3)
       \frac{(16384|z|)^{n+1}}{1-16384|z|}.
 \tag{8c}
\]

The full-source vertices are equally explicit. The coefficient of
`z^n`, `n>=1`, in `L_m(z)^(-1)` is

\[
 \sum_{p=1}^n(-1)^p
       \sum_{\substack{n_1+\cdots+n_p=n\\n_1,\ldots,n_p\ge1}}
       \left[
        \prod_{j=1}^{p}
        \left(L_m(0)^{-1}
              \frac{\partial_z^{n_j}L_m(0)}{n_j!}\right)
       \right]L_m(0)^{-1}.
 \tag{8d}
\]

Multiply this series by both complete `Q_3(z)` series to obtain every
coefficient of the Schur matrix in (8), and keep the original
Berezin normalization and Gaussian source contact. Equations
(8a)--(8d) supply vertices and a certified remainder for the same
scalar and source transformation. Counting their subsequent gauge
contractions by loops is a further calculation.

## 3. Every original physical source coefficient

At any original block width `B`, use the original contact
`c_B=(1-B^{-1})/2` and row `B^{-1/2}Q_B`. There are exactly
`12V/B^4` physical source coordinates. A root path has length at most
`4(B-1)`, hence on the disk of section 1

\[
 \|Q_B(z)\|\le e^{(B-1)/512}.
 \tag{9}
\]

Write `I_J(z;U)` for any original undivided coordinate word and
`k=|J|` for its degree. Its Gaussian noise and full fine Berezin
integral are unchanged. In its noise expansion, a subset of `l` fine
rows contributes the Pfaffian of a complementary matrix of size
`12V-l`. The singular-value bound for that complementary Pfaffian is
`(256/255)^((12V-l)/2)`. Its row exterior volume is bounded by the
product of the actual row norms. The complementary noise Pfaffian is
bounded by `c_B^((k-l)/2)`. Thus, summing the at most `binom(k,l)`
subsets at each even `l`,

\[
 |I_J(z;U)|\le
 \left(\frac{256}{255}\right)^{6V}
 \left(\sqrt{c_B}+B^{-1/2}e^{(B-1)/512}\right)^k.
 \tag{10}
\]

The same bound holds for fixed terminal rows of norm at most one;
their exterior volumes can be kept if a sharper bound is useful.
Every contact is included. The argument uses Pfaffian minors, including
when `D_m(0)` has a kernel. As a function of the constant mass, each
coefficient is a polynomial of degree at most `6V`.
[Original ordered Majorana minors](ordered_source_minors.md)

Combining (4) and (10) bounds the absolute degree-`n` remainder by the
right side of (10) times

\[
 \frac{(2048|z|)^{n+1}}{1-2048|z|}.
 \tag{11}
\]

Summing over the entire original coordinate-source algebra changes the
right side of (10) to

\[
 \left(\frac{256}{255}\right)^{6V}
 \left(1+\sqrt{c_B}+B^{-1/2}e^{(B-1)/512}\right)^{12V/B^4}.
 \tag{12}
\]

This finite sum includes all degrees and simultaneous saturation. Odd
words vanish, so retaining their positive majorants in (12) is harmless.

Keep the original gauge factor fixed while differentiating this
fermionic response. The compact integral is holomorphic by (10), and
the normalized absolute remainder is bounded by

\[
 \begin{aligned}
 &\frac1{Z_0}\int
 \left|I_J(z;U)-\sum_{j=0}^{n}
         \frac{z^j}{j!}\partial_z^j I_J(0;U)\right|\,d\mu_\beta(U)\\
 &\quad\le
 \frac{Z_1}{Z_0}
 \left(\frac{256}{255}\right)^{6V}
 \left(\sqrt{c_B}+B^{-1/2}e^{(B-1)/512}\right)^k
 \frac{(2048|z|)^{n+1}}{1-2048|z|},
 \qquad Z_1=\int d\mu_\beta.
 \end{aligned}
 \tag{13}
\]

Bounded gauge spectators independent of `z` preserve (13). The
denominator is the original unsquared vacuum at `z=0`, not a changed
partition function. On the running family the existing pressure theorem
only supplies

\[
 \frac{Z_1}{Z_0}
 \le p(1)^{-1}e^{CV\beta^{-1/40}}
 \le2^{12V}e^{CV\beta^{-1/40}}.
 \tag{14}
\]

Equations (13)--(14) are finite-cutoff estimates for every original
coefficient. They are not a uniform C14 estimate.
[Original massless relative pressure](massless_relative_pressure.md)

## 4. What the second and third perturbative orders control

A gauge-link Taylor order is not by itself a Feynman-loop count. In
particular the fermion logarithm has arbitrarily many gauge vertices
already in a single closed fermion loop. A claimed two- or three-loop
subtraction must first identify its coefficients with the complete
current regulator, counterterms, gauge contractions and source contacts.

For any of the holomorphic functions above, if the observable has
separately been proved even in its coupling parameter, its remainder
after degree four is bounded by its stated supremum constant times

\[
 \frac{(|z|/R)^6}{1-(|z|/R)^2},
\]

and after degree six by that constant times

\[
 \frac{(|z|/R)^8}{1-(|z|/R)^2}.
 \tag{15}
\]

These follow by summing only the even Taylor coefficients. They require
evenness of the actual observable; no parity operation is applied to
the physical matrix. Without this hypothesis the corresponding bounds
are powers five and seven with denominator `1-|z|/R`, as in (7).

For the local first-lift density, `R=1/16384` and the constant is
`6 log(4/3)`. If the ray parameter is the bare coupling
`g=2/sqrt(beta)` and the rescaled generators on that ray have the unit
norm specified in section 1, (15) becomes, for `beta>2^30`,

\[
 6\log(4/3)\frac{(2^{30}/\beta)^3}{1-2^{30}/\beta},\qquad
 6\log(4/3)\frac{(2^{30}/\beta)^4}{1-2^{30}/\beta}.
 \tag{16}
\]

These are explicit local ultraviolet error bounds after the exact
even fourth- or sixth-degree subtraction. A Gaussian fluctuation
integral also includes generators outside the stated unit ball; its
contribution needs its own estimate with the original measure.

Summing (16) over sites introduces `V=N^4`. At fixed perturbative
order, `N^4/(log N)^3` and `N^4/(log N)^4` diverge on the running
family. A small error per fine site therefore supplies no constant
bound for the whole scalar ratio. A connected local renormalization
argument could exploit the local estimate; that argument is additional
to (16).

## 5. The actual collar has finite-order real bounds

The gauge factor is the smooth autocorrelation `w=f*f` specified in
[the original regulator](gauge_weight.md). It is not analytic near the
identity. Thus Cauchy's formula for the fermion part cannot be applied
to the entire gauge weight.

There is nevertheless an explicit real derivative bound. The original
fundamental generator has norm at most `1/2` when its adjoint generator
has norm at most one. Four fundamental plaquette steps therefore give,
around any real ray point and for `|z|<=1/4`,

\[
 |\operatorname{Tr}U_p(z)-\operatorname{Tr}U_p(0)|
 \le2(e^{2|z|}-1)\le8|z|.
\]

Inside the support of the original bump, put
`t=1-240^2(2-Tr U)`, so `0<t<=1` and `f(U)=exp(-1/t)`.
In the complex disk of radius `t/921600` around a real point, its
argument changes by at most `t/2`, because
`240^2*8=460800`. On that disk
`Re(1/t_complex)>=2/(3t)`. Cauchy's formula and maximization of
`t^{-n} exp(-2/(3t))` give, for `n>=1`,

\[
 |\partial_z^n f(U_p(z))|_{z=0}
 \le n!\left(\frac{921600}{t}\right)^n e^{-2/(3t)}
 \le 1382400^n(n!)^2.
\]

Outside the bump support all real derivatives are zero; at its boundary
they are zero by smoothness. The same estimate applies to
`f(U_p(z)^{-1}V)` in the defining convolution. Differentiating that
compact integral, using `0<=f<=1`, gives

\[
 \left|\partial_z^n\frac{w(U_p(z))}{w(1)}\right|_{z=0}
 \le\frac{1382400^n(n!)^2}{w(1)}.
 \tag{17}
\]

This is a finite-order real derivative estimate, not an analytic-series
assertion. For completeness the original constant has the explicit
positive lower bound

\[
 w(1)\ge\frac{4e^{-4}}{3\sqrt2\,\pi^3\cdot240^3}.
 \tag{18}
\]

Indeed on fundamental eigenangles
`0<=theta<=1/(240 sqrt(2))`, the bump denominator is at least `1/2`,
so `f^2>=e^{-4}`. Integrating the normalized Haar density
`(2/pi) sin^2(theta)` and using `sin(theta)>=2theta/pi` gives (18).

The real Taylor remainder of one normalized collar after degree `n-1`
is at most `1382400^n n! |z|^n/w(1)`. For the full product of its
`6V` factors, the Leibniz formula and `w(U)<=w(1)` give

\[
 \left|\partial_z^n\prod_p\frac{w(U_p(z))}{w(1)}\right|
 \le\left(\frac{1382400}{w(1)}\right)^n(n!)^2
       \binom{6V+n-1}{n}.
 \tag{19}
\]

To verify the count, distribute `n` derivatives as nonnegative orders
over `6V` factors. There are `binom(6V+n-1,n)` distributions, and
the product of their factorials is at most `n!`. Equation (19)
displays the volume cost instead of treating the complete collar as a
single analytic factor. All collar vertices through the chosen
perturbative order and the real remainder must be retained.

## 6. Why these bounds do not remove the physical quartet term

At positive constant mass, the original real inverse obeys
`||D_m^{-1}||<=1/m`. On the smaller complex disk

\[
 |z|\le\min\left\{\frac1{2048},\frac m{32}\right\},
\]

(1)--(2) give
`||D_m(z)-D_m(0)||<=8m/(32-m)<m/2`. Hence

\[
 \|D_m(z)^{-1}\|\le\frac2m.
 \tag{20}
\]

This valid full-matrix positive-mass branch has a shrinking disk for
the original inverse as `m` tends to zero. The uniform disk (5) is
for the exact lifted matrix, whose residual full source still has to
be integrated. Its gap cannot be assigned to `D_m`.

In the original quadratic physical response, a positive fine quartet
with squared singular value `u_i` contributes the exact diagonal
density

\[
 x_b^2(1-u_i)a_i b_i\prod_{j\ne i}u_j,
 \qquad x_b=\frac2{b+1}.
\]

Here `a_i,b_i` are the two chiral row-overlap scalars of one complete
quaternionic pair, as defined in the
[matched-quartet identity at PR354 head](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9aab10e8091445cccdc28de0dd7ceaac4c6d7d56/n1/research/overlap_adjoint_20261205/terminal_paired_visibility.md).
Its own inverse pole has cancelled
its own Pfaffian factor. The displayed density need not acquire a
small factor from `u_i`. At an actually detected four-zero-mode field,
the same raw coefficient is its nonzero zero-mode residue. These
coefficients exist smoothly through the zero by the full Pfaffian
polynomial; a logarithm of the original massless Pfaffian does not.
The same two unresolved positive integrals are already stated in the
[original quadratic response](terminal_quadratic_response.md), without
any spectral modification.

The original index-four source law also lives in a different admitted
index component from the almost-sure massless vacuum. The reviewed
Wilson gap gives fundamental orbit distance at least `sqrt(2)/16`
between different-index fields. Consequently a small analytic chart
about the thermal identity field never contains that component.
Expanding about every component instead keeps their unknown original
source normalizations. [Index separation](typical_patch_covering_review.md)
and [positive four-mode integral](charge_four_relative_pressure.md)

Thus (7), (8), (17) and (19) provide quantitative finite-order ultraviolet
suppliers. Completing C14 still requires an estimate for the original
vacuum-normalized physical quartet integral and the complete terminal
source hierarchy. Fixed-order local remainders and finite-volume
holomorphy do not supply that missing estimate.

## Exact finite replay

`check_finite_order_uv_vertices.py` uses the original four-spin charge
matrix and all three adjoint colors. Its dense twelve-coordinate
charge-compatible polynomial fixture has noncommuting matrix
coefficients. A direct signed Pfaffian recursion, normalized by its
signed constant coefficient, independently reproduces every
complete-trace coefficient through degree six. The checker also
verifies both inverse-product orders, every ordered-composition
multiplicity, trace reversal, the class counts above, and the exact
rational margins. The one-cell charge has Pfaffian minus one, and
that sign is explicitly retained before normalization.

This replay checks finite algebra. Its polynomial fixture is not a
replacement gauge configuration and proves no gauge-integrated
bound. The complex disks, real collar bounds and infinite-cutoff
scope are established by the analytic arguments above.

Signed: OpenAI Codex, `/root/source_integrability`.
