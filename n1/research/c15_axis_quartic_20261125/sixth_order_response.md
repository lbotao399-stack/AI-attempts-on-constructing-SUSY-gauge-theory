# Exact sixth-order response and the remaining nonlinear matching obstruction

Human operator: Li Botao. AI calculation: ChatGPT GPT-6 Astra Pro, root agent.
Date: 24 November 2026 (America/Los_Angeles). Issue #68; Wilson–Majorana,
bounded C15 continuation. Input: PR #71 at
`55abb55d3b08115154a567aa79415c8a65211490`; canonical assessment
`a573a6a4aab8412655530317e6e4fae2dac7e617`.

The [exact nonlinear reduction](nonlinear_axis_reduction.md), independently
reviewed in [nonlinear_review.md](nonlinear_review.md), retains every original
physical link and its longitudinal holonomy. We now compute the sixth-order
coefficient of its full classical minimum. The neighborhood is at fixed finite
depth and volume. No uniform nonlinear chart or physical C15 closure is assumed.

## 1. Complete sixth-order transition coefficient

Use the existing moments `m_k`, the mean of the kth powers of all relative
path angles, with their original equal multiplicities. The real and imaginary
parts of the mean are the existing `q(t)` and `s(t)`. Their needed Taylor
coefficients are

\[
\begin{array}{c|rrrr}
 & [t^0]&[t^2]&[t^4]&[t^6]\\ \hline
q(t)&1&-m_2/8&m_4/384&-m_6/46080
\end{array},
\qquad
[t]s=m_1/2,\quad[t^3]s=-m_3/48,\quad[t^5]s=m_5/3840.
\]

Expanding the exact expression `4(sqrt(q*q+s*s)-q)` gives

\[
\begin{split}
[t^6]4(a-q)={}&
\frac{m_1^6}{256}-\frac{3m_1^4m_2}{256}
+\frac{m_1^3m_3}{192}+\frac{m_1^2m_2^2}{128}
-\frac{m_1^2m_4}{768}-\frac{m_1m_2m_3}{192}
+\frac{m_1m_5}{1920}+\frac{m_3^2}{1152}.
\end{split}                                                    \tag{1}
\]

The `m_6` terms cancel exactly. For equal path angles this is their sixth
power divided by 11520, the Wilson cosine coefficient. At zero mean it is
`m_3^2/1152`.

For a single path angle `r_l`, differentiation of the already proved quartic
coefficient gives, with `N` the number of equally weighted paths,

\[
\frac1N\left(
\frac{m_1m_2}{8}+\frac{m_1^2r_l}{8}-\frac{m_3}{24}
-\frac{m_1r_l^2}{8}-\frac{m_1^3}{8}\right).                 \tag{2}
\]

The program uses the three distinct transverse path angles for the scalar
solve and all 81 path angles for the full-link check; their multiplicities
agree exactly.

## 2. Motion of the minimizing history

Write the linear and cubic Taylor coefficients of each incoming profile as
`y_i^(1)` and `y_i^(3)`; these are Taylor coefficients of the original profiles, not
additional physical fields. The Hessian is exactly the positive quadratic
history matrix in equation (1) of the original README. At cubic order its
product with the cubic profile equals minus the gradient of the complete
quartic action evaluated on the linear history. Solving that entire matrix
equation gives every cubic profile entry.

In the sixth-order action, the cubic profile contributes one half of its
quadratic Hessian form plus its pairing with that quartic gradient. Using its
stationary equation, their sum is minus one half the gradient paired with the
inverse Hessian and the same gradient. It is nonpositive. The fifth-order
profile contributes only its pairing with the vanishing linear stationary
gradient and hence contributes zero. This accounts for every term of degree
six, rather than evaluating only the linear lift.

For a concrete exact calculation take the first-step terminal profile
`y=(1,-1)`. Reflection and sign symmetry make the six incoming entries

\[
\bigl(y_0(0),y_0(1),y_0(0),-y_0(0),-y_0(1),-y_0(0)\bigr).
\]

The quadratic polynomial in these two entries is

\[
166y_0(0)^2-104y_0(0)y_0(1)+55y_0(1)^2
-4t y_0(0)-2t y_0(1)+t^2.
\]

Its Hessian and inverse are exactly

\[
\begin{pmatrix}332&-104\\-104&110\end{pmatrix},\qquad
\begin{pmatrix}55/12852&13/3213\\13/3213&83/6426\end{pmatrix}.
\]

The complete quartic polynomial is

\[
\begin{split}
&-\frac{89}{8}y_0(0)^4+4y_0(0)^3y_0(1)
+\frac32t y_0(0)^3-6y_0(0)^2y_0(1)^2
-\frac34t^2y_0(0)^2\\
&\quad+4y_0(0)y_0(1)^3+\frac16t^3y_0(0)
-\frac{25}{16}y_0(1)^4+\frac34t y_0(1)^3
-\frac38t^2y_0(1)^2+\frac1{12}t^3y_0(1)-\frac{t^4}{48}.
\end{split}
\]

Consequently

\[
\begin{pmatrix}[t]y_0(0)\\[t]y_0(1)\end{pmatrix}
=\begin{pmatrix}3/119\\5/119\end{pmatrix},\qquad
\left.\begin{pmatrix}\partial_{y_0(0)}\\\partial_{y_0(1)}\end{pmatrix}
\text{(quartic polynomial)}\right|_{t=1,\,y_0(0)=3/119,\,y_0(1)=5/119}
=\begin{pmatrix}662680/5055477\\40160/722211\end{pmatrix},
\]

\[
\begin{pmatrix}[t^3]y_0(0)\\[t^3]y_0(1)\end{pmatrix}
=-\begin{pmatrix}55/12852&13/3213\\13/3213&83/6426\end{pmatrix}
\begin{pmatrix}662680/5055477\\40160/722211\end{pmatrix}
=\begin{pmatrix}-157610/200533921\\-751160/601601763\end{pmatrix}.
\]

All coefficients below divide by the number of transverse terminal sites:

\[
[t^2]A_1=\frac{108}{119},\qquad
[t^4]A_1=-\frac{2846619}{200533921},
\]

\[
[t^6]A_1=
\frac{25043983393}{255578476975290}
-\frac{262250541800}{3041383876005951}
=\frac{39747622863}{3379315417784390}.                       \tag{3}
\]

The first sixth-order summand is the direct scalar value on the linear
profile; the second is the full cubic minimizer correction.

## 3. Required longitudinal correction

At an outgoing direction-1 link the linear relative path angles have mean
zero after the quadratic lift. If their third moment is `m_3`, (1) gives
`m_3^2/1152` on the uncorrected linear history. The exact polar matching
construction requires the common cubic root-to-root angle shift `m_3/24`.
Its quadratic and quartic contributions give

\[
\frac12\left(\frac{m_3}{24}\right)^2
-\frac{m_3}{24}\frac{m_3}{24}
+\frac{m_3^2}{1152}=0.                                    \tag{4}
\]

Thus all longitudinal sixth-order costs vanish, as they must from their exact
zero-cost nonlinear construction. For the profile in (3), the spurious
uncorrected longitudinal contribution per transverse site would be
`160000/18631670971498641`. The full-link replay checks its exact cancellation.

The nonzero total longitudinal holonomy cannot generally be replaced by
periodic gauge differences: the independent example `y=(1,2,3)` requires
cubic holonomy `-59/3538944`. See
[the independent holonomy calculation](nonlinear_review.md).

## 4. Exact additional profiles and histories

The following are minimized coefficients, including the cubic motion of every
internal scalar profile and the longitudinal phase lift. All entries are
ordinary Taylor coefficients with their factorials included.

| Depth | Terminal profile | Quadratic | Quartic | Sixth |
|---|---|---|---|---|
| 1 | (1,-1) | 108/119 | -2846619/200533921 | 39747622863/3379315417784390 |
| 1 | (1,-1/2,-1/2) | 81/128 | -811053/134217728 | -10905981723/175921860444160 |
| 1 | (1,1/2,-1/2,-1,-1/2,1/2) | 81/100 | -179901/80000000 | -44425085589/3808000000000000 |
| 1 | (2,-1/3,1/7) | 2011/1568 | -40493783573/1631424872448 | -351580015794035717/909329599048596848640 |
| 2 | (1,-1) | 972/1163 | -18675521307/1829442899761 | -3113787021700611311/86333482119155708354010 |
| 3 | (1,-1) | 8748/10559 | -122529858256539/12430573319535361 | -151653950430815361763240019/3951147961372571105537389046130 |

The certificate additionally records the separate direct and relaxation
terms, every first-step linear and cubic coordinate, and every exact cubic
stationarity residual.

## 5. The positive quartic repair still fails nonlinear matching

Keep exactly the positive covariant reference of README Section 5, with its
fixed damping parameter `ell >= 1/c`. For `y=(1,-1)`, the outgoing fluxes are
`(-2,2)` and the old reference is exactly

\[
\frac{108}{119}\sin^2t+4(1-\cos t)^2.
\]

Its quartic and sixth coefficients are `83/119` and `-451/3570`.
The new homogeneous quartic correction on this profile has quartic coefficient

\[
-\frac{2846619}{200533921}-\frac{83}{119}
=-\frac{142714816}{200533921}.
\]

On the same profile all damped curvature factors equal their linear factors
times the common scalar

\[
\frac{\sin t}{t(1+4\ell\sin^2t)}.
\]

Conjugations commute in the Cartan direction; the orthogonal-plane subtraction
cancels exactly. Taking the fourth power of this common factor gives the
exact sixth-order correction. Hence

\[
[t^6](S_1^++\Delta S_1)
=\frac{2283437056}{200533921}\ell
+\frac{698096537}{2005339210}.                              \tag{5}
\]

Since the allowed `ell` exceeds one, subtracting (3) gives a strictly positive
mismatch, bounded below by the exact value at `ell=1`,

\[
[t^6](S_1^++\Delta S_1-A_1)
\ge\frac{3965590897309056}{337931541778439}>0.                \tag{6}
\]

There is a stronger obstruction to adding an arbitrary single-plaquette
class function and changing the common stiffness. Repeat the two scaled
profiles `(1,-1)/2` and `(1,-1/2,-1/2)*2/3` to period six, subtract the identity
value and divide each action by its number of nonzero fluxes. Both then have
the same nonzero plaquette conjugacy class at amplitude `t`. Subtract their
normalized evaluations. Any single-plaquette class function cancels exactly.

The two quadratic differences agree and equal `-207/7616`; their quartic
differences also agree because the correction was designed to match every
axial quartic. The sixth coefficient of the actual-minus-repaired difference
is instead exactly

\[
-\frac{7104764066755}{841100226985984}\ell
-\frac{2745244749468437684880229}
       {10032110808596950000418684928}<0.                   \tag{7}
\]

To obtain (7), the second unscaled period-three reference has sixth
coefficient

\[
\frac{246178197}{134217728}\ell
+\frac{298820259}{5368709120},
\]

and actual coefficient `-10905981723/175921860444160`. Subtract the reference
from the actual coefficients, divide respectively by `128` and `729/32`
(the sums of sixth powers of their unscaled fluxes), and subtract. This gives
(7) without a numerical fit.

For every fixed allowed `ell`, the ratio of the actual and reference
two-profile differences is therefore a nonconstant analytic function near
zero. The pinned first-step physical Laplace limit would force a common
rescaled stiffness to equal that ratio at every fixed sufficiently small
amplitude if a uniformly bounded scalar residual existed. Choosing two
amplitudes contradicts this. This argument permits arbitrary coupling-dependent
plaquette functions and stiffness, but keeps the reference's damping parameter
fixed. It does not assert a result for a coupling-dependent damping parameter.

The positive quartic construction remains valid and useful. Equations
(5)–(7) identify a further necessary nonlinear correction. Its exact opposite
physical compensator is retained throughout; no physical theory is changed.

## 6. Verification and scope

Commands actually run from this directory:

```sh
python3 -I -B verify_axis_sixth.py
python3 -I -B verify_sixth_full_links.py
```

The first solves the complete simultaneous scalar history equations at six
inputs through depth three. The second differentiates the actual original
path and plaquette words with respect to every Cartan link coordinate, with
all other color derivatives vanishing by the constant Cartan stabilizer. It
checks 648, 7776 and 972 link coordinates on three finite tori, all 9396 path
products and 14094 plaquettes. Every linear and cubic Euler residual is
exactly zero and the full sixth coefficient equals the scalar answer.

The independent review of the sixth-order calculation is
[sixth_order_review.md](sixth_order_review.md). The separate review of the
reference obstruction is [sixth_reference_review.md](sixth_reference_review.md).
The finite checks certify the exact identities they execute. The nonlinear
identification rests on the fixed-depth analytic theorem and its stated
coercivity input. Neither is a proof of critical source control or of every
next-step input bound. The Wilson score remains 40/100.
