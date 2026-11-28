# Mass derivative of the complete electric fermion connection

28 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/electric_estimate`.
Task `cliff40-15`, Issue 149, original Wilson–Majorana B08.3.
Input: `7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`.

The preceding connection theorem bounds the coefficient itself and
explicitly leaves its mass response open. This note bounds that response
on all original modes. It does not bound a new source divided by the
long-time complete-current signal.

## 1. Statement in the original notation

Keep the original endpoint Haar derivative
`D_i^j=L_(x,i)^j+R_(x-e_i,i)^j`, positive full slice density
`F_kappa`, `kappa=1/[2(m+4)]`, all `6N^3` canonical modes and
all their occupations. The gauge coordinates and beta are held fixed
when differentiating in m. On the original cap `|m|<=1/2592`,

\[
\boxed{\begin{aligned}
&\left\|\partial_m\left(
F_\kappa^{-1/2}[D_i^j,F_\kappa^{1/2}]
-[D_i^j,F_\kappa^{1/2}]F_\kappa^{-1/2}
\right)\right\|\\
&\hspace{35mm}\le125694.
\end{aligned}}\tag{1}
\]

Every norm in (1) is the operator norm on the complete original Fock
space at the stated gauge configuration. Its constant is independent
of N, beta, and that configuration. The mixed gauge/mass derivative
contains the entire differentiated density; no canonical occupation,
creation order, annihilation order or induced cubic term is removed.

For either original coherent order, one obtains

\[
\boxed{\begin{aligned}
&\left\|\partial_m\left[
(F_\kappa^{-1/2}cF_\kappa^{1/2})
\left(F_\kappa^{-1/2}[D_i^j,F_\kappa^{1/2}]
-[D_i^j,F_\kappa^{1/2}]F_\kappa^{-1/2}\right)
\right]\right\|\le140000,\\
&\left\|\partial_m\left[
\left(F_\kappa^{-1/2}[D_i^j,F_\kappa^{1/2}]
-[D_i^j,F_\kappa^{1/2}]F_\kappa^{-1/2}\right)
(F_\kappa^{1/2}c^\dagger F_\kappa^{-1/2})
\right]\right\|\le140000.
\end{aligned}}\tag{2}
\]

Here c is any one of the original canonical rows in the complete
source, with its spinor row left open. The original antisymmetric
two-spinor tensor in the creation rows is unchanged. Summing the
original three colors, three spatial directions and all sites, then
retaining all four output rows, gives for the bounded connection part
of the electric middle column the derivative bound

\[
\boxed{\frac{2520000N^3}{\beta}.}\tag{3}
\]

The differential part and both outer transfer derivatives remain
separately present in the full differentiated marked current.

## 2. Complete canonical matrix and improved conditioning constants

The original source theorem uses the positive Hermitian matrix S for
conjugation by `F_kappa` on the column of **all** annihilation and
creation operators. Retain that notation. Its original
`P=A/(2 kappa)=A_can` is independent of m, and
`B_m=B/(2 kappa)` satisfies

\[
\begin{gathered}
(1+m)I\le B_m\le(m+7)I,\qquad \|P\|\le3,\\
\partial_mB_m=I,\qquad\partial_mP=0,\\
\|D_i^jB_m\|_1\le8,\qquad\|D_i^jP\|_1\le8.
\end{gathered}\tag{4}
\]

The trace norm in (4) is the sum of **all** singular values. Both
incident links are already included in the constants eight. These
are the source theorem and the complete polynomial-response theorem,
not new assumptions. The exact full matrices are

\[
S=\begin{pmatrix}
B_m+P^\dagger B_m^{-T}P&P^\dagger B_m^{-T}\\
B_m^{-T}P&B_m^{-T}
\end{pmatrix},\qquad
S^{-1}=\begin{pmatrix}
B_m^{-1}&-B_m^{-1}P^\dagger\\
-PB_m^{-1}&B_m^T+PB_m^{-1}P^\dagger
\end{pmatrix}.\tag{5}
\]

For the two whole canonical coefficient vectors x,y, the positive
quadratic form of S is

\[
x^\dagger B_mx+(Px+y)^\dagger B_m^{-T}(Px+y).
\]

Use `||P||<=3` and bound its two-variable positive scalar matrix by
its trace. The inverse in (5) gives the same trace bound. Thus

\[
\|S\|,\ \|S^{-1}\|
\le m+7+\frac{10}{1+m}<18.\tag{6}
\]

No estimate of the exponentially large full-Fock condition number is
used. Equation (6) concerns the full `12N^3` canonical coefficient
matrix, which is sufficient for every quadratic calculation below.

Differentiating (5) in m gives

\[
\partial_m S=
\begin{pmatrix}I&0\\0&0\end{pmatrix}
-\begin{pmatrix}P^\dagger\\ I\end{pmatrix}
B_m^{-2T}\begin{pmatrix}P&I\end{pmatrix}.
\tag{7}
\]

The two matrices on the right are positive before the displayed
subtraction. Hence the norm of their difference is at most the larger
of their norms, and

\[
\|\partial_mS\|
\le\max\left\{1,\frac{10}{(1+m)^2}\right\}<11.
\tag{8}
\]

Differentiate (5) in the entire `D_i^j` of (4), retaining every term.
The row \(\begin{pmatrix}P&I\end{pmatrix}\) has norm at most
`sqrt(10)`, while its differentiated row has trace norm at most eight.
The trace-norm product inequality yields

\[
\begin{aligned}
\|D_i^jS\|_1
&\le8+\frac{16\sqrt{10}}{1+m}
          +\frac{80}{(1+m)^2}<140,\\
\|D_i^j\partial_mS\|_1
&\le\frac{16\sqrt{10}}{(1+m)^2}
          +\frac{160}{(1+m)^3}<212.
\end{aligned}\tag{9}
\]

For the second line, differentiating the two inverse factors in
`B_m^(-2T)` gives the two terms with the coefficient 160. No mixed
derivative of P or of `D_i^jB_m` is present because their exact
canonical forms are m-independent.

The constants in (6), (8), (9) follow from the exact cap inequalities

\[
\begin{gathered}
(1+m)^{-1}<\frac{1001}{1000},\qquad
(1+m)^{-2}<\frac{1003}{1000},\qquad
(1+m)^{-3}<\frac{1004}{1000},\\
m+7<\frac{7001}{1000},\qquad \sqrt{10}<\frac{16}{5}.
\end{gathered}\tag{10}
\]

For example the second line of (9) is strictly below

\[
\frac{256}{5}\frac{1003}{1000}
+160\frac{1004}{1000}
=\frac{132496}{625}<212.
\tag{11}
\]

## 3. Exact connection on the complete canonical space

The original density is a positive Gaussian. Its logarithm is a
scalar plus a quadratic in all canonical modes. Differentiation and
Gaussian conjugation preserve that complete scalar-plus-quadratic
space. Therefore the Fock connection in (1), and its m derivative,
are anti-self-adjoint quadratic operators. Both have zero full Fock
trace: before differentiation this is trace cyclicity of its two
displayed products; after differentiation it follows by differentiating
that zero identity. Thus no scalar ambiguity remains.

Conjugation by `F_kappa^(1/2)` on all linear canonical operators acts
with `S^(1/2)`. The coefficient matrices multiply in the reversed
order specified in the original source theorem. Differentiating this
whole identity shows that the coefficient matrix for the commutator
with the Fock connection in (1) is exactly

\[
(D_i^jS^{1/2})S^{-1/2}
-S^{-1/2}(D_i^jS^{1/2}).\tag{12}
\]

One way to verify its order is to differentiate
`F_kappa^(1/2) c F_kappa^(-1/2)=S^(1/2)c` with c now denoting the
entire original canonical column. The left logarithmic derivative
of the Fock square root corresponds to the right logarithmic
derivative of the canonical matrix, and conversely. Their difference
is precisely (12).

The exact full-Fock norm identity for a centered self-adjoint
quadratic is one quarter of the trace norm of its complete canonical
commutator matrix. Multiplying an anti-self-adjoint quadratic by i
gives the same identity. Consequently (1) follows by bounding one
quarter of the trace norm of the m derivative of (12).

## 4. Sylvester derivatives and the bound 125694

By (6), every eigenvalue of S is at least `1/18`. Differentiating its
positive square root, including at repeated eigenvalues, gives

\[
S^{1/2}(D_i^jS^{1/2})
+(D_i^jS^{1/2})S^{1/2}=D_i^jS.
\tag{13}
\]

For any right side, the solution is the convergent integral of its
left and right multiplication by `exp(-uS^(1/2))` for `u>=0`.
Its operator and trace norms are therefore bounded by the respective
right-side norm times `sqrt(18)/2`. This proof does not use eigenvector
derivatives or an entrywise Schur bound.

Equations (8), (9), (13) give

\[
\|\partial_mS^{1/2}\|\le\frac{11\sqrt{18}}2,
\qquad
\|D_i^jS^{1/2}\|_1\le70\sqrt{18}.
\tag{14}
\]

Differentiate (13) in m. Both product derivatives are retained:

\[
\begin{aligned}
&S^{1/2}(D_i^j\partial_mS^{1/2})
+(D_i^j\partial_mS^{1/2})S^{1/2}\\
&=D_i^j\partial_mS
-(\partial_mS^{1/2})(D_i^jS^{1/2})
-(D_i^jS^{1/2})(\partial_mS^{1/2}).
\end{aligned}\tag{15}
\]

Thus

\[
\|D_i^j\partial_mS^{1/2}\|_1
\le\frac{\sqrt{18}}2
\left(212+\frac{11\cdot140\cdot18}{2}\right),
\qquad
\|\partial_mS^{-1/2}\|
\le\frac{11\,18^{3/2}}2.
\tag{16}
\]

Now differentiate both ordered terms in (12), apply the trace-norm
commutator inequality to each resulting commutator, and use
`||S^(-1/2)||<=sqrt(18)`. The factor one quarter from the full
quadratic norm identity gives

\[
\boxed{\begin{aligned}
&\frac14\left\|\partial_m\left[
(D_i^jS^{1/2})S^{-1/2}
-S^{-1/2}(D_i^jS^{1/2})\right]\right\|_1\\
&\quad\le\frac{18\cdot212}{4}
         +\frac{18^2\cdot11\cdot140}{4}\\
&\quad=954+124740=125694.
\end{aligned}}\tag{17}
\]

This proves (1) for every original gauge configuration and every
spatial volume on the admitted cap.

## 5. Both coherent orders and the complete cubic contribution

The original source theorem identifies the two half-conjugated rows
with rows of `S^(-1/2)` or `S^(1/2)` on the full canonical column.
The canonical anticommutation relations bound an operator row by its
Euclidean coefficient norm. Equations (14), (16) therefore give for
both original orders the common bound

\[
\left\|\partial_m(F_\kappa^{-1/2}cF_\kappa^{1/2})\right\|,
\quad
\left\|\partial_m(F_\kappa^{1/2}c^\dagger F_\kappa^{-1/2})\right\|
\le297\sqrt2.
\tag{18}
\]

The original row norm is at most `(1+m)^(-1/2)`. The earlier complete
connection theorem gives its norm at most
`6 log[16(m+7)]/(1+m)<31` on this same cap. For the last strict
inequality, `16(m+7)<113<(8/3)^5<e^5` and (10) suffice.
Differentiate each complete product in its original order. Its two
norm contributions are therefore at most

\[
297\sqrt2\cdot31+125694\sqrt{\frac{1001}{1000}}
<\frac{27621}{2}+\frac{125819694}{1000}
=\frac{69815097}{500}<140000.
\tag{19}
\]

This proves (2). The original spinor output column has four rows,
so its norm is at most twice the row bound. The original factors
`gamma_0 gamma_i` and the creation-row antisymmetric tensor are
unitary and do not change that norm. The `9N^3` original site,
direction and color summands and the coefficient `1/beta` then give
`2*9*140000 N^3/beta`, which is (3).

Because the connection is a quadratic and each half-conjugated row is
linear, the complete product includes its full linear and cubic
canonical terms. Equations (2), (19) bound that complete product and
its complete derivative; they do not retain only its linear part.

## 6. Precisely retained gap

The original complete normalized electric middle source has the two
coherent orders

\[
(F_\kappa^{-1/2}cF_\kappa^{1/2})
\left(2D_i^j+
F_\kappa^{-1/2}[D_i^j,F_\kappa^{1/2}]
-[D_i^j,F_\kappa^{1/2}]F_\kappa^{-1/2}\right)
\tag{20}
\]

and the corresponding creator row with the same parentheses on its
left. The derivative of `2D_i^j` is zero, while its row derivative
is controlled by (18); the derivative remains an unbounded
differential operator. Its full source-weighted physical norm has
not been bounded here. The outer two transfer factors and their
mass derivatives also remain in the full marked-current derivative.
The original physical partition derivative must still be subtracted
when a normalized correlation is differentiated.

The new theorem supplies a previously missing local coefficient
response. It supplies neither an estimate for
`||T^p T_(chi^E) T^q||_2 / ||T^p T_chi T^q||_2` nor the original
integrated numerator signs. No B08.3 completion or score increment
is claimed. The original actual tuned-mass conditions on one fixed
running-coupling family remain open.

## Sources and verification

All paths are under `n1/research/cliff40_20261126/15/` at the declared input commit:

1. `b08_actual_admissibility_20261128/relative/sources/source_transfer_theorem.md`,
   equations (1), (11)–(16): complete Gaussian matrix S and both canonical orders.
2. `b08_running_domain/response/polynomial_full_current_response.md`,
   complete density-response calculation surrounding equations (22)–(23):
   two-bond trace-norm bounds in (4).
3. `b08_actual_admissibility_20261128/connection/concurrent_complete_fermion_connection_bound.md`,
   sections 1–5: original connection, scalar gauge-density cancellation,
   full quadratic norm identity, original row bound and source ordering.

The companion exact checker uses all 64 occupation states of six
canonical complex modes and all 12 linear canonical operators in an
auxiliary noncommuting Gaussian fixture. It checks the two full Fock
connections, their mixed derivatives and their exact canonical matrices,
as well as rational constant calculations. This is a test of the
displayed finite algebra, not a physical lattice integral or a proof of
the unestablished current-relative estimate. Distinct internal AI review
is recorded separately.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/electric_estimate`.

