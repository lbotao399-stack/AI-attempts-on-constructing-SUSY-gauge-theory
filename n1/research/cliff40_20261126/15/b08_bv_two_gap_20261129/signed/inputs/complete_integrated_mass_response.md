# Complete response at the original separated Ward cut

29 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/mass_response_29`.
Task `cliff40-15`, Issue 149, original Wilson–Majorana B08.3.
Immutable input: `6e6b8a885167a7d4005d531344b4b8f713c34380`.

This note expands the inherited exact mass insertion at the original
separated sources. It identifies the full Pfaffian response and the
full propagator response, including the terms that cannot be split
at singular gauge fields. It proves no mass sign, tuned mass or score
increment. All equations below use the unchanged complete original
gauge and Majorana integrals.

## 1. No original source is mass dependent

The original mass parameter enters only through

\[
D_W(m)=D_W(0)+mI,
\qquad
\Sigma=\frac12\sum_x\lambda_x^TC\lambda_x.
\tag{1}
\]

The original sources `chi`, `S_0`, and `T_0`, their centered time
differences, and the complete `B_0` are polynomials independent of
`m`. In particular, in the cubic term of the original `B_0`,

\[
\partial_m(X_{(x,\mu),a}D_W)
=X_{(x,\mu),a}I=0.
\tag{2}
\]

The full identity, including that cubic term, remains

\[
B_0=-R+\sum_j\gamma(F^j)(W\lambda)^j
+\frac{g^2}{4}\sum_{\mu,j}\gamma_\mu\lambda_x^j
\left[\lambda^TC\left(
X_{(x,\mu),j}D_W+
(\operatorname{Ad}U^{-1}_{x-\mu,\mu})^{jk}
X_{(x-\mu,\mu),k}D_W\right)\lambda\right].
\tag{3}
\]

Thus there is no independent mass derivative of a Grassmann source
row to append to the spacetime formulas below. The mass-dependent
canonical source factors in a transfer representation must all be
differentiated; their complete reconstruction equals these formulas.

## 2. Full source rows at the prescribed separation

At a gauge field with invertible original Wilson matrix, the complete
normalized conditional current contraction gives

\[
\begin{aligned}
\mathcal G^\chi(m;U)C
&=\sum_{\vec x,j,k}
\gamma(F^j(t,\vec x))
(D_W(m)^{-1})^{jk}_{(t,\vec x),0}
\gamma(F^k(0))^\dagger,\\
\mathcal G^{\partial_0^c T_0}(m;U)C
&=\frac12\sum_{\vec x,j,k}\sum_{\mu=1}^3
\left[
\gamma_\mu F^j_{0\mu}(t+1,\vec x)
(D_W(m)^{-1})^{jk}_{(t+1,\vec x),0}\right.\\
&\hspace{47mm}\left.
-\gamma_\mu F^j_{0\mu}(t-1,\vec x)
(D_W(m)^{-1})^{jk}_{(t-1,\vec x),0}
\right]\gamma(F^k(0))^\dagger,\\
\mathcal G^{\partial_0^c S_0}(m;U)C
&=\frac12\sum_{\vec x,j,k}
\left[
\gamma(F^j(t+1,\vec x))\gamma_0
(D_W(m)^{-1})^{jk}_{(t+1,\vec x),0}\right.\\
&\hspace{47mm}\left.
-\gamma(F^j(t-1,\vec x))\gamma_0
(D_W(m)^{-1})^{jk}_{(t-1,\vec x),0}
\right]\gamma(F^k(0))^\dagger.
\end{aligned}
\tag{4}
\]

Here `t=N/3`, and `0` is the original probe site. Each displayed
quantity is the original four-by-four matrix on the free spinor
positions; no spinor component, clover plane, clover leaf or thermal
orientation is selected or removed. Applying the original
`ell_1(G)=tr(C G)` and `ell_2(G)=tr(C gamma_0 G)` to the full
matrix, after multiplying its displayed right side by `C^{-1}`,
gives the original conditional readouts. The physical readouts are
their complete gauge integrals with the original oriented Pfaffian.

## 3. The complete integrated derivative

In this section `Tr` means the trace over all original sites, colors
and four spinor positions. It is not the four-spinor trace in `ell_i`.
For `m>0` all original Wilson matrices are invertible and

\[
\partial_m\frac{\operatorname{Pf}(CD_W(m))}
                       {\operatorname{Pf}(C)}
=\frac{\operatorname{Pf}(CD_W(m))}
       {\operatorname{Pf}(C)}\frac12\operatorname{Tr}D_W(m)^{-1},
\qquad
\partial_m D_W(m)^{-1}=-D_W(m)^{-2}.
\tag{5}
\]

Consequently the original unnormalized current response is exactly

\[
\boxed{\begin{aligned}
\partial_m\hat c_i
={}&\int dU\,e^{-S_W/g^2}
\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}\\
&\ \cdot\ell_i\!\left(
\sum_{\vec x,j,k}\gamma(F^j(t,\vec x))
\left[
\frac12\operatorname{Tr}D_W(m)^{-1}
                  (D_W(m)^{-1})^{jk}_{(t,\vec x),0}
-(D_W(m)^{-2})^{jk}_{(t,\vec x),0}
\right]\gamma(F^k(0))^\dagger C^{-1}
\right).
\end{aligned}}
\tag{6}
\]

The full electric-current response, at precisely the same original
cut, is

\[
\boxed{\begin{aligned}
\partial_m\hat\tau_i
={}&\int dU\,e^{-S_W/g^2}
\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}\\
&\ \cdot\ell_i\!\left(
\frac12\sum_{\vec x,j,k}\sum_{\mu=1}^3
\left\{
\gamma_\mu F^j_{0\mu}(t+1,\vec x)
\left[
\frac12\operatorname{Tr}D_W(m)^{-1}
                  (D_W(m)^{-1})^{jk}_{(t+1,\vec x),0}
-(D_W(m)^{-2})^{jk}_{(t+1,\vec x),0}
\right]\right.\\
&\hspace{28mm}\left.
-\gamma_\mu F^j_{0\mu}(t-1,\vec x)
\left[
\frac12\operatorname{Tr}D_W(m)^{-1}
                  (D_W(m)^{-1})^{jk}_{(t-1,\vec x),0}
-(D_W(m)^{-2})^{jk}_{(t-1,\vec x),0}
\right]\right\}
\gamma(F^k(0))^\dagger C^{-1}
\right).
\end{aligned}}
\tag{7}
\]

The derivative of `hat s_i` is obtained without omitting a term by
replacing, in each of the two displayed time-slice rows in (7),
`sum_mu gamma_mu F^j_{0mu}` by the complete row
`gamma(F^j) gamma_0` in (4). No replacement is made in the probe.

The normalized derivatives include the full vacuum normalization:

\[
\begin{aligned}
\partial_m c_i&=\frac{\partial_m\hat c_i}{Z_N}
                         -c_i\frac{\partial_mZ_N}{Z_N},\\
\partial_m\tau_i&=\frac{\partial_m\hat\tau_i}{Z_N}
                         -\tau_i\frac{\partial_mZ_N}{Z_N},\\
\frac{\partial_mZ_N}{Z_N}
&=\frac1{Z_N}\int dU\,e^{-S_W/g^2}
\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}
\frac12\operatorname{Tr}D_W(m)^{-1}.
\end{aligned}
\tag{8}
\]

The complete square of the propagator in (6)--(7) means

\[
(D_W(m)^{-2})^{jk}_{x0}
=\sum_{z,l}(D_W(m)^{-1})^{jl}_{xz}
                 (D_W(m)^{-1})^{lk}_{z0}.
\tag{9}
\]

The full four-spinor multiplication is retained. The sum includes
the source sites, the probe site, and every other original site;
it is not a separated-insertion restriction.

For `m>0`, (6)--(8) decompose the normalized derivative into the
conditional propagator derivative and the connected response of the
full Pfaffian mass score. The latter is the score-weighted source
integral in (6) or (7), minus the last term of (8). Even a sign for
the conditional propagator derivative would not determine the
connected term.

## 4. The actual signed law and kernel strata

For each complete fixed gauge field, a Pfaffian times the conditional
two-gluino contraction is a polynomial minor of the original
antisymmetric Majorana matrix. Its derivative is another polynomial.
Thus the *combined* expression

\[
\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}
\left[
\frac12\operatorname{Tr}D_W(m)^{-1}
                    (D_W(m)^{-1})^{jk}_{xy}
-(D_W(m)^{-2})^{jk}_{xy}
\right]
\tag{10}
\]

has the unique polynomial continuation obtained by differentiating
that complete minor. This observation specifies its value on every
kernel stratum. One cannot declare the two terms of (10) separately
integrable merely because their sum has that continuation.

For every real mass before normalization, and throughout the original
cap after division by the known positive `Z_N`, the globally valid
statement is exactly

\[
\begin{aligned}
\partial_m\hat c_i&=-\hat c_i^\Sigma,&
\partial_m\hat\tau_i&=-\hat\tau_i^\Sigma,&
\partial_m\hat s_i&=-\hat s_i^\Sigma,&
\partial_m\hat b_i&=-\hat b_i^\Sigma,\\
\partial_m\langle\Phi_t\chi(0)^T\rangle_m
&=-\langle\Phi_t\chi(0)^T\Sigma\rangle_m
+\langle\Phi_t\chi(0)^T\rangle_m\langle\Sigma\rangle_m.
\end{aligned}
\tag{11}
\]

The original `B_0` in (3) therefore retains every four- and six-gluino
minor in `hat b_i^Sigma`. At negative mass the original oriented
Pfaffian may have either sign. Replacing it with its absolute value
would change (6)--(11) and would not be a response theorem for the
required physical law.

## 5. Exact derivative of the original scalar mass

At any regular mass the original two readouts obey

\[
\hat s_i+A\hat\tau_i+\mathfrak m\hat c_i=0,
\qquad
\hat\delta=\hat c_1\hat\tau_2-\hat c_2\hat\tau_1\ne0.
\tag{12}
\]

Differentiate (12), use (11), multiply its first equation by
`hat tau_2` and its second by `hat tau_1`, and subtract. The complete
scalar response becomes

\[
\boxed{
\partial_m\mathfrak m
=\frac{
(\hat s_1^\Sigma+A\hat\tau_1^\Sigma+
                       \mathfrak m\hat c_1^\Sigma)\hat\tau_2
-(\hat s_2^\Sigma+A\hat\tau_2^\Sigma+
                       \mathfrak m\hat c_2^\Sigma)\hat\tau_1}
{\hat\delta}.}
\tag{13}
\]

All common vacuum normalization terms cancel in (13). This is not a
cancellation of the conditional gauge score: its source-weighted
contribution remains in each complete mass insertion in (11).

Differentiating the original integrated Ward identity, including its
explicit bare mass, gives the exact additional identity

\[
\boxed{\hat s_i^\Sigma+\hat b_i^\Sigma
                         +m\hat c_i^\Sigma=\hat c_i.}
\tag{14}
\]

The right side is the explicit bare-mass derivative term. It is not
a contact between the separated source and probe. Omitting it would
be an error. Substitution
of (14) into (13), with the original `hat mu=mathfrak m-m`, yields

\[
\boxed{\begin{aligned}
\partial_m\mathfrak m
=1+\frac{
(-\hat b_1^\Sigma+A\hat\tau_1^\Sigma+
                       \hat\mu\hat c_1^\Sigma)\hat\tau_2
-(-\hat b_2^\Sigma+A\hat\tau_2^\Sigma+
                       \hat\mu\hat c_2^\Sigma)\hat\tau_1}
{\hat\delta}.
\end{aligned}}
\tag{15}
\]

Using `hat b_i=A hat tau_i+hat mu hat c_i` shows directly that (15)
is exactly the inherited original-condition equation (3.3).
Equation (13) can use the linear complete currents and four-gluino
mass insertions; it has not discarded the original cubic source,
whose contribution is encoded by the exact identity (14).

Neither (13) nor (15) has a fixed sign supplied by current-kernel
coercivity. Both numerator factors are the complete *integrated*
readouts. Their product is not a product on one common gauge history.

## 6. Exact scope of the conditional sign tests

The actual original-field examples with both signs of the conditional
current-kernel derivative refute the proposed pointwise operator
monotonicity. The separate original-field examples with both signs of
the conditional separated-current response refute a pointwise scalar
monotonicity at that cut. Neither conclusion implies either sign of
(6)--(8), fixes the sign of (13), or prohibits an integrated
monotonicity theorem obtained by additional analysis of the complete
physical integral.

The complete current contact lower bound also does not provide a
lower bound for the original separated determinant. The inherited
positive full transfer does not supply a relative logarithmic
derivative of `c_2(N/3)` from an absolute insertion budget. At the
original cut the signed source-weighted score, the full propagated
mass insertion, and the electric-current mixed readouts in (7) are
the terms still requiring control.

This calculation supplies no negative or positive endpoint sign and
no sequence satisfying

\[
g_N^2=\frac{K_0}{\log N},\qquad
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N)\longrightarrow0.
\tag{16}
\]

It is an expansion and cross-check of the inherited complete
response, not a new accepted B08.3 theorem. The reviewed assessment
remains `1011/25=40.44`; no scoring file is changed.

## Immutable dependencies

All dependencies refer to the input commit stated above.

1. `n1/research/stage30_20261124/wilson/ward/current_and_ward.md`:
   original full sources, Wilson matrix, four-leaf curvature and
   complete cubic Ward defect.
2. `n1/research/cliff40_20261126/15/b08_actual_tuning_20261128/tuning/sources/original_condition.md`,
   sections 1--3: original cut, original scalar readouts and full
   polynomial mass response.
3. `n1/research/cliff40_20261126/15/b08_ordered_current_20261129/physical/full_spacetime_current_coercivity.md`,
   equations (8)--(12): oriented Pfaffian and complete Clifford
   contraction sign.
4. `n1/research/cliff40_20261126/15/b08_ordered_current_20261129/thermal/inputs/polynomial_full_current_response.md`,
   section 5: complete canonical mass insertions, including the
   coincident source derivatives.
