# Every original Haar derivative lies in the complete source Ward algebra

28 November 2026 UTC. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/ward_supplier_4045`. Task `cliff40-15`,
Issue 149, original Wilson–Majorana B08.3. Exact input commit
`f3692cd2fc578b86139bd51bf7a3cdeee04b4c5c`, tree
`7d5642d4f53426088881047563419bd075415484`.

**Result.** The original odd supersymmetry variation, the complete left
Berezin derivatives and their graded commutators generate every original
one-link Haar derivative. The construction uses words of length at most
four in those original odd derivations. Conjugating by the complete
original action gives the corresponding identity with every force,
point-split cubic term, source contact and normalization derivative
retained. Consequently every polynomial correction in the existing
unrestricted Haar-certificate theorem has an explicit realization by
the complete source Ward algebra.

This is a constructive identity about the original model's correction
class. It does not construct a nonnegative correction of the actual
Ward numerator or residual. The complete physical sign, admissible
mass and simultaneous running-coupling theorem remain unproved.
The accepted score remains `2021/50`; no new credit is requested.

## 1. Full original operators and the exact endpoint identity

Use the original `Q_xi`, `X_(x,mu),a`, `C`, `gamma_mu`, `lambda`,
`T_a=-i sigma_a/2`, canonical Berezin orientation, action and all
original sources of `current_and_ward.md`, equations (1)–(2), (15)–(22).
Retain `3|N`, `N>=36`, `t=N/3`, `|m|<=1/2592`, and the same fixed
allowed `K_0` when `g_N^2=K_0/log N` is prescribed. The identities
below do not establish that the user-selected `K_0=1` is allowed.

The anticommutator of two odd derivations means their sum in the two
orders; the commutator of even derivations means their difference in
the two orders. All fermion derivatives below are **left** derivatives.
The source's spinor labels `alpha,beta` run through all four positions.
For each original site, direction and color, the exact identity is

\[
\boxed{\begin{aligned}
&\frac1{2g}\sum_{\alpha,\beta}
(\gamma_\mu C^{-1})_{\alpha\beta}
\left\{\frac{\partial^L}{\partial\lambda^a_{x,\beta}},
Q_{e_\alpha\mathbf1_{y=x}}\right\}\\
&\qquad=
X_{(x,\mu),a}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b}.
\end{aligned}}
\tag{1}
\]

Both sides act on the full algebra of the original gauge coordinates
and Majorana coordinates. In particular the right side acts on
gauge-dependent source rows, clovers and transported factors; it is
not an identity restricted to the gauge action.

To verify (1), the original variation on an outgoing link gives

\[
\left\{\frac{\partial^L}{\partial\lambda^a_{x,\beta}},
Q_{e_\alpha\mathbf1_{y=x}}\right\}U_{x\nu}
=\frac g2(C\gamma_\nu)_{\beta\alpha}T_aU_{x\nu}.
\tag{2}
\]

On the incoming link it gives

\[
\begin{aligned}
\left\{\frac{\partial^L}{\partial\lambda^a_{x,\beta}},
Q_{e_\alpha\mathbf1_{y=x}}\right\}U_{x-\nu,\nu}
&=\frac g2(C\gamma_\nu)_{\beta\alpha}
(\operatorname{Ad}U_{x-\nu,\nu})^{ba}T_bU_{x-\nu,\nu}\\
&=\frac g2(C\gamma_\nu)_{\beta\alpha}U_{x-\nu,\nu}T_a.
\end{aligned}
\tag{3}
\]

It vanishes on all other original link generators. On every original
Majorana generator it is zero: `Q_xi lambda=-gamma(F)xi/g` is independent
of `lambda`, while differentiating a generator first gives a constant.
The anticommutator is an even derivation, so equality on these complete
generators proves equality on every finite source polynomial.

The complete spinor contraction is

\[
\sum_{\alpha,\beta}
(\gamma_\mu C^{-1})_{\alpha\beta}
(C\gamma_\nu)_{\beta\alpha}
=\operatorname{tr}_{\rm spin}(\gamma_\mu\gamma_\nu)
=4\delta_{\mu\nu}.
\tag{4}
\]

The factor `(1/(2g))(g/2)4=1` proves (1). No chosen spinor output
replaces this full contraction. The direction `mu` is the original
label of the link derivative being reconstructed; the complete
certificate still sums every original link and direction.

At a temporal seam the continued `lambda` and `xi` both change sign.
Their product in the link variation is periodic. Differentiating with
respect to the independent original Majorana coordinate therefore
leaves precisely the positive endpoint factors in (2)–(3). No periodic
fermion boundary condition has been substituted.

## 2. Color commutators separate the two original endpoints

The two links in (1) are distinct for the original periods. The
outgoing term is the derivative under left multiplication, whereas
the transported incoming term is exactly right multiplication, as
shown in (3). With the original convention
`[T_a,T_b]=epsilon_abc T_c`, the derivations therefore obey

\[
\begin{aligned}
[X_{(x,\mu),b},X_{(x,\mu),c}]
&=-\epsilon_{bca}X_{(x,\mu),a},\\
\big[
(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{bd}X_{(x-\mu,\mu),d},
(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ce}X_{(x-\mu,\mu),e}
\big]
&=\epsilon_{bca}
(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{af}
X_{(x-\mu,\mu),f}.
\end{aligned}
\tag{5}
\]

The opposite signs in (5) are essential. All derivatives of the
displayed adjoint transports in the second line are included; treating
those transports as constants would give the wrong sign. Derivatives
on the two different links commute.

The full original single-link derivation is consequently

\[
\boxed{\begin{aligned}
X_{(x,\mu),a}
={}&\frac12\left[
X_{(x,\mu),a}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b}\right]\\
&-\frac14\sum_{b,c}\epsilon_{abc}
\Big[
X_{(x,\mu),b}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{bd}
X_{(x-\mu,\mu),d},\\
&\hspace{37mm}
X_{(x,\mu),c}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ce}
X_{(x-\mu,\mu),e}
\Big].
\end{aligned}}
\tag{6}
\]

Indeed the commutator sum equals

\[
-2X_{(x,\mu),a}
+2(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b},
\tag{7}
\]

which gives (6) with the displayed coefficients. Substituting (1)
into each endpoint expression in (6) is the promised construction
using only the original odd supersymmetry derivations and original
left source derivatives. The first term has length two; each term
of the commutator has length four.

This is a global polynomial derivation identity. It requires neither
inverting an endpoint-average operator nor choosing a gauge field
where that operator is invertible. In particular central links and
every physical Majorana kernel stratum remain covered.

## 3. Conjugation by the full action keeps all contacts and cubic terms

For any displayed derivation, use ordinary conjugation by the even
original Boltzmann factor. For the two original odd derivations this
means the exact operators

\[
\begin{aligned}
e^{S_{\rm total}}
\frac{\partial^L}{\partial\lambda^a_{x,\beta}}
e^{-S_{\rm total}}
&=\frac{\partial^L}{\partial\lambda^a_{x,\beta}}
-\frac{\partial^L S_f}{\partial\lambda^a_{x,\beta}},\\
e^{S_{\rm total}}Q_\xi e^{-S_{\rm total}}
&=Q_\xi-Q_\xi S_{\rm total}.
\end{aligned}
\tag{8}
\]

The last terms multiply the polynomial on which the operator acts.
The full `Q_xi S_total` is exactly equation (18) of the original Ward
source, including its point-split cubic term. Its equivalent current
formula retains every Wilson, product, Bianchi and force remainder.

Even conjugation preserves every graded commutator. Equations
(1) and (6) therefore remain true after conjugating **each operator**
by the complete action. In particular their reconstructed output is
exactly

\[
\boxed{
e^{S_{\rm total}}X_{e,a}e^{-S_{\rm total}}
=X_{e,a}-\beta(X_{e,a}A)
-\frac12\lambda^TC(X_{e,a}D_W)\lambda,
\qquad A=S_W/4.}
\tag{9}
\]

Expanding the compositions in (8) differentiates their multiplication
terms too. Those are the required higher-source contacts. Equations
(8)–(9) do not hold if the complete cubic contribution is deleted.
The exponentials in this argument only express conjugation. After
cancellation every displayed operator has finite polynomial
coefficients on the original fields.

For any original finite source polynomial `O`, exact Berezin
integration gives the following full intertwining identity:

\[
\begin{aligned}
&\int d_C\lambda\,e^{-S_f}
\left[X_{e,a}-\beta(X_{e,a}A)
-\frac12\lambda^TC(X_{e,a}D_W)\lambda\right]\mathcal O\\
&\qquad=
\left[X_{e,a}-\beta(X_{e,a}A)\right]
\int d_C\lambda\,e^{-S_f}\mathcal O.
\end{aligned}
\tag{10}
\]

Differentiation of every gauge-dependent row of `O` is included in
the first term. Equation (10) is valid at zero Pfaffians: both sides
are complete finite Berezin polynomials, with no physical inverse.
It also holds with any other independent histories left as spectators.

The full product Haar/Berezin integral of (8) is zero by the original
measure-divergence theorem and the exact left Berezin integration
rule. Thus each finite word on the right side of conjugated (6)
integrates to zero: its outermost original weighted odd derivative
has zero integral. This explicitly derives the weighted Haar identity
from the complete source Ward identities, rather than assuming a
fermionic cancellation at a fixed gauge field.

## 4. Constructing any polynomial Haar correction with complete sources

Given an original polynomial vector coefficient `H_(j,e,a)`, choose
`O` homogeneous of top Majorana degree in every independent history,
with its complete canonical oriented Berezin integral exactly
`H_(j,e,a)`. The original source algebra permits this finite polynomial.
At the original period the degree in each history is `12N^4`; for
`N=36` it is exactly `20155392`. Every original Majorana coordinate
occurs in this auxiliary test. The derivation acts only on history
`j`; all other histories remain independent spectators with their
full integrals. The auxiliary source has total degree `40310784` for
two histories and `80621568` for four histories at that period.

The canonical top-degree Majorana form is invariant under the original
local gauge group. At each site its transformation has determinant
`det(I_4 tensor Ad(h_x))=(det Ad(h_x))^4=1`. The auxiliary test therefore
has exactly the gauge transformation of its coefficient `H_(j,e,a)`.
The complete coordinate source algebra permits such auxiliary labeled
tests for change-of-variables identities; it does not assert that a
colored test separately preserves the physical transfer Hilbert space.
For a gauge-invariant scalar correction `H`, its gradient coefficients
`X_(j,e,a)H` transform covariantly in the original based adjoint frame,
and the complete sum in (11) is gauge invariant. Thus invariant scalar
certificates use covariant auxiliary coefficients throughout. None of
these auxiliary tests replaces an original physical observable.

Every positive-degree term of `S_f` annihilates that top-degree test,
so its raw Berezin integral with `exp(-S_f)` is exactly the requested
`H_(j,e,a)`. Applying (10) and then the explicit weighted form of
(1), (6) gives exactly

\[
\sum_{j,e,a}\left[
X_{(j,e,a)}H_{(j,e,a)}
-\beta(X_{(j,e,a)}A_r)H_{(j,e,a)}
\right].
\tag{11}
\]

This auxiliary zero-integral insertion adds a correction; it does not
replace any source in the original physical numerator. There is no
division by the physical partition or a fieldwise Pfaffian. More
economical lower-degree source realizations can also be used whenever
their complete raw coefficient is the desired polynomial; no such
degree bound is asserted here.

For the original scalar correction use `H_(j,e,a)=X_(j,e,a)H`.
Equation (11) is then exactly `L_(beta,r)H`. In particular it includes
the already constructed individual-plaquette correction

\[
H=\sum_{j,p}\left[
1-\left(\frac{\operatorname{tr}_{\mathbf2}U_{j,p}}2\right)^2
\right],
\tag{12}
\]

with every cross-plaquette drift retained. Its previously proved
central-field value `36rN^4` is therefore reachable by the complete
supersymmetry/source algebra, even though the simpler action/source
ansatz did not reach it. This reachability statement, rather than the
already known value, is the consequence of (1)–(11).

The original two-history and four-history kernels stay respectively

\[
K_P(U_1,U_2),\qquad
(\eta/N)^2K_\delta(U_1,U_2)K_\delta(U_3,U_4)
-K_P(U_1,U_2)K_P(U_3,U_4).
\tag{13}
\]

All gauge and Majorana integrations in (13) remain independent. The
construction acts on one specified history at a time and cannot turn
the four-history product into a same-history square.

Together with the input finite-regulator Haar completeness theorem,
(1)–(11) show that there is no additional loss of correction space
from requiring a correction to come from the **complete** source Ward
algebra. They do not establish the sign premise of that theorem for
the actual kernels. The very high source degree in the explicit
general realization is also not a claimed practical certificate
search bound or a bound uniform in the regulator.

## 5. Parameter differentiation and an exact redundancy check

For the original `Sigma=partial_m S_f`, the full variation is

\[
\boxed{
Q_\xi\Sigma=\frac1g\sum_x\xi_x^TC\chi(x).}
\tag{14}
\]

This follows directly from `gamma(F)^T C=-C gamma(F)` and the original
`Q_xi lambda`. Inserting `Sigma^k chi(0)` in the separated Ward identity
therefore gives, with the original ordering,

\[
\begin{aligned}
\Big\langle\big[(\partial_0^cS_0)_t+B_{0,t}+m\chi_t\big]
\Sigma^k\chi(0)^T\Big\rangle
=k\big\langle\chi_t\Sigma^{k-1}\chi(0)^T\big\rangle.
\end{aligned}
\tag{15}
\]

Equation (15) is exactly the `k`th mass derivative of the original raw
Ward equation. The complete four-, six- and higher-Majorana minors
are retained, but this mass-source extension supplies no independent
sign information. It is recorded as a redundancy check, not a new
tuning theorem.

For the constructive operators, `partial_m(X S_total)=X Sigma=0`.
Their complete mass derivatives consequently agree with differentiating
every raw source by inserting `-Sigma`. At fixed original canonical
fields `partial_beta S_total=A`, so differentiating the reconstructed
operator (9) gives exactly multiplication by `-X A`.

In the unweighted expression (1), the factor `1/(2g)` has derivative
`1/(4g beta)`. Its derivative cancels the derivative `-1/(2 beta)`
of the gluino-linear gauge part of `Q_xi`; the gluino-shift part is
annihilated by the left Berezin derivative in (1). Thus no derivative
of the `g` normalization is suppressed.

For every original normalized amplitude, retain the original complete
quotient rule, for example

\[
\partial_m\frac{\widehat c_i}{Z_N}
=\frac{\partial_m\widehat c_i}{Z_N}
-\frac{\widehat c_i\,\partial_mZ_N}{Z_N^2}.
\tag{16}
\]

The same statement applies to `s_i,tau_i,b_i` and to the coupling
derivative. Raw polynomial identities never replace `Z_N` by the
positive gauge-only integral of the certificate theorem.

## 6. Scope, verification and the next actual estimate

The analytic proof is equality of derivations on the complete
generators, the exact original Clifford trace, the opposite left/right
Lie brackets, and even conjugation by the full original action.
The verifier separately checks these finite algebraic identities and
the displayed parameter factors. It does not evaluate the actual
`N=36` integral or verify a positive physical certificate.

The attempted electric/magnetic route still has its original density
and clover derivative terms: differentiating `F_kappa[chi^B]` differentiates
both `chi^B` and the complete local quadratic fermion exponential.
The latter is the cubic insertion in that source coefficient. The
exact source map is not multiplicative at coincident sources, so a
product of separately mapped linear fields cannot replace it. No
signed mixed-response inequality is inferred from this manipulation.

The next mathematical input remains a constructive nonnegative
correction of the actual two-history numerator or four-history
residual, or a direct integrated electric/magnetic estimate adequate
for the actual original quotient. The present result supplies an
explicit full-source realization of all polynomial Haar corrections
available to that search. B08.3, its paired signs and admissibility,
and the later trajectory statements remain open.

## Source provenance

`source_registry.json` records the six byte-exact input-tree sources,
their Git blobs and SHA-256 digests. The original Ward and condition
definitions, the input Haar completeness theorem, the preceding
actual-source correction, the full electric/magnetic theorem and
the complete coherent source map are the only imported ingredients.
This is an internal AI research contribution, awaiting a distinct
review. No external human refereeing or formal proof-system result
is claimed.
