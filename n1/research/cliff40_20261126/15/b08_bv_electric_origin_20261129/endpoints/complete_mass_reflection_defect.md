# The complete Wilson insertion in the original mass reflection

29 November 2026 UTC. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/signed_acceptance`.
Input: PR #231, `a00e789ab1062eeca85dc33fa8f1c42cccb71fce`.

This is an exact source calculation and an endpoint-search limitation.
It evaluates neither physical endpoint. It proves no sign of the
original numerator, no determinant exclusion and no admissible tuned
family. The reviewed score remains `1011/25 = 40.44`.

## 1. Original fields and full finite change of variables

Retain the original domain

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta_N=4\log N.
\tag{1}
\]

The original decomposition [current_and_ward.md](inputs/current_and_ward.md),
equation (9), is `D_W(m)=K+W+m`. Here `K` is the complete central
Clifford difference and `W` is the complete Wilson difference, with
every original forward and backward transport and the temporal seam.
Use the original four-spinor chirality matrix
`gamma_5=gamma_0 gamma_1 gamma_2 gamma_3`. The Clifford and charge
identities give

\[
\gamma_5^2=I_4,\qquad
\gamma_5^TC=C\gamma_5,\qquad
\gamma_5K\gamma_5=-K,\qquad
\gamma_5W\gamma_5=W,\qquad
\det(i\gamma_5)=1.
\tag{2}
\]

Apply `lambda -> i gamma_5 lambda` at every original site and color.
The full oriented Berezin Jacobian is
`det(i gamma_5)^(3N^4)=1`. The transformation is constant in space and
time, so the antiperiodic temporal condition and both thermal
orientations are unchanged. It is a finite polynomial substitution;
no background Dirac inverse is introduced. Directly,

\[
(i\gamma_5)^TC D_W(m)(i\gamma_5)=C(K-W-m),
\tag{3}
\]

\[
\boxed{
\exp\!\left[-\tfrac12\lambda^TC(K-W-m)\lambda\right]
=\exp[-S_f(-m)]\exp(\lambda^TCW\lambda).}
\tag{4}
\]

The second factor in (4) is the complete Grassmann polynomial

\[
\exp(\lambda^TCW\lambda)
=\sum_{k=0}^{6N^4}\frac{(\lambda^TCW\lambda)^k}{k!}.
\tag{5}
\]

For a two-gluino original source the terms with `k=6N^4` vanish
identically; every term from `k=0` through `6N^4-1` remains. There is
no small-Wilson-term approximation in (4) or (5). The transformed
quadratic form is only a way to evaluate the displayed insertion in
the original law at `-m`; it is not an alternative regulator or a new
allowed mass prescription. All equations hold on singular Pfaffian
strata as polynomial identities.

## 2. Every original source and readout sign

The original source matrices give, with the output spinor retained,

\[
\chi(i\gamma_5\lambda)=i\gamma_5\chi(\lambda),\qquad
S_0(i\gamma_5\lambda)=-i\gamma_5S_0(\lambda),\qquad
T_0(i\gamma_5\lambda)=-i\gamma_5T_0(\lambda).
\tag{6}
\]

Every electric and magnetic clover leaf is unchanged. These relations
hold separately for each of the six curvature planes and for the
complete sums, including both electric half-clovers. They commute
with the exact centered time difference and the full spatial sum.
The two original readouts satisfy

\[
\gamma_5^TC\gamma_5=C,\qquad
\gamma_5^TC\gamma_0\gamma_5=-C\gamma_0.
\tag{7}
\]

Hats in the following table mean exactly the original unnormalized
gauge and Berezin integral of the displayed complete source. The mass
argument applies to that integral; the insertion in the source does
not change the meaning of a hat.

| Original readout at `m` | Complete original integral at `-m` |
|---|---|
| `widehat c_1(m)` | `- widehat{ell_1(chi_t chi(0)^T) exp(lambda^T C W lambda)}(-m)` |
| `widehat c_2(m)` | `+ widehat{ell_2(chi_t chi(0)^T) exp(lambda^T C W lambda)}(-m)` |
| `widehat s_1(m)` | `+ widehat{ell_1((partial_0^c S_0)_t chi(0)^T) exp(lambda^T C W lambda)}(-m)` |
| `widehat s_2(m)` | `- widehat{ell_2((partial_0^c S_0)_t chi(0)^T) exp(lambda^T C W lambda)}(-m)` |
| `widehat tau_1(m)` | `+ widehat{ell_1((partial_0^c T_0)_t chi(0)^T) exp(lambda^T C W lambda)}(-m)` |
| `widehat tau_2(m)` | `- widehat{ell_2((partial_0^c T_0)_t chi(0)^T) exp(lambda^T C W lambda)}(-m)` |

For example, the full `chi` two-source matrix acquires
`-gamma_5 (...) gamma_5^T`; the `S_0` and `T_0` matrices acquire
`+gamma_5 (...) gamma_5^T`. Equation (7) then gives all six signs in
the table. No spinor position or curvature plane is omitted.

Consequently the exact original numerator is

\[
\begin{aligned}
P(m)={}&-
\widehat{\ell_2((\partial_0^cS_0)_t\chi(0)^T)
 e^{\lambda^TCW\lambda}}(-m)
\widehat{\ell_1((\partial_0^cT_0)_t\chi(0)^T)
 e^{\lambda^TCW\lambda}}(-m)\\
&+
\widehat{\ell_1((\partial_0^cS_0)_t\chi(0)^T)
 e^{\lambda^TCW\lambda}}(-m)
\widehat{\ell_2((\partial_0^cT_0)_t\chi(0)^T)
 e^{\lambda^TCW\lambda}}(-m),
\end{aligned}
\tag{8}
\]

and the exact determinant is

\[
\begin{aligned}
\widehat\delta(m)={}&
\widehat{\ell_1(\chi_t\chi(0)^T)
 e^{\lambda^TCW\lambda}}(-m)
\widehat{\ell_2((\partial_0^cT_0)_t\chi(0)^T)
 e^{\lambda^TCW\lambda}}(-m)\\
&-
\widehat{\ell_2(\chi_t\chi(0)^T)
 e^{\lambda^TCW\lambda}}(-m)
\widehat{\ell_1((\partial_0^cT_0)_t\chi(0)^T)
 e^{\lambda^TCW\lambda}}(-m).
\end{aligned}
\tag{9}
\]

Each product in (8) and (9) has two independently integrated
histories. On expanding (5), each product has both full sums
`0 <= k,l <= 6N^4-1`, with coefficient `1/(k! l!)`. Replacing this
by one history, one insertion or the term `k=l=0` is not (8) or (9).

The vacuum transformation also gives

\[
\widehat{e^{\lambda^TCW\lambda}}(-m)=Z_N(m),\qquad
\left\langle e^{\lambda^TCW\lambda}\right\rangle_{-m}
=\frac{Z_N(m)}{Z_N(-m)}>0.
\tag{10}
\]

This source-free equality supplies none of the six inserted-source
signs in (8) and (9). Division by the actual positive partitions
preserves the displayed signs; division of (8) by (9) cancels the
common normalization powers exactly. The original actual-current
normalization remains `Z_N(m)c_2(m)` from the second table row.

## 3. The Wilson insertion has its full Ward contact

The original odd derivation and its order convention are equations
(15), (17), (20) and (21) of the pinned current source. Their full
graded product gives

\[
\begin{aligned}
Q_\xi(\lambda^TCW\lambda)
={}&2(Q_\xi\lambda)^TCW\lambda
      -\lambda^TC(Q_\xi W)\lambda\\
={}&\frac2g\sum_x\xi_x^TC\gamma(F_x^a)(W\lambda)^a_x
 +\sum_{e,a}v_e^a\lambda^TC(X_{e,a}W)\lambda\\
={}&\frac2g\sum_x\xi_x^TC\gamma(F_x^a)(W\lambda)^a_x\\
&+\frac g2\sum_{x,\mu,a}\xi_x^TC\gamma_\mu\lambda_x^a
\left[\lambda^TC\left(
X_{(x,\mu),a}W+
(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b}W\right)\lambda\right].
\end{aligned}
\tag{11}
\]

The sign in the second line is positive because the odd `v_e^a`
moves to the left across the first gluino. The last line retains
both endpoint terms and the full adjoint transport. Each `X W`
differentiates the complete forward and backward Wilson shifts,
including their seam signs. The cubic term in (11) is not removed
by a coincident Fierz identity.

For the original local ghost on slice `t`, the probe `chi(0)` is
separated, but the insertion in (5) is not. With the original mass
equal to `-m`, the exact Ward statement is

\[
\begin{aligned}
&\sum_x\xi_x^TC\,
\widehat{[\sum_\mu\partial_\mu^cS_\mu+B_0-m\chi](x)
 e^{\lambda^TCW\lambda}\chi(0)^T}(-m)\\
&\hspace{35pt}=
g\,\widehat{e^{\lambda^TCW\lambda}
 Q_\xi(\lambda^TCW\lambda)\chi(0)^T}(-m).
\end{aligned}
\tag{12}
\]

The independent probe contact is exactly zero by the original
separation argument; the right side of (12) remains. The left side
contains the complete original `B_0`, including its cubic gluino
part. Equation (11) specifies the additional linear and cubic
insertion contacts, rather than dropping either one.

No inverse is used in (11) or (12). In particular, all four-gluino
and higher Pfaffian minors generated by (5) remain at kernel points.
All gauge weights in this calculation are unchanged. The field
substitution therefore also commutes with an exact finite character
expansion. It does not alter either original electric character
boundary term. Applying a Ward identity under a finite character
weight still requires both such boundary terms, in addition to
(11); the unweighted Haar error cancellation cannot remove them.

## 4. Endpoint and small-ratio scope

At `m=1/2592`, (8) compares the original positive endpoint with
the complete Wilson-inserted source at the negative endpoint.
It does not compare `P(1/2592)` with `-P(-1/2592)`. The latter
would require an additional equality or a certified signed bound
for the full insertion products. Neither is supplied here.

The first obstruction is already (3): the original fixed Wilson
term does not stay fixed under an axial mass reflection. Keeping
it fixed gives (4), not an oddness assertion for `P`. Spatial
or temporal reflections preserve the scalar mass and therefore
do not repair this endpoint comparison. The two endpoint values
remain complete original compact integrals at the same prescribed
coupling. No assertion that either is nonzero is made.

The inherited numerator calibration proves its nonzero highest
coefficient and that of its quotient-response polynomial. It
explicitly does not give their signs in this cap. The inherited
common-zero theorem remains

\[
P=\widehat\delta=0
\quad\Longleftrightarrow\quad
\widehat\tau_1=\widehat\tau_2=0.
\tag{13}
\]

Equation (8) neither excludes this set nor constructs the original
regular sequence satisfying

\[
\widehat\delta_N(m_N)\ne0,\qquad
|m_N|\le1/2592,\qquad
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|\longrightarrow0.
\tag{14}
\]

This calculation makes the attempted mass-reflection step complete;
it does not add a generic interval acceptance condition. The actual
same-mass electric centers and their complete signed contractions
remain necessary for the route under investigation. The fixed-period
weighted remainder bound supplies no endpoint sign or normalized
current margin here.

## 5. Verification and attribution boundary

`verify_complete_mass_reflection.py` checks the complete four-spinor
Clifford and charge equations, every original forward and backward
hopping spin coefficient, all six curvature planes in (6), both
readouts and the numerator/determinant signs. A separate exact
Grassmann check verifies the graded factor two, the insertion
derivative and the mass-inserted degree signs on every monomial of
its algebraic fixture. The fixture checks universal algebra only;
it is not a Wilson lattice integral or a physical endpoint value.

The analytic substitution applies to the full original lattice;
the finite verifier does not execute its exponentially large
Pfaffian or gauge contractions. The four original source copies
are fetched from PR #231 and verified by their Git blob hashes.
No theorem of endpoint existence, physical monotonicity, current
normalization or numerator nonvanishing is claimed. A distinct
reviewer must review this authored calculation; its author does
not independently certify it in acceptance.
