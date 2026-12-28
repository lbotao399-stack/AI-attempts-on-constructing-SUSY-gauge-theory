# The full Ward defect does not acquire two clover factors by algebraic cancellation

Human operator: Li Botao. Calculation: ChatGPT, GPT-6 Astra Pro,
`/root/history_exchange`. `/root` proposed testing complete Ward
cancellation before taking norms and the small-action specialization
below. `/root/acceptance_audit` independently checked the four
ordered leaves and the original force normalization and sign.
These are internal AI contributions. Issue149, task `cliff40-15`,
Wilson–Majorana B08.3, PR239 continuation; exact input
`baf072ab38acceeb214ef348394e2009379d7f3e`.

The [full tilted-current calculation](complete_tilted_coercivity_and_clover_contacts.md)
retains transported-curvature and Clifford commutators. This note
tests the proposed next step: whether the complete `B_0` cancels
all of their linear curvature/force terms pointwise and leaves
two factors of the original clover. The following exact original
source calculation excludes that particular factorization.
It does not exclude an integrated Ward cancellation or prove a
sign for an original two-history numerator.

## 1. An original compact field with every full clover zero

Take any even admitted `N`, so `6` divides `N` and `N>=36`, and
keep the original `g_N^2=1/log N`, `beta_N=4 log N`. Use the
original generators `T_j=-i sigma_j/2`. On the original gauge
configuration space choose

\[
U_{x,1}=\exp\!\left[(-1)^{x_0}\frac{g_N^2}{N^4}T_3\right],
\qquad U_{x,0}=U_{x,2}=U_{x,3}=I_2.
\tag{1}
\]

This is a value of the original links, not a restriction of the
physical measure. Every gluino color and all four spinor outputs
remain. Even `N` makes (1) exactly periodic, including the original
temporal wrap. The gluino retains its antiperiodic continuation.

The four prescribed `01` clover leaves, in their original order,
are exactly

\[
\begin{aligned}
&\exp\!\left[-2(-1)^{x_0}\frac{g_N^2}{N^4}T_3\right],\qquad
 \exp\!\left[+2(-1)^{x_0}\frac{g_N^2}{N^4}T_3\right],\\
&\exp\!\left[+2(-1)^{x_0}\frac{g_N^2}{N^4}T_3\right],\qquad
 \exp\!\left[-2(-1)^{x_0}\frac{g_N^2}{N^4}T_3\right].
\end{aligned}
\tag{2}
\]

They cancel in `sum_p(U_p-U_p^{-1})/8`. Every leaf in each of
the other five planes is `I_2`, because the direction-one link
is constant in all three spatial directions. Hence, at every
site including both sides of the wrap,

\[
F_{01}=F_{02}=F_{03}=F_{12}=F_{13}=F_{23}=0,
\qquad \chi^E=\chi^B=\chi=0,\qquad S_\mu=0.
\tag{3}
\]

All four leaves of all six planes have been evaluated. No source
term was deleted to obtain (3).

## 2. Differentiate the entire original Wilson action

The action is exactly `S_W=2 sum_p(2-tr_2 U_p)`, with Boltzmann
weight `exp(-S_W/g_N^2)`. The original left link derivative
`X_(x,mu),j` inserts `T_j U_(x,mu)` on a positive occurrence and
`-U_(x,mu)^{-1}T_j` on a negative occurrence. Each link belongs
to six action plaquettes.

For the direction-one color-three derivative, its two temporal
plaquettes each give
`2(-1)^{x_0} sin(g_N^2/N^4)` to `X S_W`. The four spatial
plaquettes give zero. The other color derivatives give zero
by the original generator trace. Thus differentiating the whole
action, rather than just one chosen leaf, gives

\[
\begin{aligned}
X_{(x,1),3}S_W
 &=4(-1)^{x_0}\sin\!\left(\frac{g_N^2}{N^4}\right),\\
X_{(x,\mu),j}S_W&=0
 \quad\text{if }(\mu,j)\ne(1,3).
\end{aligned}
\tag{4}
\]

The direction-zero force cancels between its two opposite
direction-one neighbors; the remaining directions have identity
plaquettes. This accounts for every original action derivative.

The [original endpoint force][source], equation (7), is

\[
E_\nu^j(x)=-\frac12\left[
X_{(x,\nu),j}S_W+
(\operatorname{Ad}U_{x-\nu,\nu}^{-1})^{jk}
X_{(x-\nu,\nu),k}S_W\right].
\tag{5}
\]

The force at `x-1` is the same as at `x`, and its inverse
adjoint link fixes color three. Therefore

\[
\boxed{
E_1^3(x)=-4(-1)^{x_0}\sin\!\left(\frac{g_N^2}{N^4}\right),
\qquad E_\nu^j(x)=0\ \text{if }(\nu,j)\ne(1,3).}
\tag{6}
\]

There is no additional `beta_N` in (6): it differentiates `S_W`,
as prescribed in the source theorem. Its coupling factors enter
the full action variation exactly as in that theorem's (18)–(20).

## 3. Retain the complete Wilson, product, force and cubic terms

The original mass-independent defect is `B_0=B-m chi`, with
`B` exactly [the source theorem][source], equation (19). Since
the clovers vanish at every site, their covariant differences
vanish as well. The original product and Bianchi terms are
zero, and the force defect is

\[
R_{\rm product}=R_{\rm Bianchi}=0,\qquad
R_{\rm force}=\gamma_1E_1^3\lambda^3,
\qquad \sum_j\gamma(F^j)(W\lambda)^j=0.
\tag{7}
\]

Substitution into the entire original formula gives

\[
\boxed{\begin{aligned}
B_0(x)={}&4(-1)^{x_0}\sin\!\left(\frac{g_N^2}{N^4}\right)
                       \gamma_1\lambda_x^3\\
&+\frac{g_N^2}{4}\sum_{\mu,j}\gamma_\mu\lambda_x^j
\left[\lambda^TC\left(
 X_{(x,\mu),j}D_W+
 (\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}
 X_{(x-\mu,\mu),k}D_W\right)\lambda\right].
\end{aligned}}
\tag{8}
\]

The output is the entire four-spinor. Both hopping orientations,
all four directions, all three colors, both endpoint variations,
the charge-conjugation matrix and every antiperiodic seam sign
remain in the cubic term. That term has not been set to zero.

The sine in the first line is nonzero for every admitted `N`,
since `0<g_N^2/N^4<1`. An original Grassmann polynomial of degree
three cannot cancel its nonzero coefficient of degree one.
Consequently the full `B_0` is not a polynomial in which every
term contains two original clover factors: such a polynomial
would vanish on (1), contrary to (8). In fact this witness rules
out a factorization requiring even one clover factor in every
term. It does not rule out expressions retaining the actual
plaquette force or other physical finite differences.

This conclusion is before the Berezin and gauge integrations.
Those integrations can relate terms of different Grassmann
degree through the full Pfaffian contractions and source
contacts. Equation (8) supplies no lower bound, no dominance
claim and no sign for that integrated cancellation. Both
independent histories in the original numerator remain.

## 4. The obstruction persists at vanishing original gauge-action cost

There are exactly `N^4` nonidentity action plaquettes in (1),
all in plane `01`, each with trace
`2 cos(g_N^2/N^4)`. Thus the full original action cost is

\[
\begin{aligned}
\frac{S_W}{g_N^2}
&=\beta_NN^4\left[1-\cos\!\left(\frac{g_N^2}{N^4}\right)\right]\\
&\le\frac{\beta_NN^4}{2}\left(\frac{g_N^2}{N^4}\right)^2
=\frac{2g_N^2}{N^4}
=\frac{2}{N^4\log N}\longrightarrow0.
\end{aligned}
\tag{9}
\]

The inequality follows from `1-cos u=2 sin^2(u/2)<=u^2/2`.
Every nonidentity plaquette also satisfies the exact norm bound

\[
\|U_p-I_2\|
=2\sin\!\left(\frac{g_N^2}{2N^4}\right)
\le\frac1{N^4\log N}\longrightarrow0.
\tag{10}
\]

Therefore the pointwise obstruction is present inside every
fixed small-plaquette condition at sufficiently large even
admitted cutoff. This fact still assigns no positive measure
or weight to the displayed family and does not compare its
contribution with the actual `N^3 Z_N c_2(t)` norm. No
restriction to this family is made in the original integral.

## 5. Exact full-source check

Run from the repository root:

```sh
python -I -B n1/research/cliff40_20261126/15/b08_bv_physical_margin_20261201/signed/verify_complete_ward_clover_cancellation.py
```

The checker uses the exact rational specialization
`U_(x,1)=(3 I_2-4 i(-1)^x0 sigma_3)/5` of the same alternating
family on the original admitted `N=36` torus. It checks every
direction and color and every original leaf at both time
parities and both ends of the temporal seam. The original
force is then exactly `E_1^3=-96(-1)^x0/25`.

It differentiates all six action plaquettes for each link,
using both original inverse-link derivative rules. It also
constructs the full original cubic Grassmann polynomial from
both differentiated Wilson hopping terms, all endpoint
transports and all spinor outputs. Each of its four output
polynomials has exactly `329` nonzero degree-three monomials
at each checked representative, after the common factor
`g_N^2/4`. These entire polynomials are retained in the
calculation. Their degree-three coefficients cannot cancel
the nonzero full-spinor degree-one coefficient
`96(-1)^x0 gamma_1 lambda^3/25`.

The two exact groups pass. This checks the field and source
algebra on the actual admitted torus; it is not an evaluation
of the interacting Haar integral, an estimate of the
relative long-current error or a signed endpoint proof.

[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/baf072ab38acceeb214ef348394e2009379d7f3e/n1/research/cliff40_20261126/15/b08_bv_exact_center_20261129/haar/inputs/current_and_ward.md
