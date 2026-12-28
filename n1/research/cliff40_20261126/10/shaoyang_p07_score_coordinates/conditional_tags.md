# Exact conditioning of the physical bond tags

Author: OpenAI ChatGPT GPT-6 Astra Pro, separate research agent
`/root/physical_scores`; operator: Shaoyang Guo. This is a bounded input to
P07, not an independent publication or a C15 acceptance claim.

## 1. Exact source and retained measure

The literal source is `YM/RG/Block.lean` at
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`,
Git blob `b5b53828c5fb3fe94e1a69a4b0a24625371290ad`.
Its definitions `SitesChoice`, `BondChoice`, `prediction`, `likelihood`,
and `noise`, rather than a new tag model, are used below. The source says

```
Choices := SitesChoice × BondChoice
likelihood(U,(r,t)) = product_x frameMass(U,r_x)
                   * product_b predictorMass(connector(U,r,b),t_b)
prediction(U,(r,t))_b = predict(connector(U,r,b),t_b)
noise(Q,V) = product_b z^(-1) exp(-c price(V_b Q_b^(-1)))
```

Here `c=beta*S.kernel.penalty`, `z=S.penaltyZ(beta)`, and the entire
incoming Wilson–Majorana body `rho_k(U) f_k(U)` is unchanged. Positivity
and finite positive normalization are the same hypotheses as PR #249,
head `2a303587ee6011021006905c0d2c222cb59a3f65`, on main input
`e071c72aa4c73ff5faa50a160e38365ca1f70cc9`. No signed body is absolutized.

Put `H=(U,r)` with **all** original site tags retained, and define

\[
 p_b(q\mid H)=\operatorname{predictorMass}
                  (\operatorname{connector}(U,r,b),q),\qquad
 n_b(q;H,V)=z^{-1}e^{-c\operatorname{price}(V_bP_b(H,q)^{-1})},
\]
\[
 k_b(H,V)=\sum_qp_b(q\mid H)n_b(q;H,V)>0,
 \qquad \pi_b(q\mid H,V)=\frac{p_b(q\mid H)n_b(q;H,V)}{k_b(H,V)}.
\]

The zero-mass tags stay zero-mass; no division by a tag mass is used.
`sum_q p_b=1` and positive noise imply the strict inequality. Thus

\[
 d\bar\mu_V(H)=\rho_k(U)f_k(U)\prod_x\operatorname{frameMass}(U,r_x)
                 \prod_b k_b(H,V)\,dU,
 \quad d\bar\nu_V=d\bar\mu_V/Z(V),
 \quad Z(V)=\rho_{k-1}(V),                                    \tag{T1}
\]
\[
 d\nu_V(H,t)=d\bar\nu_V(H)\prod_b\pi_b(t_b\mid H,V).          \tag{T2}
\]

Equations (T1)–(T2) are an exact disintegration of the actual tagged
posterior. The conditional bond tags are independent, while the retained
`U` and site tags are generally correlated. All compact and rough fields,
the physical Pfaffian body, thermal data and the **same** denominator
remain. This does not integrate or estimate the remaining gauge law.

Every conditional score mean below has the original fine prediction
footprint, its endpoint site tags and the coarse bond `V_b`. The
expectation under `bar nu` generally depends on all coarse bonds.

## 2. Collision bounds from the physical vector score

For a unit color direction `a`, let `s_b^a` be the actual score in
normalized-conditional source equation (7). Its linear dependence on `a`
defines a real three-vector `S_b` with

\[
 s_b^a=a\cdot S_b,\qquad \|S_b\|\le c.                       \tag{T3}
\]

Indeed in the inherited SU(2) metric, the source proves
`|s_b^a| <= c ||a||` for every `a`; taking the dual norm gives (T3).
Equivalently `S_b` is `c` times the imaginary quaternion part, up to the
unchanged trace-convention sign, of `V_b prediction_b^{-1}`.

Define, conditionally on `H`,

\[
 m_b^a=\mathbb E_\pi s_b^a,\quad
 \Sigma_b=\operatorname{Cov}_\pi(S_b),\quad
 C_b(a,d)=a^T\Sigma_b d,\quad
 T_b(a,d,e)=\operatorname{cum}_\pi(s_b^a,s_b^d,s_b^e).
\]

The full vector, not independent bounds on its three components, gives

\[
 0\preceq\Sigma_b\preceq c^2I,
 \quad \|\Sigma_b-\mathbb E_{\bar\nu}\Sigma_b\|\le c^2,
 \quad \|\Sigma_b-\tfrac12c^2I\|\le\tfrac12c^2.              \tag{T4}
\]

For any fixed unit colors, one complete matrix/source amplitude `F`
integrable under `bar nu`, and `M=E_bar nu ||F||`, this proves

\[
 \|\operatorname{Cov}_{\bar\nu}(F,C_b(a,d))\|\le c^2 M.      \tag{T5}
\]

The formula is `E[F a^T(Sigma_b-E Sigma_b)d]`; it applies to mixed colors
as well as variances. A scalar estimate `|C_b|<=c^2` alone would instead
give the weaker `2c^2 M`. For a third score mean `m_q^e`, subtract the
constant `c^2 a dot d/2` from the second cumulant argument and use the
sharp two-score bound `||cum(F,Y,Z)|| <= 4 M ||Y||_infty ||Z||_infty`:

\[
 \|\operatorname{cum}_{\bar\nu}(F,C_b(a,d),m_q^e)\|
       \le 2c^3 M.                                        \tag{T6}
\]

For the conditional third score cumulant, centered scalar scores satisfy
`||s^e-E s^e||_infty<=2c`, while each variance is at most `c^2`.
Cauchy–Schwarz gives `|T_b(a,d,e)|<=2c^3`, hence

\[
 \|\operatorname{Cov}_{\bar\nu}(F,T_b(a,d,e))\|\le4c^3 M.   \tag{T7}
\]

For completeness, the sharp two-score bound used in (T6) follows from
`cum(F,Y,Z)=Cov(F,(Y-EY)(Z-EZ))`. If `|Y|,|Z|<=1`, the four corner
values of the centered product have total range
`2(1+max(|EY|,|EZ|))<=4`; its expectation lies in that interval. This
proves the L1 bound with constant 4, without exponential moments of `F`.

These bounds are for unit direction suprema. An entrywise sum over three
color components at each score costs up to `3^p`; no such sum is hidden.

## 3. Two and three score insertions, with all collisions

First suppose `F=1_E K_XY` is `H`-measurable. This includes any fixed
fine-field/site-tag rough event independent of the bond-choice tags.
Use exactly the physical `D'`, `B` or `T` kernel of #249, with its `3` and
`sqrt(3)` factors. Then

\[
 \boxed{\operatorname{cum}_{\nu}(F,s_b^a,s_q^d)
 =\operatorname{cum}_{\bar\nu}(F,m_b^a,m_q^d)
   +\mathbf1_{b=q}\operatorname{Cov}_{\bar\nu}(F,C_b(a,d)).} \tag{T8}
\]

For score labels `i=1,2,3` having bonds `b_i` and fixed colors `a_i`,

\[
\begin{aligned}
 \operatorname{cum}_{\nu}(F,s_1,s_2,s_3)
 ={}&\operatorname{cum}_{\bar\nu}(F,m_1,m_2,m_3)\\
 &+\sum_{\{i,j\}\subset\{1,2,3\}}
   \mathbf1_{b_i=b_j}\operatorname{cum}_{\bar\nu}
          (F,C_{b_i}(a_i,a_j),m_k)\\
 &+\mathbf1_{b_1=b_2=b_3}\operatorname{Cov}_{\bar\nu}
          (F,T_{b_1}(a_1,a_2,a_3)),                          \tag{T9}
\end{aligned}
\]

where `k` is the remaining label. The sum contains exactly three pair
partitions, including when all three bonds coincide. No repeated bond or
color is omitted. In particular, for **pairwise distinct bonds** the
original cumulant equals the corresponding cumulant of the retained
conditional score means, exactly. Independence of the discarded bond
tags gives no further cancellation of this term.

Proof: use the formal square-zero parameter `u`, and condition
`E[(1+uF) exp(sum_i t_i s_i)]` on `H`. Its conditional logarithm is
`uF + sum_b log E_pi exp(sum_(i:b_i=b) t_i s_i)`. Only bounded scores
are exponentiated, and the single `F` factor needs only its assumed L1
price. Expand the outer logarithm and extract the coefficient linear in `u` and
each `t_i`. A block of score labels contributes its conditional cumulant;
conditional independence makes that block zero unless all its bonds
coincide. The five partitions of three score labels give (T9), and the
two partitions give (T8). The argument is applied coefficientwise to a
matrix or complete even source amplitude, so no matrix exponential
identity is required.

Let `w_b=(1+sep(b.origin,o))^p` and `W_j=sum_b w_b^j`, exactly as in #249.
For direction fields `a_{i,b}` of norm at most one, define `J_p(F)` to be
the ordered weighted sum of the norm of the actual cumulant of `F` and
`p` scores, and define `bar J_p(F)` by replacing all scores with `m` and
the law with `bar nu`. Equations (T5)–(T9) give

\[
 J_2(F)\le\bar J_2(F)+c^2 M W_2,                         \tag{T10}
\]
\[
 J_3(F)\le\bar J_3(F)
                +6c^3 M W_2W_1+4c^3 M W_3.              \tag{T11}
\]

The collision corrections have `W2`, `W2 W1` and `W3` costs, while the
unproved distinct-score supplier remains in `bar J2`/`bar J3`. These are
an exact refinement, **not** a claim that the whole original extensive
bound has improved: the remaining quantities may still have `W1^2` and
`W1^3` volume losses.

The residual scores `epsilon_b=s_b-m_b` have zero conditional mean.
For `H`-measurable `F`,

\[
 \operatorname{cum}_{\nu}(F,\epsilon_b^a,\epsilon_q^d)
     =\mathbf1_{b=q}\operatorname{Cov}_{\bar\nu}(F,C_b(a,d)),\tag{T12}
\]
\[
 \operatorname{cum}_{\nu}(F,\epsilon_1,\epsilon_2,\epsilon_3)
     =\mathbf1_{b_1=b_2=b_3}\operatorname{Cov}_{\bar\nu}(F,T_{b_1}).
                                                                    \tag{T13}
\]

These are exact projections onto conditionally centered tag fluctuations
at a fixed `V`. They are not new derivatives of the physical law: `m_b`
depends on `V`, so differentiating an `epsilon` inserts its derivatives.

## 4. Bond-tag-dependent rough events are not discarded

For a general fixed measurable rough event, put `F=1_E K_XY` and

\[
 f_0=\mathbb E_\pi F,\quad
 u_b^a=\operatorname{Cov}_\pi(F,s_b^a),\quad
 u_{bq}^{ad}=\operatorname{cum}_\pi(F,s_b^a,s_q^d).
\]

The exact two-score formula is now

\[
\begin{aligned}
 \operatorname{cum}_{\nu}(F,s_b^a,s_q^d)
 ={}&\operatorname{cum}_{\bar\nu}(f_0,m_b^a,m_q^d)
  +\mathbf1_{b=q}\operatorname{Cov}_{\bar\nu}(f_0,C_b(a,d))\\
 &+\operatorname{Cov}_{\bar\nu}(u_b^a,m_q^d)
  +\operatorname{Cov}_{\bar\nu}(u_q^d,m_b^a)
  +\mathbb E_{\bar\nu}u_{bq}^{ad}.                       \tag{T14}
\end{aligned}
\]

All five terms come from the five partitions of `{F,s_b,s_q}`. The last
three are essential and may be nonzero. The source-weighted posterior
mass remains

\[
 M_E=\mathbb E_{\bar\nu}\mathbb E_\pi[1_E\|K_{XY}\|]
   =Z(V)^{-1}\int_E\|K_{XY}\|\,d\mu_V,\qquad
 q_E=\mu_V(E)/Z(V).                                       \tag{T15}
\]

No event probability factors into marginals. If a fixed deterministic
set `T` contains **every bond-tag read** of `E`, then conditional
independence implies `u_b=0` for `b` outside `T`, and `u_bq=0` if either
bond is outside `T`. This only concerns tag reads; the fine-field and
site-tag footprint of the event can still be large. Set `W_T=sum_(b in T) w_b`.
The conditional centered-score bounds yield
`E||u_b||<=2c M_E` and `E||u_bq||<=4c^2 M_E`. Consequently

\[
 J_2(F)\le\bar J_2(f_0)+c^2M_EW_2
              +8c^2M_EW_TW_1+4c^2M_EW_T^2.              \tag{T16}
\]

For a global tag event, use `T=all bonds`; these terms have the original
volume losses. A finite tag footprint does not by itself localize `f0`
under the remaining gauge law. Although `F` is fixed in `V`, `f0` generally
is not; (T14)–(T16) are fixed-`V` cumulant statements.

For three scores with an arbitrary tag event, keep the full exact formula

\[
 \operatorname{cum}_{\nu}(F,s_1,s_2,s_3)
 =\sum_{\pi\vdash\{0,1,2,3\}}
    \operatorname{cum}_{\bar\nu}
       \bigl(\operatorname{cum}_{t\mid H}((X_i)_{i\in B})
                                                       :B\in\pi\bigr),
 \quad X_0=F,\ X_i=s_i.                                  \tag{T17}
\]

Here a one-block outer cumulant is its expectation; a singleton inner
cumulant is its conditional expectation. The inner law is exactly
`product_b pi_b`; the symbol indexing the outer sum denotes a set partition. For a block not containing `F`, only
coincident bonds survive. The block containing `F` must keep all event
tag dependencies. The simplified (T9) is asserted only for an
`H`-measurable event.

## 5. Nonlinear ordered derivative contacts after conditioning

Let `h_I` denote the original ordered derivative of `log noise_b` for
the label sublist `I` on one bond, preserving the matrix order from
normalized-conditional source equations (6)–(7). Differentiating the
positive finite tag sum defining `k_b` gives

\[
 \bar h_i=\mathbb E_\pi h_i=m_i,
 \quad \bar h_{ij}=\mathbb E_\pi h_{ij}
                      +\operatorname{Cov}_\pi(s_i,s_j),     \tag{T18}
\]
\[
\begin{aligned}
 \bar h_{123}={}&\mathbb E_\pi h_{123}
  +\operatorname{Cov}_\pi(h_{12},s_3)
  +\operatorname{Cov}_\pi(h_{13},s_2)
  +\operatorname{Cov}_\pi(h_{23},s_1)
  +\operatorname{cum}_\pi(s_1,s_2,s_3).                     \tag{T19}
\end{aligned}
\]

These are `ordered derivatives log k_b`, not only its conditional mean
scores. Contacts containing distinct bonds vanish in `sum_b log k_b`.
Equations (T18)–(T19) keep the original physical normalization and matrix
orders. For a tag-dependent event, derivatives of `f0` are also retained;
(T14)/(T17) exhibit their finite-order contributions. No hard event is
differentiated in `U`.

## 6. Support, source and volume accounting

Every `H` conditional expectation carries the original event and
prediction footprints. For the safe complete-output assignment
`Lambda`, multiply (T10), (T11) and (T16) by
`exp(a_s coverNumber(B,Lambda))`. A sum of root cells adds the actual
number of root cells, as in #249. No endpoint exponent is spent again
or confused with a support exponent. Inserting the already-proved
endpoint prices from #249 is allowed on its stated all-compact,
first-step, quadratic-source domain; this note does not reprove them.

The remaining physical supplier is now concrete: jointly summable
`cum_bar nu(F,m_b,m_q)` and its three-score counterpart on the retained
fine gauge/site-tag posterior (T1), with the same rough denominator and
complete support weights. The bond-tag decomposition has not supplied
that mixing, the later interacting gap, a forced-copy invoice, or an
all-order numerical margin for W5 (41).

## 7. Separate gauge-orbit specialization

[longitudinal_identity.md](longitudinal_identity.md) gives the exact sparse
two-score Ward identity and its weighted bound, with its additional
gauge-invariant scalar/event hypotheses stated separately.

## 8. Finite verification scope

`verify_tags.py` checks (T8), (T9), (T12)–(T14), (T16), (T17), the physical
covariance-matrix budgets and (T18)–(T19) using exact rational arithmetic.
Its finite latent space retains the exact product conditional-tag
structure; quaternion predictions have one common rational scalar part,
so their base noise factors cancel exactly and all trace jets remain
rational. It is an algebraic check, not an integration or counterexample
for the actual Wilson–Majorana gauge measure. The analytic reduction
(T1)–(T19) has the explicitly stated physical domain. No Lean build or
external human review is claimed.
