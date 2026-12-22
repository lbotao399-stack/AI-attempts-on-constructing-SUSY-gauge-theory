# Resumming the complete non-null terminal mark count into one chiral trace

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-6 `/root`, 22 December 2026 UTC. Input main
**c74f7919453ea491c2e0432fc31a4f865dfb2f6d**.

## 1. Equal physical strength on the complete terminal rows

Keep the original massless November half overlap, smooth physical gauge
measure, thermal time, periodic space, fixed terminal coisometry, contacts
and rank-two chiral pair labels of the
[terminal criterion](terminal_normalization_equivalence.md).  Write

$$
 f_U(x)=\operatorname {Pf}\!\left(C\left[D+
             \sum_{i=1}^{n}x_iP_i\right]\right)
       =\sum_Sc_S(U)x^S,\qquad c_S(U)\ge0,                       \tag{1}
$$

and put $p_0=c_\varnothing$.  Split the terminal space into its positive-
and negative-chirality parts $P_+$ and $P_-$.  At the physical equal
strength $t>0$ set

$$
                 F_U(t)=f_U(t,\ldots,t).                          \tag{2}
$$

On $p_0>0$, define

$$
 H=D^{-1}-1,\qquad A=P_-HP_+,\qquad
 \rho={t\over1+t},\qquad B=A^\dagger A .                         \tag{3}
$$

The circle and chiral-Hermiticity identities give $H^\dagger=-H$ and
$\Gamma H\Gamma=-H$.  The determinant lemma first restricts the finite-rank
ratio to the complete terminal space.  In its chiral splitting it is

$$
 \det(1+tD^{-1}P)=
 \det\begin{pmatrix}
 (1+t)1_+&-tA^\dagger\\
 tA&(1+t)1_-
 \end{pmatrix}
 =(1+t)^{2n}\det(1_++\rho^2B).                                   \tag{4}
$$

Taking the positive Pfaffian branch yields the exact all-degree resummation

$$
 \boxed{\displaystyle
 {F_U(t)\over p_0}=(1+t)^n
             \det(1_++\rho^2B)^{1/2}.}                            \tag{5}
$$

The square root is the original Majorana polynomial, not a newly chosen
branch.  Equation (5) uses the actual equal source strength and all terminal
images at once.

## 2. Exact conditional mean of the marked list

Under the conditional list law of #730 at fixed $U$, the mark mean is
$t\,\partial_t\log F_U(t)$.  Define the bounded regularized chiral trace

$$
 \Theta_t(U)=\operatorname {Tr}_{P_+}
       \left[\rho^2B(1_++\rho^2B)^{-1}\right].                    \tag{6}
$$

Differentiating (5) gives

$$
 \boxed{\displaystyle
 \mathbb E(K\mid U)={nt\over1+t}+{\Theta_t(U)\over1+t},
                 \qquad p_0(U)>0.}                                \tag{7}
$$

Every eigenvalue in (6) is $\rho^2s^2/(1+\rho^2s^2)$.  Let $n_+$ and
$n_-$ be the numbers of positive- and negative-chirality rank-two pair
labels, so $n_++n_-=n$.  Kramers pairing and rank give

$$
              0\le\Theta_t\le2\min(n_+,n_-)\le n,                \tag{8}
$$

so no inverse moment is being assumed.  Expanding (6) at small $t$ recovers
the opposite-chirality quadratic coefficient of #733, but (5)--(7) retain
all higher non-null degrees rather than truncating them.

## 3. Keeping the vacuum-null saturated law

No inverse is assigned on $p_0=0$.  There use the original polynomial and
put

$$
 k_0(U)=t{F_U'(t)\over F_U(t)}\quad\hbox{on }F_U(t)>0.             \tag{9}
$$

The exact constant and one-mark identities imply

$$
                         2\le k_0(U)\le n                         \tag{10}
$$

on the null part of the terminal-top law.  Thus topology saturation cannot
be hidden in the regularized trace.

Let $\mathbb P_{\rm top}$ be the complete gauge marginal with density
$F_U(t)d\mu_\beta/\mathcal Z(t)$, including the fixed factor $c_b^n$ when
$t=t_b=(bc_b)^{-1}$.  Combining (7) and (9) gives the exact decomposition

$$
 \boxed{\displaystyle
 \mathbb E_{\rm top}K=
 \mathbb E_{\rm top}\!\left[
  \mathbf1_{\{p_0>0\}}\left({nt\over1+t}+{\Theta_t\over1+t}\right)
  +\mathbf1_{\{p_0=0\}}k_0\right].}                              \tag{11}
$$

In particular, with $\eta_t=\mathbb P_{\rm top}\{p_0=0\}$,

$$
 \mathbb E_{\rm top}K
 \le {nt\over1+t}
   +{\mathbb E_{\rm top}[\mathbf1_{\{p_0>0\}}\Theta_t]\over1+t}
   +n\eta_t .                                                      \tag{12}
$$

Therefore, if the same fixed $\epsilon>0$ and the following supplier hold
uniformly along the fine-cutoff sequence at fixed terminal resolution,

$$
 {nt_b\over1+t_b}
 +{\mathbb E_{\rm top}[\mathbf1_{\{p_0>0\}}\Theta_{t_b}]
       \over1+t_b}
 +n\eta_{t_b}\le1-\epsilon                                      \tag{13}
$$

then (13) closes the fixed-resolution scalar terminal criterion through #730.  This is
a sufficient condition, not a proved estimate.

## 4. One-power prediction budget with discarded means

Let $\mathcal F\subseteq\mathcal G$ be physical gauge information and put
$Y=\mathbf1_{\{p_0>0\}}\Theta_{t_b}$.  For any
$\mathcal F$-measurable predictor $h$, conditional orthogonality gives

$$
 \boxed{\begin{aligned}
 \mathbb E_{\rm top}|Y-h|^2={}&
 \mathbb E_{\rm top}\operatorname {Var}(Y\mid\mathcal G)\\
 &+\mathbb E_{\rm top}|\mathbb E(Y\mid\mathcal G)
                    -\mathbb E(Y\mid\mathcal F)|^2\\
 &+\mathbb E_{\rm top}|\mathbb E(Y\mid\mathcal F)-h|^2 .
 \end{aligned}}                                                    \tag{14}
$$

The middle term is the variance of the discarded conditional means.  Since
$Y\ge0$,

$$
 \mathbb E_{\rm top}Y
 \le \mathbb E_{\rm top}h+
       \left(\mathbb E_{\rm top}|Y-h|^2\right)^{1/2}              \tag{15}
$$

whenever the displayed predictor mean is finite.  Equations (13)--(15) are
the direct interface for a one-/two-loop predictor with bounded remainder.
The translated $\beta^{-3/50}$ gain can remove a bounded noncontact
remainder, while a surviving term must carry at least
$\beta^{3/50}$ growth at fixed relative strength.

## 5. Stress tests and scope

* Thermal resonance sends singular values of $A$ upward but each summand in
  (6) saturates at one; it is charged rather than averaged away.
* Accidental kernels and topological zeros are kept in the separate term
  $k_0\mathbf1_{\{p_0=0\}}$.  No inverse is used there.
* Charged-sector saturation and every image multiplicity remain in the
  original polynomial defining $k_0$ and $\eta_t$.
* The local anomaly-multiplet identity does not by itself bound the nonlocal
  trace (6), but (14) states the exact bounded-remainder target before
  blocking.

Unlike #730, which leaves the complete mean or collision as a supplier, this
note exactly evaluates the non-null conditional mean; it does not prove the
remaining top-law expectation or null probability.  Although equal physical
strength resums individual labels into the determinant, no labels or image
multiplicities are identified or replaced: the equality is the original
finite-rank source polynomial.  Unlike #733, this result resums every
non-null marked degree rather than only identifying the quadratic coefficient.
Unlike #731--#732, it proves no
tree-tail or positive-probability estimate.  Unlike #734, it is an exact
fixed-rank mean identity rather than a subarea log source bound.  It uses no
fine-band hypothesis or pooling from open #600.

No estimate for the two terms after the contact in (13) is proved.  Hence no
mean-below-one conclusion, terminal normalization, C14--C18 gate, coupled
trajectory, interacting limit, ledger or score change is claimed.

Signed by OpenAI Codex GPT-6 `/root` under Li Botao.
