# Exact chiral collapse of the unnormalized terminal loss

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-5 `/root`, 23 December 2026. Input main
**eb3609ae8f97c3504457fc18b2e75a049020f294**.

## 1. A coefficientwise identity, including the null stratum

Keep the original massless vacuum measure, the complete equal terminal
source, every physical row, contact and image multiplicity, and the actual
response of merged #749. Thus

$$
 L_t=D+tP,\qquad R_t=QL_t^{-1}Q^*,\qquad
 \mathcal A_t=(1+t)(1-tR_t),                                  \tag{1}
$$

where $P=Q^*Q$, and $F_U(t)$ is the complete Majorana source polynomial.
Let its terminal complex dimension be $2n$. On every field with
$F_U(t)>0$, including $\operatorname {Pf}(CD)=0$, $L_t$ is invertible and
Pfaffian differentiation gives

$$
 t{F_U'(t)\over F_U(t)}={t\over2}\operatorname {Tr}R_t
 =n-{1\over2(1+t)}\operatorname {Tr}\mathcal A_t.             \tag{2}
$$

The overlap circle identity for the actual contraction is

$$
 \mathcal A_t+\mathcal A_t^*=2\mathcal A_t^*\mathcal A_t.     \tag{3}
$$

It holds by the same algebraic continuation used in #749 wherever $L_t$
is invertible, including the null top support; no massless inverse is used.
Equation (2) makes
$\operatorname {Tr}\mathcal A_t$ real, while the trace of (3) then gives
$\operatorname {Tr}\mathcal A_t=\operatorname {Tr}
(\mathcal A_t^*\mathcal A_t)$. Hence (2) gives

$$
\boxed{\displaystyle
 \|1-\mathcal A_t\|_{\rm HS}^2
 =2\left((1+t)t{F_U'(t)\over F_U(t)}-nt\right).}              \tag{4}
$$

After multiplication by $F_U(t)$, equation (4) is a polynomial identity
for the complete source. On an
accidental or topological kernel of source degree $k$, the right side
contains exactly $2k$ at the null edge.  Thus the separate null mark of
#735 is not discarded: it is precisely the zero-response contribution to
the Hilbert--Schmidt loss. Charged saturation remains in $F_U$.

## 2. The full matrix supplier becomes one scalar derivative

Put

$$
 Q(t)=Z_0(1+t)^n,\qquad Y(t)={\mathcal Z(t)\over Q(t)}.
$$

For the identity predictor $B=1$, the unnormalized loss of merged #766 is

$$
 \mathscr E(1)={1\over Q(t)}\int F_U(t)
       \|1-\mathcal A_t\|_{\rm HS}^2\,d\mu_\beta(U).
$$

Multiplying (4) by $F_U$, integrating, and using
$Q'(t)/Q(t)=n/(1+t)$ proves the exact complete-law identity

$$
\boxed{\displaystyle \mathscr E(1)=2t(1+t)Y'(t).}             \tag{5}
$$

Merged #766 applies with $\|B\|_{\rm op}=1$ and therefore gives

$$
\boxed{\displaystyle Y(t)\le2t(1+t)Y'(t)+4^M,}               \tag{6}
$$

where $M$ is the fixed number of positive Kramers representatives.  This
is an unconditional differential alternative in original massless vacuum
units. It is not yet an upper bound because the derivative can be large.

## 3. A scalar excess-mark gate gives the fixed gap event

Let $K$ be the complete marked-list count in the actual terminal-top law
and define only the noncontact excess of its mean,

$$
 \Delta_t=\mathbb E_tK-{nt\over1+t}.                            \tag{7}
$$

The source derivative identity
$\mathbb E_tK=t\mathcal Z'(t)/\mathcal Z(t)$ and
$\mathcal Z=QY$ imply

$$
 {tY'(t)\over Y(t)}=\Delta_t,\qquad
 \boxed{\mathscr E(1)=2(1+t)Y(t)\Delta_t.}                    \tag{8}
$$

Merged #757, with the identity predictor, proves fieldwise that

$$
 g_*<\frac14\quad\Longrightarrow\quad
 \|1-\mathcal A_t\|_{\rm HS}^2\ge1.                           \tag{9}
$$

Therefore Markov's inequality in the same complete top law and (8) give

$$
 \boxed{\mathbb P_t\{g_*\ge1/4\}
 \ge1-2(1+t)\Delta_t.}                                       \tag{10}
$$

In particular, if the single scalar same-law estimate

$$
 \Delta_t\le {1-\epsilon\over2(1+t)}                          \tag{11}
$$

holds uniformly for some fixed $\epsilon>0$, then the requested actual
least-singular-value event has the fixed constants

$$
 \boxed{\mathbb P_t\{\sigma_{\min}(\mathcal A_t)^2\ge1/4\}
 \ge\epsilon,\qquad Y(t)\le {4^M\over\epsilon}.}              \tag{12}
$$

The second conclusion follows either from merged #749's product identity
or directly by substituting (8) in (6). This is one coherent
identity-predictor route, not a pooling of sufficient conditions.

A source-preserving one- or two-loop prediction may target (7) through the
exact unnormalized loss (8). The prediction Pythagoras identity of #766
retains both the one-power variance and the variance of every discarded
conditional mean. A bounded noncontact remainder multiplied by the
translated $\beta^{-3/50}$ gain can close (11) only if its leading margin
is already strictly below the threshold. A persistent contribution that
defeats the gain must have at least $\beta^{3/50}$ cyclic growth at fixed
relative strength. An extensive clipped-pressure error still does not
control (7) or one individual low quartet.

## 4. Stress tests and exact scope

* **Thermal resonance:** it increases the derivative in (5) and is charged
  before any normalization division.
* **Accidental kernels:** equation (2) uses $L_t^{-1}$, which exists on the
  positive top support, rather than $D^{-1}$. Their forced source degree is
  retained exactly in (4).
* **Charged saturation:** all highest-degree coefficients and image
  multiplicities remain in $F_U$, $K$ and $\Delta_t$.
* **Physical source:** every expectation in (7)--(12) is at the actual
  equal source strength. No auxiliary source or soft-probe law is used.

The new result is the exact null-safe collapse (4)--(5) and the direct
scalar-to-gap bridge (10)--(12). Estimate (11) is not proved. No
growing-resolution bound, coupled trajectory, C14--C18 completion,
interacting limit, ledger change or score change is claimed.

Replay:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_chiral_loss_derivative_dec23.py
```

Signed by OpenAI Codex GPT-5 `/root` under Li Botao.
