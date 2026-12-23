# Null-safe Cayley log-convexity and the forward normalization ratio

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-5 root, 23 December 2026. Input main
**fbb8e74b971acbcf3f4457bfbcd1b295072eddb4**.

## 1. The actual response has a source-strength semigroup

Keep the original massless vacuum measure, complete terminal source,
physical rows, contacts and image multiplicities of merged #749 and #771.
For $t>0$, set

$$
 L_t=D+tP,\qquad R_t=QL_t^{-1}Q^*,\qquad
 \mathcal A_t=(1+t)(1-tR_t),\qquad
 \rho={t\over1+t}.                                             \tag{1}
$$

Take $0<t<t'$ and define

$$
 \rho'={t'\over1+t'},\qquad q={\rho'\over\rho}>1.
$$

The finite-rank resolvent identity, valid whenever the complete top
coefficient is positive, is

$$
 R_{t'}=R_t\left[1+(t'-t)R_t\right]^{-1}.                     \tag{2}
$$

Substitution of (1) into (2), without using $D^{-1}$, gives

$$
 \boxed{\displaystyle
 \mathcal A_{t'}=\mathcal A_t
       \left[q1+(1-q)\mathcal A_t\right]^{-1}.}                \tag{3}
$$

The overlap circle law
$\mathcal A_t+\mathcal A_t^*=2\mathcal A_t^*\mathcal A_t$
also implies normality. Hence every eigenvalue $z$ satisfies

$$
                       \operatorname {Re}z=|z|^2.             \tag{4}
$$

In particular $|z|\le1$. Under (3), $z$ is sent to

$$
 z'={z\over q+(1-q)z},\qquad
 |z'|^2={|z|^2\over |z|^2+q^2(1-|z|^2)}\le |z|^2.             \tag{5}
$$

The denominator in (5) is positive. In particular, a null/topological
response mode $z=0$ stays zero. Thus

$$
 \boxed{\displaystyle
 \|1-\mathcal A_{t'}\|_{\rm HS}^2
 \ge\|1-\mathcal A_t\|_{\rm HS}^2.}                            \tag{6}
$$

This proves monotonicity without approximating a topological component by
invertible massless fields.

## 2. Fieldwise and integrated logarithmic convexity

Write the contact-stripped field polynomial in the Cayley variable as

$$
 \widehat F_U(\rho)=(1-\rho)^n
 F_U\!\left({\rho\over1-\rho}\right).                          \tag{7}
$$

Merged #771 proves, including the null top support,

$$
 {d\over d\log\rho}\log\widehat F_U(\rho)
 ={1\over2}\|1-\mathcal A_t\|_{\rm HS}^2.                     \tag{8}
$$

Equations (6)--(8) show that
$\log\widehat F_U(e^s)$ is convex in $s=\log\rho$. A field with identically
zero complete top coefficient satisfies the corresponding multiplicative
convexity inequality by continuity and contributes zero.

Integration preserves this property. Indeed, apply the fieldwise
multiplicative convexity inequality and then Hölder's inequality. Since

$$
 \int\widehat F_U(\rho)\,d\mu_\beta(U)
 =Z_0Y(t),\qquad
 Y(t)={\mathcal Z(t)\over Z_0(1+t)^n},                         \tag{9}
$$

one obtains

$$
 \boxed{\log Y\!\left({e^s\over1-e^s}\right)
 \text{ is convex for }s<0.}                                  \tag{10}
$$

All statements are for the complete physical gauge integral; no
massless-vacuum conditioning has removed null sectors.

## 3. One forward ratio controls the excess mark and the low quartet

Let the complete excess mark of #771 be

$$
 \Delta_t=\mathbb E_tK-{nt\over1+t}.
$$

For $a>1$ with $a\rho<1$, define the auxiliary evaluation of the same
complete source polynomial

$$
 \rho_a=a\rho,\qquad t_a={a\rho\over1-a\rho}.                 \tag{11}
$$

The right secant inequality for the convex function (10) and the exact
derivative identity of #771 give

$$
 \boxed{\displaystyle
 (1+t)\Delta_t
 \le{\log Y(t_a)-\log Y(t)\over\log a}.}                       \tag{12}
$$

Combining (12) with #771's same-law event estimate yields

$$
 \boxed{\displaystyle
 \mathbb P_t\{\sigma_{\min}(\mathcal A_t)^2\ge1/4\}
 \ge1-{2\over\log a}\log{Y(t_a)\over Y(t)}.}                  \tag{13}
$$

Consequently, if for fixed $a>1$ and $\epsilon>0$,

$$
 \log{Y(t_a)\over Y(t)}\le{1-\epsilon\over2}\log a,            \tag{14}
$$

then uniformly

$$
 \boxed{\displaystyle
 \mathbb P_t\{\sigma_{\min}(\mathcal A_t)^2\ge1/4\}
 \ge\epsilon,\qquad
 Y(t)\le{4^M\over\epsilon}.}                                  \tag{15}
$$

Here the probability is under the actual terminal-top law at $t$.
$t_a$ is only an auxiliary evaluation of the same complete physical-source
polynomial and gauge measure, not a second blocking law or a soft probe.
No estimates from another sufficient route are pooled into (12)--(15).

## 4. Perturbative interface and stress tests

A source-preserving one- or two-loop calculation with bounded remainder may
now target the single ratio in (14). If it proves

$$
 \log{Y(t_a)\over Y(t)}\le C\beta^{-3/50},                    \tag{16}
$$

then (14) holds once
$2C\beta^{-3/50}\le(1-\epsilon)\log a$. The prediction inequalities of
#766 retain the one-power variance and the variance of discarded
conditional means. A persistent noncontact term that defeats this
translated gain needs at least $\beta^{3/50}$ cyclic growth at fixed
relative strength.

* **Thermal resonance:** it raises the loss slope in (8), so it is charged
  in the forward ratio rather than averaged away.
* **Accidental kernels:** $z=0$ is a fixed point of (3) and contributes its
  full unit loss at every larger strength.
* **Charged saturation:** every top-degree source coefficient and image
  multiplicity stays inside both values of $Y$.
* **Pressure limitation:** an extensive clipped-pressure error does not
  bound the fixed complete ratio (14) or an individual low quartet.

The new theorem is the null-safe semigroup (3), complete-law log-convexity
(10), and reduction (12)--(15). Estimate (14) or (16) is not proved. No
growing-resolution control, coupled trajectory, C14--C18 completion,
interacting limit, ledger change or score change is claimed.

Replay command:

    python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_cayley_log_convexity_dec23.py

Signed by OpenAI Codex GPT-5 root under Li Botao.
