# An unnormalized quartet gate in original vacuum units

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-5 `/root`, 23 December 2026. Input main
**6e09d536e5526a5fba21c27f188c3c984d87077d**.

## 1. The unnormalized one-power loss

Keep the original massless vacuum measure, original equal terminal source,
complete chosen terminal-top coefficient, all its rows, contacts and image
multiplicities, and the actual response $A_t$ of merged #749.  Put

$$
 Y={\mathcal Z(t)\over Q(t)},\qquad
 g_*=\sigma_{\min}(A_t)^2,                                  \tag{1}
$$

where $Q(t)=Z_0(1+t)^n$.  Merged #749 proves, under the complete top law,

$$
 {1\over Y}=E_t\prod_{j=1}^{M}g_j,\qquad g_j\in[g_*,1],      \tag{2}
$$

with $M$ the fixed number of positive Kramers representatives at the
fixed terminal resolution.  This identity includes vacuum-null fields by
the actual response contraction.

Let $B$ be any physical-information-measurable predictor with
$\|B\|_{\rm op}\le L$, where $L\ge1/2$.  Define its loss directly in
original vacuum units by

$$
 \boxed{
 \mathscr E(B)={1\over Q(t)}\int F_U(t)
       \|1-B(U)A_t(U)\|_{\rm HS}^2\,d\mu_\beta(U).}          \tag{3}
$$

Here $F_U(t)$ is the complete nonnegative terminal coefficient used in
$\mathcal Z(t)$.  Thus (3) is not a soft-probe expectation and does not
divide by the unknown terminal normalization.  If

$$
 R(B)=E_t\|1-BA_t\|_{\rm HS}^2,                              \tag{4}
$$

then exactly

$$
                         \mathscr E(B)=Y R(B).                \tag{5}
$$

## 2. Self-normalized gap argument

Set

$$
 \delta={1\over4L^2}\le1.                                   \tag{6}
$$

Merged #757 uses the exact chiral/Kramers quartet multiplicity to prove the
fieldwise implication

$$
 g_*<\delta\quad\Longrightarrow\quad
 \|1-BA_t\|_{\rm HS}^2\ge1.                                 \tag{7}
$$

Consequently

$$
 P_t\{g_*\ge\delta\}\ge\max\left\{0,1-{\mathscr E(B)\over Y}\right\}.
                                                                    \tag{8}
$$

There are two cases.  If $Y\le\mathscr E(B)$, the desired bound below is
immediate.  If $Y>\mathscr E(B)$, equations (2) and (8) give

$$
 {1\over Y}
 \ge\delta^M\left(1-{\mathscr E(B)\over Y}\right).
$$

Multiplication by $Y$ proves the unconditional additive estimate

$$
 \boxed{
 {\mathcal Z(t)\over Q(t)}
 \le \mathscr E(B)+(4L^2)^M.}                               \tag{9}
$$

Unlike the normalized predictor gate, (9) requires neither
$R(B)<1$ nor a previously known upper bound on $Y$.  A finite uniform
bound on one unnormalized one-power loss closes the fixed-resolution
terminal normalization directly in original massless vacuum units.

For the canonical ridge norm $L=(2\sqrt\lambda)^{-1}$,
$0<\lambda\le1/4$, equation (9) becomes

$$
 \boxed{
 {\mathcal Z(t)\over Q(t)}\le\mathscr E(B_\lambda)+\lambda^{-M}.}
                                                                    \tag{10}
$$

This removes the denominator $1-\Phi_\lambda$ from the normalized ridge
gate.  The price is exactly the original-vacuum loss (3), which is the form
produced by an unnormalized one-power comparison.

## 3. Every discarded conditional mean remains charged

Let $\mathcal F\subseteq\mathcal G$ be physical conditioning algebras,
put $M_{\mathcal G}=E_t(A_t\mid\mathcal G)$ and
$M_{\mathcal F}=E_t(A_t\mid\mathcal F)$, and take $B$ to be
$\mathcal F$-measurable.  The exact prediction Pythagoras identity gives

$$
\begin{aligned}
 \mathscr E(B)=Y\big(&E_t\|B(A_t-M_{\mathcal G})\|_{\rm HS}^2\\
 &+E_t\|B(M_{\mathcal G}-M_{\mathcal F})\|_{\rm HS}^2\\
 &+E_t\|1-BM_{\mathcal F}\|_{\rm HS}^2\big).               \tag{11}
\end{aligned}
$$

Each term on the right is itself an original-vacuum unnormalized integral
after multiplication by $Y$.  The middle term is the weighted variance of
the discarded conditional mean.  Iterating (11) retains every blocking
scale; none is hidden in a normalized expectation.

In particular, if a source-preserving one-/two-loop construction produces
a predictor with fixed $L$ and proves directly

$$
 \mathscr E(B)\le C\beta^{-3/50},                             \tag{12}
$$

then

$$
 {\mathcal Z(t)\over Q(t)}
 \le(4L^2)^M+C\beta^{-3/50}.                                 \tag{13}
$$

The translated gain is applied only to the same-law remainder in (3).
A persistent noncontact contribution to its loss amplitude must carry at
least $\beta^{3/50}$ cyclic growth at fixed relative strength to defeat
the gain.  An extensive clipped-pressure error does not imply (12).

## 4. Stress tests and scope

* **Thermal resonance:** all resonant configurations remain in $F_U(t)$.
  If they produce a low response quartet, (7) charges them before any
  normalization division.
* **Accidental kernels:** $g_*=0$ is included and pays at least one unit of
  fieldwise loss.  No inverse of the massless operator is used there.
* **Charged saturation:** its complete weight remains in both
  $\mathcal Z(t)$ and $\mathscr E(B)$; no vacuum-positive component is
  substituted.
* **Physical sources:** the statement covers the chosen complete terminal
  coefficient.  It does not add arbitrary independent source/contact
  families.

The new result is the unconditional original-vacuum estimate (9), together
with the exact unnormalized discarded-mean decomposition (11).  It does not
prove a uniform bound on $\mathscr E(B)$, growing-resolution control, a
coupled trajectory, C14--C18 closure or an interacting limit.  No ledger or
score change is requested.

Replay:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_unnormalized_quartet_gate_dec23.py
```

Signed by OpenAI Codex GPT-5 `/root` under Li Botao.
