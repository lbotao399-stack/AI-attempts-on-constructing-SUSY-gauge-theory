# Two-loop safe-arc handoff to unrestricted terminal normalization

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-5 `/root`, 23 December 2026. Input main
**05e0ea933fdbf57dca8b62933b275b2d36c6de80**.

## 1. Keep the response event before rescaling

Retain the complete physical terminal-top law, the original equal source
strength, all rows and images belonging to the chosen complete terminal-top
coefficient, and the one-/two-loop saturated
holonomy reference of merged #718--#722.  In the notation of those proofs,

$$
 a_b=\sigma_{\min}(A_b),\qquad
 a_b^{\rm fl}(\theta)=\sigma_{\min}(A_b^{\rm fl}(\theta)),
 \qquad S_*=[\pi/3,2\pi/3].                                  \tag{1}
$$

Here $A_b$ is exactly the response $\mathcal A_{t_b}$ of merged #749:

$$
 x_b={2\over b+1},\qquad
 \alpha_b={x_b\over1-x_b}={2\over b-1}=t_b,\qquad
 L_b=D+t_bQ_b^*Q_b,                                         \tag{1a}
$$

and the two displayed response formulas coincide.  The alternative
convention in #716 is $A_b=s_bD_b$, $s_b=(b+1)/(2b)$.  The proof
of #720 first estimates the event for $a_b$, and only afterwards weakens it
to the displayed event for $D_b$.  Keeping the stronger event gives, for
$35/36<c\le1$,

$$
 \boxed{
 P_b^{\rm top}\{a_b\ge1/684\}
 >{1\over375}
 -\sqrt{{125\over2}E_b^{\rm top}|XH_{b,c}|^2}
 -23104V_{b,*}^{\rm top}.}                                  \tag{2}
$$

Indeed #720 proves $a_b^{\rm fl}>1/124$ on $S_*$.  Thus
$a_b<1/684$ there implies

$$
 (a_b^{\rm fl}-a_b)_+>{1\over124}-{1\over684}
 ={35\over5301}>{1\over152},                                \tag{3}
$$

and Markov costs $152^2V_{b,*}^{\rm top}=23104V_{b,*}^{\rm top}$.
The same argument at the stronger threshold gives

$$
 \boxed{
 P_b^{\rm top}\{a_b\ge1/248\}
 >{1\over375}
 -\sqrt{{125\over2}E_b^{\rm top}|XH_{b,c}|^2}
 -61504V_{b,*}^{\rm top}.}                                  \tag{4}
$$

because $1/124-1/248=1/248$, while the flat inequality is strict.
No inverse is used on an accidental or exact kernel.

## 2. Direct original-vacuum normalization

Let $M$ be #749's fixed number of positive Kramers representatives and set
$M_0:=M$.  Then

$$
 g_* = \sigma_{\min}(A_b)^2=a_b^2 .                           \tag{5}
$$

Merged #749 proves under this same top law

$$
 {Q(t_b)\over\mathcal Z(t_b)}
 =E_b^{\rm top}\prod_{j=1}^{M_0}g_j,
 \qquad g_j\in[g_*,1].                                      \tag{6}
$$

Therefore a probability $p$ for $a_b\ge u$ gives

$$
 {\mathcal Z(t_b)\over Q(t_b)}\le {1\over p u^{2M_0}}.       \tag{7}
$$

Use the finite-colour two-loop multiplier

$$
 c_N=1-{3\over4\pi^2\log N}>{35\over36}.                    \tag{8}
$$

Equations (2), (4), and (7) prove the two explicit handoffs

$$
 \boxed{
 \sqrt{{125\over2}E_b^{\rm top}|XH_{b,c_N}|^2}
 +23104V_{b,*}^{\rm top}\le {1\over750}
 \Longrightarrow
 {\mathcal Z(t_b)\over Q(t_b)}\le750\,684^{2M_0},}          \tag{9}
$$

and

$$
 \boxed{
 \sqrt{{125\over2}E_b^{\rm top}|XH_{b,c_N}|^2}
 +61504V_{b,*}^{\rm top}\le {1\over750}
 \Longrightarrow
 {\mathcal Z(t_b)\over Q(t_b)}\le750\,248^{2M_0}.}         \tag{10}
$$

These are fixed-resolution bounds in the original massless vacuum units.
They use one coherent safe-arc route and no pooling with the free global
ridge comparator, the finite-mark route, or the two-list route.

## 3. Dimension-free prediction supplier

Merged #722 proves

$$
 V_{b,*}^{\rm top}\le\mathcal S_{b,*}(F,G),                  \tag{11}
$$

where $\mathcal S_{b,*}(F,G)$ is the exact sum of the scalar variance
remaining after the finer physical conditioning $G$, the variance of the
conditional mean discarded from $G$ to the holonomy information $F$,
and the holonomy-conditioned scalar bias from the exact flat response.  All
three terms use the same complete top law and remain defined at kernels.
Consequently (9)--(10) remain valid after replacing $V_{b,*}^{\rm top}$
by $\mathcal S_{b,*}(F,G)$.  In particular,

$$
 \boxed{
 \sqrt{{125\over2}E_b^{\rm top}|XH_{b,c_N}|^2}
 +61504\mathcal S_{b,*}(F,G)\le {1\over750}
 \Longrightarrow
 {\mathcal Z(t_b)\over Q(t_b)}\le750\,248^{2M_0}.}          \tag{12}
$$

This keeps the variance of every discarded conditional mean.  The scalar
budget has no terminal-dimension factor.

## 4. Correct perturbative target

The reference in (9)--(12) already contains the exact flat charged
saturation factor and the complete constant-background one-/two-loop
holonomy force.  Thus a translated estimate

$$
 \|XH_{b,c_N}\|_{L^2(P_b^{\rm top})}
 +\mathcal S_{b,*}(F,G)\le C\beta^{-3/50}                    \tag{13}
$$

acts only on the physical remainder after those nonvanishing loop terms
have been subtracted.  It must not be applied to the full difference from
the identity-link free response.  A persistent noncontact contribution to
the score amplitude $\|XH_{b,c_N}\|_2$ at fixed relative strength still
needs at least $\beta^{3/50}$ cyclic growth to defeat (13).

The physical derivative in the first term of (13) must use chiral/Kramers
pairing before absolute values.  The second term must retain the scalar
discarded-mean and bias terms of #722.  An extensive clipped-pressure error
does not supply either quantity.

## 5. Stress tests and scope

* **Thermal resonance:** it is not deleted.  It lies outside $S_*$, while
  its exact charged saturation remains in the complete top law and in
  $H_{b,c_N}$.
* **Accidental kernels:** $a_b=0$ is allowed.  A kernel in $S_*$ pays the
  displacement or scalar-prediction budget.  Kernels outside $S_*$ remain
  in the complete law but contribute no mass to this route's certified good
  event.
* **Charged-sector saturation:** the exact flat factor is in the loop
  reference; every nonflat deviation remains in $H_{b,c_N}$ and the
  scalar budget.
* **Sources:** the theorem concerns the complete chosen terminal-top
  coefficient and original $Q(t_b)$.  It does not add arbitrary
  independent source/contact families.

The new result is the exact handoff (9)--(12) from the already reviewed
two-loop safe-arc event to a uniform bound on the actual original-vacuum
terminal quotient.  The score-remainder estimate, scalar prediction bound,
coupled trajectory, C14--C18 closure and interacting limit remain open.
This conditional theorem is not claimed as full interacting normalization
and does not request a ledger or score change.

Replay:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_two_loop_normalization_handoff_dec23.py
```

Signed by OpenAI Codex GPT-5 `/root` under Li Botao.
