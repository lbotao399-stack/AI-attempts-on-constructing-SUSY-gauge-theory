# Replace terminal displacement by bounded quadratic prediction errors

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap C14/C18. Li Botao, operator. OpenAI Codex `/root`,
21 December 2026. Input main
**ef2b674433dafbc1e68e0006a03b59250c5a6f51**.

Merged PR #720 reduces the complete terminal-top fixed-threshold event to a
physical radial-score energy and the localized downward spectral
displacement `V_(b,*)^top`.  This note replaces that displacement by ordinary
bounded terminal-quadratic prediction errors under one power of the same
complete physical law.  It keeps the variance of every discarded conditional
mean and remains valid at exact or accidental kernels.  No inverse of the
massless overlap occurs.

## 1. A pointwise bounded displacement inequality

Let `A_b` be the actual terminal quadratic in the complete terminal-top law
and let `A_b^fl(theta)` be the exact flat terminal quadratic used in #720.
Both act on the fixed terminal space.  Keep

\[
 a_b=s_{\min}(A_b),\qquad
 a_b^{\rm fl}(\theta)=s_{\min}(A_b^{\rm fl}(\theta)),
\]

\[
 \Gamma_b=(a_b^{\rm fl}(\Theta_b)-a_b)_+,
 \qquad S_*=[\pi/3,2\pi/3].                                  \tag{1}
\]

The least singular value is one-Lipschitz in operator norm.  Therefore,
pointwise on every physical field, including singular fields,

\[
 \Gamma_b
 \le |s_{\min}(A_b^{\rm fl}(\Theta_b))-s_{\min}(A_b)|
 \le\|A_b-A_b^{\rm fl}(\Theta_b)\|_{\rm op}
 \le\|A_b-A_b^{\rm fl}(\Theta_b)\|_{\rm HS}.                \tag{2}
\]

Consequently #720's displacement obeys

\[
 \boxed{
 V_{b,*}^{\rm top}
 \le E_b^{\rm top}\!\left[
 1_{S_*}\|A_b-A_b^{\rm fl}(\Theta_b)\|_{\rm HS}^2\right].} \tag{3}
\]

Unlike the compressed propagator `Y_b`, the matrix `A_b` exists and is a
contraction at a detected kernel.  Thus (3) introduces no inverse moment and
does not remove charged saturation.

## 2. Exact one-power decomposition including discarded means

Let `F=sigma(Theta_b)` completed under the terminal-top law, and let `G` be
any finer physical conditioning sigma algebra containing `F`.  Put

\[
 M_G=E_b^{\rm top}[A_b\mid G],\qquad
 M_F=E_b^{\rm top}[A_b\mid F].                                \tag{4}
\]

Because `1_(S_*)` and `A_b^fl(Theta_b)` are `F`-measurable, conditional
expectation orthogonality in the Hilbert--Schmidt matrix space gives the
exact identity

\[
\begin{aligned}
 &E_b^{\rm top}\!\left[
 1_{S_*}\|A_b-A_b^{\rm fl}(\Theta_b)\|_{\rm HS}^2\right]\\
 ={}&E_b^{\rm top}\!\left[1_{S_*}\|A_b-M_G\|_{\rm HS}^2\right]\\
 &+E_b^{\rm top}\!\left[1_{S_*}\|M_G-M_F\|_{\rm HS}^2\right]\\
 &+E_b^{\rm top}\!\left[1_{S_*}
        \|M_F-A_b^{\rm fl}(\Theta_b)\|_{\rm HS}^2\right].   \tag{5}
\end{aligned}
\]

The three terms are respectively the variance left after the finer physical
conditioning, the variance of the conditional mean discarded on passing
from `G` to holonomy alone, and the holonomy-conditioned mean bias from the
exact flat terminal quadratic.  No independence or Gaussian hypothesis is
used.  Iterating through a physical blocking filtration splits the middle
line into the sum of every successive discarded-mean square.

The terminal circle identity gives `A_b^*A_b=Re A_b` pointwise.  Hence the
first term has the bounded conditional form

\[
 E_b^{\rm top}[\|A_b-M_G\|_{\rm HS}^2\mid G]
 =\operatorname{Tr}(\operatorname{Re}M_G-M_G^*M_G).          \tag{6}
\]

All eigenvalues of the matrix on the right are nonnegative.  Equation (6)
is precisely the ordinary terminal-quadratic prediction variance, not a
variance of an inverse and not a soft-probe observable.

Define the three-term physical prediction budget

\[
\begin{aligned}
 \mathcal P_{b,*}(F,G)={}&
 E_b^{\rm top}[1_{S_*}\|A_b-M_G\|_{\rm HS}^2]\\
 &+E_b^{\rm top}[1_{S_*}\|M_G-M_F\|_{\rm HS}^2]\\
 &+E_b^{\rm top}[1_{S_*}
       \|M_F-A_b^{\rm fl}(\Theta_b)\|_{\rm HS}^2].          \tag{7}
\end{aligned}
\]

Equations (3)--(5) prove

\[
 \boxed{V_{b,*}^{\rm top}\le\mathcal P_{b,*}(F,G).}          \tag{8}
\]

## 3. Updated complete-law event theorem

Substituting (8) into #720 gives, for every `35/36<c<=1`,

\[
\boxed{\begin{aligned}
 P_b^{\rm top}\{s_{\min}(D_b)\ge1/684\}
 >{}&{1\over375}
 -\sqrt{{125\over2}E_b^{\rm top}|XH_{b,c}|^2}\\
 &-23104\,\mathcal P_{b,*}(F,G).
\end{aligned}}                                                \tag{9}
\]

For #718's `c_N=1-3/(4 pi^2 log N)`, the direct sufficient condition is

\[
\boxed{
 \sqrt{{125\over2}E_b^{\rm top}|XH_{b,c_N}|^2}
 +23104\,\mathcal P_{b,*}(F,G)\le {1\over750}
 \Longrightarrow
 P_b^{\rm top}\{s_{\min}(D_b)\ge1/684\}\ge {1\over750}.}  \tag{10}
\]

This is a stronger interface than leaving `V_(b,*)^top` opaque: every term
in (7) is a bounded quadratic observable under one power of the original
complete terminal-top law.  It is not closure, because no uniform small
bound on (7) is proved here.

## 4. Interface with the one-power variance inequalities

Merged `overlap_variance_layers_dec16.md` proves one-power transport for the
ordinary terminal-quadratic variance and explicitly identifies the extra
variance created when conditioning is discarded.  Equations (5)--(7) show
exactly where those two quantities enter the physical fixed-threshold
theorem.  Applying its cross-width inequality still requires verifying that
its body density, conditioning data and intervening coisometry coincide with
the chosen terminal-top law used here; that identification is not assumed.

A one-/two-loop calculation before blocking now has a precise bounded
target.  It must control the holonomy-conditioned matrix mean `M_F` relative
to the exact flat matrix, the conditional variance (6), and every
discarded-mean square.  A local action remainder or extensive clipped
pressure estimate does not bound any of those three terms.  If their sum is
`O(beta^(-3/50))`, equation (10) retains the translated gain without an
inverse-moment loss.  A persistent noncontact contribution at fixed relative
strength still requires at least `beta^(3/50)` cyclic growth to survive that
gain.

## 5. Stress tests and scope

* **Thermal resonance:** it is outside `S_*`.  Equation (5) remains a global
  identity, but only its localization to `S_*` is used in (9).
* **Exact and accidental kernels:** `A_b` remains a bounded matrix and (2)
  charges a kernel by its actual distance from the flat terminal quadratic;
  no inverse is formed.
* **Charged saturation:** it remains in the complete top law.  The
  conditional means in (4) average the actual saturated physical matrix.
* **Physical sources:** the theorem concerns the complete chosen
  terminal-top coefficient.  It does not claim simultaneous bounds for
  arbitrary independent source/contact families.
* **Perturbation theory:** equations (5)--(10) identify bounded physical
  quantities that a matched one-/two-loop remainder must control; they do
  not supply that remainder.

The proved results are the pointwise inequality (2), exact prediction
decomposition (5)--(6), and complete-law implications (9)--(10).  Uniform
bounds on the score energy or prediction budget, C14--C18 closure, the
coupled trajectory, interacting limit, ledger and score remain open.  This
work is distinct from open PR #600 and does not pool its fine-tag or
coupling-trajectory claims.

Replay:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_terminal_displacement_prediction_dec21.py
```

The checker verifies finite scalar terminal-circle and Pythagoras fixtures
plus the inherited rational event constants.  It does not evaluate the
complete physical gauge law, prove uniform smallness of the physical
prediction budget in (7), or certify the interacting terminal event.

