# Dimension-free scalar prediction for the terminal spectral event

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap C14/C18. Li Botao, operator. OpenAI Codex /root,
22 December 2026. Input main
**e065cbc10e3d3ad4eb2686bb6edb85a2c504fb5f**.

Merged PR #721 replaces the localized terminal displacement by an exact
three-term prediction budget for the complete terminal matrix. This note
passes to the bounded scalar least singular value itself. The new budget is
dimension-free, is no larger than the matrix budget, retains the variance of
every discarded conditional mean, and remains defined at exact and
accidental kernels.

## 1. The bounded physical scalar

Keep the complete terminal-top law, optimized safe arc and exact flat
terminal matrix of PRs #720--#721. Put

\[
 a_b=s_{\min}(A_b),\qquad
 a_b^{\rm fl}(\theta)=s_{\min}(A_b^{\rm fl}(\theta)),
 \qquad S_*=[\pi/3,2\pi/3].                                  \tag{1}
\]

The terminal circle identity implies \(0\le a_b\le1\) on every field. In
particular \(a_b=0\) is allowed and no inverse or logarithm of \(A_b\) is
used. The localized downward displacement is

\[
 \Gamma_b=(a_b^{\rm fl}(\Theta_b)-a_b)_+,\qquad
 V_{b,*}^{\rm top}=E_b^{\rm top}[1_{S_*}\Gamma_b^2].         \tag{2}
\]

Pointwise,

\[
 \Gamma_b^2\le |a_b-a_b^{\rm fl}(\Theta_b)|^2.                \tag{3}
\]

This is strictly more economical than first bounding by a matrix norm.

## 2. Exact scalar Pythagoras with all discarded means

Let \(F=\sigma(\Theta_b)\), completed under the physical top law, and let
\(G\) be any finer physical conditioning sigma algebra containing \(F\).
Define

\[
 m_G=E_b^{\rm top}[a_b\mid G],\qquad
 m_F=E_b^{\rm top}[a_b\mid F].                                \tag{4}
\]

Since \(1_{S_*}\) and \(a_b^{\rm fl}(\Theta_b)\) are \(F\)-measurable,
scalar conditional-expectation orthogonality gives

\[
\begin{aligned}
 &E_b^{\rm top}\!\left[
 1_{S_*}|a_b-a_b^{\rm fl}(\Theta_b)|^2\right]\\
={}&E_b^{\rm top}[1_{S_*}|a_b-m_G|^2]\\
 &+E_b^{\rm top}[1_{S_*}|m_G-m_F|^2]\\
 &+E_b^{\rm top}[1_{S_*}|m_F-a_b^{\rm fl}(\Theta_b)|^2].
                                                               \tag{5}
\end{aligned}
\]

The terms are the residual scalar variance after \(G\), the variance of the
scalar conditional mean discarded from \(G\) to holonomy alone, and the
holonomy-conditioned scalar bias from the exact flat least singular value.
Iteration along any physical blocking filtration splits the middle term
into the sum of every successive discarded-mean square.

Define their sum by

\[
\begin{aligned}
 \mathcal S_{b,*}(F,G)={}&
 E_b^{\rm top}[1_{S_*}|a_b-m_G|^2]\\
 &+E_b^{\rm top}[1_{S_*}|m_G-m_F|^2]\\
 &+E_b^{\rm top}[1_{S_*}|m_F-a_b^{\rm fl}(\Theta_b)|^2].
                                                               \tag{6}
\end{aligned}
\]

Equations (2)--(5) prove the dimension-free bound

\[
 \boxed{V_{b,*}^{\rm top}\le\mathcal S_{b,*}(F,G).}           \tag{7}
\]

Every scalar in (6) lies in \([0,1]\). Thus no terminal-rank factor occurs.

## 3. Comparison with the matrix prediction budget

Let \(M_G=E[A_b\mid G]\) and \(M_F=E[A_b\mid F]\), and let
\(\mathcal P_{b,*}(F,G)\) be PR #721's matrix budget. The least singular
value is one-Lipschitz in Hilbert--Schmidt norm, so pointwise

\[
 |a_b-a_b^{\rm fl}(\Theta_b)|^2
 \le\|A_b-A_b^{\rm fl}(\Theta_b)\|_{\rm HS}^2.                \tag{8}
\]

Using the exact identities (5) here and (5) of #721 gives

\[
 \boxed{\mathcal S_{b,*}(F,G)
 \le\mathcal P_{b,*}(F,G).}                                  \tag{9}
\]

There is also a direct interface for the first variance term. Conditional
on \(G\), take two independent copies \(A_b,A_b'\) from the same conditional
law. Then

\[
\begin{aligned}
 \operatorname{Var}(a_b\mid G)
 &=\frac12E[(s_{\min}(A_b)-s_{\min}(A_b'))^2\mid G]\\
 &\le\frac12E[\|A_b-A_b'\|_{\rm HS}^2\mid G]\\
 &=E[\|A_b-M_G\|_{\rm HS}^2\mid G]\\
 &=\operatorname{Tr}(\operatorname{Re}M_G-M_G^*M_G).
                                                               \tag{10}
\end{aligned}
\]

Thus the existing ordinary terminal-quadratic variance controls the scalar
within-conditioning variance with no loss. The scalar discarded-mean and
bias terms must still be controlled; they are not deleted by (10).

## 4. Improved complete-law event interface

Substitution of (7) into PR #720 yields, for \(35/36<c\le1\),

\[
\boxed{\begin{aligned}
 P_b^{\rm top}\{s_{\min}(D_b)\ge1/684\}
 >{}&{1\over375}
 -\sqrt{{125\over2}E_b^{\rm top}|XH_{b,c}|^2}\\
 &-23104\,\mathcal S_{b,*}(F,G).
\end{aligned}}                                                \tag{11}
\]

For \(c_N=1-3/(4\pi^2\log N)\), a direct sufficient condition is

\[
\boxed{
 \sqrt{{125\over2}E_b^{\rm top}|XH_{b,c_N}|^2}
 +23104\,\mathcal S_{b,*}(F,G)\le {1\over750}
 \Longrightarrow
 P_b^{\rm top}\{s_{\min}(D_b)\ge1/684\}\ge {1\over750}.}      \tag{12}
\]

Equation (12) is stronger than #721's matrix-budget implication because of
(9). It is still conditional on a uniform physical bound for the scalar
budget and score energy.

## 5. Perturbative and topological targets

The scalar formulation makes the remaining one-/two-loop target
dimension-free. Before blocking one must bound:

1. \(\operatorname{Var}(a_b\mid G)\) using (10) and the one-power terminal
   variance;
2. every scalar discarded-mean square;
3. the scalar holonomy-conditioned bias from the exact flat gap.

Nonzero-index and detected charged sectors are not removed. They contribute
through the actual bounded value \(a_b\), including \(a_b=0\). The cubical
action theorem gives a route to suppress index changes, but its existing
source-normalized statement does not cover the massless complete top law;
no such suppression is imported here. Neutral accidental near-kernels
remain in the same three scalar terms.

If the total scalar budget is \(O(\beta^{-3/50})\), (12) retains the
translated gain without a factor equal to the terminal dimension. A
persistent noncontact scalar term at fixed relative strength still needs at
least \(\beta^{3/50}\) cyclic growth to survive that gain.

## 6. Stress tests and scope

* **Thermal resonance:** it remains outside \(S_*\); no pointwise global gap
  is asserted.
* **Exact and accidental kernels:** \(a_b=0\) is admitted and all quantities
  in (4)--(6) remain bounded.
* **Charged saturation:** it remains in the complete top law and therefore
  in the conditional scalar means.
* **Physical sources:** only the complete chosen terminal-top coefficient is
  claimed, not arbitrary independent source/contact families.
* **Cross-width transport:** equation (10) supplies the within-conditioning
  interface. Applying the full cross-width inequality still requires the
  body-density, conditioning and coisometry identification stated in #721.

The proved results are the exact scalar decomposition (5), comparison
(9)--(10), and complete-law implications (11)--(12). Uniform physical
bounds on the score energy or scalar prediction budget, C14--C18 closure,
coupled trajectory, interacting limit, ledger and score remain open. This
work is distinct from open PR #600 and does not pool its claims.

Replay:

    python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_terminal_scalar_prediction_dec22.py

The checker verifies exact finite terminal-circle scalar/matrix fixtures,
conditional Pythagoras and inherited constants. It does not evaluate the
complete physical gauge law, bound the scalar budget uniformly, or certify
the interacting event.

