# Project the complete physical score to the terminal holonomy Fisher budget

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap C14/C18. Li Botao, operator. OpenAI Codex `/root`,
21 December 2026. Input main
**5afcb934ffdb121016071e6d072820cbe3ee1521**.

Merged PR #716 reduced a fixed terminal least-singular-value event to the
relative Fisher information of the complete terminal-top holonomy marginal
and an actual spectral displacement.  This note supplies the missing
conditioning map from that marginal Fisher information to one complete
configuration-space physical score.  It then rewrites the latter exactly as
the signed gauge-plus-Pfaffian curvature isolated in merged PR #709.  No soft
probe or replacement probability is introduced.

## 1. Radial physical opening field

Let `M` be the product gauge-field configuration space and let
`theta:M -> [0,pi]` be the shifted thermal angle used in PRs #696 and #716.
The fundamental conjugacy angle is `phi=(pi-theta)/2`. On the regular set
`0<theta<pi`, write the holonomy as

\[
 P=\cos\!\left({\pi-\theta\over2}\right)1
   +2\sin\!\left({\pi-\theta\over2}\right)n^iT_i,
 \qquad T_i=-\frac {\mathrm i}2\sigma_i .                    \tag{1}
\]

After transporting the colour axis `n` to one chosen temporal link, left
multiplication in the direction `-n^iT_i` defines a smooth radial field `X`
with

\[
                         X\theta=1.                            \tag{2}
\]

This corrects the explanatory angle and generator factor in the original
merged version of this note. The projection proof below uses only (2), so
its identities and terminal constants are unchanged.

This is a physical link variation, not a vertical gauge transformation.
Changing the chosen link changes the lift inside a holonomy fibre but not the
conditional identity below.  Central holonomies form a Haar-null set.  All
formulas are first applied with compact support in the regular set and then by
the stated finite-energy approximation.

Let the complete nonnegative terminal-top probability be

\[
                 dP_b^{\rm top}=\rho_b\,dV,                   \tag{3}
\]

where `dV` is product Haar measure.  The density includes the chosen terminal
top coefficient, charged saturation, accidental-kernel components, the
physical collar and the positive Majorana exponent.  As in PR #716,
"complete" here does not add arbitrary independent source/contact insertions
or other source-image families.

Define its complete body score along the radial field by

\[
 d_{b,X}=\rho_b^{-1}\operatorname{div}(\rho_bX)
         =\operatorname{div}X+X\log\rho_b .                   \tag{4}
\]

At density zeros this is understood through the undivided weak derivative;
the score inequalities below are obtained by positive regularization and
lower semicontinuity.  The signed-curvature equality has the stronger
approximation hypothesis stated in section 3.

## 2. Exact marginal-score projection

Let `p_b(theta)dtheta` be the holonomy pushforward of (3).  Coarea on the
regular set gives this density.  There are no endpoint atoms because (3) is
absolutely continuous with respect to product Haar and the central-holonomy
sets have Haar measure zero.  PR #716's reference density is denoted by
`q_b(theta)dtheta=d tau_b^ref(theta)` and is strictly positive on the open
Weyl interval.  Put

\[
 \ell_b(\theta)=\partial_\theta\log q_b(\theta),\qquad
 R_b=d_{b,X}-\ell_b(\theta).                                  \tag{5}
\]

For equations (8)--(10), assume `R_b` belongs to
`L^2(P_b^top)`.  If it does not, set `mathcal C_b=+infinity`; all ensuing
upper bounds are then vacuous and no sector is removed.

For every smooth compactly supported test `phi` in the open interval,
weighted integration by parts and (2) give

\[
 \int \phi'(\theta)p_b(\theta)d\theta
 =E_b^{\rm top}[X\phi(\theta)]
 =-E_b^{\rm top}[\phi(\theta)d_{b,X}].                        \tag{6}
\]

Consequently, in the weak sense and almost everywhere,

\[
 \partial_\theta\log p_b(\theta)
   =E_b^{\rm top}[d_{b,X}\mid\theta],                         \tag{7}
\]

and the relative marginal score from PR #716 is exactly

\[
 \boxed{\quad
 S_b(\theta):=\partial_\theta\log\frac{p_b}{q_b}(\theta)
       =E_b^{\rm top}[R_b\mid\theta].
 \quad}                                                       \tag{8}
\]

Conditional Jensen therefore proves the unrestricted one-power estimate

\[
 \boxed{\quad
 I_b^{\rm top}=E_b^{\rm top}[S_b(\theta)^2]
       \le E_b^{\rm top}[R_b^2]=:\mathcal C_b .
 \quad}                                                       \tag{9}
\]

More precisely, orthogonality gives the exact retained-variance identity

\[
 \boxed{\quad
 \mathcal C_b=I_b^{\rm top}
      +E_b^{\rm top}[\operatorname{Var}(R_b\mid\theta)].
 \quad}                                                       \tag{10}
\]

Thus no fibre fluctuation or discarded conditional mean is silently removed.
For any nested conditioning algebras containing the holonomy algebra, the
second term in (10) has the same three-term prediction decomposition as
equations (23)--(24) of PR #716.

Equation (8) also discharges only PR #716's separate **holonomy-marginal**
absolute-continuity premise: the complete Haar density has an absolutely
continuous holonomy pushforward, the central fibres are Haar-null, and `q_b`
is positive in the interior.  It does not establish endpoint regularity,
boundary-flux control or finite Fisher energy.  Finiteness of the Fisher
information follows whenever the right side of (9) is finite.

## 3. Exact signed-curvature form

Let `chi_k` be a compact exhaustion of the regular set.  Apply the scalar
constant-section case of PR #709's weighted Yano identity to `chi_k X`.
Assume that its weighted divergence converges in `L^2(P_b^top)` to
`d_{b,X}`, that the corresponding curvature integrands converge in `L^1`,
and that the radial boundary flux vanishes.  Passing to the limit gives

\[
 E_b^{\rm top}[d_{b,X}^2]
 =E_b^{\rm top}\!\left[
    \operatorname{tr}((\nabla X)^2)+\operatorname{Ric}(X,X)
       -\operatorname{Hess}\log\rho_b(X,X)\right].           \tag{11}
\]

Here `tr((nabla X)^2)=(nabla_i X^j)(nabla_j X^i)`; it is not the
Hilbert--Schmidt square.  Applying (6) to compactly supported approximations
of `ell_b`, and using the same boundary-flux and integrability convergence,
yields

\[
 E_b^{\rm top}[d_{b,X}\ell_b(\theta)]
             =-E_b^{\rm top}[\ell_b'(\theta)].                \tag{12}
\]

Combining (5), (11) and (12) gives the exact physical curvature supplier

\[
 \boxed{
 \begin{aligned}
 \mathcal C_b=E_b^{\rm top}\!\big[&
    \operatorname{tr}((\nabla X)^2)+\operatorname{Ric}(X,X)
       -\operatorname{Hess}\log\rho_b(X,X)\\
    &+2\ell_b'(\theta)+\ell_b(\theta)^2\big].
 \end{aligned}}                                               \tag{13}
\]

For the positive body density, PR #709 supplies without alteration

\[
 \begin{aligned}
 \operatorname{Hess}\log\rho_b(X,X)
 =&\operatorname{Hess}\log w_\beta(X,X)\\
 &+\frac12\operatorname{Re}\operatorname{Tr}\!\left[
 L_b^{-1}\nabla_X^2L_b
 -L_b^{-1}(\nabla_XL_b)L_b^{-1}(\nabla_XL_b)\right].            \tag{14}
 \end{aligned}
\]

The negative fermion bubble in (14), the gauge Hessian and the explicit
reference terms in (13) must be combined before absolute values and before
blocking.  This is precisely a one-/two-loop bounded-remainder target, now
for the scalar holonomy score actually needed by PR #716 rather than for an
unrelated full score norm.

The uncut identities (11)--(13) are therefore conditional on this explicit
exhaustion and boundary-flux approximation.  Lower semicontinuity by itself
would give only an inequality, not the displayed curvature equality.  Failure
of the approximation leaves `mathcal C_b=+infinity`; it does not delete a
charged or kernel sector.

## 4. Direct insertion into the terminal gap theorem

Substitution of (9) into equation (21) of PR #716 gives

\[
 \boxed{
 P_b^{\rm top}\{s_{\min}(D_b)\ge1/684\}
 >\frac1{2000}-\sqrt{\frac{125\mathcal C_b}{2}}
                    -467856V_b^{\rm top}.}                    \tag{15}
\]

In particular,

\[
 \boxed{
 \sqrt{\frac{125\mathcal C_b}{2}}+467856V_b^{\rm top}
 \le\frac1{4000}
 \Longrightarrow
 P_b^{\rm top}\{s_{\min}(D_b)\ge1/684\}\ge\frac1{4000}.}    \tag{16}
\]

This replaces an unstructured marginal Fisher premise by one complete
physical signed-curvature budget.  It does not prove that budget or the
spectral displacement estimate.

## 5. Running, chiral order and stress tests

If the combined one-/two-loop evaluation of (13), with its unexpanded
remainder, proves `mathcal C_b <= C^2 beta^(-3/25)`, then (15) uses exactly
the translated `C beta^(-3/50)` amplitude.  A persistent noncontact radial
score still needs at least `beta^(3/50)` cyclic growth at fixed relative
strength to defeat the gain.  The chiral/Kramers pairing in (14) must be
used before taking absolute values; classical dimensions alone do not bound
the fermion bubble.

* **Thermal resonance:** no resonant component is removed.  Any endpoint or
  resonant radial singularity contributes to `mathcal C_b` through the weak
  score or its boundary flux.
* **Accidental kernels:** their full denominator weight is in `rho_b`; the
  remaining downward spectral motion is separately and honestly retained in
  `V_b^top`.
* **Charged saturation:** it changes both `rho_b` and the reference score
  `ell_b`; (13) differentiates their actual difference instead of restoring
  a vacuum zero by hand.
* **Pressure and bounded first forces:** PR #711 still applies.  Neither
  controls `mathcal C_b`; the signed Hessian or an unrestricted `L^2` Stein
  estimate is genuinely required.

The proved new results are (8)--(10), the exact positive-regular-body
curvature identity (13) under the stated exhaustion and boundary-flux
condition, and the direct physical-curvature reduction (15)--(16).  A uniform bound on
`mathcal C_b`, the displacement `V_b^top`, arbitrary independent physical
sources and contacts, C14--C18 closure, the coupled trajectory, interacting
limit, ledger and score remain open.  This is not a full interacting
normalization theorem.

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_holonomy_score_projection_dec21.py
```

for exact conditional-projection, shifted-curvature, nested-variance and
terminal-budget checks.


