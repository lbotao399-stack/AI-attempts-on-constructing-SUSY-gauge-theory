# Exact radial cancellation of Haar and the saturated two-loop reference

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap C14/C18. Li Botao, operator. OpenAI Codex `/root`,
21 December 2026. Input main
**1417d0d546ee23b37bd2d768cb760eff9366a16e**.

Merged PR #717 projected the terminal holonomy Fisher information to one
complete physical configuration-space score. This note computes that score
in the thermal angle convention of PRs #696 and #716. It corrects the
explanatory radial-coordinate formula in #717 and proves that the Weyl Haar
Jacobian and the chosen flat saturated finite-colour one-/two-loop reference
cancel algebraically in the complete-law relative score before any absolute
value or blocking. This is not a factorization theorem for the unrestricted
rough-field density: every deviation from the flat saturation factor and
constant-background loop potential remains in the defined remainder.

## 1. Correct thermal radial coordinate

The variable `theta` used in PRs #696 and #716 is not the fundamental
conjugacy angle. Put

\[
 \phi={\pi-\theta\over2},\qquad
 P=\cos\phi\,1+2\sin\phi\,n^iT_i,qquad
 T_i=-{\mathrm i\over2}\sigma_i .                            \tag{1}
\]

Thus `theta=0` is the charged thermal resonance and `theta=pi` is the
trivial holonomy. After transporting `n` to one chosen temporal link, left
multiplication in the direction `-n^iT_i` defines a physical radial field
`X`. Since multiplication by `exp(-t n^iT_i)` sends
`phi` to `phi-t/2`,

\[
                              X\theta=1.                       \tag{2}
\]

This corrects the factor and angle in equation (1) of PR #717. Its proofs
used only (2), so their conditional projection and terminal constants are
unchanged.

Change variables from the chosen temporal link to the Polyakov product `P`,
keeping the remaining links fixed. Haar invariance makes product Haar equal
to `dP` times the remaining product measure. In `(theta,n)` coordinates,

\[
 dP=C\cos^2(\theta/2)d\theta\,d\Omega(n),qquad
 \operatorname{div}X=\partial_\theta\log\cos^2(\theta/2)
                    =-\tan(\theta/2).                          \tag{3}
\]

The coordinate endpoints are Haar-null; only `theta=pi` is the trivial
central holonomy. Equations below are weak identities on the open Weyl
interval, with the same positive-regularization convention as PR #717.

## 2. A uniform one-/two-loop saturated reference

Retain PR #696's exact charged-saturation factor **on the flat
constant-holonomy comparator**

\[
 F_b(\theta)=\left\{\sin^2(\theta/2)
 \left[1+s_b^{-2}\cot^2(\theta/64)\right]\right\}^2,
 \qquad s_b={b+1\over2b}.                                     \tag{4}
\]

It satisfies `810000 <= F_b <= 4097^2`. Its resonance limit is finite and
strictly positive:

\[
 F_b(0)=1048576\,s_b^{-4}.                                    \tag{5}
\]

Let

\[
 W_1(\theta)={\pi^2\over12}-{\theta^2\over2}
                         +{\theta^3\over3\pi}.                \tag{6}
\]

For either the one-loop value `c=1` or any finite-colour two-loop multiplier
`35/36<c<=1`, define

\[
 q_{b,c}(\theta)d\theta=Z_{b,c}^{-1}
 \cos^2(\theta/2)F_b(\theta)e^{-cW_1(\theta)}d\theta.         \tag{7}
\]

PR #716's safe-arc and logarithmic-Sobolev proof remains valid uniformly in
this entire interval. Indeed `osc(cW_1)<=osc(W_1)`, so

\[
 \exp\{\operatorname{osc}(cW_1-\log F_b)\}
 <{6\,4097^2\over810000}<125,                                 \tag{8}
\]

and the same envelope used in PR #696 gives

\[
 q_{b,c}\{\pi/4\le\theta\le3\pi/4\}>{1\over2000}.           \tag{9}
\]

The all-mode flat terminal gap on this arc is unchanged because it is a
property of the terminal quadratic, not of the reference tilt.

## 3. Exact reference-score cancellation inside the complete law

Let `rho_b` be the density, relative to product Haar, of the complete
nonnegative terminal-top law for the chosen coefficient. It includes charged
saturation, accidental-kernel weight, the collar and the positive Majorana
exponent. Define the reference density relative to Haar and its logarithmic
remainder by

\[
 r_{b,c}(\theta)=F_b(\theta)e^{-cW_1(\theta)},\qquad
 H_{b,c}=\log\rho_b-\log r_{b,c}(\theta).                      \tag{10}
\]

Normalization constants do not affect derivatives. From (3), the complete
physical body score is

\[
 d_{b,X}=-\tan(\theta/2)+X\log\rho_b,                          \tag{11}
\]

whereas the reference marginal score is

\[
 \ell_{b,c}=\partial_\theta\log q_{b,c}
 =-\tan(\theta/2)+\partial_\theta\log F_b-cW_1'.              \tag{12}
\]

Subtracting before estimating proves the pointwise identity

\[
 \boxed{\quad
 d_{b,X}-\ell_{b,c}(\theta)=XH_{b,c}.
 \quad}                                                       \tag{13}
\]

Thus the `L^2` supplier in PR #717 is exactly

\[
 \boxed{\quad
 \mathcal C_{b,c}=E_b^{\rm top}[|XH_{b,c}|^2].
 \quad}                                                       \tag{14}
\]

The identity is also valid in the weak extended-value sense: regularize the
physical density by a positive density, use (13), and take the lower
semicontinuous limit. If the limit is infinite, the terminal implication is
vacuous rather than deleting the corresponding saturated or kernel sector.

Equation (13) is stronger than separately bounding the curvature terms in
PR #717. The Haar divergence cancels exactly. The chosen flat two-quartet
saturation reference cancels algebraically through `F_b`; no factorization
of the unrestricted density by `F_b` is asserted. Choosing the finite-colour multiplier

\[
 c_N=1-{3\over4\pi^2\log N}>{35\over36}                       \tag{15}
\]

also cancels the full constant-background two-loop reference force of PR
#677. Hence `XH_{b,c_N}` contains every difference from those chosen
references: lattice-to-continuum, transverse/rough-field, deviations of the
actual saturation from `F_b`, three-and-higher-loop, transported-image and
genuinely interacting terms. This is an identity defining the remainder; it
is not a perturbative factorization or a bound on it.

The resonance is not hidden in (13). The two singular derivatives inside
`partial_theta log F_b` cancel at leading order because

\[
 2\cot(\theta/2)
 -{s_b^{-2}\over16}
 {\cot(\theta/64)\csc^2(\theta/64)
  \over1+s_b^{-2}\cot^2(\theta/64)}=O(\theta),                \tag{16}
\]

consistent with the finite limit (5). Any remaining physical resonant
singularity is therefore charged to `XH_{b,c}`, not to a mismatched reference
coordinate.

## 4. Direct terminal theorem in remainder units

Repeating PR #716 with `q_{b,c}` and using (8)--(9), then applying PR #717's
conditional projection and (14), gives

\[
 \boxed{
 P_b^{\rm top}\{s_{\min}(D_b)\ge1/684\}
 >{1\over2000}-\sqrt{{125\over2}
       E_b^{\rm top}[|XH_{b,c}|^2]}-467856V_b^{\rm top}.}     \tag{17}
\]

Consequently,

\[
 \boxed{
 \sqrt{{125\over2}E_b^{\rm top}[|XH_{b,c_N}|^2]}
 +467856V_b^{\rm top}\le{1\over4000}
 \Longrightarrow
 P_b^{\rm top}\{s_{\min}(D_b)\ge1/684\}\ge{1\over4000}.}   \tag{18}
\]

If a source-preserving one-/two-loop remainder theorem proves

\[
 \|XH_{b,c_N}\|_{L^2(P_b^{\rm top})}
 \le C\beta_N^{-3/50},                                      \tag{19}
\]

then (17) uses exactly that translated amplitude. A persistent noncontact
remainder must still carry at least `beta_N^(3/50)` cyclic growth at fixed
relative strength to defeat it. The chiral/Kramers pairing must be used in
the physical derivative in (19) before absolute values; the protected local
anomaly insertion does not by itself identify the transported multilocal
remainder.

## 5. Scope and stress tests

* **Thermal resonance:** the flat charged saturation comparator is matched
  exactly; every unmatched rough-field or source-image resonance remains in
  the nonnegative norm (14).
* **Accidental kernels:** their weight remains in `rho_b`, and their downward
  spectral displacement remains explicitly in `V_b^top`.
* **Charged saturation:** `F_b` is the exact two-quartet factor only on the
  flat comparator, not a soft probe. Its difference from unrestricted
  saturation and all other source-image families remain in `H_{b,c}`.
* **Pressure:** an extensive log-pressure estimate does not imply (19).
* **Boundary:** (13) is an interior weak-score identity. It does not prove the
  endpoint flux approximation required for the signed-curvature equality in
  PR #717; route (14) instead takes the residual `L^2` norm as its supplier.

The proved results are the corrected radial lift (1)--(3), the uniform
two-loop reference extension (7)--(9), the exact relative-score cancellation
of the chosen reference contributions (13)--(14),
and the remainder-unit terminal reduction (17)--(18). The uniform physical
remainder estimate (19), the actual displacement, independent source/contact
families, C14--C18 closure, coupled trajectory, interacting limit, ledger and
score remain open. No conditional or finite result is claimed as full
interacting normalization.

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_radial_remainder_cancellation_dec21.py
```

for radial-coordinate, reference-score, resonance-cancellation, two-loop
constant and terminal-budget checks.

