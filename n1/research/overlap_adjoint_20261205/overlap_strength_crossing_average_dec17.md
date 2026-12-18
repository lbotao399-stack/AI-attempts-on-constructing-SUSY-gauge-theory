# Chiral crossing average recovers a square-root strength gain

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization.  This note continues the
complete-density one-power estimate of PR #625.

**Status.**  In the exact local normal form of one isolated terminal
quartet crossing, integration in the crossing coordinate improves the
density-weighted mixed strength-score cost by another half power.  After
the Fisher factor `u^2=a^4`, the contribution is proportional to
`sqrt(u)=a` times the physical terminal visibility.  This is an exact
spectral-averaging supplier, not yet a theorem that the unrestricted
Wilson/overlap law admits uniform crossing charts.  No normalization gate,
continuum limit, or score is claimed.

## 1. Physical quartet normal form

Let `theta` be a real coordinate transverse to an isolated chiral
quartet crossing and let `tau>0` be its terminal visibility.  The circle
normal form is

\[
 A_u(\theta)={\theta\over\theta+i\sqrt u\,\tau},\qquad
 |A_u(\theta)|^2={\theta^2\over\theta^2+u\tau^2}.           \tag{1}
\]

The vacuum quartet factor is `theta^2`; insertion of the complete
physical terminal source replaces it by

\[
 p_u(\theta)=g_u(\theta)(\theta^2+u\tau^2),                  \tag{2}
\]

where `g_u(\theta,\xi)` contains the complete spectator density, the
common gauge weight, and the coarea Jacobian; the latter two factors are
independent of `u`.  Equation (2) is the local version of
`p_u=p_c[v+u(1-v)]`: since
`v=\theta^2/(\theta^2+\tau^2)`, the full-strength factor
`theta^2+\tau^2` cancels its denominator exactly.

No source has been replaced.  The variables `theta` and `tau` are
coordinates of an actual terminal quartet of the complete transported
source, not an inserted probe.  No field, colour, momentum, or source
component is projected out.  The normal form keeps the physical top density,
including the quartet multiplicity already absorbed into its one positive
factor.

## 2. Constant-visibility crossing

First let the physical link-path parameter be `t=theta`, with `tau`
fixed.  The isolated-quartet contribution to the mixed strength score is

\[
 q_u(\theta)
 =\partial_u\partial_\theta\log(\theta^2+u\tau^2)
 =-{2\theta\tau^2\over(\theta^2+u\tau^2)^2}.               \tag{3}
\]

For `0\le g_u(\theta)\le G`,

\[
 \begin{aligned}
 \int_{\mathbb R}p_u(\theta)q_u(\theta)^2\,d\theta
 &\le4G\tau^4\int_{\mathbb R}
 {\theta^2\,d\theta\over(\theta^2+u\tau^2)^3}\\
 &={\pi G\tau\over2u^{3/2}}.                                 \tag{4}
 \end{aligned}
\]

Therefore

\[
 \boxed{\;
 u^2\int_{\mathbb R}p_u q_u^2\,d\theta
 \le {\pi\over2}G\tau\sqrt u .
 \;}                                                          \tag{5}
\]

The equality fixture with constant `g_u=G` on the whole real line proves
sharpness only in the scalar crossing algebra.  It does not assert that an
actual finite Wilson/overlap chart has constant spectator or covers the
whole line.  A finite physical chart obtains the upper bound by extending
its nonnegative integrand by zero.

## 3. Moving visibility and an arbitrary physical direction

Along a differentiable link path let

\[
 \dot\theta=\partial_t\theta,\qquad
 \dot\tau=\partial_t\tau
\]

at the chart point.  These velocities may depend on the fibre coordinate
`theta`.  The isolated-quartet mixed score is

\[
 q_u(\theta)
 ={2\theta\tau(\theta\dot\tau-\tau\dot\theta)
   \over(\theta^2+u\tau^2)^2}.                               \tag{6}
\]

If both velocities are constant along the `theta` fibre and the spectator
is constant, `g_u=G`, the cross term is odd and exact integration gives

\[
 u^2\int_{\mathbb R}p_u q_u^2\,d\theta
 ={\pi G\tau\over2}\dot\theta^2\sqrt u
  +{3\pi G\tau\over2}\dot\tau^2u^{3/2}.                    \tag{7}
\]

For a general fibre-dependent direction and an arbitrary measurable
spectator satisfying `0\le g_u\le G`, use
`|x-y|^2\le2x^2+2y^2` before integration:

\[
 \begin{aligned}
 u^2\int p_uq_u^2\,d\theta
 &\le8Gu^2\tau^4\int
 {\theta^2\dot\theta(\theta)^2
  \over(\theta^2+u\tau^2)^3}\,d\theta\\
 &\quad+8Gu^2\tau^2\int
 {\theta^4\dot\tau(\theta)^2
  \over(\theta^2+u\tau^2)^3}\,d\theta .
 \end{aligned}
\]

Taking fibre suprema and using the two exact scalar integrals gives

\[
 \boxed{\;
 u^2\int_{\mathbb R}p_u q_u^2\,d\theta
 \le \pi G\tau\|\dot\theta\|_{\infty,\theta}^2\sqrt u
      +3\pi G\tau\|\dot\tau\|_{\infty,\theta}^2u^{3/2}.
 \;}                                                          \tag{8}
\]

The visibility derivative is therefore better by an additional power of
`u`.  Neither estimate contains an inverse power of `tau`.

## 4. Complete-law supplier

For the complete density the mixed score is the sum of its actual quartet
contributions,

\[
 \partial_u\partial_t\log p_u=\sum_r q_{u,r}.               \tag{9}
\]

For several isolated quartets, Cauchy--Schwarz gives
`(sum_r q_r)^2\le l sum_r q_r^2`, with the fixed terminal quartet count
`l=3*32^4`.  Applying (8) chart by chart reduces the complete
strength-score Fisher term to a visibility-weighted coarea budget of the
form

\[
 {1\over Z_u}\int d\xi\,
 G(\xi)\sum_r\tau_r(\xi)
 [\|\dot\theta_r\|_{\infty,\theta}^2\sqrt u
  +3\|\dot\tau_r\|_{\infty,\theta}^2u^{3/2}],             \tag{10}
\]

up to the fixed factor `pi*l`.  Here `xi` denotes the remaining gauge
coordinates and `G` must include the actual coarea Jacobian, spectator
top factors, transported rows, thermal seam, charged sectors, and all image
multiplicities.

The spectator bound, coarea Jacobian, and chart-overlap multiplicity must
be uniform in `u` over the used strength interval and uniform in the
cutoff.  Otherwise they can erase the displayed square-root power.

If the translated/cyclic estimate supplies the uniform bound

\[
 {1\over Z_u}\int G\sum_r\tau_r
 (\|\dot\theta_r\|_{\infty,\theta}^2+
  \|\dot\tau_r\|_{\infty,\theta}^2)\,d\xi
 \le C\beta^{-3/50},
\]

then (10) yields the conditional chartwise combined gain
`C sqrt(u) beta^{-3/50}`.  A persistent noncontact term at fixed
relative strength still needs at least `beta^{3/50}` cyclic growth.
The extensive clipped-pressure error does not imply the coarea estimate.

## 5. Exact boundary of the result

The missing physical theorem is now specific: construct a uniformly
locally finite family of crossing charts for the actual terminal quadratic
under the complete gauge law, with bounded coarea Jacobians and spectators,
and control overlaps where several quartets cross simultaneously.  All
bounds and the chart multiplicity must be uniform in both strength and
cutoff.

- **Thermal resonance:** clustered or tangent crossings can destroy a
  uniform transverse coordinate and remain outside the proved supplier.
- **Accidental kernels:** the normal form includes `theta=0`, but a
  nonisolated kernel or vanishing visibility `tau=0` requires a separate
  chart or the bounded-mark fallback of PR #619.
- **Charged-sector saturation:** equations (1)--(10) apply to each charged
  or neutral quartet; no sector is projected out.  Uniform charged
  multiplicity and chart overlap remain to be proved.
- **Density-zero fields:** (2)--(10) are extended by zero in the
  density-weighted score integral; their bounded mark remains in PR #619.

Thus the calculation is stronger than the pointwise estimate of PR #625,
but it is not a full interacting bound until the coarea supplier in (10) is
proved in original massless-vacuum units.

## 6. Reproduction

Run

```sh
python3 n1/research/overlap_adjoint_20261205/check_overlap_strength_crossing_average_dec17.py
```

The checker verifies (3), the exact integrals (4) and (7), the arbitrary
spectator and fibre-dependent velocity bound (8), and the powers of `u`,
`tau`, `dot(theta)`, and `dot(tau)`.  It does not test the
multi-quartet coarea construction.

## 7. Independent review

- Technical review: `/root/origin_fisher_technical`, PASS after checking
  the quartet density, mixed score, exact integral constants,
  fibre-dependent bounds, multi-quartet factor, and checker output.
- Scope review: `/root/origin_fisher_scope`, SCOPE PASS after checking the
  actual complete source, spectator density, uniformity requirements,
  diagnostic-only equality fixture, resonance and kernel boundaries,
  charged/image sectors, and no-gate/no-score conclusion.
