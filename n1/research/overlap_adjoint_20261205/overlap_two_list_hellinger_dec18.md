# A complete-law two-list Hellinger criterion for terminal normalization

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, continuing
PRs #629--#630, 18 December 2026.

**Status.** The actual conditional chiral-count list can be compared directly
with the corrected safe-flat physical predictor list, without choosing a
gauge path or restricting to one index component. A fixed complete-law
Hellinger mismatch below an explicit constant gives a uniform normalization
margin and an explicit fixed terminal least-singular-value event. The
required interacting mismatch bound remains open. No C14--C18 gate,
continuum limit, or score is claimed.

## 1. Actual and predictor count lists

Fix the complete physical endpoint strength `0<a<=1`. For a sample `(s,U)`
of the translated-origin endpoint top law, use the exact nonnegative chiral
strength polynomial

\[
 p_a(s,U)=\sum_{j=0}^l a^j b_j(s,U),\qquad
 \nu_j(s,U)={a^j b_j(s,U)\over p_a(s,U)},qquad
 l=3\cdot32^4.                                                \tag{1}
\]

The list `nu=(nu_0,...,nu_l)` is a probability vector and

\[
 \nu_0={p_0\over p_a},\qquad m_a=\sum_{j=0}^l j\nu_j.         \tag{2}
\]

All physical sources, charged sectors, thermal seam data and image
multiplicities remain in the coefficients. Density-zero samples have zero
endpoint-law weight and need no arbitrary list value.

Let `pi=(pi_0,...,pi_l)` be the count list of the corrected safe-flat
physical predictor attached to the same translated origin and admitted
holonomy data, as in #617--#618. This is a predictor built from the physical
source, not a soft probe. The reviewed safe-flat mark bound is pointwise:

\[
 \sum_{j=0}^l j\pi_j\le {1\over16},\qquad
 \pi_0\ge {15\over16}.                                      \tag{3}
\]

No assumption that `pi` is independent of `(s,U)` is used below.

## 2. Two-list affinity and the endpoint event

Define the samplewise Hellinger affinity and squared mismatch

\[
 C(s,U)=\sum_{j=0}^l\sqrt{\pi_j\nu_j},\qquad
 h^2(s,U)=\sum_{j=0}^l(\sqrt{\nu_j}-\sqrt{\pi_j})^2
          =2(1-C).                                           \tag{4}
\]

Both square-root lists are unit vectors in the nonnegative sphere. Fix

\[
 0<\eta<\arccos {1\over4},\qquad
 q_\eta=\arccos {1\over4}-\eta,qquad
 c_\eta=\cos q_\eta.                                       \tag{5}
\]

If `C>=c_eta`, their spherical distance is at most `q_eta`. By (3) and the
spherical triangle inequality,

\[
 \arccos\sqrt{\nu_0}
 \le \arcsin {1\over4}+q_\eta={\pi\over2}-\eta.
\]

Therefore the two-list event has the pointwise consequence

\[
 \boxed{\quad C\ge c_\eta\quad\Longrightarrow\quad
 \nu_0\ge\sin^2\eta.\quad}                                  \tag{6}
\]

This includes accidental zeros and exact terminal kernels because (4) uses
only the nonnegative coefficient lists. It does not cross a spectral chart.

## 3. Complete-law mismatch and normalization

Let `E_a` denote expectation under the unrestricted translated-origin
endpoint top law and put

\[
 \mathcal H_a=E_a h^2=2(1-E_aC).                              \tag{7}
\]

Since `0<=C<=1`, the elementary bounded-variable estimate gives

\[
 P_a\{C\ge c_\eta\}
 \ge 1-{\mathcal H_a\over2(1-c_\eta)}.                       \tag{8}
\]

Indeed `E_aC<=c_eta+(1-c_eta)P_a{C>=c_eta}`. Thus, whenever

\[
 \delta_\eta:=1-{\mathcal H_a\over2(1-c_\eta)}>0,            \tag{9}
\]

equations (2), (6) and (8) give

\[
 {Z_0\over Z_a}=E_a\nu_0
 \ge\delta_\eta\sin^2\eta.                                 \tag{10}
\]

Since the exact degree-`l` partition polynomial has nonnegative
coefficients, `Z_a>=a^l Z_1`. Consequently

\[
 \boxed{\quad
 {Z_1\over Z_0}\le
 {a^{-l}\over\delta_\eta\sin^2\eta}.
 \quad}                                                       \tag{11}
\]

Unlike the path criterion of #630, (7)--(11) have no path-existence
probability and no connected-component loss. Every endpoint sample enters
the same expectation.

## 4. Explicit terminal least-singular-value event

Set

\[
 \epsilon_\eta=a^l\delta_\eta\sin^2\eta.                    \tag{12}
\]

The exact vacancy identity under the actual strength-one terminal top law is

\[
 {Z_0\over Z_1}=E_1\prod_{i=1}^l v_i,                        \tag{13}
\]

where the squared singular values are counted once per quartet. Equations
(11)--(13) yield

\[
 \boxed{\quad
 P_1\left\{s_{\min}\ge\sqrt{\epsilon_\eta/2}\right\}
 \ge {\epsilon_\eta\over2-\epsilon_\eta}.
 \quad}                                                       \tag{14}
\]

Thus any cutoff-uniform mismatch satisfying (9) proves the requested fixed
positive threshold and probability in the unrestricted terminal law.

## 5. Original-unit two-list integral

The affinity in (7) is an explicit complete-source tilted integral:

\[
 Z_aE_aC
 =\sum_{j=0}^l\int
 \sqrt{\pi_j(s,U)\,p_a(s,U)\,a^jb_j(s,U)}\,
 d\mu_\beta\,{ds\over|S|}.                                   \tag{15}
\]

Equivalently,

\[
 Z_a\mathcal H_a
 =\int p_a\sum_j(\sqrt{\nu_j}-\sqrt{\pi_j})^2
 d\mu_\beta\,{ds\over|S|}.                                 \tag{16}
\]

Equations (15)--(16) use one power of the complete endpoint density and the
original massless-vacuum normalization. They retain fluctuations of every
conditional count list; replacing the random actual list by only its
conditional mean would be a different and insufficient estimate.

## 6. Prediction interfaces without discarded means

For any intermediate physical predictor list `rho`, the Euclidean triangle
inequality and `(x+y)^2<=2x^2+2y^2` give

\[
 \mathcal H_a
 \le2E_a\sum_j(\sqrt{\nu_j}-\sqrt{\rho_j})^2
   +2E_a\sum_j(\sqrt{\rho_j}-\sqrt{\pi_j})^2.                \tag{17}
\]

The first term retains the fluctuations discarded when passing to `rho`;
the second is its prediction bias relative to the safe-flat list. Neither
may be deleted. A coarser but sometimes accessible bound is

\[
 \mathcal H_a\le E_a\sum_j|\nu_j-\pi_j|,                     \tag{18}
\]

because `(sqrt(x)-sqrt(y))^2<=|x-y|`. These are complete-list inequalities:
no individual low quartet is inferred from an extensive pressure estimate.

If cyclic transport or a one-/two-loop calculation with a bounded remainder
supplies

\[
 \mathcal H_a=O(\beta^{-3/50}),                              \tag{19}
\]

then `delta_eta` tends to one for every fixed `eta`; no square-root loss of
the translated power occurs. A persistent noncontact list mismatch at fixed
relative strength still needs at least `beta^(3/50)` cyclic growth to defeat
(19). Classical dimensions and the extensive clipped-pressure error do not
prove (19).

## 7. Physical scope

The predictor list must be the corrected physical safe-flat comparator of
#617--#618 with the same origin, holonomy and source conventions. An
arbitrary convenient reference distribution would not justify (3). The
two-list tilt in (15) is a diagnostic of the admitted source family, not a
replacement source or soft probe.

Thermal resonance can enlarge `mathcal H_a`. Exact kernels, accidental
coefficient zeros and disconnected index components remain in the endpoint
expectation. All charged-sector contributions and image multiplicities
remain in the coefficients `b_j`; no independent charged-sector saturation
bound is proved. The theorem gives a full interacting conclusion only after
a cutoff-uniform estimate satisfying (9) is proved under the complete
physical gauge law. It does not establish trajectory matching or any
C14--C18 gate by itself.

## 8. Reproduction

Run

```sh
python3 n1/research/overlap_adjoint_20261205/check_overlap_two_list_hellinger_dec18.py
```

The checker verifies the sharp sphere geometry, the bounded-variable
probability constant, complete endpoint coefficient ensembles, the
terminal-gap probability, varying physical predictor lists, all-count-sector
zeros and both prediction inequalities. The fixtures are algebraic
diagnostics, not a Wilson/overlap interacting quadrature.

Some random predictor fixtures impose the exact geometric consequence
`pi_0>=15/16` rather than separately realizing the stronger physical mark
bound in (3); the sharp fixture saturates the full mark anchor.

## 9. Independent review

- Technical review: `/root/bounded_mark_technical_review`, PASS after
  checking the #617--#618 and #629--#630 inputs, sphere constant, probability
  direction, partition ratios, terminal-gap constant, tilted identities,
  prediction inequalities, zero/kernel treatment, beta exponent and checker.
- Scope review: `/root/bounded_mark_scope_review`, SCOPE PASS after checking
  the physical samplewise predictor, complete endpoint law, disconnected
  sectors, seam, kernels, charged/image contributions, discarded prediction
  fluctuations, no pooling and no-gate/no-score conclusion.



