# Exact Hellinger prediction budget with discarded conditional means

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, continuing
the complete-law two-list criterion of PR #631, 18 December 2026.

**Status.** The complete two-list Hellinger mismatch of #631 decomposes
exactly into a conditional square-root-count fluctuation and a physical
safe-flat prediction bias. Refining or discarding conditioning transfers the
variance of the conditional square-root-count mean between these two terms;
their sum is unchanged. The fluctuation has an exact two-history
representation. Uniform bounds on the two physical terms remain open. No
C14--C18 gate, interacting limit, or score is claimed.

## 1. Complete square-root count vector

At the fixed physical endpoint strength `a`, use the complete translated
endpoint top law of #631 and write

\[
 \nu_j={a^jb_j\over p_a},\qquad
 \Psi=(\sqrt{\nu_0},\ldots,\sqrt{\nu_l}),\qquad
 \|\Psi\|_2=1.                                                \tag{1}
\]

On the common zero-body set `p_a=0`, assign `Psi` any fixed unit vector.
That set has zero endpoint-law weight, so every expectation below is
independent of this convention.

Let

\[
 \Phi=(\sqrt{\pi_0},\ldots,\sqrt{\pi_l}),\qquad
 \|\Phi\|_2=1,
\]

be the corrected physical safe-flat predictor list from #617--#618. Every
source, charged contribution, seam and image multiplicity remains inside
`nu`; `Phi` is only a predictor and is not inserted into the endpoint
density.

Choose any physical conditioning sigma-algebra `G` that contains the
translated-origin and predictor data, so `Phi` is `G`-measurable. Define the
raw conditional square-root-count mean

\[
 R_G=E_a[\Psi\mid G].                                        \tag{2}
\]

The vector `R_G` has norm at most one but need not itself be the square root
of a probability list. It is a regression variable, not a replacement
source.

## 2. Exact fluctuation--prediction identity

Conditional Hilbert-space orthogonality gives

\[
 \boxed{\quad
 \mathcal H_a
 :=E_a\|\Psi-\Phi\|_2^2
 =\mathcal V_G+\mathcal P_G,
 \quad}                                                       \tag{3}
\]

where

\[
 \mathcal V_G=E_a\|\Psi-R_G\|_2^2
 =\sum_{j=0}^lE_a\operatorname{Var}_a(\sqrt{\nu_j}\mid G),   \tag{4}
\]

\[
 \mathcal P_G=E_a\|R_G-\Phi\|_2^2.                          \tag{5}
\]

There is no Cauchy loss in (3). The first term is the complete actual-list
fluctuation not predicted by `G`; the second is the squared bias of that
conditional mean from the safe-flat physical list. Deleting either term is
invalid.

If `Psi'` is a synthetic conditionally independent copy of `Psi` given `G`,
drawn from the same complete endpoint-source conditional law, then

\[
 \boxed{\quad
 \mathcal V_G={1\over2}E_a\|\Psi-\Psi'\|_2^2.
 \quad}                                                       \tag{6}
\]

Thus the fluctuation supplier is an exact two-list, two-history tilted
quantity and includes every coefficient sector. The copy is used only to
represent the variance: it is not a second physical source, doubled action,
extra normalization hypothesis, or pooling of construction routes. Identity
(6) is unavailable for two histories that do not share this `G`-conditioned
law.

## 3. Exact discarded-mean transfer

Let `G_0` be coarser than `G_1`, assume the physical predictor `Phi` is
already `G_0`-measurable, and write `R_i,V_i,P_i` for (2), (4), (5). The
Hilbert-space total-variance identity gives

\[
 \mathcal V_0=\mathcal V_1+\mathcal D_{10},\qquad
 \mathcal D_{10}=E_a\|R_1-R_0\|_2^2.                         \tag{7}
\]

The same orthogonality, now around `Phi`, gives

\[
 \mathcal P_1=\mathcal P_0+\mathcal D_{10}.                  \tag{8}
\]

Consequently

\[
 \mathcal V_0+\mathcal P_0
 =\mathcal V_1+\mathcal P_1=\mathcal H_a.                    \tag{9}
\]

The variance `D_10` of the discarded conditional mean is therefore retained
exactly: coarsening moves it from prediction bias into fluctuation, while
refining moves it in the opposite direction. This is the square-root-count
counterpart of the matrix prediction identity in #618.

## 4. Direct terminal-gap consequence

Keep the constants of #631,

\[
 0<\eta<\arccos {1\over4},\qquad
 c_\eta=\cos(\arccos(1/4)-\eta).                             \tag{10}
\]

Equations (3) and #631 give

\[
 \delta_\eta
 =1-{\mathcal V_G+\mathcal P_G\over2(1-c_\eta)}.             \tag{11}
\]

If `delta_eta>0`, then in original massless-vacuum units

\[
 {Z_0\over Z_a}\ge\delta_\eta\sin^2\eta,
 \qquad
 {Z_1\over Z_0}\le {a^{-l}\over\delta_\eta\sin^2\eta}.      \tag{12}
\]

With

\[
 \epsilon_\eta=a^l\delta_\eta\sin^2\eta,                   \tag{13}
\]

the actual unrestricted strength-one terminal law satisfies

\[
 P_1\{s_{\min}\ge\sqrt{\epsilon_\eta/2}\}
 \ge{\epsilon_\eta\over2-\epsilon_\eta}.                   \tag{14}
\]

Thus it is sufficient to prove any complete-law pair of estimates whose sum
obeys

\[
 \mathcal V_G+\mathcal P_G<2(1-c_\eta).                      \tag{15}
\]

## 5. Original-unit suppliers

The one-history terms use exactly one power of the complete endpoint density:

\[
 \mathcal V_G=1-E_a\|R_G\|_2^2,
 \qquad
 \mathcal P_G=E_a\|R_G-\Phi\|_2^2.                          \tag{16}
\]

Equation (6) is the corresponding conditionally independent two-history
representation under that same conditional product law. In coefficient form
its integrand is

\[
 \sum_{j=0}^l
 \left(sqrt{{a^jb_j\over p_a}}-
       \sqrt{{a^jb'_j\over p'_a}}\right)^2,                  \tag{17}
\]

with both complete physical histories, sources and density factors retained.
No individual low quartet is separated and no extensive pressure allowance
is used.

If a one- or two-loop calculation with a uniform nonlinear remainder, or a
cyclic prediction estimate, proves

\[
 \mathcal V_G+\mathcal P_G=O(\beta^{-3/50}),                 \tag{18}
\]

then the full translated power reaches `mathcal H_a` with no square-root
loss. A persistent noncontact fluctuation or bias at fixed relative strength
still needs at least `beta^(3/50)` cyclic growth to defeat (18). Classical
dimensions and the extensive clipped-pressure error do not imply either
term.

## 6. Physical scope

The conditioning must preserve the physical predictor data; otherwise (8)
does not apply with the same `Phi`. The raw mean `R_G` is never interpreted
as a new terminal source or probability list. All disconnected index
components, thermal resonances, and exact or accidental kernel sectors with
positive endpoint body remain in `Psi` and the endpoint expectations,
together with charged-sector contributions and image multiplicities. Common
zero bodies remain zero-weight. Independent insertions that can saturate such
a zero body are not controlled by this endpoint-body identity. Square roots
make zero coefficient sectors on a positive body harmless without a spectral
inverse.

Neither (3) nor (6) supplies a numerical interacting bound. The theorem
only reorganizes the exact complete-law target of #631 into fluctuation and
prediction suppliers while retaining discarded means. It proves no coupled
trajectory, C14--C18 gate, or continuum theorem by itself.

## 7. Reproduction

Run

```sh
python3 n1/research/overlap_adjoint_20261205/check_overlap_hellinger_prediction_dec18.py
```

The checker verifies (3), the conditional two-history identity (6), nested
conditioning (7)--(9) with a nonzero discarded-mean term, varying physical
predictors, exact-zero count sectors, and the terminal-gap constants.

## 8. Independent review

- Technical review: `/root/averaged_comparator_technical`, PASS after
  checking the regression identity, two-history factor, nested-conditioning
  signs, #631 constants, original-unit forms, beta exponent and checker.
- Scope review: `/root/averaged_comparator_scope`, SCOPE PASS after requiring
  and checking the zero-body convention, positive-body kernel qualification,
  independent saturating-insertion exclusion and synthetic same-source
  conditional-copy wording. The review also checked predictor measurability,
  discarded means, resonance, charged/image terms, no pooling and
  no-gate/no-score scope.



