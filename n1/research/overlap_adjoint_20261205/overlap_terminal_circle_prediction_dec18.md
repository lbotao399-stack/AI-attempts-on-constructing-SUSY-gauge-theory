# Terminal-circle prediction gives a direct unrestricted vacancy bound

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, 18 December
2026, continuing PRs #618 and #631--#633.

**Status.** The complete count-list Hellinger mismatch is bounded by one half
of a same-strength terminal-matrix square. That square has the exact
one-power variance--prediction decomposition of #618, including every
discarded conditional mean. More strongly, a fixed matrix-square margin below
`15/4` gives a direct positive lower bound on the zero-count probability and
hence a fixed least-singular-value event in the unrestricted strength-one
terminal law. A uniform interacting estimate of the matrix square remains
open. No C14--C18 gate, continuum limit, or score is claimed.

## 1. Same-strength physical terminal matrices

Fix the active polynomial strength

\[
 0<a\le\left({a_h\over256\sqrt l}\right)^2,
 \qquad l=3\cdot32^4.                                      \tag{1}
\]

It is the square of the amplitude convention in #613. In the common
translated physical terminal frame let

\[
 A=A_a(U),\qquad B=A_a(H_{\rm flat}(U)),                    \tag{2}
\]

where `A` is the actual complete terminal quadratic and `B` is the corrected
safe-flat predictor. Use the measurable fixed nonresonant flat extension of
#633 outside the averaged-holonomy safe chart. The extension is predictor-only
and is not inserted into the endpoint density.

The exact terminal-circle identities are

\[
 \operatorname {Re}A=A^*A=AA^*,\qquad
 \operatorname {Re}B=B^*B=BB^*.                            \tag{3}
\]

Thus `A` and `B` are normal contractions. Write their squared singular values
once per exact adjoint quartet as `v_1,...,v_l` and `w_1,...,w_l`. At this
same strength the complete coefficient-count Bernoulli probabilities are

\[
 q_r=1-v_r,qquad q_r^{\rm flat}=1-w_r.                    \tag{4}
\]

All transported physical rows, thermal seam signs, charged copies and image
multiplicities remain in `A` and its quartet list.

The reviewed safe-flat count bound gives

\[
 m(B):=\sum_{r=1}^l(1-w_r)\le {1\over16}.                 \tag{5}
\]

In particular

\[
 \sigma_{\min}(B)^2\ge {15\over16},\qquad
 \|1-B\|_{\rm HS}^2=4m(B)\le {1\over4}.                   \tag{6}
\]

## 2. Mirsky bridge from count Hellinger to matrices

Order `v_r,w_r` in the same direction. Hellinger data processing from the
independent Bernoulli configurations to their total counts gives

\[
 h^2(\nu,\pi)
 \le\sum_{r=1}^l\left[
   (\sqrt {v_r}-\sqrt {w_r})^2
  +(\sqrt {1-v_r}-\sqrt {1-w_r})^2\right].                 \tag{7}
\]

Each singular value of `A` and `B` has quartet multiplicity four. Mirsky's
singular-value inequality therefore gives

\[
 \sum_r(\sqrt {v_r}-\sqrt {w_r})^2
 \le {1\over4}\|A-B\|_{\rm HS}^2.                          \tag{8}
\]

The circle identity also gives

\[
 (1-A)^*(1-A)=1-A^*A,
 \qquad (1-B)^*(1-B)=1-B^*B.                               \tag{9}
\]

Hence the singular values of `1-A` and `1-B` are respectively
`sqrt(1-v_r)` and `sqrt(1-w_r)`, again with multiplicity four. Applying
Mirsky to these two matrices gives

\[
 \sum_r(\sqrt {1-v_r}-\sqrt {1-w_r})^2
 \le {1\over4}\|A-B\|_{\rm HS}^2.                         \tag{10}
\]

Combining (7)--(10) proves the samplewise theorem

\[
 \boxed{\quad
 h^2(\nu,\pi)\le {1\over2}\|A-B\|_{\rm HS}^2.
 \quad}                                                     \tag{11}
\]

The constant is sharp: for one quartet, `A=0` and `B=1` give equality two
after the fourfold terminal multiplicity is included. No eigenvector
matching, simultaneous diagonalization, spectral derivative, or inverse is
used.

On a common endpoint body with `p_a=0`, assign `nu` any fixed normalized
list. Such bodies have zero endpoint-law weight. Positive-body exact and
accidental kernel blocks remain in (3)--(11). Independent insertions that can
saturate a common zero body are not controlled by this endpoint-body theorem.

## 3. Exact one-power variance--prediction identity

Let `G` contain the translated physical origin, frame/seam data and the
safe-flat comparator, so `B` is `G`-measurable. Define

\[
 M_G=E_a[A\mid G],\qquad
 V_G=E_a[(A-M_G)^*(A-M_G)\mid G].                            \tag{12}
\]

Conditional Hilbert-space orthogonality gives

\[
 \boxed{\quad
 L_G:=E_a\|A-B\|_{\rm HS}^2
 =E_a\operatorname {Tr}V_G+E_a\|M_G-B\|_{\rm HS}^2.
 \quad}                                                     \tag{13}
\]

Thus (11) yields

\[
 \mathcal H_a\le {L_G\over2}.                              \tag{14}
\]

Both positive terms in (13) use one power of the complete physical endpoint
density in original massless-vacuum units. The first is the full chiral
matrix variance and the second is the physical matrix prediction bias.

For nested conditioning `G_0` contained in `G_1`, with `B` already
`G_0`-measurable, put

\[
 D_{10}=E_a\|M_1-M_0\|_{\rm HS}^2.                          \tag{15}
\]

Then

\[
 E_a\operatorname {Tr}V_0=E_a\operatorname {Tr}V_1+D_{10},
 \qquad
 E_a\|M_1-B\|_{\rm HS}^2=E_a\|M_0-B\|_{\rm HS}^2+D_{10}.
                                                                    \tag{16}
\]

Consequently `L_{G_0}=L_{G_1}`. Refining moves the discarded-mean square from
variance into prediction; coarsening moves it back. It is never deleted.

## 4. Direct vacancy lower bound below `15/4`

The Hellinger consequence (14) is not the sharpest use of `L_G`. Put

\[
 b=\sqrt{15/16}.                                             \tag{17}
\]

Choose fixed constants satisfying

\[
 L_G<R<4b^2={15\over4}.                                    \tag{18}
\]

On the event `||A-B||_HS^2<=R`, the fourfold smallest-singular-value term in
Mirsky gives

\[
 \sigma_{\min}(A)\ge b-\frac{\sqrt R}{2},
 \qquad
 d_R:=\left(b-\frac{\sqrt R}{2}\right)^2>0.                \tag{19}
\]

The terminal circle and the Hilbert--Schmidt triangle inequality give

\[
 m(A)={1\over4}\|1-A\|_{\rm HS}^2
 \le\left({1\over4}+{\sqrt R\over2}\right)^2=:M_R.        \tag{20}
\]

Thus every `v_r>=d_R` and `sum_r(1-v_r)<=M_R`. Concavity of `log` on
`[d_R,1]` gives

\[
 \log v\ge {1-v\over1-d_R}\log d_R,
 \qquad
 \prod_{r=1}^lv_r\ge d_R^{M_R/(1-d_R)}.                    \tag{21}
\]

Markov's inequality and the exact zero-count identity now give the direct
original-unit lower bound

\[
 \boxed{\quad
 {Z_0\over Z_a}=E_a\prod_{r=1}^lv_r
 \ge K_R:=\left(1-{L_G\over R}\right)
 d_R^{M_R/(1-d_R)}>0.
 \quad}                                                     \tag{22}
\]

This requires only a fixed strict margin below `15/4`; it does not use the
Hellinger event threshold.

Since the exact degree-`l` strength polynomial has nonnegative coefficients,
`Z_a>=a^lZ_1`. Put

\[
 \epsilon_R=a^lK_R.                                        \tag{23}
\]

The unrestricted strength-one vacancy identity and the bounded-variable
estimate then give

\[
 \boxed{\quad
 P_1\{s_{\min}(A_1)\ge\sqrt{\epsilon_R/2}\}
 \ge {\epsilon_R\over2-\epsilon_R}.
 \quad}                                                     \tag{24}
\]

Equations (18)--(24) are the requested fixed positive threshold and
probability whenever the matrix prediction budget is bounded uniformly in
the cutoff.

## 5. Physical and perturbative scope

Thermal resonance remains inside both positive terms of (13). Positive-body
topological and accidental kernels contribute zero singular values and are
charged by the same matrix square. Every charged quartet and image copy
appears four times in the Hilbert--Schmidt norm and once in the count and
vacancy products; the factors in (8), (10), and (19) account for this exactly.
Disconnected positive-body index components require no path or pooling.

At a regular nonresonant flat chart, `L_G` can be attacked directly at one or
two loops. Such a calculation must preserve the transported physical rows
and prove a uniform nonlinear remainder for chart exits, thermal resonance
and kernel tails. A complete-law estimate

\[
 L_G=O(\beta^{-3/50})                                      \tag{25}
\]

transfers the full translated gain without a square-root loss. A persistent
noncontact variance or prediction term at fixed relative strength needs at
least `beta^(3/50)` cyclic growth to defeat (25). The extensive clipped
pressure error does not control either term in (13).

## 6. Reproduction

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_terminal_circle_prediction_dec18.py
```

The checker verifies terminal-circle normality, both Mirsky bounds, complete
Poisson-binomial pushforwards, the sharp constant in (11), aligned and
noncommuting terminal matrices, exact kernels, repeated charged/image
factors, the regression and discarded-mean identities, and (19)--(24).
These are finite algebraic checks, not an interacting gauge quadrature.

## 7. Independent review

- Technical review: `/root/averaged_comparator_technical`, final PASS after
  checking the same-strength convention, circle/complement identities,
  Hellinger direction, both Mirsky constants, quartet multiplicity,
  regression and nested-conditioning signs, direct vacancy constants,
  nonnegative strength-polynomial comparison, terminal-event constant and
  expanded checker.
- Scope review: `/root/averaged_comparator_scope`, final SCOPE PASS after
  checking the complete physical source, common translated frame/seam/origin,
  predictor-only extension, zero-body and saturating-insertion qualifications,
  positive-body kernels, resonance, charged/image sectors, disconnected
  components, conditional perturbative language, no pooling and no gate or
  score claim.

