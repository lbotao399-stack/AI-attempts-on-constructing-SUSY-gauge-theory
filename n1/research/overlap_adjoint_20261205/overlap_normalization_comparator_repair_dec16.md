# Operator-event normalization and the four-holonomy comparator

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, C18 at B08.5.  Li Botao, human operator.  OpenAI Codex,
16 December 2026.  Input main
`397427bbd188951c91b805dde453ac65c30004ca`.

This note repairs the comparator used in
[`overlap_toron_smooth_test_dec16.md`](overlap_toron_smooth_test_dec16.md)
and inherited by
[`overlap_toron_perturbative_margin_dec16.md`](overlap_toron_perturbative_margin_dec16.md).
Those sufficient theorems are algebraically correct, but their comparator
sets all spatial torons to one.  Consequently their Hilbert--Schmidt
hypothesis can fail already on an exactly flat, safely gapped field.  The
correct comparator retains all four flat holonomies.  More directly, the
normalization gate is exactly an operator-norm probability statement.

The spatial-toron counterexample and the normal-form route were discovered
concurrently in open PR
[#600](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/600),
claude_c14_20261216/clause3_normalization.md (Claude Opus 5.5).
The present work independently replays the counterexample, extracts the
source-preserving operator-event theorem, and repairs the already-merged
#606/#607 statements on main; it does not claim the concurrent reference-law
work as a new result.

## 1. Exact normal form of the terminal quadratic

Let `Q=Q_c`, `QQ*=1`, and let

$$
 L=D+\alpha Q^*Q,\qquad
 A=(1+\alpha)(1-\alpha QL^{-1}Q^*),\qquad
 x={\alpha\over1+\alpha}={2\over c+1}.
$$

For invertible overlap `D`, the Ginsparg--Wilson circle gives

$$
 \operatorname{Re}D^{-1}=1.
$$

Thus, with the actual physical source retained,

$$
 QD^{-1}Q^*=1+iY,\qquad
 Y=Q\operatorname{Im}(D^{-1})Q^*=Y^*.
$$

Woodbury now gives the exact identity

$$
 \boxed{A=(1+ixY)^{-1},\qquad
 \sigma_{\min}(A)^{-2}=1+x^2\|Y\|_{\rm op}^2.}                 \tag{1}
$$

If `D` has a kernel, the already-proved injectivity of `Q` on that kernel
gives `ker A=Q ker D`, hence `sigma_min(A)=0`.

Let `mu_c` be the unrestricted terminal top law.  Therefore the direct
normalization gate is equivalent to

$$
 \boxed{\exists K<\infty,\ \epsilon>0\ \ \forall N:\quad
 \Pr_{\mu_c}\{\det D\ne0,\ x\|Q\operatorname{Im}(D^{-1})Q^*\|_{\rm op}
 \le K\}\ge\epsilon .}                                       \tag{2}
$$

Indeed (2) is the least-singular-value event with
`tau^2=(1+K^2)^(-1)`.  The one-power prediction inequality then gives

$$
 \boxed{{Z_c\over Z_0}\le
 \left({1+K^2\over\epsilon}\right)^{3\cdot32^4}.}             \tag{3}
$$

Equations (1)--(3) include accidental kernels, topological saturation and
the complete projected terminal mass.  They do not replace the missing
probability estimate by a pressure or logarithmic moment: any positive
mu_c-probability of a kernel or topological sector makes
`E log sigma_min(A)=-infinity`.

## 2. Why the temporal-only flat comparator is not viable

The comparator in the two preceding notes keeps the physical temporal
Polyakov conjugacy class but sets all spatial links equal to one.  Consider
instead the exactly flat connection

$$
 U_0=1,\qquad U_1=\exp(i\vartheta\sigma_3/N),\qquad U_2=U_3=1.
$$

Its temporal angle is safely nonresonant, so the cutoff is one and the
actual terminal quadratic is gapped.  Nevertheless the terminal blocking
depends on the spatial angle.  A frame-free partial Mirsky bound, using
the exact alias sums for every low mode, gives at `vartheta=0.1`

$$
 \|A_{\rm flat}(0,\vartheta,0,0)
       -A_{\rm flat}(0,0,0,0)\|_{\rm HS}^2
 \ge
 \begin{cases}
 2.30\,10^{-4},&c=3,\\
 2.53\,10^{-4},&c=9,\\
 2.21\,10^{-4},&c=27.
 \end{cases}                                                    \tag{4}
$$

For every `0<h<H<pi`, the old threshold obeys

$$
 {p g_h^2\over16}\le {1\over16\cdot97^2}
 =6.642576\,10^{-6}.                                           \tag{5}
$$

Thus the old Hilbert--Schmidt sufficient hypothesis fails by more than a
factor of thirty even at this flat safe point, while the desired
least-singular-value event holds.  This is not a counterexample to the
normalization gate or to the implication proved in the preceding notes;
it is a counterexample to using that particular sufficient hypothesis as
a perturbative target.  The accompanying replay checks (1), (4), and (5).

## 3. Four-holonomy repair

Choose measurably a nearest commuting flat connection `H_tilde(U)`.  In
its Cartan frame define `H_sharp(U)` by retaining its three spatial flat
angles and replacing only its temporal angle by the conjugacy angle of
the **physical** temporal Polyakov loop at the terminal-source base point.
No soft or projected Polyakov probe is introduced.

For the Lipschitz cutoff `f=f_{h,H}` of the preceding notes, the uniform
flat calculation with arbitrary spatial angles gives

$$
 f(U)>0\quad\Longrightarrow\quad
 \sigma_{\min}(A_{\rm flat}(H^\sharp(U)))\ge
 g_h={h\over h+96\pi}.                                        \tag{6}
$$

Put

$$
 \eta_f=|E_{\mu_c}f-E_\nu f|,\qquad
 b_f=E_{\mu_c}\left[f\,
 1_{\{\|A-A_{\rm flat}(H^\sharp)\|_{\rm op}>g_h/2\}}\right].
$$

Weyl's inequality gives the repaired event estimate

$$
 \boxed{\Pr_{\mu_c}\{\sigma_{\min}(A)\ge g_h/2\}
 \ge E_\nu f-\eta_f-b_f.}                                    \tag{7}
$$

The physical adjoint-Polyakov Fourier estimate is unchanged:

$$
 \eta_f\le {1\over2}\sum_{n=1}^{K}|a_n|\Delta_n
       +{8\over\pi(H-h)K}.                                    \tag{8}
$$

Hence, if `p=inf_N E_nu f>0`,

$$
 K_0\ge {64\over\pi(H-h)p},\qquad
 {1\over2}\sum_{n=1}^{K_0}|a_n|\Delta_n\le {p\over8},
 \qquad b_f\le {p\over4},                                    \tag{9}
$$

then (7)--(8) give

$$
 \boxed{\Pr_{\mu_c}\{\sigma_{\min}(A)\ge g_h/2\}\ge {p\over2},
 \qquad {Z_c\over Z_0}\le
 \left({8\over p g_h^2}\right)^{3\cdot32^4}.}               \tag{10}
$$

The optional Hilbert--Schmidt estimate
`b_f<=4 g_h^(-2) E[f||A-A_flat(H_sharp)||_HS^2]` remains true, but
is deliberately not part of the primary target: it charges all
`12*32^4` terminal rows, whereas (7) needs only an operator event.

The one-power chiral variance, including the variance of discarded
conditional means, remains available as one possible supplier for that
event.  It is not silently discarded.  Equations (7)--(10) also preserve
the finite-winding versus rate-matched distinction of the preceding note.

## 4. Remaining estimate

Neither (2) nor (9) is proved under the interacting top law.  The corrected
constant-mode reference must include the noncommuting quartic; a purely
Gaussian one-loop flat-holonomy density is nonintegrable at commuting
central points.  Perturbation theory must therefore control the residual
operator event or the physical Polyakov moments relative to a normalized
quartic reference, with a bounded remainder under the complete law.

No C14--C18 gate or score changes here.  The result removes an invalid
perturbative target and replaces it by the exact source-preserving event
that a subsequent one-/two-loop estimate must prove.
