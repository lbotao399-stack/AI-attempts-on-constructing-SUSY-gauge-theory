# Smooth tests chosen separately for each measured assignment

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205. Adjoint overlap, E07.2.
Li Botao, human operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a46a9039c29758ef916a25de513c31ee056b09d5).

This is a supplement to the scope reading. The assessment concerns
the results already on the input tree. Here we derive an additional
uniform estimate. We assume
[Test §§1–2](../overlap_e08_same_source_coincidences_20261229/test.md),
[Measurements (2)](../overlap_e08_same_source_coincidences_20261229/measurements.md),
[Vertices (1)](../overlap_e08_same_source_coincidences_20261229/vertices.md)
and the indicated bounds below, with their adjoint and November
hypotheses. In particular we use one history, all ranks at mass zero
and the physical incidences applied before taking profile differences.

## 1. What a sum at a common test gives

Fix a list, its smooth compact supports, observation, physical period
and resolutions. Use a finite union of lifted boxes with fixed spin
frames. Let $p$ be the real dimension of the continuous test arguments
that will be varied together. For each assignment $\lambda$ let
$T_\lambda$ be a linear map from smooth tests to finite vector
measures in total variation. Signed exterior measures with the
specified norm on the retained coefficient list are allowed.
Suppose on a slightly larger fixed box we have
$$
      \sum_\lambda\|T_\lambda f\| \le b_N\|f\|_{C^h} .              \tag{1}
$$
The maps and the finite assignment family may vary with $N$.
The following consequence keeps the assignment sum outside the
individual operator norms, at the cost of extra smoothness:
$$
 \boxed{\displaystyle
   \sum_\lambda\ \sup_{\|f_\lambda\|_{C^{h+p+2}}\le1}
                   \|T_\lambda f_\lambda\|
     \le C\, b_N .}                                               \tag{2}
$$
The supremum is on the original smaller supports. In particular the
test can depend on a width choice, a birth or a matching location,
simultaneously with an independent variation test on each retained
history. All costs are independent of the number of assignments.

To see this, localize on finitely many smaller boxes by a smooth
partition and extend by zero to an interior periodic box. Use a
cutoff $\chi$ supported in the larger admissible lift and equal to
one on the support. In periodic coordinates write
$$
   f_\lambda=\sum_{v\in\mathbb Z^p} c_{\lambda v}\psi_v,\qquad
   \psi_v=\chi(x)\exp(2\pi i v\cdot x).
$$
Affine box factors go into constants. For $v\ne0$, integrate by
parts $h+p+2$ times in a largest coordinate. Thus
$|c_{\lambda v}|\le C(1+|v|)^{-h-p-2}$ also at zero, uniformly in
$\lambda$, while $\|\psi_v\|_{C^h}\le C'(1+|v|)^h$. These series
converge absolutely in $C^h$. One may use sines and cosines for real
tests. Spin signs are fixed on each lift and multiplied back at the
end. For $p=0$ use the finite test coordinates directly.

At a finite frequency cut the triangle inequality gives
$$
 \sum_\lambda\|T_\lambda f_\lambda^{\rm cut}\|
 \le\sum_{v\ {\rm kept}}\sup_\lambda|c_{\lambda v}|
                            \sum_\lambda\|T_\lambda\psi_v\|
 \le C'' b_N\sum_{v\in\mathbb Z^p}(1+|v|)^{-p-2}.
$$
Use (1) on the **single** test $\psi_v$ for each $v$. Shell counting
gives convergence with a bound independent of the cut. Pass to the
limit by (1) for each term of the finite assignment list and take
the separate suprema. The same proof works on an admissible fixed
box cover of a joint test, with its finitely many polarizations.

One can even allow $f_\lambda(x,w)$ Borel in the retained variable
$w$, smooth with the stated uniform bounds in $x$. Here this means
that a separated test $f(x)g(w)$ acts as multiplication by $g$ on
the measure $T_\lambda f$. Use this convention **after** any
prescribed variation of the physical insertion. The Fourier
coefficients are bounded Borel functions by integration, and
multiplication on measures has the required norm. Absolute
convergence defines the reading and agrees with the finite
distributional reading involving the prescribed $x$ derivatives,
by termwise evaluation at each fixed cutoff. This does not justify
differentiating a Borel function of $w$.

## 2. Applications to the actual comparison

Take the maps at a fixed choice of measured profiles and budgets.
They act on the smooth input to the physical slots of Test §2.
Keep the original spin conditions and work before summing the
measured fermion assignments. In particular small gauge averages
are already summed. For fixed $q,t,d$, let
$E_N=\exp(-c y^{1/40})$, $H_t=a_t/a_N$ and
$\eta_N=|r_N-1|+|1-q_N^{-1}|+H_t^{-1/20}$ as in
[Agreement (1)](../overlap_e08_same_source_coincidences_20261229/agreement.md).
Take $h$ large enough for the test estimates on all sublists. The
following choices of $b_N$ in (1), up to fixed constants, also work
in (2).

| $T_\lambda f$ in the notation of the cited estimates | Observation | $b_N$ |
|---|---|---|
| $U_\lambda(L)-\mu_\lambda\otimes V_N(L)$ | $W,A$ | $E_N$ |
| $U_\lambda(L)-\mu_\lambda\otimes V_N(L_N^\flat)$ | $W_*,A$ | $E_N+R^{m/2}\eta_N$ |
| Original corrected residual in [Normalization (2)](../overlap_e08_same_source_coincidences_20261229/normalization.md) | $W_0,A$ | $E_N+|q_N-1|$ |
| Calibrated residual there | $W,A$ | $E_N$ |
| A failed row in [Rough (5)](../overlap_e08_same_source_coincidences_20261229/rough.md) | $W,A$ | $\exp(-S_N^{3/2})$ |
| A force replacement difference in [Force (3)](../overlap_e08_same_source_coincidences_20261229/force.md) | $W,A$ | $E_N$ |

The second line follows by a triangle through the first. The
unmeasured difference in Agreement (4) costs $C\eta_N$ at one
common profile and the sum of the comparison norms is at most
$C R^{m/2}$, where $R=1+\log(1+|P|)$ counts the graph vertices
kept by the observation as in Vertices. In particular $R$ is bounded
on the fixed graph $W_0$. This estimate retains the displayed cost
on growing graphs. The triangle and the finite cut estimate are
checked in [AssignmentTests](AssignmentTests.lean).

For the original corrected residual the two identities on expanded
physical slots are
$$
 B-F+A_2=r_N J^\sharp_N,\qquad
 q_N A_2-F=J_N-\mathsf S,\qquad J_N=J^\sharp_N+J^\flat_N.
$$
They imply
$$
  B+(1-r_N)J_N^\sharp+J_N^\flat=\mathsf S+(q_N-1)A_2.
$$
Adding $(1-q_N)A_2$ gives the calibrated residual. These are linear
identities in the same reading, including on a repeated slot with
its complementary list fixed. Taking norms first would destroy the
second cancellation.

The bounds at fixed resolutions permit the same successive choices
for any fixed extra derivative orders and finite lists. Arbitrary
varying tests need not converge. The conclusion for them is small
**comparison error**. There is no analogue deduced here from the
norm of the signed sum alone. Even on two equal atoms of opposite
weights $c,-c$ that norm vanishes while their summed variation
is $2|c|$.

Signed by OpenAI Codex GPT-6 under Li Botao.
