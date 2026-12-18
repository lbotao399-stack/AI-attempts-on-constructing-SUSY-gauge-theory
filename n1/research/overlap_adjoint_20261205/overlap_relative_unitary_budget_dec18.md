# Relative-unitary character budget for perturbative normalization control

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, 18 December
2026, continuing PRs #618 and #634.

**Status.** The one-power terminal prediction budget of #634 is exactly a
bounded relative-unitary character defect. The scalar character defect has
vanishing first variation at comparator agreement, while the matrix tangent
itself is generally nonzero; the first nonzero character term is a positive
quadratic form. A positive-probability safe chart, a one-/two-loop tangent
bound and a squared nonlinear remainder already suffice for a direct vacancy
theorem; no full-dimensional bad-chart penalty is needed. Those uniform
interacting estimates remain open. No C14--C18 gate, continuum limit, or
score is claimed.

## 1. Exact relative unitary

Use the same active polynomial strength, complete actual terminal quadratic
`A`, physical safe-flat predictor `B`, translated origin, terminal frame and
thermal seam as #634. The circle identities give

\[
 U=2A-1,\qquad V=2B-1,
 \qquad U^*U=V^*V=1.                                      \tag{1}
\]

Let the full terminal dimension be

\[
 n=4l,\qquad l=3\cdot32^4,                                \tag{2}
\]

and define the physical relative unitary

\[
 W=V^*U.                                                    \tag{3}
\]

No source or measure is changed: `V` is a predictor inside a bounded
observable under the complete actual endpoint law.

Pointwise,

\[
 \begin{aligned}
 \|A-B\|_{\rm HS}^2
 &= {1\over4}\|U-V\|_{\rm HS}^2\\
 &= {1\over2}\{n-\operatorname {Re}\operatorname {Tr}W\}.
 \end{aligned}                                             \tag{4}
\]

If the eigenvalues of `W` are `exp(i kappa_j)` with principal angles
`-pi<=kappa_j<=pi`, then

\[
 \boxed{\quad
 \|A-B\|_{\rm HS}^2
 =\sum_{j=1}^n\sin^2(\kappa_j/2).
 \quad}                                                     \tag{5}
\]

Thus exact or accidental kernels and thermal resonance never create an
inverse in this observable; each full terminal direction contributes a
number in `[0,1]`.

## 2. Measurable phase energy

Let `K` be the Hermitian Borel functional calculus of the spectral argument
in `(-pi,pi]`, so `W=exp(iK)`. At `-1` take the value `pi`. This is a
measurable phase diagnostic; it is not an analytic logarithm across the
branch cut. For `|kappa|<=pi`,

\[
 {\kappa^2\over\pi^2}
 \le\sin^2(\kappa/2)
 \le{\kappa^2\over4}.                                      \tag{6}
\]

Consequently

\[
 \boxed{\quad
 {1\over\pi^2}\|K\|_{\rm HS}^2
 \le\|A-B\|_{\rm HS}^2
 \le{1\over4}\|K\|_{\rm HS}^2.
 \quad}                                                     \tag{7}
\]

The lower bound records equivalence of the bounded character and intrinsic
unitary phase energies. The upper bound is the perturbative supplier. Any
Taylor expansion of `K` below is restricted to a chart avoiding `-1`.

## 3. Exact relative-character first-variation cancellation

Let `W(t)` be any twice differentiable relative-unitary path with `W(0)=1`
and put

\[
 e(t)={1\over2}\{n-\operatorname {Re}\operatorname {Tr}W(t)\}.
                                                                    \tag{8}
\]

The tangent `dot W(0)` is anti-Hermitian. Therefore

\[
 e'(0)=-{1\over2}\operatorname {Re}\operatorname {Tr}\dot W(0)=0.
                                                                    \tag{9}
\]

Twice differentiating `W(t)^*W(t)=1` gives

\[
 \operatorname {Re}\operatorname {Tr}\ddot W(0)
 =-\|\dot W(0)\|_{\rm HS}^2,
\]

and hence

\[
 \boxed{\quad
 e''(0)={1\over2}\|\dot W(0)\|_{\rm HS}^2.
 \quad}                                                     \tag{10}
\]

This is the generic quadratic onset of the squared distance between two
unitaries at comparator agreement. It does **not** say that `dot W(0)` or the
one-loop tangent vanishes. The terminal-circle construction makes this
relative-character identity available for the complete physical matrices;
variance and prediction may be estimated through their invariant sum without
creating a linear term in that scalar character.

## 4. Safe-chart perturbative supplier

Let `S` be any measurable regular chart on which the principal generator has
a physical perturbative decomposition

\[
 K=K_1+R.                                                    \tag{11}
\]

Here `K_1` must be the RG-improved one-loop, or one-plus-two-loop, tangent of
the **complete transported physical source**. The remainder `R` includes the
nonlinear overlap response and transported-row variation. It is not a soft
probe remainder.

Define

\[
 p_S=P_a(S),\qquad
 D_1=E_a[1_S\|K_1\|_{\rm HS}^2],\qquad
 D_R=E_a[1_S\|R\|_{\rm HS}^2].                            \tag{12}
\]

Minkowski in the joint Hilbert space and (7) give

\[
 E_a[1_S\|A-B\|_{\rm HS}^2]
 \le D:={1\over4}(\sqrt {D_1}+\sqrt {D_R})^2.              \tag{13}
\]

Choose any fixed `0<T<15/4`. Markov's inequality inside the complete endpoint
law yields

\[
 P_a\bigl(S\cap\{\|A-B\|_{\rm HS}^2\le T\}\bigr)
 \ge p_S-{D\over T}.                                       \tag{14}
\]

On this event apply the pointwise Mirsky, mark and log-concavity estimates
(19)--(21) of #634. With

\[
 d_T=\left(\sqrt{15/16}-{\sqrt T\over2}\right)^2,
 \qquad
 M_T=\left({1\over4}+{\sqrt T\over2}\right)^2,              \tag{15}
\]

the unrestricted endpoint law obeys the direct lower bound

\[
 \boxed{\quad
 {Z_0\over Z_a}
 \ge K_{S,T}:=\left(p_S-{D\over T}\right)_+
 d_T^{M_T/(1-d_T)}.
 \quad}                                                     \tag{16}
\]

Thus it is enough to prove a cutoff-uniform positive safe probability and

\[
 {D\over p_S}< {15\over4}                                  \tag{17}
\]

with fixed slack. If `K_{S,T}>0`, set `epsilon=a^lK_{S,T}`. The exact
nonnegative strength polynomial and vacancy identity give

\[
 P_1\{s_{\min}(A_1)\ge\sqrt{\epsilon/2}\}
 \ge {\epsilon\over2-\epsilon}.                            \tag{18}
\]

This conclusion concerns the unrestricted law even though a positive-
probability safe subset supplies the lower bound. The complement is retained
with its nonnegative vacancy contribution, not removed from the measure.

A stronger but unnecessary global route follows from (5):

\[
 L_G\le {D_1+D_R\over2}+nP_a(S^c).                          \tag{19}
\]

Equation (16) is preferable because it does not charge `n=4l` on every bad
sample. For example, estimates `D_1+D_R=O(beta^{-3/50})` and
`inf p_S>0` make (17) hold for all sufficiently large cutoff, with no
square-root loss in the translated exponent.

The role of one-/two-loop running is now precise: it must bound the complete
quadratic tangent `D_1`, with anomalous rather than merely classical scaling,
while the bounded nonlinear remainder `D_R` and a uniform safe probability
are proved separately. A persistent noncontact contribution at fixed
relative strength needs at least `beta^(3/50)` cyclic growth to defeat the
translated input.

## 5. Physical scope

The common terminal frame is essential: `W=V^*U` compares two matrices with
the same translated origin and seam convention. Thermal resonance, positive-
body topological and accidental kernels, charged sectors and every image copy
remain in `W`, `K`, and the bad-chart event. Common endpoint bodies of zero
actual density have zero `E_a` weight. Independent insertions that saturate
such bodies are outside this endpoint-body theorem.

The measurable phase is only a bounded diagnostic. It does not define a
new action, source, regulator interpolation or gauge-field path, and no
topology components are pooled. Equations (16)--(18) are useful only after
the complete-law safe probability, tangent and remainder estimates are
proved; perturbative power counting alone is not such a proof.

## 6. Reproduction

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_relative_unitary_budget_dec18.py
```

The checker verifies (1), (4)--(7), the exact first and second variations,
branch-endpoint invariance, the safe/remainder inequality, the positive-safe-
event vacancy bound and the `15/4` handoff on finite complete matrices. It
does not evaluate the interacting gauge integral or supply the uniform
estimates required by (17).

## 7. Independent review

- Technical review: `/root/averaged_comparator_technical`, PASS after checking
  unitarity, the character and Borel-phase identities, phase constants,
  variation constants, Minkowski and Markov steps, the imported #634 vacancy
  factors, unrestricted endpoint and strength-one conclusions, optional tail
  bound, beta exponent and all checker outputs.
- Scope review: `/root/averaged_comparator_scope`, final SCOPE PASS after
  requiring the distinction between the vanishing scalar-character first
  variation and the generally nonzero matrix tangent, and checking the same
  source/strength/frame/seam, predictor-only diagnostic, positive safe subset,
  nonnegative complement, kernels, resonance, charged/image sectors, zero
  bodies, conditional perturbative claims, no pooling and no gate or score.

