# Folded relative-phase marks give a global unrestricted vacancy criterion

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, 18 December
2026, continuing PRs #634--#635.

**Status.** The relative-unitary budget of #635 admits a global decomposition
with no logarithm and no preselected perturbative chart. A smooth sine energy
controls all relative phases on one folded half-circle; a marked eigenphase
count charges the complementary branch. A fixed mean branch count plus the
one-power sine energy gives a direct positive lower bound on the unrestricted
vacancy probability. Uniform interacting bounds on these two global
suppliers remain open. No C14--C18 gate, continuum limit, or score is claimed.

## 1. Global folded variables

Use the same active strength, complete actual terminal quadratic `A`, physical
safe-flat predictor `B`, translated origin, terminal frame and thermal seam as
#634--#635. Define

\[
 U=2A-1,\qquad V=2B-1,\qquad W=V^*U.                       \tag{1}
\]

All three matrices are unitary. If the full terminal eigenvalues of `W` are
`exp(i kappa_j)`, `-pi<kappa_j<=pi`, then

\[
 \ell(W):=\|A-B\|_{\rm HS}^2
 =\sum_{j=1}^{n}\sin^2(\kappa_j/2),
 \qquad n=4l.                                               \tag{2}
\]

Introduce the globally smooth Hermitian sine coordinate

\[
 S(W)={W-W^*\over2i},
 \qquad
 \|S(W)\|_{\rm HS}^2=\sum_j\sin^2\kappa_j.                 \tag{3}
\]

Fix any `-1<c<1` and mark the folded branch by the integer

\[
 N_c(W)=\#\{j:\cos\kappa_j<c\},                            \tag{4}
\]

counting the full physical multiplicity. This is a diagnostic of `W`; it is
not a spectral truncation of the source or action.

## 2. Exact folded inequality

For a single phase put `x=sin^2(kappa/2)`. Then

\[
 \sin^2\kappa=4x(1-x)=2x(1+\cos\kappa).                    \tag{5}
\]

On a sample with `N_c=0`, every `cos kappa_j>=c`, and therefore

\[
 \boxed{\quad
 \ell(W)\le {\|S(W)\|_{\rm HS}^2\over2(1+c)}.
 \quad}                                                     \tag{6}
\]

Globally one also has the pointwise marked inequality

\[
 \ell(W)\le {\|S(W)\|_{\rm HS}^2\over2(1+c)}+N_c(W),      \tag{7}
\]

because each marked direction contributes at most one to (2).

The mark is indispensable. For `W=-1` on any full terminal subspace,
`S(W)=0` there while every direction contributes one to `ell`. Consequently
no one- or two-loop estimate of the smooth sine coordinate alone can control
thermal/branch resonance or a nonperturbative phase fold.

## 3. One-power global probability bound

Let `E_a` denote the complete unrestricted endpoint law and define

\[
 b_c=E_aN_c(W),\qquad
 J=E_a\|S(W)\|_{\rm HS}^2.                                 \tag{8}
\]

There is first a branch-only criterion. Put

\[
 b=\sqrt{15/16},\qquad
 r_c=\sqrt{(1-c)/2}.                                       \tag{8a}
\]

On `N_c=0`, the relative unitary obeys

\[
 \|A-B\|_{\rm op}
 ={1\over2}\|W-1\|_{\rm op}\le r_c.                        \tag{8b}
\]

If `c>-7/8`, then `r_c<b`. The safe-flat bound
`sigma_min(B)>=b` and the singular-value triangle inequality give

\[
 \sigma_{\min}(A)\ge b-r_c,\qquad
 \prod_{r=1}^lv_r\ge d_c^l,\qquad
 d_c=(b-r_c)^2>0.                                          \tag{8c}
\]

Since `P_a\{N_c=0\}>=1-b_c`, the complete vacancy has the direct lower bound

\[
 \boxed{\quad
 {Z_0\over Z_a}\ge (1-b_c)_+d_c^l.
 \quad}                                                     \tag{8d}
\]

Therefore the single uniform estimate `b_c<1` with fixed slack, for any fixed
`c>-7/8`, already proves a fixed positive terminal gap event after the exact
strength-polynomial transfer. This is the requested mean-mark-count route.
The sine energy below gives a second route and can improve constants without
requiring `c>-7/8`.

The union bound and Markov's inequality applied to (6) give, for every fixed
`0<T<15/4`,

\[
 \begin{aligned}
 &P_a\{N_c=0,\ \ell(W)\le T\}\\
 &\qquad\ge
 1-b_c-{J\over2(1+c)T}.                                    \tag{9}
 \end{aligned}
\]

Indeed `P_a{N_c>0}<=E_aN_c`, and on `N_c=0` the event `ell>T` implies
`||S||_HS^2>2(1+c)T`. Every expectation in (8)--(9) contains one power of
the complete physical endpoint density and retains the variance of all
discarded conditioning.

On the event in (9), apply the pointwise Mirsky, mark and log-concavity bounds
of #634. Put

\[
 d_T=\left(\sqrt{15/16}-{\sqrt T\over2}\right)^2,
 \qquad
 M_T=\left({1\over4}+{\sqrt T\over2}\right)^2.             \tag{10}
\]

The complete original-unit vacancy obeys

\[
 \boxed{\quad
 {Z_0\over Z_a}\ge
 K_{c,T}:=\left(1-b_c-{J\over2(1+c)T}\right)_+
 d_T^{M_T/(1-d_T)}.
 \quad}                                                     \tag{11}
\]

Thus a direct sufficient condition is

\[
 b_c+{J\over2(1+c)T}<1                                    \tag{12}
\]

with fixed slack for some fixed `c` and `T<15/4`.

If `K_{c,T}>0`, set `epsilon=a^lK_{c,T}`. The exact nonnegative strength
polynomial and strength-one vacancy identity give

\[
 \boxed{\quad
 P_1\{s_{\min}(A_1)\ge\sqrt{\epsilon/2}\}
 \ge{\epsilon\over2-\epsilon}.
 \quad}                                                     \tag{13}
\]

This is an unrestricted conclusion. Samples with marked phase branches are
not deleted; their nonnegative vacancy contribution is simply not needed for
the lower bound.

## 4. Perturbative and chiral interface

Unlike the Borel phase in #635, `S(W)` is a polynomial expression in the two
physical terminal unitaries and is smooth through `W=-1`. Construct `S_1` on
a regular chart from the complete RG-improved tangent and extend it measurably
by zero off that chart. Define the global remainder by

\[
 S(W)=S_1+R_S,                                               \tag{14}
\]

Thus `R_S` contains the nonlinear transported-source response **and** every
chart exit. With these global variables, Minkowski gives

\[
 J\le\left(
 \sqrt{E_a\|S_1\|_{\rm HS}^2}
 +\sqrt{E_a\|R_S\|_{\rm HS}^2}
 \right)^2.                                                 \tag{15}
\]

There is also an exact globally smooth quadratic--quartic identity. Define

\[
 D=(A-B)^*(A-B)={1-\operatorname {Re}W\over2}.              \tag{15a}
\]

Then `S(W)^2=4D(1-D)`, and hence

\[
 \boxed{\quad
 \|A-B\|_{\rm HS}^2
 ={1\over4}\|S(W)\|_{\rm HS}^2
  +\operatorname {Tr}D^2.
 \quad}                                                     \tag{15b}
\]

The first term starts at quadratic order around comparator agreement; the
second is the positive Schatten-four remainder. At `W=-1` the sine term
vanishes and `Tr D^2` charges the entire resonant subspace. Thus a global
one-/two-loop route may replace the discontinuous branch estimate by a
uniform bound on these two smooth terms, but neither term is bounded here.

The branch mark `b_c` is a genuinely separate nonperturbative supplier.
Equation (7) and the `W=-1` fixture prove that it cannot be inferred from a
small sine energy. Chiral/quaternionic multiplicities may strengthen a future
mark estimate, but no such degeneracy improvement is assumed here.

If the two terms in (15) carry the translated `beta^(-3/50)` gain and
`b_c<=1-delta` uniformly for fixed `delta>0`, then (12) holds for sufficiently
large cutoff after choosing fixed `T`. A persistent noncontact sine energy at
fixed relative strength needs at least `beta^(3/50)` cyclic growth to defeat
that gain. Classical dimensions and the extensive clipped-pressure error do
not bound either global supplier.

## 5. Physical scope

The matrices use the same physical source, strength, translated origin,
terminal frame and seam. Thermal resonance, positive-body exact and accidental
kernels, charged sectors and every image copy remain inside `W`, `S`, and
`N_c`. Common endpoint bodies of zero actual density have zero `E_a` weight;
independent insertions that saturate them are outside this endpoint-body
theorem. Disconnected positive-body topology components require no path and
are not pooled.

The integer in (4) only marks an event in the complete law. No field, colour,
momentum, source row or terminal eigenspace is removed. Conditions (12) and
(15) are still unproved interacting estimates, not consequences of finite
checks or perturbative power counting alone.

## 6. Reproduction

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_folded_phase_mark_dec18.py
```

The checker verifies (2)--(7), the `W=-1` obstruction, the branch-only gap
(8a)--(8d), ensemble probability bound (9), direct vacancy bound (11), the
quadratic--quartic identity (15b), exact multiplicities and smooth sine
perturbations. It does not evaluate the interacting gauge integral or supply
the uniform estimates in (12).

## 7. Independent review

- Technical review: `/root/averaged_comparator_technical`, final PASS after
  checking all folded constants, the branch-only `c>-7/8` criterion,
  probability and vacancy bounds, strength transfer, quadratic--quartic
  identity, beta exponent, the global zero extension of the perturbative
  tangent and every checker output.
- Scope review: `/root/averaged_comparator_scope`, final SCOPE PASS after
  checking the same physical source/strength/frame/seam, diagnostic-only mark,
  unrestricted use of the unmarked subset, nonnegative complement, branch
  resonance, positive-body kernels, charged/image sectors, zero bodies,
  global chart-exit remainder, no projection or pooling and no gate or score.

