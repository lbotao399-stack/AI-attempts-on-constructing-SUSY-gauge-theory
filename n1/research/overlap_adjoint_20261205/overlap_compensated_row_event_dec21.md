# A compensated trace and first-quartet mark reduce the complete-row event

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap C14/C18. Li Botao, operator. OpenAI Codex `/root`,
21 December 2026. Input main
**531837d1d2fdab7552a0c487a6604ff341ec1066**.

This note replaces the impossible supplier used conditionally in merged PR
#713 and connects the
compensated two-mass mark of merged PR #658 to the complete-row event of
merged PR #712.  Everything is evaluated under one power of the original
massless vacuum law.  No source, soft probe, replacement gauge law, or
topology pooling is introduced.

Write this law explicitly as

\[
                  dP_0=Z_0^{-1}p_0\,d\mu_\beta .        \tag{0}
\]

## 1. The compulsory ultraviolet term and its cancellation

Order the complete symplectic-chiral quartets by their squared overlap
singular values

\[
 0\le v_1\le\cdots\le v_{3N^4}\le1,
 \qquad z_i=2N\sqrt{v_i}.
\]

At the physical inverse-length mass put

\[
 r_i={1-v_i\over1-v_i+4N^2v_i},\qquad
 L_N=\sum_i r_i.
\tag{1}
\]

PR #658 proves fieldwise

\[
                 L_N\ge {3\over392}N^2.                 \tag{2}
\]

Consequently PR #713's conditional premise
\(E_0L_N\le C(1+\log N)^a\) is impossible for every fixed \(a\).
Its implication is algebraically correct but cannot supply the trace event.

Use instead PR #658's same-field, two-mass cancellation

\[
 Q_N=L(1/(2N))-{1\over4}L(1/N)
     =\sum_i {3r_i^2\over1+3r_i}.                       \tag{3}
\]

It is nonnegative and retains every base-overlap quartet and its complex
multiplicity, including kernel contributions.  It does not encode terminal
source-image multiplicities or implement charged saturation.  PR #658 proves

\[
 {2\over\sqrt3}\sqrt{Q_N}
 \le\sqrt{\operatorname{Tr}J^4}
 \le {4\over\sqrt3}\sqrt{Q_N}+{\sqrt3\over2},
 \qquad J=(1+(2N\,\mathrm{chir}\,D)^2)^{-1/2}.          \tag{4}
\]

The full complex dimension is \(12N^4\).  Cauchy--Schwarz and the
upper side of (4) give, whenever \(C_0N^\alpha>3\),

\[
 \boxed{
 \{\operatorname{Tr}J^2>C_0N^{2+\alpha}\}
 \subseteq
 \left\{Q_N>{(C_0N^\alpha-3)^2\over64}\right\}.}       \tag{5}
\]

Thus the scale-compatible supplier

\[
                  E_0Q_N\le C(1+\log N)^a              \tag{6}
\]

implies the trace cutoff of #712 with probability tending to one for every
fixed \(\alpha>0\).  Unlike the premise in PR #713, (6) has the correct free
ultraviolet scale: merged PR #659 proves
\(Q_N^{\rm free}=9\log N/(8\pi^2)+O(1)\).

## 2. A bounded mark for the unresolved low product

Fix the number \(m\ge1\) of lowest quartets used by #712 and define

\[
 P_{N,m}=\prod_{i=1}^m\min(1,z_i),\qquad
 B_N={4r_1^2\over1+3r_1}.                               \tag{7}
\]

The variable \(B_N\) is exactly four thirds of the first-quartet summand in
\(Q_N\), so \(0\le B_N\le1\).  It has no quadratic ultraviolet sum.

For \(0<t<1\), the event \(P_{N,m}<t\) implies
\(z_1<t^{1/m}\).  Indeed every factor in the product is at least
\(\min(1,z_1)\).  Set

\[
 a=t^{1/m},\qquad
 \rho_N(a)={1-a^2/(4N^2)\over1-a^2/(4N^2)+a^2},\qquad
 \lambda_N(a)={4\rho_N(a)^2\over1+3\rho_N(a)}.          \tag{8}
\]

Both \(r_1\) and \(B_N\) decrease with \(z_1\), hence

\[
 \boxed{\quad
 \{P_{N,m}<t\}\subseteq\{B_N\ge\lambda_N(t^{1/m})\},
 \qquad
 P_0(P_{N,m}<t)\le {E_0B_N\over\lambda_N(t^{1/m})}.
 \quad}                                                  \tag{9}
\]

The approach to the sharp threshold one is quantitative.  For \(0\le z\le1\),

\[
 1-{4r(z)^2\over1+3r(z)}
 ={(1-r(z))(1+4r(z))\over1+3r(z)}
 \le {5\over4}(1-r(z))\le {5\over4}z^2.               \tag{10}
\]

Choose \(t=cN^{-\kappa}\), with fixed \(c>0\), \(\kappa>0\), and large
enough \(N\) that \(t<1\).  If for some fixed \(\epsilon>0\)

\[
                         E_0B_N\le1-\epsilon,           \tag{11}
\]

then, as soon as
\(c^{2/m}N^{-2\kappa/m}\le2\epsilon/5\), equations (9)--(10) give

\[
 \boxed{\quad
 P_0\{P_{N,m}\ge cN^{-\kappa}\}
 \ge1-{1-\epsilon\over1-\epsilon/2}
 ={\epsilon\over2-\epsilon}\ge{\epsilon\over2}.
 \quad}                                                  \tag{12}
\]

At \(\kappa=0\) and \(0<c<1\), (9) remains valid, but a uniform positive
lower probability requires a uniform strict mean margin below the fixed
number \(\lambda_N(c^{1/m})\), not merely a pointwise inequality below it.

## 3. Conditional positive original-vacuum mass of the complete-row event

Let \(\mathcal R\) be #712's event

\[
 \mathcal R=\{\operatorname{Tr}J^2\le C_0N^{2+\alpha},\ 
                   P_{N,m}\ge cN^{-\kappa}\},
 \qquad 0<\alpha<2/5,\quad0<\kappa<7/27.               \tag{13}
\]

The trace implication (5) itself holds for every fixed \(\alpha>0\).  The
range in (13) is the stricter range required by PR #712's event-restricted
coefficient theorem.  Assuming both still-open interacting suppliers (6)
and (11), combining (5), (6), and (12) proves

\[
 \boxed{
 P_0(\mathcal R)\ge {\epsilon\over2}
 -{C(1+\log N)^a\over(C_0N^\alpha-3)^2/64}.}           \tag{14}
\]

Thus
\[
 (6)+(11)\quad\Longrightarrow\quad
 \liminf_NP_0(\mathcal R)\ge\epsilon/2.
\]
The finite-\(N\) lower bound is at least \(\epsilon/4\) for all sufficiently
large \(N\).  This is conditional positive original-vacuum mass, not
probability tending to one.  It is not a positive-mass statement under the
terminal-top or a source-weighted law, and it gives no source-coefficient
bound on \(\mathcal R^c\).

## 4. Conditional prediction with every discarded mean retained

The bounded mark also admits the requested one-power prediction form.  Let
\(\mathcal F\subseteq\mathcal G\) be two conditioning sigma-algebras and put

\[
 \widehat B_{\mathcal F}=E_0[B_N\mid\mathcal F],\qquad
 \widehat B_{\mathcal G}=E_0[B_N\mid\mathcal G].
\]

Let \(H\in\mathcal F\) have probability at least \(\pi\), and suppose on
\(H\) that \(\widehat B_{\mathcal F}\le1-2\epsilon\).  If
\(\lambda_N(t^{1/m})\ge1-\epsilon\), then (9) and Chebyshev give

\[
 P_0\{P_{N,m}\ge t\}
 \ge \pi-{v_{\mathcal F}\over\epsilon^2},
 \qquad
 v_{\mathcal F}=E_0[1_H(B_N-\widehat B_{\mathcal F})^2].          \tag{15}
\]

The exact conditional Pythagoras identity is

\[
 \boxed{
 v_{\mathcal F}
 =E_0[1_H\operatorname{Var}(B_N\mid\mathcal G)]
  +E_0[1_H(\widehat B_{\mathcal G}
                    -\widehat B_{\mathcal F})^2].}      \tag{16}
\]

The second term is precisely the variance of the conditional mean discarded
when passing from \(\mathcal G\) to \(\mathcal F\); it cannot be omitted.
Combining (5) with (15) subtracts only the trace-tail term displayed in (14).

## 5. Resonance, kernels, and scope

An exact or accidental zero has \(z_1=0\), \(r_1=1\), and \(B_N=1\), so
the mark detects such a zero algebraically at maximal strength.  This does
not prove that thermal resonance is rare: (11) is precisely the still-open
demand for a uniform vacuum-law margin away from maximal resonance.  The
ordered list uses all base-overlap quartets and their proved multiplicities.
Exact base kernels are null under \(P_0\), but source insertions that saturate
them can cancel the vacuum zero, belong to a different weighted coefficient,
and are not controlled by (9)--(16).

The two actual interacting suppliers (6) and (11), or the conditional version
of (11), remain open.  The result does not estimate the complement of
\(\mathcal R\), exceptional-set source coefficients, charged saturation,
terminal source images after kernel cancellation, the collar moment, or any
physical-source normalization ratio.  Even conditional positive \(P_0\)-mass
of \(\mathcal R\) is not a fixed-threshold least-singular event and does not
close C14--C18, trajectory matching, or the interacting limit.  No ledger or
score change is claimed.

PR #658 supplies the compulsory ultraviolet obstruction, the compensated
identity, and the fourth-trace comparison.  PR #713's implication was
algebraically correct but had a premise already ruled out by PR #658.  PR
#712 supplies only an event-restricted thermal-row bound.  The new content
here is the bounded first-quartet implication (9)--(12), its combination with
the compensated trace, and the conditional-variance form (15)--(16).

The next perturbative target is now ultraviolet-consistent: prove (6) with a
bounded one-/two-loop remainder, and prove either the bounded first-mark margin
(11) or the conditional predictor/variance estimate (15)--(16) before
blocking.  Extensive clipped pressure alone supplies neither estimate; the
\(\beta^{-3/50}\) gain still requires its separate cyclic-growth supplier for
persistent noncontact source terms.

## 6. Reproduction

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_compensated_row_event_dec21.py
```

The checker verifies the scalar identities, compensated trace inclusion,
low-product implication, probability bounds, nested conditional Pythagoras,
and free/resonant fixtures.  These finite checks do not prove (6) or (11).

