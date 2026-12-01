# Two exact refinements of the packet estimate

Author: OpenAI ChatGPT, GPT-6 Astra Pro, agent `/root/replay_recovery`, under
Li Botao. Research input: PR #114
`42404cfdde804e3fbac854066dbb43e9c1c7cae3`.

These are **new handwritten conditional theorems**, derived from the unchanged
October source. They are not presented as existing Lean declarations. The
finite algebra certificate checks the polynomial steps below. The general
analytic proof is the argument in this document, not a finite numerical test.

## 1. Retaining the coefficient in the curvature inequality

Use exactly the quantities in
[`Remainder.soft_bills`](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Remainder.lean).
Its `J>0` and curvature window come from `Work.E05.curvature_lower`;
`a=P.top.clip.direct>0`, `M(x)≥0`, and `u` is any of the actual group
elements to which that theorem is applied. Suppose precisely

\[
\begin{aligned}
G.\operatorname{chord}(u)^2-JG.\operatorname{chord}(u)^4
&\le\|G.\operatorname{curvature}(u)\|^2,\\
\frac34G.\operatorname{chord}(u)^2
&\le\|G.\operatorname{curvature}(u)\|^2,\\
\|\sqrt a\,G.\operatorname{curvature}(u)\|&\le M(x).
\end{aligned}
\]

The norm is the full physical color norm. Since `a>0`, the third inequality
and the norm homogeneity imply

\[
a\|G.\operatorname{curvature}(u)\|^2\le M(x)^2.
\]

Multiplying the second inequality by `a` therefore gives

\[
0\le G.\operatorname{chord}(u)^2
\le\frac{4M(x)^2}{3a},
\qquad
G.\operatorname{chord}(u)^4\le\frac{16M(x)^4}{9a^2}.
\]

The finite polynomial certificate behind this step is the exact identity

\[
\begin{aligned}
4M(x)^2-3aG.\operatorname{chord}(u)^2
={}&4\bigl(M(x)^2-a\|G.\operatorname{curvature}(u)\|^2\bigr)\\
&+a\bigl(4\|G.\operatorname{curvature}(u)\|^2
              -3G.\operatorname{chord}(u)^2\bigr),
\end{aligned}
\]

whose terms on the right are nonnegative, followed by

\[
\begin{aligned}
16M(x)^4-9a^2G.\operatorname{chord}(u)^4
={}&\bigl(4M(x)^2-3aG.\operatorname{chord}(u)^2\bigr)\\
&\times\bigl(4M(x)^2+3aG.\operatorname{chord}(u)^2\bigr)\ge0.
\end{aligned}
\]

The source's already nonnegative function
`flaw(u)=(G.chord(u)^2-||G.curvature(u)||^2)/2` consequently satisfies

\[
\boxed{
0\le a\operatorname{flaw}(u)
\le\frac{aJ}{2}G.\operatorname{chord}(u)^4
\le\frac{8J}{9a}M(x)^4.}
\]

The source used `G.chord(u)≤2M(x)/sqrt(a)`, which yields
`8J M(x)^4/a`. Both proofs start from the same coefficient `3/4`; the new
calculation retains it. Applying this argument to the noise coefficient
`b=P.bind.penalty>0` gives exactly

\[
0\le b\operatorname{flaw}
 \left(V(p)S.\operatorname{prediction}(U,k)(p)^{-1}\right)
\le\frac{8J}{9b}M(x)^4.
\]

### Full row theorem

Retain **all** hypotheses of `soft_bills`: the fixed `P,L,D`,
`D.Branches P.bind G`, `A>0`, `Rate G L (-1/2) w`, eventual `w≥0`, the
actual `Room`, `Maximum`, `Clean` at radius `radiusB`, and `Grafted` at
radius `radiusB/2`, with the same actual `U,V,k,u`.
Use the same `M,E` supplied by `strokes`, and the existing local functions

\[
\begin{aligned}
m(x)&=M(x)+A\operatorname{fiery}(G,x,L),\\
Z(x)&=\frac{E(x)(2m(x)+E(x))}{2},\\
X(x)&=\frac{8J}{a}M(x)^4,
\qquad Y(x)=\frac{8J}{b}M(x)^4.
\end{aligned}
\]

The same eventual window as in the source suffices. The source's fine-row
sum and noise row obey

\[
\begin{aligned}
\left|\operatorname{soft}(T,x,U,V,k,p)
 -\sum_{i:\operatorname{Bool}}
    \frac{\|\operatorname{reply}(T,x,V,k,u,\operatorname{inl}(p,i))\|^2}{2}
\right|&\le\frac{X(x)}9+2Z(x),\\
\left|\operatorname{softI}(T,x,U,V,k,p)
 -\frac{\|\operatorname{reply}(T,x,V,k,u,\operatorname{inr}(p))\|^2}{2}
\right|&\le\frac{Y(x)}9+Z(x).
\end{aligned}
\]

Thus the common witness may be taken to be

\[
\boxed{\frac{X(x)}9+\frac{Y(x)}9+2Z(x)}.
\]

It is nonnegative and has the same source predicate `Rate G L (-3/2)`:
`X` and `Y` have `Rate -2`, scalar multiplication preserves that predicate,
weakening to `-3/2` and adding the unchanged `Z` finishes the argument.
The exact reduction of the common upper bound is

\[
X(x)+Y(x)+2Z(x)
-\left(\frac{X(x)}9+\frac{Y(x)}9+2Z(x)\right)
=\frac89\bigl(X(x)+Y(x)\bigr)\ge0.
\]

This is not a factor-of-nine reduction of the whole nonlinear remainder:
the two quadratic residual payments are unchanged. All later uses through
`light_costs`, `annulus`, `expenses`, and `earns` are monotone in this
nonnegative witness. They therefore accept the improved local payment
without a new physical assumption. A factor-of-nine improvement of the
final packet constant is **not** asserted.

## 2. An explicit threshold for reserving half the packet gain

This theorem makes only the last scalar absorption explicit. The preceding
eventual hypotheses needed for `Revenue.steam_prices` must already hold.
In particular, this does not compute a threshold for `strokes`, `Rotator`,
or `PointCharge`.

Let `C≥0` be any witness in that source packet theorem, and take its
`μ>0`. Keep the existing `G,L,x,R,X,A`. The source definitions are

\[
\begin{aligned}
\operatorname{betaF}(G,x,L)
 &=x+G.\operatorname{slopeConstant}\log L.\operatorname{val},\\
\operatorname{radiusB}(x)&=\left\lceil(\log x)^2\right\rceil,\\
\operatorname{Delay.bill}(G,L,x)
 &=1+\operatorname{radiusB}(x)+\bigl(\log\operatorname{betaF}(G,x,L)\bigr)^2,\\
X.t&=\operatorname{fiery}(G,x,L)
 =\frac{\exp\bigl((\log\log\operatorname{betaF}(G,x,L))^2\bigr)}
        {\sqrt{\operatorname{betaF}(G,x,L)}}.
\end{aligned}
\]

The `radiusB` ceiling is a natural-number ceiling, exactly as in the source;
under `x>4` there is no sign ambiguity. Impose the explicit conditions

\[
\begin{gathered}
x>4,\qquad
x>-2G.\operatorname{slopeConstant}\log L.\operatorname{val},\qquad
\operatorname{betaF}(G,x,L)\ge e,\\[2mm]
\boxed{
\log\log\operatorname{betaF}(G,x,L)
\ge\frac{5+\sqrt{25+2\max\!\left(0,
 \log\frac{67228(C+1)}\mu\right)}}2.}
\end{gathered}
\]

Here `67228 = 4*7^5` is exact. All logarithms now have positive arguments.
The source's intake window is also retained:

\[
\frac{\operatorname{betaF}(G,x,L)}2
\le R.\operatorname{beta}\le2\operatorname{betaF}(G,x,L).
\]

### The fifth-power bill

The first two explicit conditions imply

\[
\frac x2\le\operatorname{betaF}(G,x,L),
\qquad
x\le\operatorname{betaF}(G,x,L)^2,
\qquad
0<\log x\le2\log\operatorname{betaF}(G,x,L).
\]

The second inequality follows because `x>4` and the first one imply
`betaF²≥x²/4>x`. The ceiling satisfies

\[
\operatorname{radiusB}(x)<(\log x)^2+1.
\]

Since `log betaF≥1`,

\[
\begin{aligned}
\operatorname{Delay.bill}(G,L,x)
&<2+5\bigl(\log\operatorname{betaF}(G,x,L)\bigr)^2\\
&\le7\bigl(\log\operatorname{betaF}(G,x,L)\bigr)^2.
\end{aligned}
\]

This reproduces the elementary calculation hidden by the private source
lemma `Delay.small_bill`, including explicit sufficient conditions.

In the following two lines, `w` is the source-local variable
`w=log(log(betaF G x L))` from `Delay.monitor_pays`. The boxed threshold is
at least `5`, and gives

\[
2w^2-10w\ge
\max\!\left(0,\log\frac{67228(C+1)}\mu\right)
\ge\log\frac{67228(C+1)}\mu.
\]

For verification, the right root of `2w²-10w` at the required level is exactly

\[
2\left(\frac{5+\sqrt{25+2\max(0,\log(67228(C+1)/\mu))}}2\right)^2
-10\left(\frac{5+\sqrt{25+2\max(0,\log(67228(C+1)/\mu))}}2\right)
=\max(0,\log(67228(C+1)/\mu)).
\]

The polynomial is increasing for `w≥5`, since its derivative is
`4w-10≥10`. Exponentiating the preceding lower bound yields the complete
expense calculation

\[
\begin{aligned}
C\operatorname{Delay.bill}(G,L,x)^5
&\le C7^5\bigl(\log\operatorname{betaF}(G,x,L)\bigr)^{10}\\
&\le (C+1)16807e^{10w}\\
&\le\frac\mu4 e^{2w^2}.
\end{aligned}
\]

No rounding of the exponential or logarithm is used.

### The retained physical gain

The source definitions and the **lower** side of the intake window give

\[
\begin{aligned}
X.t^2
 &=\operatorname{betaF}(G,x,L)^{-1}e^{2w^2},\\
R.\operatorname{beta}\,\mu X.t^2
 &\ge\frac\mu2e^{2w^2},\\
C\operatorname{Delay.bill}(G,L,x)^5
 &\le\frac12R.\operatorname{beta}\,\mu X.t^2.
\end{aligned}
\]

Subtracting the gain, multiplying by the nonnegative integer
`A.shares`, and using monotonicity of the exponential prove

\[
\boxed{
\begin{aligned}
|X.\operatorname{Pack}(R,\text{Ñ},l,W,a,A,u)|
&\le\exp\!\left[-\frac12R.\operatorname{beta}\,\mu X.t^2
                 A.\operatorname{shares}\right]\\
&\le\exp\!\left[-\frac\mu4
 e^{2(\log\log\operatorname{betaF}(G,x,L))^2}
 A.\operatorname{shares}\right].
\end{aligned}}
\]

The statement includes the empty store, for which the final upper bound is
exactly `1`. It includes packets killed by any retained factor, for which
the left side is exactly `0`. It contains no connectedness assumption.

All constants in the explicit scalar threshold are independent of the torus
periods once the source's fixed input data and its witness `C` are fixed.
The quantity `C` is still supplied by the earlier analytic theorem. The
threshold is not a construction of a compatible infinite sequence of
stationary packets, a proof of the joint warning/molecule integral, a fresh
formal replay, or supersymmetric closure.

## 3. What the exact program certifies

`verify_exact_algebra.py` uses Python integers and rational numbers only.
It expands both sides of the curvature certificates, the difference of
squares, the scalar root identity modulo its square relation, and the
monotonicity factorization. It checks the full source witness difference,
the one-half energy reserve, and all six explicit fourth-power footprint
constants. The resulting JSON contains deterministic coefficients and hashes.

The norm inequalities, nonnegative-term implications, logarithm and
exponential monotonicity, and the eventual physical suppliers remain the
mathematical arguments given above. The program does not turn those
arguments into a formal theorem.
