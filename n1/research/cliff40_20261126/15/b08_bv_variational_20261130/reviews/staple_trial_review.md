# Distinct review of the complete polynomial trial

30 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension.
Reviewed author: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.
Input PR #239: dd7e11c123c06a6d04a54d472648f33054741565;
tree 5c256ff2f6a82e277b54bfe3851b45d70871029d.

**Passed within the stated scope.** The trial is completely specified,
its sewn norm and mixed pairing retain both thermal orientations, and
the two magnetic moment bounds follow from the full original magnetic
source metric. No positive physical variational excess follows from
the established bounds. This is a distinct internal AI review, not
external human review or proof-assistant certification. It adds no
primary method group and no completion credit.

The reviewer authored the companion interference component but did
not contribute to the trial's magnetic moment estimates or its norm
bounds. The present review is restricted to the frozen trial component.
The full final author proof, verifier, provenance and receipt, and all
seven inherited input copies, are bound in the accompanying JSON.

## 1. Complete source and multiplier

The trial in [equation (2)](../trial/complete_polynomial_trial.md) uses
the entire original electric mark, including both temporal orders,
the full canonical density and every induced source contact. Its
coefficient is exactly (e^{-80N^3}). The inherited upper norm

\[
\|T\|_{\mathrm{kin}}\le e^{40N^3}
\]

therefore gives, on every unequal original transition,

\[
0<e^{-80N^3}(r-s)^2
\le\frac{(r-s)^2}{\|T\|_{\mathrm{kin}}^2}
\le(1-s/r)^2<1.
\]

This has the correct inequality direction. No physical top eigenvalue
is assigned or substituted for the kinematic upper bound. All
equal-momentum state sectors remain in the complete thermal sum.
The direction vanishes on equal eigenvalues, without removing their
ordinary-current contribution.

The four columns in equation (6) span the whole real symmetric
polynomial family of total degree at most two. The double commutator
is twice the symmetric-square column minus twice the two-sided
column. This gives the exact transition multiplier ((r-s)^2),
with the same exponential coefficient on the entire source.

## 2. Both thermal arcs and all sewn products

The complete commutator form in equation (4) has coefficient one
quarter and both displayed arcs. Its smallest exponent is (t-3).
Opening the entire electric mark gives the four mixed coefficients

\[
\frac12,-1,1,-\frac12
\]

at separations (t-1,t,t+2,t+3), exactly as in equation (7).
Opening both double commutators retains all nine products. Their
ordinary coefficients are

\[
1,-4,6,-4,1,
\]

and their centered derivative coefficients are

\[
\frac12,-2,\frac52,0,-\frac52,2,-\frac12.
\]

The extra transfers give total powers (N+2) and (N+4) in these
auxiliary traces. The original (T(\beta_N,m)) and (Z_N) are
unchanged. The source adjoint is applied to both polynomial legs;
no source is moved through a thermal arc.

The independent verifier evaluates these identities using a positive
non-diagonal four-dimensional matrix and four complete complex
outputs closed under adjoint. Both sources fail to commute with the
matrix. At (N=42,45), it checks all ten degree-two cross pairs,
both arcs for each pair, all four mixed cuts, all six nonzero squared
cuts, movement of the entire double commutator between the two
columns, and both trial signs. These finite matrices test exact
noncommuting algebra only. They supply no physical spectrum,
Pfaffian coefficient or interacting matrix element.

## 3. Full magnetic budget and new moments

The inherited four-output magnetic identity retains the entire
spatial/color quadratic form

\[
2\sum_{i<j}F_{ij}^{T}B_m^{-1}F_{ij},
\]

and gives both ordered row bounds (24N^3/(1+m)). The unweighted
pairing is not used. The full paired middle-source weight divided
by (r^N+s^N) is exactly

\[
\frac12\frac{x^{t-1}(1-x^2)(1-x^t)}{1+x^{3t}},
\qquad x=s/r.
\]

The first and second powers of the multiplier add respectively

\[
(1-x)^2,\qquad (1-x)^4
\]

as upper factors. Summing both orientations once gives the physical
coefficient (12/(1+m)), as used in equation (11). Since

\[
\frac{(1-x^2)(1-x^t)}{1+x^{3t}}\le2(1-x),
\]

the exact remaining maxima give

\[
\begin{aligned}
24\sup_{0<x<1}x^{t-1}(1-x)^3
&=648\frac{(t-1)^{t-1}}{(t+2)^{t+2}},\\
24\sup_{0<x<1}x^{t-1}(1-x)^5
&=75000\frac{(t-1)^{t-1}}{(t+4)^{t+4}}.
\end{aligned}
\]

The positive-remainder factorization and these constants are checked
independently at (t=14,15); the analytic maximization applies to
every original (t\ge12). Both complete spinor orders and all
spatial cross terms remain in the argument before the bound.

The author's sharper (t=12) endpoints were independently checked
by differentiating the full rational weights and isolating their
stationary roots with exact Sturm arithmetic. After removal of the
known endpoint factors, each stationary polynomial has degree 48
and exactly one root in ((0,1)). This method does not call the
author's logarithmic-derivative bisection routine. The two maxima
lie strictly in

\[
\begin{aligned}
\frac{(1169935035612154209710183967,
         1169935035612154209710183968)}{10^{30}},\\
\frac{(80733985049989808991702775,
         80733985049989808991702776)}{10^{30}}.
\end{aligned}
\]

These are scalar weight enclosures. They do not evaluate the
interacting magnetic moments. Strict positivity of those moments
uses the inherited full magnetic noncommutation theorem and adds
no quantitative physical lower margin.

## 4. Actual normalization and the signed remainder

The double commutator has the same real symmetric multiplier on
both thermal orientations. Moving it between complete columns
therefore gives the magnitude bound (14), with the actual
\(\sqrt{A\,c_2(t)}\) divisor unchanged. Equations (15)–(17b)
use the full identity (T_{\chi^E}=T_\chi-T_{\chi^B}), retain
both magnetic moments in the plus-trial square, and use the
proved current moment and absolute-current lower bound with
the correct directions. For the minus trial, the second magnetic
moment is no larger than the first because its transition
multiplier lies between zero and one. Thus the claimed upper
bound by the original magnetic norm is valid.

The signed variational identity is exactly

\[
\begin{aligned}
&2\langle H,X\rangle_D-\|H\|_D^2
       -\tfrac14\|T_{\chi^B}\|_D^2\\
&=A+C-
\left\|\tfrac12T_{\chi^B}
       -e^{-80N^3}[T,[T,T_{\chi^E}]]\right\|_D^2.
\end{aligned}
\]

The complete electric cross term cancels. Both signs in equation
(20a) are retained. The complete current–magnetic overlap in
equation (18) still has no evaluated sign, so neither the positive
magnetic subtraction nor an upper absolute bound establishes a
positive excess. The opposite trial is also left unevaluated.

On the original possible-zero set the required ratio remains

\[
\delta/W=(A+C)/G_+.
\]

No separate condition (C>0), no physical-state restriction and
no replacement of (c_2) have entered. The full Pfaffian sources,
all contacts, both thermal arcs and independent histories remain.
Physical numerator endpoints, determinant margin and the original
admissible small-ratio family are still open. Ward and ledger are
unchanged. Reviewed score: (1011/25=40.44). New credit: zero.

## Replay

The frozen author command is run without write options. Its entire
standard output equals its committed receipt byte for byte. The
review verifier imports no author code; it recomputes the exact
matrix trace audit and the distinct stationary-root enclosures,
checks its entire recorded result object and all file bindings,
and prints a compact JSON summary. Its checks add zero primary
or diagnostic groups.

Signed: ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension.
