# The actual physical stationary branch on one purchased domain

**Pure October Yang–Mills; a bounded source derivation, not a Lean replay.**

Task: `october-pure-reproduction`, [Issue #112](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112).
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/ym_proof_understanding`.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.

Primary source:
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028/submission/YM/`.
The accompanying registry compares the selected source files with
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

This unit reconstructs
\[
\operatorname{paid\_ball}
\longrightarrow\operatorname{Before.receipt}
\longrightarrow\operatorname{Receipt.adjusted/throughout}
\longrightarrow\operatorname{Before.graph}.
\]
It supplies the actual stationary branch imported by the
[analytic Taylor producer](physical_taylor_analytic_producer_derivation.md).
The derivation preserves the complete score, the full fluctuation space,
every input leg and every kernel choice. Native finite-dimensional
reindexing identities are used as stated; their coordinate implementations
are an explicitly bounded source input.

## 1. Physical inputs and the order of purchases

The source's physical variables are
\[
\begin{gathered}
G:\operatorname{Gauge},\qquad
c,f:\operatorname{Side},\qquad
S:\operatorname{StepData}c\,f,\qquad
B:\operatorname{Forest}S.\operatorname{ratio},\\
t:S.\operatorname{Choices},\qquad
p:\operatorname{Clip},\qquad
R:\operatorname{PathData}G,\\
\mu,C,\Lambda:\mathbb R,\qquad n,j:\mathbb N,\qquad
Q:\operatorname{KernelChoices}.
\end{gathered}
\]
The hypotheses used by `Before.receipt` and `Before.graph` are exactly
\[
\begin{gathered}
R.\operatorname{Bounds}p\,\mu\,C\,\Lambda,\qquad
\operatorname{Larger}S,\qquad
S.\operatorname{patch}.J=j,\qquad S.\operatorname{kernel}=Q,\\
A:\operatorname{Before}G\,\mu\,C\,j\,Q\,n .
\end{gathered}
\]
Here
\[
\operatorname{Larger}S
\Longleftrightarrow
S.\operatorname{patch}.\operatorname{Branches}S.\operatorname{kernel}\,G
\ \land\
100\,\operatorname{macroR}S.\operatorname{patch}\le f.\operatorname{val}
\ \land\ 1<c.\operatorname{val}.
\]

`PathData` retains its entire `row`, `loop`, `cubic` and `quartic` families.
Its `Bounds` record includes \(\mu>0\), the exponential `SumBudget` for
every plaquette row, the complete loop budget \(\Lambda\), both higher
activity budgets \(C\), invariance of every atom, summability of every
normalizing row and loop moment, and the exact `metric_zero` and
`loop_jets` conditions. Nothing in this unit replaces that record by a
selected set of rows or fields.

`pre_order` has the quantifiers
\[
\forall G\,\mu\,C\,j\,Q\,n,\qquad
3\le n\ \Longrightarrow\
\operatorname{Nonempty}
  (\operatorname{Before}G\,\mu\,C\,j\,Q\,n).
\]
It does not require a period, block side, forest, path record or physical
background. Its nine real fields and six receipts are

| Field | Literal receipt |
|---|---|
| \(A.\operatorname{lc}\) | \(\operatorname{ExpReceipt}G\,(n+1)\,A.\operatorname{lc}\) |
| \(A.Z\) | \(\operatorname{PaintSupply}G\,(n+1)\,A.Z\) |
| \(A.X\) | \(\operatorname{SquarePay}G\,n\,A.Z\,\mu\,C\,A.X\) |
| \(A.W,A.r\) | \(\operatorname{FocusReceipt}G\,n\,A.W\,A.r\) |
| \(A.D,A.\delta\) | \(\operatorname{LogReceipt}G\,A.D\,A.\delta\) |
| \(A.c_1,A.c_2\) | \(\operatorname{Harness}G\,j\,Q\,A.c_1\,A.c_2\) |

The source buys them in the order
`exp_receipt, paint_supply, square_pay, focus_receipt, log_receipt,
link_charge`. The integer condition \(3\le n\) is stored as \(A.n_{\rm ok}\).
The actual `Bounds` hypothesis supplies positive \(\mu\) when the purchase
is used.

For the source's real normed spaces \(E,F\), function \(f:E\to F\) and
point \(x:E\), `Allows` is the original full derivative contract:
\[
\operatorname{Allows}n\,f\,x\,C
\Longleftrightarrow
\operatorname{ContDiffAt}_{\mathbb R}^{\omega}f\,x
\ \land\
\forall k\le n,\quad
\left\|\operatorname{iteratedFDeriv}_{\mathbb R}^{k}f\,x\right\|\le C .
\]
It includes \(k=0\). The purchased gauge receipts are
\[
\begin{aligned}
\operatorname{ExpReceipt}G\,n\,K
&\Longleftrightarrow
\forall x:G.\operatorname{Color},\ \|x\|\le1
\ \Longrightarrow\
\operatorname{Allows}n\,
  (z\mapsto G.\operatorname{mat}(G.\operatorname{lieExp}z))\,x\,K,\\
\operatorname{PaintSupply}G\,n\,Z
&\Longleftrightarrow
0<Z\ \land\
\forall x:G.\operatorname{Color},\
\|x\|\le\operatorname{shade}G
\ \Longrightarrow\
\operatorname{Allows}n\,
 (z\mapsto G.\operatorname{mat}(G.\operatorname{lieExp}z))\,x\,Z,\\
\operatorname{SquarePay}G\,n\,Z\,\mu\,C\,Z'
&\Longleftrightarrow
0<Z'\ \land\
\forall v:G.\operatorname{Color},\
\|v\|\le C\,\operatorname{rootsCost}G\,Z\,\mu\,n\\
&\hspace{24mm}\Longrightarrow
\operatorname{Allows}n\,(z\mapsto\|z\|^2/2)\,v\,Z',\\
\operatorname{LogReceipt}G\,D\,\delta
&\Longleftrightarrow
0<D\ \land\ 0<\delta\ \land\
\forall u:G.\operatorname{El},\
G.\operatorname{chord}u\le\delta\\
&\hspace{9mm}\Longrightarrow
G.\operatorname{lieExp}(G.\operatorname{plog}(G.\operatorname{mat}u))=u
\ \land\
\|G.\operatorname{plog}(G.\operatorname{mat}u)\|
 \le D\,G.\operatorname{chord}u,\\
\operatorname{FocusReceipt}G\,n\,W\,r
&\Longleftrightarrow
0<r\ \land\
\forall X:G.\operatorname{Mat},\ \|X-1\|<r\\
&\hspace{9mm}\Longrightarrow
\operatorname{Allows}n\,
 (x\mapsto G.\operatorname{mat}(G.\operatorname{focus}x))\,X\,W\\
&\hspace{24mm}\land\
\forall u,\ G.\operatorname{Nearest}u\,X
\ \Longrightarrow\ u=G.\operatorname{focus}X .
\end{aligned}
\]
Here \(\operatorname{shade}G=1+G.\operatorname{lieDim}\).
The compact-ball purchases use the gauge's original exponential, logarithm
and nearest-point analytic theorems. Their deeper gauge proofs remain
explicit inputs.

Sources:
[PathActions.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/PathActions.lean),
`PathData/Bounds`;
[Paths.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/Paths.lean),
`Before/pre_order`;
[Calculus.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/Calculus.lean),
`Allows`;
[FrameScore.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/FrameScore.lean),
`ExpReceipt/exp_receipt`;
[FrameMin.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/FrameMin.lean),
`LogReceipt/log_receipt`.

## 2. Exact physical radius and equality of all choices

### 2.1 The full field and fixed gauge costs

The source's `Positions` spaces store the complete physical real field.
`partSpace` and `tint` are continuous linear equivalences; `paint B G`
combines these equivalences into
\[
\operatorname{Positions}(\operatorname{Joint}B\,G)
\ \simeq_L\
\operatorname{In}G\,c\times\operatorname{AxisChart}G\,B.
\]
The full field maps are
\[
\begin{aligned}
\operatorname{outer}G\,B\,v
 &=\operatorname{represent}((\operatorname{paint}B\,G\,v).1),\\
\operatorname{fine}G\,B\,v
 &=\operatorname{lifting}B\,
   (\operatorname{outer}G\,B\,v)\,
   ((\operatorname{paint}B\,G\,v).2).
\end{aligned}
\]
Their native reindexing and norm identities are imported unchanged.
In particular
\[
\|\operatorname{tint}G\,\iota\,x\|
\le\operatorname{shade}G\,\|x\|,
\qquad
\|(\operatorname{tint}G\,\iota)^{-1}x\|\le\|x\|.
\]
There is no factor depending on the number of torus sites.

The original cost functions used below are
\[
\begin{aligned}
\operatorname{composeCost}n\,K\,C
 &=n!\,K(1+C)^n,\\
\operatorname{priceCost}G\,C
 &=1+\|\operatorname{traceCharge}G\|\,C,\\
\operatorname{traceCharge}G
 &=-\frac1{G.\operatorname{repDim}}\,
   \operatorname{Complex.reCLM}\circ
   \operatorname{Matrix.traceLinearMap}
     (\operatorname{Fin}G.\operatorname{repDim})\,\mathbb R\,\mathbb C,\\
\operatorname{travelCost}G\,n\,a\,C
 &=\operatorname{composeCost}n\,
   \left[
      \exp(1)\,\|1:G.\operatorname{Mat}\|\,
      \bigl(1+2^n(1+a)\bigr)^n
   \right]\,C,\\
\operatorname{outerCost}G\,n\,Z
 &=\operatorname{composeCost}n\,Z\,(\operatorname{shade}G),\\
\operatorname{fineCost}G\,n\,Z
 &=\operatorname{outerCost}G\,n\,Z+\|1:G.\operatorname{Mat}\|\\
 &\quad+
 2^n\bigl(\operatorname{outerCost}G\,n\,Z+\|1:G.\operatorname{Mat}\|\bigr)^2.
\end{aligned}
\]
The entire-matrix travel estimate is a stated input here. Its dependence
on walk length is exactly the one displayed.

For a general real normed input space \(E\), the source uses
\[
\begin{aligned}
\operatorname{Inputs}U\,n\,C
\Longleftrightarrow{}&
U(0)=1\ \land\ 0\le C\\
&\land\
\forall e:\operatorname{Bond}f,\ \forall x:E,\ \|x\|\le1
\Longrightarrow
\operatorname{Allows}n\,
(z\mapsto G.\operatorname{mat}(U(z)e))\,x\,C .
\end{aligned}
\]
`fine_supply` gives this for the actual `fine G B` with
\(\operatorname{fineCost}G\,n\,Z\).

### 2.2 Every radius in the predictor payment

For the source patch \(P\),
\[
\begin{aligned}
P.\operatorname{radius}&=(P.J+3)P.L.\operatorname{val},\\
\operatorname{points}P
 &=\bigl(2(P.J+3)P.L.\operatorname{val}+1\bigr)^4,\\
\operatorname{rootGap}P
 &=\frac{2}{(\operatorname{points}P)^2}
 =\frac{2}
 {\bigl(2(P.J+3)P.L.\operatorname{val}+1\bigr)^8},\\
\operatorname{alignCost}P
 &=1+24(\operatorname{points}P)^2.
\end{aligned}
\]
The factor \(24\) is the cardinality of `Lattice.Order`, the permutation
group of the four axes. The `rootGap` denominator is the square of the
number of patch points.

The original local variables \(e\) in `scoreCost` and \(F\) in
`connectorCost` give the exact definitions
\[
\begin{aligned}
e&=\operatorname{composeCost}n\,K\,1,\\
\operatorname{scoreCost}P\,G\,n\,K\,C
 &=\operatorname{priceCost}G
 \left[
 2^n\left(
 2^n e\,
 \operatorname{travelCost}G\,n\,(8P.\operatorname{radius})\,
   (\operatorname{composeCost}n\,C\,1)
 \right)e
 \right],\\
\operatorname{hilbertRadius}P\,G\,n\,K\,C
 &=\min\left\{
 1,\frac{\operatorname{rootGap}P}
 {2(1+\operatorname{scoreCost}P\,G\,n\,K\,C)}
 \right\},\\
\operatorname{Inputs.variation}G\,C
 &=\frac{C}{G.\operatorname{colorScale}},\\
\operatorname{Inputs.pathChange}G\,P\,C
 &=1+8P.\operatorname{radius}\,\frac{C}{G.\operatorname{colorScale}},\\
\operatorname{connectorMove}P\,G\,C
 &=2\,\operatorname{alignCost}P\,
          \operatorname{Inputs.pathChange}G\,P\,C
   +P.L.\operatorname{val}\frac{C}{G.\operatorname{colorScale}},\\
\operatorname{hatsCost}P\,G\,n\,K\,C
 &=\operatorname{composeCost}n\,K
 \left[
 \operatorname{implicitCost}1\,
   (\operatorname{scoreCost}P\,G\,(n+1)\,K\,C)\,
   (\operatorname{rootGap}P/2)^{-1}\,n
 \right],\\
F&=\operatorname{hatsCost}P\,G\,n\,K\,C,\\
\operatorname{connectorCost}P\,G\,n\,K\,C
 &=2^n
 \left(2^nF\,\operatorname{travelCost}G\,n\,P.L.\operatorname{val}\,C\right)F .
\end{aligned}
\]
The original finite-order frame-branch invoice is defined, for the source
parameters \(R,M,C:\mathbb R\), by
\[
\begin{aligned}
\operatorname{implicitCost}R\,M\,C\,0&=R,\\
\operatorname{implicitCost}R\,M\,C\,(n+1)
&=\operatorname{implicitCost}R\,M\,C\,n\\
&\quad+
C\left[
M+|\operatorname{OrderedFinpartition}(n+1)|\,M
 \bigl(1+\operatorname{implicitCost}R\,M\,C\,n\bigr)^{n+1}
\right].
\end{aligned}
\]
Its `branch_jets` supplier is retained as an imported boundary of this unit.

The source's `frameRadius` is the following nested minimum, here written
with its complete arguments:
\[
\begin{aligned}
&\operatorname{frameRadius}P\,G\,n\,K\,C\,D\,\delta\,Q\\
&=\min\left\{
 \operatorname{hilbertRadius}P\,G\,n\,K\,C,\ 
 \min\left\{
 \frac{Q.\operatorname{frame\_cut}}
      {3\,\operatorname{Inputs.pathChange}G\,P\,C},\
 \min\left\{
 \frac{\delta}
 {\operatorname{alignCost}P\,\operatorname{Inputs.pathChange}G\,P\,C},\
 \frac{\operatorname{hilbertRadius}P\,G\,n\,K\,C}
 {\operatorname{points}P\,D\,\operatorname{alignCost}P\,
    \operatorname{Inputs.pathChange}G\,P\,C}
 \right\}\right\}\right\},\\[1mm]
&\operatorname{predictionRadius}P\,G\,Q\,n\,K\,C\,D\,\delta\,r\\
&=\min\left\{
 \operatorname{frameRadius}P\,G\,(n+1)\,K\,C\,D\,\delta\,Q,\
 \min\left\{
 \frac{\sqrt{Q.\operatorname{predictor\_cut}}}
      {\operatorname{connectorMove}P\,G\,C},\
 \frac r{G.\operatorname{colorScale}\,
                \operatorname{connectorMove}P\,G\,C}
 \right\}\right\},\\
&\operatorname{paidRadius}G\,n\,Z\,K\,D\,\delta\,r\,P\,Q\\
&=\operatorname{predictionRadius}P\,G\,Q\,n\,K\,
      (\operatorname{fineCost}G\,(n+1)\,Z)\,D\,\delta\,r .
\end{aligned}
\]
Under the receipts of `paid_ball`, every denominator is positive and
\[
0<
\operatorname{paidRadius}G\,n\,Z\,K\,D\,\delta\,r\,P\,Q
\le1 .
\]
The strict input ball, rather than its boundary, is used for all tag
identities.

### 2.3 Why both types of choices agree on that ball

For this part the exact common hypotheses are
\[
\begin{gathered}
2\le n,\qquad
\operatorname{Inputs}U\,(n+1)\,C,\qquad
\operatorname{ExpReceipt}G\,(n+1)\,K,\qquad
\operatorname{LogReceipt}G\,D\,\delta,\\
x\in\operatorname{ball}\left(
0,\operatorname{frameRadius}S.\operatorname{patch}\,G\,(n+1)\,
 K\,C\,D\,\delta\,S.\operatorname{kernel}\right).
\end{gathered}
\]
The frame supplier `frame_comparison` then states, for every actual site choice
\(t:S.\operatorname{SitesChoice}\) and every \(y:\operatorname{Site}c\),
\[
\begin{aligned}
S.\operatorname{frames}(Ux)\,t\,y
&=S.\operatorname{patch}.\operatorname{frameFromCoordinates}G\\
&\quad\left(
\operatorname{branchLog}S.\operatorname{patch}\,
 (S.\operatorname{ratio}.\operatorname{embed}y)\,U\,x
\right),\\
\forall i:S.\operatorname{patch}.\operatorname{Points},\qquad
G.\operatorname{chord}
 (S.\operatorname{frames}(Ux)\,t\,y\,i)
&\le
\operatorname{alignCost}S.\operatorname{patch}\,
\operatorname{Inputs.pathChange}G\,S.\operatorname{patch}\,C\,\|x\|.
\end{aligned}
\]
The first equality contains the same function for every \(t\).
The complete connector has two such frames and one walk of length
\(S.\operatorname{patch}.L.\operatorname{val}\), hence
\[
\forall t\,b\,i,\qquad
G.\operatorname{chord}(S.\operatorname{connector}(Ux)\,t\,b\,i)
\le\operatorname{connectorMove}S.\operatorname{patch}\,G\,C\,\|x\|.
\]

`uses_bond` uses the source-local names
\[
Y=S.\operatorname{connector}(Ux)\,t.1\,b,\qquad
J=\operatorname{connectorMove}S.\operatorname{patch}\,G\,C,\qquad
L=S.\operatorname{kernel}.\operatorname{predictor\_cut},\qquad
a=J\|x\|.
\]
For \(x\) in the stated prediction ball,
\[
0\le a<\sqrt L,\qquad L>0.
\]
Since every patch weight is nonnegative and their sum is one,
\[
\begin{aligned}
S.\operatorname{patch}.\operatorname{bondCost}Y\,1
&\le
\sum_{i:S.\operatorname{patch}.\operatorname{Points}}
 S.\operatorname{patch}.\operatorname{weight}i\ \frac{a^2}{2}\\
&=\frac{a^2}{2}
\le\frac L2<L .
\end{aligned}
\]
Thus the actual predictor takes its `best` branch for every \(t,b\).
The same weights give
\[
\begin{aligned}
\|\operatorname{averageX}S.\operatorname{patch}\,Y-1\|
&\le G.\operatorname{colorScale}\,J\|x\|\\
&<r .
\end{aligned}
\]
The `FocusReceipt` therefore identifies the actual predictor with
\[
S.\operatorname{prediction}(Ux)\,t\,b
=G.\operatorname{focus}
 \bigl(\operatorname{averageX}S.\operatorname{patch}\,
             (S.\operatorname{connector}(Ux)\,t.1\,b)\bigr).
\]
For equality of tags, `picked_tags` needs only the common frame equality
and the strict `usesBest` test:
\[
\forall t,t':S.\operatorname{Choices},\qquad
S.\operatorname{prediction}(Ux)\,t
=S.\operatorname{prediction}(Ux)\,t'.
\]
This last equality does not require the `FocusReceipt`; the latter supplies
the analytic derivative invoice.

For finite-dimensional \(E\), `frame_pay, connector_pay, prediction_pay`
give, at every point of the same open domains,
\[
\begin{aligned}
&\operatorname{Allows}n\,
 (x\mapsto G.\operatorname{mat}
  (S.\operatorname{frames}(Ux)\,t\,y\,i))\,x\,
  (\operatorname{hatsCost}S.\operatorname{patch}\,G\,n\,K\,C),\\
&\operatorname{Allows}n\,
 (x\mapsto G.\operatorname{mat}
  (S.\operatorname{connector}(Ux)\,t\,b\,i))\,x\,
  (\operatorname{connectorCost}S.\operatorname{patch}\,G\,n\,K\,C),\\
&\operatorname{Allows}n\,
 (x\mapsto G.\operatorname{mat}
  (S.\operatorname{prediction}(Ux)\,t\,b))\,x\,
 \left[
 \operatorname{composeCost}n\,W
  (\operatorname{connectorCost}S.\operatorname{patch}\,G\,n\,K\,C)
 \right].
\end{aligned}
\]
The weighted average in the last composition pays exactly the displayed
connector cost because
\(\sum_i S.\operatorname{patch}.\operatorname{weight}i=1\).
Equality on an open ball supplies the actual analytic germ at each point.

Sources:
[Array.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/Array.lean),
`paint/tint/outer/fine/outerCost/fineCost/fine_supply`;
[Travel.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/Travel.lean),
`traceCharge/priceCost/travelCost`;
[FrameBall.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/FrameBall.lean),
`Inputs/hilbertRadius/frameRadius/selects/branch_jets`;
[Prediction.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/Prediction.lean),
`FocusReceipt` and all displayed predictor suppliers.

## 3. The complete paid score, its all-leg bounds and its normalization

The actual real function is
\[
\begin{aligned}
\operatorname{priced}B\,t\,p\,R
 &=\operatorname{uncurry}(\operatorname{tested}B\,t\,p\,R)
     \circ\operatorname{paint}B\,G,\\
\operatorname{priced}B\,t\,p\,R\,x
 &=\operatorname{mainTerm}p\,R\,(\operatorname{fine}G\,B\,x)\\
 &\quad+
\operatorname{noiseTaylor}S\,
  (\operatorname{outer}G\,B\,x)\,
  (\operatorname{fine}G\,B\,x)\,t .
\end{aligned}
\]
The score uses the full quadratic, cubic and quartic activities. The same
`PathData` also retains its loop family, consumed in the subsequent thermal
term; it is not an additional term in this definition of `tested`.

For the source's signed configurations
\[
\operatorname{signedFine}B\,x\,s
=\operatorname{pull}s\,0\,(\operatorname{fine}G\,B\,x),
\]
the exact full local score is
\[
\begin{aligned}
\operatorname{quad}B\,p\,R\,s\,i\,x
&=p.\operatorname{direct}\,
 G.\operatorname{price}
  (\operatorname{faceValue}(\operatorname{signedFine}B\,x\,s)\,i)\\
&\quad+\frac12
 \|R.\operatorname{ell}(\operatorname{signedFine}B\,x\,s)\,i\|^2,\\
\operatorname{named}B\,s\,p\,R\,i\,x
&=\sum_{j:\operatorname{PlaqAxes}}
 \operatorname{quad}B\,p\,R\,s\,(i,j)\,x\\
&\quad+\sum_{j:\mathbb N}
 (R.\operatorname{cubic}j).\operatorname{unmasked}
   (\operatorname{signedFine}B\,x\,s)\,i\\
&\quad+\sum_{j:\mathbb N}
 (R.\operatorname{quartic}j).\operatorname{unmasked}
   (\operatorname{signedFine}B\,x\,s)\,i,\\
\operatorname{mainTerm}p\,R\,(\operatorname{fine}G\,B\,x)
&=\frac1{384}
 \sum_{s:\operatorname{Signed}}\sum_{i:\operatorname{Site}f}
      \operatorname{named}B\,s\,p\,R\,i\,x .
\end{aligned}
\]
The two infinite sums are the source's convergent `tsum`. The factor is
exact:
\[
|\operatorname{Signed}|=|\operatorname{Perm}(\operatorname{Fin}4)|\,
 |\operatorname{Fin}4\to\operatorname{Bool}|
=4!\,2^4=384.
\]
Every signed configuration and every atom label remains in the sum.

The all-leg contract uses the source functions `entry` and `spanSites`:
`entry` is the native evaluation of the whole iterated derivative on its
complete ordered list of legs, and
\[
\operatorname{spanSites}l\,y\,q
=\sum_{i:\operatorname{Fin}k}
  \operatorname{separation}y\,(l(qi)).
\]
The precise `Scatter` quantifiers are
\[
\begin{aligned}
\operatorname{Scatter}l\,a\,N\,F\,x\,C
\Longleftrightarrow\
\forall k\le N,\ \forall q:\operatorname{Fin}k\to\iota,\
\forall j:\operatorname{Fin}k,\qquad
\|\operatorname{entry}F\,x\,q\|
\le C e^{-a\operatorname{spanSites}l\,(l(qj))\,q}.
\end{aligned}
\]
For \(k=0\) the final index type is empty. This contract places no
volume-independent bound on the value of the extensive scalar score.
The full native entry identities remain imported, without a component
expansion of the color field.

The source tariffs are
\[
\begin{aligned}
\operatorname{entryWidth}n\,L\,\mu
 &=\frac{\mu}{4(n+1)(1+L.\operatorname{val})},\\
\operatorname{weaker}n\,a&=\frac{a}{2(n+1)},\\
\operatorname{countCost}a
 &=\frac{e^{2a}6!}{a^6}\,2^4
 =\frac{11520\,e^{2a}}{a^6},\\
\operatorname{pathPrice}G\,Z\,\mu\,n
 &=\operatorname{composeCost}n
   \left[
   \left(1+\frac{2^n}{e^{\mu/4}-1}\right)^n
   \right](\operatorname{fineCost}G\,n\,Z),\\
\operatorname{rootsCost}G\,Z\,\mu\,n
 &=\operatorname{pathPrice}G\,Z\,\mu\,n\,
   |\operatorname{Work.F02.slotConst}G|\,
   \|\operatorname{Work.F02.colorReal}G\|\,e^\mu,\\
\operatorname{atomCost}G\,Z\,\mu\,n\,k
 &=\operatorname{pathPrice}G\,Z\,\mu\,n\,
   |\operatorname{Work.F02.slotConst}G|^k e^\mu .
\end{aligned}
\]
The denominator in `pathPrice` is
\(\operatorname{Work.F02.radius}(\mu/2)=e^{\mu/4}-1>0\).
The full-color `colorReal` and entire-atom producers are retained as
native input identities; the complete-atom payment was expanded in the
accepted analytic Taylor unit.

The exact costs of the physical scalar and noise parts are
\[
\begin{aligned}
\operatorname{quadCost}G\,n\,Z\,Z'\,\mu\,C\,p\,L
&=|p.\operatorname{direct}|\,
  \operatorname{priceCost}G
   (\operatorname{travelCost}G\,n\,4\,(\operatorname{fineCost}G\,n\,Z))\\
&\quad\cdot
  \exp\!\left(
  \operatorname{entryWidth}n\,L\,\mu\
  n(5+L.\operatorname{val})
  \right)\\
&\quad+
 \left(\sum_{i=0}^{n}
      |\operatorname{OrderedFinpartition}i|\right)
 Z'\bigl(1+C\,\operatorname{rootsCost}G\,Z\,\mu\,n\bigr)^n,\\
\operatorname{faceBudget}G\,n\,Z\,Z'\,\mu\,C\,p\,L
&=6\,\operatorname{quadCost}G\,n\,Z\,Z'\,\mu\,C\,p\,L\\
&\quad+
 C\,\operatorname{atomCost}G\,Z\,\mu\,n\,3
 +C\,\operatorname{atomCost}G\,Z\,\mu\,n\,4,\\
\operatorname{mainCost}G\,n\,Z\,Z'\,\mu\,C\,p\,L
&=\operatorname{faceBudget}G\,n\,Z\,Z'\,\mu\,C\,p\,L\
 \operatorname{countCost}
   (\operatorname{entryWidth}n\,L\,\mu/2),\\
\operatorname{noiseCost}P
&=3P.L.\operatorname{val}+16P.\operatorname{radius}
 =(16P.J+51)P.L.\operatorname{val},\\
\operatorname{noiseEntry}G\,n\,Z\,K\,W\,\mu\,P
&=\operatorname{priceCost}G
 \left[
 2^n\,\operatorname{outerCost}G\,(n+1)\,Z\
 \operatorname{composeCost}n\,W
  (\operatorname{connectorCost}P\,G\,n\,K\,
       (\operatorname{fineCost}G\,(n+1)\,Z))
 \right]\\
&\quad\cdot
 \exp\!\left(
 \operatorname{entryWidth}n\,P.L\,\mu\
 n(16P.J+51)P.L.\operatorname{val}
 \right),\\
\operatorname{allCost}G\,n\,Z\,Z'\,\mu\,C\,K\,W\,p\,P\,Q
&=1+\left|
 \operatorname{mainCost}G\,n\,Z\,Z'\,\mu\,C\,p\,P.L\right.\\
&\qquad\left.+
 |Q.\operatorname{penalty}|\,
 \operatorname{noiseEntry}G\,n\,Z\,K\,W\,\mu\,P\
 4\,\operatorname{countCost}(\operatorname{entryWidth}n\,P.L\,\mu/2)
 \right| .
\end{aligned}
\]

The coefficient \(6\) counts the complete plaquette-axis set. The
coefficient \(4\) in the noise payment counts all coarse bond directions
at the same embedded site. The sum over fine sites is paid by exponential
summability. For the main score, the signed normalization cancels exactly:
\[
\frac1{384}
 \sum_{s:\operatorname{Signed}}
 \operatorname{faceBudget}G\,n\,Z\,Z'\,\mu\,C\,p\,S.\operatorname{patch}.L\
 \operatorname{countCost}
   (\operatorname{entryWidth}n\,S.\operatorname{patch}.L\,\mu/2)
=\operatorname{mainCost}G\,n\,Z\,Z'\,\mu\,C\,p\,S.\operatorname{patch}.L .
\]
No normalization by the number of fine sites is inserted.

More explicitly, `scatter` starts with
`Beacon` bounds of common price \(C\), locality rate \(a>0\), and site
multiplicity \(h_c\). Its exact payment is
\[
\begin{aligned}
\operatorname{Scatter}l\,
 \frac{a}{2(N+1)}\,N\,
 \left(z\mapsto\sum_i f(i)(z)\right)\,x\,
 \left(C\,h_c\,\operatorname{countCost}(a/2)\right).
\end{aligned}
\]
For the physical main score \(h_c=1\), because the signed affine site map
is injective. For the noise score \(h_c=4\), because the coarse-site
embedding is injective and all four directions are retained.

The final `paid_ball` statement uses \(2\le n\), the same `Bounds`,
`Branches`, `PaintSupply` at order \(n+1\), `SquarePay` at order \(n\),
`ExpReceipt` at order \(n+1\), and the displayed `LogReceipt/FocusReceipt`.
For every \(t:S.\operatorname{Choices}\), its conclusion is
\[
\begin{gathered}
0<\operatorname{paidRadius}G\,n\,Z\,K\,D\,\delta\,r\,
 S.\operatorname{patch}\,S.\operatorname{kernel},\\
\forall x\in
\operatorname{ball}\left(
0,\operatorname{paidRadius}G\,n\,Z\,K\,D\,\delta\,r\,
 S.\operatorname{patch}\,S.\operatorname{kernel}\right),\\
\operatorname{ContDiffAt}_{\mathbb R}^{\omega}
 (\operatorname{priced}B\,t\,p\,R)\,x,\\
\operatorname{Scatter}(\operatorname{address}B\,G)\,
 \frac{\mu}{8(n+1)^2(1+S.\operatorname{patch}.L.\operatorname{val})}\,
 n\,(\operatorname{priced}B\,t\,p\,R)\,x\\
\hspace{15mm}\left[
\operatorname{allCost}G\,n\,Z\,Z'\,\mu\,C\,K\,W\,p\,
 S.\operatorname{patch}\,S.\operatorname{kernel}
\right],\\
\forall t':S.\operatorname{Choices},\qquad
\operatorname{priced}B\,t\,p\,R\,x
=\operatorname{priced}B\,t'\,p\,R\,x .
\end{gathered}
\]
The equality is pointwise throughout the same open ball, so it also gives
equality of all derivative germs there.

Sources:
[ScoreBounds.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/ScoreBounds.lean),
`quad/named/main_beacons/penalized/paid_ball` and all displayed tariffs;
[Scatter.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/Scatter.lean),
`Scatter/price_relative/scatter`;
[Entries.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/Entries.lean),
`entryWidth/pathPrice/rootsCost/atomCost`;
[Space/Index.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Space/Index.lean),
`Signed` and its complete finite equivalence.

## 4. The flat Hessian: complete curl and predictor energies

The source definitions retain whole physical color vectors:
\[
\begin{aligned}
\operatorname{wheel}p\,R\,z
&=\sum_{x:\operatorname{Face}(\operatorname{Per}f)}
 \left[
 p.\operatorname{direct}\,
       \|\operatorname{faceCurl}x\,z\|^2
 +\|\operatorname{ellLine}R\,x\,z\|^2
 \right],\\
\operatorname{flatPrice}S\,p\,R\,z
&=\frac1{384}\sum_{s:\operatorname{Signed}}
   \operatorname{wheel}p\,R\,(\operatorname{pulled}z.2\,s)\\
&\quad+
 S.\operatorname{kernel}.\operatorname{penalty}
 \sum_b\|\operatorname{residual}S\,z\,b\|^2 .
\end{aligned}
\]
The complete row term \(\operatorname{ellLine}R\) remains present.

`gear_limit` and `wheel_limit` have the exact factors
\[
\begin{aligned}
\lim_{\substack{t\to0\\t\ne0}}
\frac{\operatorname{quadratic}p\,R
       (\operatorname{represent}(t\mathbin{\bullet}z))}{t^2}
&=\frac{\operatorname{wheel}p\,R\,z}{2},\\
\lim_{\substack{u\to0\\u\ne0}}
\frac{\operatorname{flat}S\,t\,p\,R(u\mathbin{\bullet}z)}{u^2}
&=\frac{\operatorname{flatPrice}S\,p\,R\,z}{2}.
\end{aligned}
\]
The entire cubic and quartic activities have zero second-order limit,
by `uncut_limit` at \(k=0\) and \(k=1\), respectively. Their complete sums
remain in the function whose limit is taken.

In the original `price_identity` proof, the local functions are
\[
f=\operatorname{flat}S\,t\,p\,R,\qquad
T=\operatorname{uncurry}(\operatorname{tested}B\,t\,p\,R),\qquad
g=\operatorname{inclusion}B.
\]
The scalar second-order limit and the complete smoothness supplier give
\[
f(0)=0,\qquad \operatorname{fderiv}_{\mathbb R}f(0)=0,\qquad
\operatorname{iteratedFDeriv}_{\mathbb R}^{2}f(0)[y,y]
=\operatorname{flatPrice}S\,p\,R\,y .
\]
The actual local identity is \(T=f\circ g\) as germs at zero. The unchanged
full inclusion identity gives
\[
g(0)=0,\qquad
\operatorname{fderiv}_{\mathbb R}g(0)\,y
=\bigl(y.1,\operatorname{stretch}B\,y\bigr).
\]
The second derivative of the composition is therefore
\[
\begin{aligned}
\operatorname{iteratedFDeriv}_{\mathbb R}^{2}(f\circ g)(0)[y,y]
&=
\operatorname{iteratedFDeriv}_{\mathbb R}^{2}f(0)
 \left[
 \operatorname{fderiv}_{\mathbb R}g(0)y,\
 \operatorname{fderiv}_{\mathbb R}g(0)y
 \right]\\
&\quad+
\operatorname{fderiv}_{\mathbb R}f(0)
 \left(\operatorname{iteratedFDeriv}_{\mathbb R}^{2}g(0)[y,y]\right)\\
&=\operatorname{flatPrice}S\,p\,R
      \bigl(y.1,\operatorname{stretch}B\,y\bigr).
\end{aligned}
\]
The last term in the first equality is exactly zero.

Consequently, for every actual \(t\),
\[
\begin{gathered}
\operatorname{ContDiffAt}_{\mathbb R}^{\omega}T(0),\qquad
T(0)=0,\qquad \operatorname{fderiv}_{\mathbb R}T(0)=0,\\
\forall y,\qquad
\operatorname{iteratedFDeriv}_{\mathbb R}^{2}T(0)[y,y]
=\operatorname{flatPrice}S\,p\,R
      \bigl(y.1,\operatorname{stretch}B\,y\bigr).
\end{gathered}
\]
This is the complete quadratic-form identity; the native Hessian matrix
is subsequently identified with this same tensor.

For `wallet`, the source sets \(z=\operatorname{stretch}B(0,v)\), where
\(v:\operatorname{AxisChart}G\,B\) is arbitrary. Then
\[
\operatorname{residual}S(0,z)=-\operatorname{bills}S\,z .
\]
All \(\operatorname{wheel}p\,R\,(\operatorname{pulled}z\,s)\) are
nonnegative. The identity orientation contributes the following lower
bound to the complete normalized sum:
\[
\begin{aligned}
&\frac{p.\operatorname{direct}}{384}
 \sum_{i:\operatorname{Body}2\,f}
  \|\operatorname{dColor}G\,f\,1\,z\,i\|^2\\
&\qquad+
S.\operatorname{kernel}.\operatorname{penalty}
 \sum_{i:\operatorname{Body}1\,c}
  \|\operatorname{bills}S\,z\,i\|^2\\
&\le
\operatorname{iteratedFDeriv}_{\mathbb R}^{2}
  (\operatorname{tested}B\,t\,p\,R\,0)(0)[v,v].
\end{aligned}
\]
Thus the original
\[
\operatorname{spoke}p
=|\operatorname{Signed}|^{-1}p.\operatorname{direct}
=\frac{p.\operatorname{direct}}{384}>0
\]
has its exact signed normalization.

### 4.1 The complete shell payment and its numerical factors

`Harness` fixes \(C,D>0\) before \(L\) and both periods. For every
\(S\) with kernel \(K\), patch order \(j\), and
\(100\operatorname{macroR}S.\operatorname{patch}\le f.\operatorname{val}\),
it applies to every forest, every full configuration in the actual slice,
every fine bond and every usable choice at its parent:
\[
\operatorname{Cops}U\,1\,(S.\operatorname{prediction}U\,t)\,e\,
  (\operatorname{linkCost}K\,C\,D\,S.\operatorname{patch}.L).
\]
The exact cost is
\[
\begin{aligned}
\operatorname{linkCost}K\,C\,D\,L
&=(8L.\operatorname{val}+1)D\,L.\operatorname{val}
  +2C(L.\operatorname{val})^2\\
&\quad+
\frac{2\max\{1,K.\operatorname{predictor\_cut}^{-1}\}(2C+D)}
     {(L.\operatorname{val})^2}.
\end{aligned}
\]
`link_charge` obtains the same \(C,D\) from `planting` and pays the
root/seam walk with this cost. The geometric `planting` producer remains
an explicit upstream input.

On the full real line \(\operatorname{represent}(t\mathbin{\bullet}x)\),
`Work.F01.link_bound` differentiates the actual shell estimate. If
\(x\) vanishes on the given forest's trunks, it gives, for every fine bond
\(e\),
\[
\begin{aligned}
\|\operatorname{collect}G\,x\,e\|
&\le C
 \sum_{z\in\operatorname{box}(\operatorname{macroR}S.\operatorname{patch})}
 \sum_{p:\operatorname{PlaqAxes}}
 \left\|
 \operatorname{dColor}G\,f\,1\,x
 \left(
 \operatorname{wrap}f\,z
 +S.\operatorname{ratio}.\operatorname{embed}
      (S.\operatorname{ratio}.\operatorname{parent}e.1),\
 \operatorname{plaquette}p
 \right)
 \right\|\\
&\quad+
\left\|
 \operatorname{bills}S\,x
  (S.\operatorname{ratio}.\operatorname{parent}e.1,
   \operatorname{coord}e.2)
\right\|.
\end{aligned}
\]
The required original hypotheses are `Branches`, nonnegative \(C\), trunk
vanishing, and the shell `Cops` statement for every actual slice
configuration usable at that parent. The chord limit is normalized by
\(\|t\|^{-1}\), giving exactly the full physical color norm.

The scalar counting proof `sum_estimate` uses the source variables
\(g:\operatorname{Ratio}c\,f\), \(X:\operatorname{Finset}\operatorname{Cover}\),
\(F:\operatorname{Body}2\,f\to\mathbb R\),
\(Y:\operatorname{Body}1\,c\to\mathbb R\), and
\(u:\operatorname{Bond}f\to\mathbb R\).
For \(u(e)\ge0\) and its displayed pointwise shell bound, the algebra is
\[
\begin{aligned}
u(e)^2
&\le
\left(C\sum_{z\in X}\sum_p
 F(\operatorname{wrap}f\,z+g.\operatorname{embed}
     (g.\operatorname{parent}e.1),\operatorname{plaquette}p)
 +Y(g.\operatorname{parent}e.1,\operatorname{coord}e.2)\right)^2\\
&\le
2C^2\left(\sum_{z\in X}\sum_p
 F(\operatorname{wrap}f\,z+g.\operatorname{embed}
     (g.\operatorname{parent}e.1),\operatorname{plaquette}p)\right)^2\\
&\quad+
2Y(g.\operatorname{parent}e.1,\operatorname{coord}e.2)^2 .
\end{aligned}
\]
The second inequality follows from the square of the difference of its
two scalar summands. Cauchy–Schwarz on the complete offset/plaquette sum
then pays \(|X|\,6\).

For each fixed offset \(z\), the map
\[
(i,p)\longmapsto
(\operatorname{wrap}f\,z+g.\operatorname{embed}i,\operatorname{plaquette}p)
\]
is injective in the coarse site and plaquette label. It gives
\[
\sum_{i:\operatorname{Site}c}
\left(\sum_{z\in X}\sum_p
  F(\operatorname{wrap}f\,z+g.\operatorname{embed}i,
      \operatorname{plaquette}p)\right)^2
\le 6|X|^2\sum_{b:\operatorname{Body}2\,f}F(b)^2 .
\]
This argument requires no injectivity of the offset map into the torus.

The exact parent multiplicity is
\[
\sum_{i:\operatorname{Site}f}F(g.\operatorname{parent}i)
=|\operatorname{Site}g.\operatorname{count}|
 \sum_{i:\operatorname{Site}c}F(i).
\]
Therefore
\[
\begin{aligned}
\operatorname{curlFactor}L\,X\,C
&=2C^2\,|\operatorname{Site}L|\,4\,(|X|\,6)\,|X|
 =48C^2(L.\operatorname{val})^4|X|^2,\\
\operatorname{probeFactor}L
&=2|\operatorname{Site}L|
 =2(L.\operatorname{val})^4,\\
\sum_e u(e)^2
&\le
\operatorname{curlFactor}g.\operatorname{count}\,X\,C
 \sum_bF(b)^2
 +\operatorname{probeFactor}g.\operatorname{count}
 \sum_bY(b)^2 .
\end{aligned}
\]
These sums keep whole physical color norms when applied to the preceding
shell estimate.

### 4.2 The flat mass with all powers displayed

The source's `zeroGap` is
\[
\begin{aligned}
&\operatorname{zeroGap}P\,Q\,p\,C\,D\\
&=
\frac{\min\{\operatorname{spoke}p,Q.\operatorname{penalty}\}}
 {1+\operatorname{curlFactor}P.L\,
           (\operatorname{box}(\operatorname{macroR}P))\,
           (\operatorname{linkCost}Q\,C\,D\,P.L)
    +\operatorname{probeFactor}P.L}\\
&=
\frac{\min\{p.\operatorname{direct}/384,Q.\operatorname{penalty}\}}
 {1+
 48\bigl(\operatorname{linkCost}Q\,C\,D\,P.L\bigr)^2
    (P.L.\operatorname{val})^4
    \bigl(2(P.J+7)P.L.\operatorname{val}+1\bigr)^8
 +2(P.L.\operatorname{val})^4}
>0 .
\end{aligned}
\]
Indeed
\[
\operatorname{macroR}P=(P.J+7)P.L.\operatorname{val},\qquad
|\operatorname{box}(\operatorname{macroR}P)|
=\bigl(2(P.J+7)P.L.\operatorname{val}+1\bigr)^4.
\]
The box cardinality is in the integer cover.

For `symbolic_gap`, the original local variables are
\[
x=\operatorname{stretch}B(0,v),\quad
X=\operatorname{box}(\operatorname{macroR}S.\operatorname{patch}),\quad
e=\operatorname{linkCost}S.\operatorname{kernel}\,Z\,D\,S.\operatorname{patch}.L,
\quad
a=\operatorname{zeroGap}S.\operatorname{patch}\,S.\operatorname{kernel}\,p\,Z\,D .
\]
The complete free-field counting norm is bounded by the full bond sum.
Combining the shell estimate with `wallet` uses precisely
\[
\begin{aligned}
a\bigl(1+\operatorname{curlFactor}S.\operatorname{patch}.L\,X\,e
          +\operatorname{probeFactor}S.\operatorname{patch}.L\bigr)
&=\min\{\operatorname{spoke}p,
             S.\operatorname{kernel}.\operatorname{penalty}\},\\
a\,\operatorname{curlFactor}S.\operatorname{patch}.L\,X\,e
&\le\operatorname{spoke}p,\\
a\,\operatorname{probeFactor}S.\operatorname{patch}.L
&\le S.\operatorname{kernel}.\operatorname{penalty}.
\end{aligned}
\]
Thus, with every \(t\) and every full \(v\),
\[
\operatorname{zeroGap}S.\operatorname{patch}\,
 S.\operatorname{kernel}\,p\,Z\,D
\sum_{i:B.\operatorname{Free}}\|v(i)\|^2
\le
\operatorname{iteratedFDeriv}_{\mathbb R}^{2}
 (\operatorname{tested}B\,t\,p\,R\,0)(0)[v,v].
\]
This is exactly `PriceGap`.

Sources:
[HessCost.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/HessCost.lean),
`wheel/flatPrice/gear_limit/wheel_limit/price_identity/wallet/zeroGap/symbolic_gap`;
[Work/F01.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/F01.lean),
`chord_limit/link_bound/sum_parent/sum_ports_sq/sum_estimate`;
[LCharge.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/LCharge.lean),
`linkCost/Harness/link_charge`.

## 5. The actual receipt and the exact uniform tensor hypothesis

The source record \(Y=A.\operatorname{tables}p\,S.\operatorname{patch}\)
has
\[
\begin{aligned}
Y.\operatorname{value}
&=\operatorname{allCost}G\,n\,A.Z\,A.X\,\mu\,C\,
    A.\operatorname{lc}\,A.W\,p\,S.\operatorname{patch}\,Q,\\
Y.\operatorname{initial}
&=\operatorname{paidRadius}G\,n\,A.Z\,A.\operatorname{lc}\,
 A.D\,A.\delta\,A.r\,S.\operatorname{patch}\,Q,\\
Y.\operatorname{width}
&=\frac{\mu}{8(n+1)^2(1+S.\operatorname{patch}.L.\operatorname{val})},\\
Y.\operatorname{gap}
&=\operatorname{zeroGap}S.\operatorname{patch}\,Q\,p\,A.c_1\,A.c_2,\\
Y.\operatorname{coords}&=\operatorname{townCost}G.
\end{aligned}
\]
The source `townCost` counts every coarse one-form/color label and every
fine free-bond/color label at the same fine site:
\[
\operatorname{townCost}G
=|\operatorname{TypeFace}1\times G.\operatorname{ColorIndex}|
 +|\operatorname{Axis}\times G.\operatorname{ColorIndex}|
=8\,G.\operatorname{lieDim}.
\]
The full `address` map has multiplicity at most this number at every fine site. It is
independent of the number of sites and of the chosen forest.

For the following generic calculation, the source reuses the names
\[
n:\operatorname{Side},\quad
\iota,\tau\text{ finite types},\quad
l:\iota\oplus\tau\to\operatorname{Site}n,\quad
f:\operatorname{Positions}(\iota\oplus\tau)\to\mathbb R,
\]
and \(N,K:\mathbb N\), \(a,C,r,m:\mathbb R\).
This generic \(f\) is a real scalar function; the earlier physical \(f\)
denoted the fine period. The scopes are different.

`Multiplicity \(l\,K\)` means that each fine site has at most \(K\)
labels in its fiber. `Slope f` is the full fluctuation derivative vector,
and `block f` is its complete derivative operator in the fluctuation
variable. For the last two imported native identities below, assume
\(\operatorname{ContDiffAt}_{\mathbb R}^{\omega}
f(\operatorname{meetVar}x\,v)\), as their original lemmas require.
The norm identity is unconditional; the later \(\operatorname{Receipt.born}\)
supplies this analytic premise throughout the stated domain.
The identities are
\[
\begin{aligned}
\|\operatorname{meetVar}x\,v\|&=\max\{\|x\|,\|v\|\},\\
\operatorname{Slope}f(\operatorname{meetVar}x\,v)=0
&\Longleftrightarrow
\operatorname{HasFDerivAt}
 (y\mapsto f(\operatorname{meetVar}x\,y))\,0\,v,\\
\operatorname{fderiv}_{\mathbb R}
 (\operatorname{Slope}f\circ\operatorname{meetVar}x)(v)\,w
&=\operatorname{block}f(\operatorname{meetVar}x\,v)*_{\!v}w.
\end{aligned}
\]
The native `partSpace` is an equivalence onto the full product.

The source's `Charge` uses the complete counting quadratic form. Using
the source's full dot product, its condition is
\[
\operatorname{Charge}H\,m
\Longleftrightarrow
\forall v,\qquad
m\,(v\mathbin{\cdot_v}v)
\le v\mathbin{\cdot_v}(H*_{\!v}v).
\]
This is exactly its source sum-of-squares definition, without expanding
the color field. `Sealed \(l\,a\,H\,C\)` is the full exponential kernel
bound at rate \(a\), with no omitted row or column.

The generic `Receipt` has precisely these fields:
\[
\begin{gathered}
\operatorname{Multiplicity}l\,K,\qquad
0<m,\quad0<r,\quad0<a,\quad0<C,\quad3\le N,\\
\forall x\in\operatorname{ball}(0,r),\quad
\operatorname{ContDiffAt}_{\mathbb R}^{\omega}f\,x
\ \land\
\operatorname{Scatter}l\,a\,N\,f\,x\,C,\\
\operatorname{Charge}(\operatorname{block}f(0))\,m,\qquad
\operatorname{Slope}f(0)=0 .
\end{gathered}
\]
No bound on \(f(x)\) is added.

The physical `Before.receipt` instantiation is exactly
\[
\operatorname{Receipt}(\operatorname{address}B\,G)\,
 Y.\operatorname{width}\,n\,Y.\operatorname{coords}\,
 Y.\operatorname{value}\,Y.\operatorname{initial}\,Y.\operatorname{gap}\,
 (\operatorname{priced}B\,t\,p\,R).
\]
Its hypothesis suppliers are all concrete:

| Receipt field | Actual supplier |
|---|---|
| `mult` | `town` for the same `address B G` |
| `pos_m` | `zeroGap_pos` |
| `pos_r` | `paid_ball` |
| `pos_a` | `Bounds.width`, `entryWidth` and `weaker` |
| `pos_C` | \(Y.\operatorname{value}>0\) from the exact `allCost` definition in Section 3 |
| `order` | \(A.n_{\rm ok}\) |
| `born` | `paid_ball` on every point of the same open initial ball |
| `gap` | `block_charge` transporting `symbolic_gap` by the unchanged full tensor/counting identities |
| `alone` | `price_identity` and the derivative of `paint` |

The same theorem also supplies
\[
\forall x\in\operatorname{ball}(0,Y.\operatorname{initial}),\
\forall u:S.\operatorname{Choices},\qquad
\operatorname{priced}B\,u\,p\,R\,x
=\operatorname{priced}B\,t\,p\,R\,x .
\]

Sources:
[Paths.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/Paths.lean),
`block_congr/block_charge/Before.tables/Before.receipt`;
[ImplicitRadius.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/ImplicitRadius.lean),
`Receipt`;
[Slope.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/Slope.lean),
`norm_meet/slope_zero_test/slope_block`.

## 6. From the all-leg receipt to a stable full Hessian

### 6.1 The two decay sums that pay a Hessian change

The exact period-independent counting estimate is
\[
\sum_{i:\operatorname{Site}n}
 e^{-a\,\operatorname{separation}x\,i}
\le\frac{11520e^{2a}}{a^6},
\qquad a>0.
\]
With multiplicity \(K\), this becomes
\[
\sum_{i:\iota}
 e^{-a\,\operatorname{separation}x\,(li)}
\le K\,\operatorname{countCost}a .
\]
The source `decay_count` proves the first estimate by counting distance
shells. For its original \(\alpha>0\) and \(x:\operatorname{Site}n\), it sets
\[
\begin{aligned}
d(i)&=\operatorname{separation}x\,i,\\
s(k)&=\{i:\operatorname{Site}n:d(i)=k\},\\
a&=(k:\mathbb R),\\
M&=\operatorname{Finset.univ.sup}d+1.
\end{aligned}
\]
Its shell estimates are
\[
|s(k)|\le(2k+1)^4,\qquad
e^{-\alpha k}
\le e^{2\alpha}\frac{6!}{(\alpha(k+2))^6},
\]
so
\[
\begin{aligned}
\sum_{i\in s(k)}e^{-\alpha k}
&\le
\frac{16e^{2\alpha}6!}{\alpha^6(k+2)^2}\\
&\le
\operatorname{countCost}\alpha\,
\frac1{(k+1)(k+2)} .
\end{aligned}
\]
The exact finite telescoping sum is
\[
\sum_{k=0}^{M-1}\frac1{(k+1)(k+2)}
=1-\frac1{M+1}\le1 .
\]
Only the geometric halo-cardinality input is imported in this elementary
calculation.

For every \(k<N\), every complete leg list \(q:\operatorname{Fin}k\to\iota\),
and every \(t:\operatorname{Fin}k\), `Scatter.taper` gives
\[
\left\|
\operatorname{fderiv}_{\mathbb R}
 (z\mapsto\operatorname{entry}f\,z\,q)(p)
\right\|
\le
C\,K\,\operatorname{countCost}a\
 e^{-a\operatorname{spanSites}l\,(l(qt))\,q}.
\]
The additional derivative leg is summed with the full multiplicity bound.
On a convex set on which the same analytic `Scatter` receipt holds at
every point, the mean-value estimate is
\[
\begin{aligned}
\|\operatorname{entry}f\,p\,q-\operatorname{entry}f\,x\,q\|
&\le
\|p-x\|\,C\,K\,\operatorname{countCost}a\
 e^{-a\operatorname{spanSites}l\,(l(qt))\,q}.
\end{aligned}
\]
These are statements about the same all-leg tensor; the native
entry-to-operator summation identity is retained as an imported
finite-dimensional identity.

At \(k=2\), for \(b,c\) in that convex set and \(\|b-c\|\le r\),
\[
\operatorname{Sealed}(l\circ\operatorname{Sum.inr})\,a\,
 (\operatorname{block}f\,b-\operatorname{block}f\,c)\,
 \left[r\,C\,K\,\operatorname{countCost}a\right].
\]
Summing the remaining full row pays a second factor
\(K\operatorname{countCost}a\):
\[
\|(\operatorname{block}f\,b-\operatorname{block}f\,c)*_{\!v}w\|
\le
r\,C\,[K\operatorname{countCost}a]^2\,\|w\|.
\]
At \(k=1\), `slope_range` gives
\[
\|\operatorname{Slope}f\,b-\operatorname{Slope}f\,c\|
\le\|b-c\|\,C\,K\,\operatorname{countCost}a .
\]

### 6.2 The first radius and the half-gap

The exact source definitions are
\[
\begin{aligned}
\operatorname{reserveH}K\,C\,a\,r\,m
&=\min\left\{\frac r2,\
\frac m{2(1+C[K\operatorname{countCost}a]^2)}
\right\},\\
\operatorname{tiltWidth}K\,M\,a\,C
&=\min\left\{\frac a4,\
\frac M{2\left(1+C\frac4a K\operatorname{countCost}(a/2)\right)}
\right\},\\
\operatorname{inversePrice}K\,C\,a\,m
&=1+(m/2/2)^{-1}K\,
   \operatorname{countCost}
    (\operatorname{tiltWidth}K\,(m/2)\,a\,C).
\end{aligned}
\]
All are positive under `Receipt`, and
\[
0<\operatorname{reserveH}K\,C\,a\,r\,m\le r/2<r.
\]

For `snaps`, use its source locals
\[
D=K\operatorname{countCost}a,\qquad
R=\operatorname{reserveH}K\,C\,a\,r\,m .
\]
If \(p\in\operatorname{closedBall}(0,R)\), then \(p\in\operatorname{ball}(0,r)\).
The full Hessian change is sealed at price \(RCD\). The full
`Charge.transfer` theorem uses both complete row and column sums and
gives
\[
\operatorname{Charge}(\operatorname{block}f\,p)
 \bigl(m-(RCD)D\bigr).
\]
The numerical estimate is
\[
\begin{aligned}
RCD^2
&\le\frac{mCD^2}{2(1+CD^2)}
\le\frac m2,\\
m-(RCD)D&\ge\frac m2 .
\end{aligned}
\]
Therefore
\[
\boxed{
\forall p\in\operatorname{closedBall}
 (0,\operatorname{reserveH}K\,C\,a\,r\,m),\qquad
\operatorname{Charge}(\operatorname{block}f\,p)(m/2).
}
\]
Analyticity gives symmetry of the full Hessian, so this positive charge
also gives positive definiteness and positive determinant.

### 6.3 The imported weighted inverse and the actual sup bound

The precise weighted inverse input is
`YM.Push.Uniform.inverse_sealed` in `Resolvent.lean`. For an arbitrary full
matrix \(S\), its hypotheses and conclusion are
\[
\begin{gathered}
\operatorname{Sealed}l\,a\,S\,C,\quad
M>0,\quad a>0,\quad
\operatorname{Charge}S\,M,\quad C\ge0,\quad
\operatorname{Multiplicity}l\,K,\quad
\det S\ne0\\
\Longrightarrow\
\operatorname{Sealed}l\,
 (\operatorname{tiltWidth}K\,M\,a\,C)\,
 S^{-1}\,(M/2)^{-1}.
\end{gathered}
\]
Its proof uses the source's weighted full-matrix coercivity argument.
That proof is retained as an imported analytic supplier in this unit.
The local rate is not automatically a later momentum-strip or
renormalization-width estimate.

Applying it to the full Hessian at every \(p\) in the closed safety ball,
`priced_inverse` yields
\[
\begin{gathered}
0<\det(\operatorname{block}f\,p),\\
\operatorname{Sealed}(l\circ\operatorname{Sum.inr})\,
 (\operatorname{tiltWidth}K\,(m/2)\,a\,C)\,
 (\operatorname{block}f\,p)^{-1}\,(m/2/2)^{-1},\\
\forall v,\qquad
\|(\operatorname{block}f\,p)^{-1}*_{\!v}v\|
\le\operatorname{inversePrice}K\,C\,a\,m\,\|v\| .
\end{gathered}
\]
The amplitude is exactly
\[
(m/2/2)^{-1}=\frac4m,
\]
and the row sum paid by the inverse is
\[
\frac4m\,K\,
\operatorname{countCost}
 \left(
 \min\left\{
 \frac a4,\
 \frac m{4\left(1+C\frac4a K\operatorname{countCost}(a/2)\right)}
 \right\}
 \right).
\]
`inversePrice` adds \(1\) to this nonnegative quantity. No counting-to-sup
conversion involving the size of the torus occurs.

Sources:
[Count.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/Count.lean),
`decay_count/Multiplicity.count`;
[Slope.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/Slope.lean),
`Scatter.taper/scatter_difference/block_near/slope_range`;
[Resolvent.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/Resolvent.lean),
`Sealed.row/rows_test/Charge.transfer/tiltWidth/inverse_sealed`;
[ImplicitRadius.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/ImplicitRadius.lean),
`snaps/priced_inverse`.

## 7. The complete \(1/4\)-contraction argument

The remaining radii are exactly
\[
\begin{aligned}
\operatorname{reserveV}K\,C\,a\,r\,m
&=\min\left\{
\operatorname{reserveH}K\,C\,a\,r\,m,\
\frac1{4\,\operatorname{inversePrice}K\,C\,a\,m
       (1+C[K\operatorname{countCost}a]^2)}
\right\},\\
\operatorname{reserveX}K\,C\,a\,r\,m
&=\min\left\{
\operatorname{reserveV}K\,C\,a\,r\,m,\
\frac{\operatorname{reserveV}K\,C\,a\,r\,m}
 {4\,\operatorname{inversePrice}K\,C\,a\,m
      (1+CK\operatorname{countCost}a)}
\right\}.
\end{aligned}
\]
Both are strictly positive. The source locals in `adjusted` are
\[
\begin{gathered}
R=\operatorname{reserveV}K\,C\,a\,r\,m,\qquad
T=\operatorname{reserveX}K\,C\,a\,r\,m,\qquad
s=\operatorname{closedBall}(0,R),\\
D=K\operatorname{countCost}a,\qquad
H=\operatorname{block}f(0),\qquad
J=\operatorname{inversePrice}K\,C\,a\,m,\\
L=(\operatorname{Matrix.toLin'}H^{-1}).\operatorname{toContinuousLinearMap},
\qquad
Y(v)=v-L(\operatorname{Slope}f(\operatorname{meetVar}x\,v)).
\end{gathered}
\]
The fixed input is any \(x:\operatorname{Positions}\iota\) with
\(\|x\|<T\). For every \(v\in s\),
\[
\|\operatorname{meetVar}x\,v\|
=\max\{\|x\|,\|v\|\}\le R
\le\operatorname{reserveH}K\,C\,a\,r\,m<r .
\]
Thus every derivative used below is taken in the same original analytic
ball. Also
\[
H^{-1}H=HH^{-1}=1,\qquad
Lz=H^{-1}*_{\!v}z,\qquad
\|Lz\|\le J\|z\|.
\]

The whole derivative operator, for every \(w:\operatorname{Positions}\tau\),
is
\[
\begin{aligned}
\operatorname{fderiv}_{\mathbb R}Y(v)\,w
&=w-H^{-1}*_{\!v}
  \bigl(\operatorname{block}f(\operatorname{meetVar}x\,v)*_{\!v}w\bigr)\\
&=H^{-1}*_{\!v}
 \bigl((H-\operatorname{block}f(\operatorname{meetVar}x\,v))*_{\!v}w\bigr).
\end{aligned}
\]
The full Hessian difference estimate gives
\[
\begin{aligned}
\|\operatorname{fderiv}_{\mathbb R}Y(v)\,w\|
&\le J\,R\,C\,D^2\,\|w\|\\
&\le
\frac{CD^2}{4(1+CD^2)}\,\|w\|\\
&\le\frac14\|w\|.
\end{aligned}
\]
Since the complete closed ball \(s\) is convex, the mean-value theorem gives
\[
\forall v,w\in s,\qquad
\|Y(v)-Y(w)\|\le\frac14\|v-w\|.
\]

At zero, `Slope \(f\,0=0\)` and `slope_range` give
\[
\begin{aligned}
\|Y(0)\|
&=\|H^{-1}*_{\!v}
      \operatorname{Slope}f(\operatorname{meetVar}x\,0)\|\\
&\le J\,\|x\|\,C\,D\\
&\le\frac{RCD}{4(1+CD)}
\le\frac R4 .
\end{aligned}
\]
The weak inequalities remain valid if \(CD=0\); no division by \(C\) or
\(D\) is used. Therefore, for every \(v\in s\),
\[
\|Y(v)\|
\le\|Y(v)-Y(0)\|+\|Y(0)\|
\le\frac14\|v\|+\frac R4
\le\frac R2 .
\]
The full closed ball is mapped into itself.

The fixed-point equation is equivalent to the original full stationarity
equation:
\[
\begin{aligned}
Y(v)=v
&\Longleftrightarrow
H^{-1}*_{\!v}\operatorname{Slope}f(\operatorname{meetVar}x\,v)=0\\
&\Longleftrightarrow
\operatorname{Slope}f(\operatorname{meetVar}x\,v)=0 .
\end{aligned}
\]
The last implication uses the complete inverse \(H\), with no omitted
direction.

The closed ball \(s\) is nonempty and complete. The Banach fixed-point
theorem at contraction constant \(1/4\) therefore proves
\[
\begin{aligned}
\forall x\in\operatorname{ball}
 (0,\operatorname{reserveX}K\,C\,a\,r\,m),\
\exists v:\operatorname{Positions}\tau,\qquad&
\|v\|\le\operatorname{reserveV}K\,C\,a\,r\,m/2,\\
&\operatorname{Slope}f(\operatorname{meetVar}x\,v)=0,\\
\forall w\in\operatorname{closedBall}
 (0,\operatorname{reserveV}K\,C\,a\,r\,m),\qquad&
\operatorname{Slope}f(\operatorname{meetVar}x\,w)=0
\Longrightarrow w=v .
\end{aligned}
\]
This is `Receipt.adjusted`, including uniqueness throughout the complete
closed zone.

Source:
[ImplicitRadius.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/ImplicitRadius.lean),
`reserveV/reserveX/holds/adjusted`. Every inequality in this section is
rederived above from its actual inputs.

## 8. One analytic branch, with the original uniform horizon

The source's `throughout` uses
\[
X=\operatorname{reserveX}K\,C\,a\,r\,m,\qquad
V=\operatorname{reserveV}K\,C\,a\,r\,m,\qquad
s=\operatorname{ball}(0,X),\qquad
t=\operatorname{closedBall}(0,V).
\]
It defines a total function \(g\) by choosing the `adjusted` fixed point
when \(x\in s\), and taking zero outside \(s\). For every \(x\in s\),
\[
\|g(x)\|\le V/2,\qquad
\operatorname{Slope}f(\operatorname{meetVar}x\,(g(x)))=0,
\]
and \(g(x)\) is the unique stationary point in \(t\).
At \(x=0\), the original zero-slope condition and uniqueness give
\[
g(0)=0.
\]

Analyticity is not inferred from making these choices. It is proved
locally at every \(x\in s\), and then glued by that same uniqueness.
The source uses the local variables
\[
y=g(x),\qquad
F=\operatorname{Slope}f\circ(\operatorname{partSpace}\iota\,\tau)^{-1},
\]
and the complete vertical derivative operator
\[
L=
\operatorname{fderiv}_{\mathbb R}F(x,y)
\circ\operatorname{ContinuousLinearMap.inr}.
\]
They satisfy
\[
\|y\|\le V/2<V,\qquad F(x,y)=0,
\qquad
\forall w,\quad
Lw=\operatorname{block}f(\operatorname{meetVar}x\,y)*_{\!v}w .
\]
The joint point is inside the closed safety ball. The full determinant
is positive there, so \(L\) is injective; finite dimensionality makes it
bijective and a continuous linear equivalence.

The standard analytic implicit-function theorem gives a local \(u\) with
\[
u(x)=y,\qquad
\operatorname{ContDiffAt}_{\mathbb R}^{\omega}u\,x,\qquad
F(i,u(i))=F(x,y)=0
\quad\text{eventually as }i\to x .
\]
The source intersects exactly these three neighborhoods:
\[
i\in\operatorname{ball}(0,X),\qquad
u(i)\in\operatorname{ball}(0,V),\qquad
F(i,u(i))=F(x,y).
\]
The second neighborhood exists because \(u(x)=y\) and \(\|y\|<V\).
At every point of their intersection,
\[
\operatorname{Slope}f(\operatorname{meetVar}i\,(u(i)))=0,
\qquad u(i)\in\operatorname{closedBall}(0,V).
\]
The already established uniqueness gives \(u(i)=g(i)\).
Equality of germs transfers analyticity to \(g\) at the original \(x\).
No newly chosen local radius replaces the purchased \(X\).

The complete conclusion is
\[
\boxed{
\begin{gathered}
\exists g:\operatorname{Positions}\iota\to\operatorname{Positions}\tau,
\quad g(0)=0,\\
\forall x\in\operatorname{ball}
 (0,\operatorname{reserveX}K\,C\,a\,r\,m),\\
\operatorname{ContDiffAt}_{\mathbb R}^{\omega}g\,x,\qquad
\|g(x)\|\le\operatorname{reserveV}K\,C\,a\,r\,m/2,\\
\forall v\in\operatorname{closedBall}
 (0,\operatorname{reserveV}K\,C\,a\,r\,m),\\
\operatorname{HasFDerivAt}
 (y\mapsto f(\operatorname{meetVar}x\,y))\,0\,v
\quad\Longleftrightarrow\quad v=g(x).
\end{gathered}}
\]
This asserts analytic existence throughout the open horizon and
uniqueness throughout the closed zone. It makes no analytic or uniqueness
claim outside those domains. Weighted estimates for the higher branch
tensors require the separate `Response.envelopes` supplier.

Source:
[ImplicitRadius.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/ImplicitRadius.lean),
`Receipt.throughout`, including its actual analytic patching proof.

## 9. Return to the whole physical field and every actual choice

For \(Y=A.\operatorname{tables}p\,S.\operatorname{patch}\), the source record
defines
\[
\begin{aligned}
Y.\operatorname{safety}
 &=\operatorname{reserveH}Y.\operatorname{coords}\,
   Y.\operatorname{value}\,Y.\operatorname{width}\,
   Y.\operatorname{initial}\,Y.\operatorname{gap},\\
Y.\operatorname{zone}
 &=\operatorname{reserveV}Y.\operatorname{coords}\,
   Y.\operatorname{value}\,Y.\operatorname{width}\,
   Y.\operatorname{initial}\,Y.\operatorname{gap},\\
Y.\operatorname{horizon}
 &=\operatorname{reserveX}Y.\operatorname{coords}\,
   Y.\operatorname{value}\,Y.\operatorname{width}\,
   Y.\operatorname{initial}\,Y.\operatorname{gap},\\
Y.\operatorname{rate}
 &=\operatorname{tiltWidth}Y.\operatorname{coords}\,
   (Y.\operatorname{gap}/2)\,Y.\operatorname{width}\,Y.\operatorname{value},\\
Y.\operatorname{inverse}
 &=\operatorname{inversePrice}Y.\operatorname{coords}\,
   Y.\operatorname{value}\,Y.\operatorname{width}\,Y.\operatorname{gap}.
\end{aligned}
\]
Consequently
\[
0<Y.\operatorname{horizon}\le Y.\operatorname{zone}
\le Y.\operatorname{safety}<Y.\operatorname{initial}.
\]

`Before.graph` first chooses one arbitrary \(t:S.\operatorname{Choices}\)
and obtains the generic \(g\) above from that actual `priced` receipt.
Its original local equivalences and physical function are
\[
L=\operatorname{tint}G\,(\operatorname{Body}1\,c),\qquad
Z=\operatorname{tint}G\,B.\operatorname{Free},\qquad
f=Z\circ g\circ L^{-1}.
\]
Both \(L\) and \(Z\) are equivalences on the complete respective spaces.
Thus
\[
\begin{aligned}
f(0)&=0,\\
L^{-1}x\in\operatorname{ball}(0,Y.\operatorname{horizon})
&\Longrightarrow
\operatorname{ContDiffAt}_{\mathbb R}^{\omega}f\,x,\\
\|Z^{-1}f(x)\|&\le Y.\operatorname{zone}/2.
\end{aligned}
\]

Fix any \(u:S.\operatorname{Choices}\), any such full physical \(x\), and
any full \(q:\operatorname{AxisChart}G\,B\) with
\(\|Z^{-1}q\|\le Y.\operatorname{zone}\).
The proof's original local variables are \(y=L^{-1}x\), \(v=Z^{-1}q\).
Then
\[
\|\operatorname{meetVar}y\,v\|
\le Y.\operatorname{zone}<Y.\operatorname{initial}.
\]
The pointwise equality from `Before.receipt` holds on the open initial
ball. Continuity of \(\operatorname{meetVar}y\) gives the equality of germs
at this very \(v\):
\[
\operatorname{priced}B\,u\,p\,R\circ\operatorname{meetVar}y
=^{\mathcal N(v)}
\operatorname{priced}B\,t\,p\,R\circ\operatorname{meetVar}y .
\]
The full continuous linear equivalences and `view_exact` therefore give
\[
\begin{aligned}
&\operatorname{HasFDerivAt}
  (\operatorname{tested}B\,u\,p\,R\,x)\,0\,q\\
&\Longleftrightarrow
\operatorname{HasFDerivAt}
 (\operatorname{priced}B\,u\,p\,R\circ\operatorname{meetVar}y)\,0\,v\\
&\Longleftrightarrow
\operatorname{HasFDerivAt}
 (\operatorname{priced}B\,t\,p\,R\circ\operatorname{meetVar}y)\,0\,v\\
&\Longleftrightarrow v=g(y)
\Longleftrightarrow q=f(x).
\end{aligned}
\]
This is the source's exact all-choice argument. It does not choose a
new stationary graph for \(u\).

Reusing the exported source name \(g\) for the physical function, the
complete `Before.Service` conclusion is
\[
\begin{gathered}
0<Y.\operatorname{horizon}\le Y.\operatorname{zone},\quad
0<Y.\operatorname{zone}\le Y.\operatorname{safety}
<Y.\operatorname{initial},\\
\operatorname{Critical}B\,p\,R\,g,\\
\forall x:\operatorname{In}G\,c,\
(\operatorname{tint}G\,(\operatorname{Body}1\,c))^{-1}x
\in\operatorname{ball}(0,Y.\operatorname{horizon}),\\
\operatorname{ContDiffAt}_{\mathbb R}^{\omega}g\,x,\qquad
\|(\operatorname{tint}G\,B.\operatorname{Free})^{-1}g(x)\|
\le Y.\operatorname{zone}/2,\\
\forall t:S.\operatorname{Choices},\
\forall q:\operatorname{AxisChart}G\,B,\
(\operatorname{tint}G\,B.\operatorname{Free})^{-1}q
\in\operatorname{closedBall}(0,Y.\operatorname{zone}),\\
\operatorname{HasFDerivAt}
  (\operatorname{tested}B\,t\,p\,R\,x)\,0\,q
\Longleftrightarrow q=g(x).
\end{gathered}
\]
The `Critical` subrecord additionally records \(g(0)=0\), analyticity at
zero, analyticity of every full `uncurry tested` at zero, and actual
stationarity eventually at zero for every choice. It follows by taking
\(q=g(x)\) in the same implication.

### 9.1 The complete Hessian and inverse package on the same domain

`Before.full_pack` holds for every chosen \(t\), every complete \(x,v\),
and every joint point satisfying
\[
\operatorname{meetVar}x\,v
\in\operatorname{closedBall}(0,Y.\operatorname{safety}).
\]
Using its original local names
\[
L=\operatorname{hessian}B\,t\,p\,R
      (\operatorname{tint}G\,(\operatorname{Body}1\,c)\,x)
      (\operatorname{tint}G\,B.\operatorname{Free}\,v),
\qquad
l=\operatorname{address}B\,G\circ\operatorname{Sum.inr},
\]
its output is
\[
\begin{gathered}
L.\operatorname{IsHermitian},\qquad0<\det L,\qquad
\operatorname{Charge}L(Y.\operatorname{gap}/2),\\
\operatorname{Sealed}l\,Y.\operatorname{width}\,L\,Y.\operatorname{value},\\
\operatorname{Sealed}l\,Y.\operatorname{rate}\,L^{-1}
 (Y.\operatorname{gap}/2/2)^{-1},\\
\forall w,\qquad
\|L^{-1}*_{\!v}w\|
\le Y.\operatorname{inverse}\|w\|,\\
\forall w,\qquad
(L^{-1}*_{\!v}w)\mathbin{\cdot_v}(L^{-1}*_{\!v}w)
\le (Y.\operatorname{gap}/2)^{-2}\,
     (w\mathbin{\cdot_v}w)
 =\frac{4}{(Y.\operatorname{gap})^2}
     (w\mathbin{\cdot_v}w).
\end{gathered}
\]
The last display is the source's complete counting estimate written as
a dot product. Its elementary proof sets \(w=S^{-1}*_{\!v}v\) and uses
\[
M(w\mathbin{\cdot_v}w)\le w\mathbin{\cdot_v}v,\qquad
(w\mathbin{\cdot_v}v)^2
\le(w\mathbin{\cdot_v}w)(v\mathbin{\cdot_v}v).
\]
If \(w\mathbin{\cdot_v}w=0\), the assertion is immediate. Otherwise
division by the positive counting norm gives
\[
w\mathbin{\cdot_v}w\le M^{-2}(v\mathbin{\cdot_v}v).
\]
The full physical Hessian identity used here is `block_congr`; the
finite-dimensional implementation remains an explicitly imported native
identity.

### 9.2 The active handoff into the Taylor producer

`Along.lean` defines
\[
\operatorname{station}g
=(\operatorname{tint}G\,B.\operatorname{Free})^{-1}
 \circ g\circ\operatorname{tint}G\,(\operatorname{Body}1\,c).
\]
`Service.series/landed/pricing/choice/entered` then give, at every point
of the same horizon,
\[
\begin{gathered}
\operatorname{ContDiffAt}_{\mathbb R}^{\omega}
 (\operatorname{station}g)\,x,\\
\operatorname{curve}(\operatorname{station}g)\,x
\in\operatorname{closedBall}(0,Y.\operatorname{safety}),\\
\forall t:S.\operatorname{Choices},\qquad
\operatorname{Slope}(\operatorname{priced}B\,t\,p\,R)
 \circ\operatorname{curve}(\operatorname{station}g)
=^{\mathcal N(x)}0 .
\end{gathered}
\]
Here the source `curve` is the full pair
\(\operatorname{meetVar}x\,(\operatorname{station}g\,x)\).
The germ equality is obtained by applying `choice` at every neighboring
point in the open horizon. It supplies every differentiated stationary
identity with the same parameters.

For an input `Before` at order \(N+3\), the actual
`Planned.JetPort.Counter.service` consumes this same receipt and service.
Its interfaces retain the full stationary tensors: carrier tensors
through \(N+2\), the complete on-shell classical action through \(N+3\),
and the full Hessian/inverse/logarithm package through \(N+1\).
The extra weighted derivative and matrix-composition suppliers
`Response.envelopes/star_cost` and `JetPort.establish/Cable.attach`
remain separate analytic inputs.

The active `Lapis.Caverns` proof uses the supplied function directly.
With its source names \(F,k,p,b,\rho,\sigma,C,\Lambda,A\), and
\(T=A.\operatorname{tables}b\,S.\operatorname{patch}\), it obtains
\[
\begin{gathered}
\|x\|<T.\operatorname{horizon}
\Longrightarrow
\forall z:\operatorname{Poll.Body}(\operatorname{Precision.Key}F\,G),\\
\operatorname{fderiv}_{\mathbb R}
 (\operatorname{Lapis.table}F\,k\,p\,b)
 (x,\operatorname{Lapis.orbit}F\,\rho\,x)\,(0,z)=0,\\
\operatorname{Lapis.gram}F\,p\,b\,\rho\,k\,x
\text{ is positive definite},\\
\operatorname{Charge}
 (\operatorname{Lapis.gram}F\,p\,b\,\rho\,k\,x)(T.\operatorname{gap}/2).
\end{gathered}
\]
This is `heart` and the positivity part of `wakes`, using the very same
`Service` and `Receipt`. `Quarry.illuminates` then combines these with its
other four analytic receipts into the previously derived full `Golf`.

Sources:
[Paths.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/Paths.lean),
`Before.full_pack/Service/graph`;
[Along.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/STATIONARY_UNIFORM/Along.lean),
`station/Service.series/landed/pricing/choice/entered`;
[InUse.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Planned/STATIONARY_JET_PORT/InUse.lean),
`Counter.background/service`;
[Caverns.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Lapis/Caverns.lean),
`heart/pulse/wakes`.

## 10. Exact closure and the remaining analytic boundaries

For each \(G,\mu,C,j,Q,n\) with \(3\le n\), one `Before` purchase can be
made before the block side, both periods, the physical path record and
the forest. For every later actual input satisfying the displayed
`Bounds/Larger` and matching \(j,Q\), its explicit tables supply a
positive horizon and a unique analytic stationary branch on that horizon.
The table prices depend on \(p\), \(P\), the purchase and the indicated
budget parameters; they do not acquire an additional torus-volume or
forest-cardinality factor. Their \(L\)-dependence remains exactly the
displayed one.

The branch itself may depend on the actual period, forest and path
record. Within each fixed physical instance, the same branch works for
every \(t:S.\operatorname{Choices}\). Neither a common branch across
different forests nor a positive radius uniform in an unbounded block
side is asserted.

| Previously imported premise | Replaced here by |
|---|---|
| `Before.receipt` for the actual score | Complete main/noise payment, common predictor radius, full gap and zero slope, with exact same-choice equality |
| Stability of the full Hessian | Third-tensor change, two multiplicity sums, and the exact reserveH half-gap calculation |
| Uniform stationary point existence | The full \(1/4\)-contraction and \(R/2\) image bound |
| Analytic continuation of the selected graph | Local analytic IFT plus uniqueness in the same complete closed zone |
| All-choice actual physical stationarity | Open-ball equality of the actual scores, equality of germs, and the full invertible tint transport |
| Use in the Taylor producer | The exact `Along → Counter → Caverns` same-function handoff |

The following suppliers remain bounded explicitly:

| Remaining input | Exact role |
|---|---|
| Native `paint/tint/entry/Slope/block`, `block_congr/block_charge` identities | Complete field and tensor reindexing, norm and full matrix identities; no coordinate reconstruction is claimed here |
| Gauge exponential/logarithm/nearest-point analyticity and `exists_allows` | Finite-dimensional compact-ball purchases |
| `FrameBall.branch_jets` and its `BranchJets/Vertical` suppliers | Derivative invoice for the original minimizing frame branch on the displayed frame radius |
| `Work.F02` entire slot/atom series and `Entries` locality suppliers | Full physical row/atom analyticity and exponential payments; already partially expanded in the accepted analytic Taylor unit |
| `planting` and its geometric shell inputs | The actual uniform `Harness` price before the block side |
| `Work.F03` path/noise limits, `from_flat` and inclusion identities | Full physical normalization of the flat second derivative, used unchanged |
| `Uniform.inverse_sealed` | Weighted full inverse bound at the exact local tiltWidth |
| `Response.envelopes/star_cost` and later `JetPort` matrix calculus | Paid higher stationary derivative tensors and determinant estimates beyond existence of the analytic graph |
| Mathlib Banach fixed-point and analytic implicit-function theorems | Standard complete-space and finite-dimensional analytic tools used with all hypotheses displayed above |

No Lean command was run for this unit. The accompanying checker verifies
whole-file SHA-256 identity, exact lexical declaration tokens and
referential integrity of the selected supplier records. It does not
elaborate Lean, validate semantic dependency closure, authenticate Git
history, or prove the retained analytic suppliers.
