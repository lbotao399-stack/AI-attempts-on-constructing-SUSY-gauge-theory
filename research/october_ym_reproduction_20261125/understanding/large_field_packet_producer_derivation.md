# The actual large-field and packet producer

Task: `october-pure-reproduction`, Issue [#112](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112). Author: ChatGPT, GPT-6 Astra Pro, `identify_october_source`. Project input: `682f6360f0271a86f725d44f710d76970e974520`.

Source: the 28 October 2026 submission, committee commit `b379615f559643d30b49fb2e05e1efb83d755fc8`, original commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. All source links below use the committee pin. The accompanying registry records literal declarations and whole-file hashes and compares those files with the original archive.

This note reconstructs the proof bodies producing `Target.Invoices.vapors`: physical energy receipt, simultaneous warning probability, packet normalization, complete optional alphabet, and actual sector integral. It expands the corresponding imported frontier in the earlier connected-source note. It does not certify all transitive nonlinear estimates, identify the Gaussian reference measure with the original Wilson measure by itself, or replace the separate exact blocking identity. Source constants and local bindings retain their original names; each change of scope is stated.

## 1. The precise output and order of choices

Fix the source gauge `G`, teller `P : Teller G`, and `R : Target G P`. The target supplies

\[
\begin{gathered}
R.\varepsilon>0,\quad R.\delta>0,\quad R.\mathrm{exp}\geq0,\quad
-\tfrac12<R.\mathrm{rate}<0,\quad R.\mathrm{halo}\geq500,\\
4R.\varepsilon<P.\mathrm{top.supportExponent},\quad
8R.\varepsilon<P.\mathrm{top.width},\quad
8R.\varepsilon<P.\mathrm{below.width},\\
R.\mathrm{relative}=R.\mathrm{exp}+2R.\varepsilon+R.\delta,\qquad
R.\mathrm{goal}(L,x)=\operatorname{betaF}(G,x,L)^{R.\mathrm{rate}},
\end{gathered}
\]

and a fixed `R.table` satisfying `LocalRatio R.table`. The exact order in `Target.issue` is

\[
\begin{aligned}
&\exists n\in\mathbb N\
\forall L:\mathrm{Side},\ n\leq L.\mathrm{val}\ \Longrightarrow\
\forall^{\mathrm{eventual}} W\to+\infty,\\
&\quad W>0\ \land\
\exists\mu>0\
\forall D:\mathrm{Patch},\ D.\mathrm{Branches}(P.\mathrm{bind},G)
\ \Longrightarrow\\
&\quad\exists o:\mathrm{Order}(G,W)\ \exists C\geq0\
\forall^{\mathrm{eventual}}x\to+\infty\
\forall c,f,\ S:\mathrm{StepData}(c,f),\ T:\mathrm{Tube}(G,S),\\
&\quad S.\mathrm{patch}=D\ \land\operatorname{Works}(P,L,x,S,T)
\ \Longrightarrow\\
&\quad\operatorname{GrantBodies}(W,x,\mu,L,R,o,C,T)\ \land\\
&\quad\forall K:\mathrm{Rep}(G,f),\
\operatorname{Intake}(P,T,x,K)\land\operatorname{Stamp}(T)
\ \Longrightarrow\operatorname{Invoices}(W,x,\mu,L,R,o,C,T,K).
\end{aligned}
\]

`Works` includes the actual funds and
\[
100(1+\operatorname{radiusB}(x))\leq c.\mathrm{val}.
\]
The threshold in \(x\) precedes the periods, actual tube, representation, forest, fields, and finite warning set. It can depend on fixed \(L,W,D,o,C\). The grant \(\mu\) precedes \(D\) and all subsequent expense parameters. This gives no single threshold for all \(L,W\).

For each actual \(K\), `Invoices.vapors` chooses
\[
k:\mathbb N\to\mathbb R,\qquad
y:\operatorname{LogIndex}(c,f)\to\mathbb R,\qquad E\geq0
\]
before choosing `F : Forest S.ratio` or `Y : Coat T F`. For every such \(Y\) with \(Y.x=x\), \(Y.\mathrm{width}=o.K\), and \(Y.\mathrm{manifest}\), it supplies, on the same data,

\[
\begin{aligned}
&|Y.\mathrm{bag}(K,o.a,U,i)|\leq k(i)
&&\text{for every }i,U,\\
&|Y.\mathrm{farLog}(K,o.a,R.\mathrm{table},z,i)|\leq y(i),\\
&|Y.\mathrm{raiseAir}(K,o.a,R.\mathrm{table},z,i)|\leq y(i)
&&\text{for every }i,z,\\
&|Y.\mathrm{Pack}(K,R.\mathrm{table},l,W,o.a,A,u)|\\
&\qquad\leq\operatorname{Packets.income}
\left(1,C\operatorname{Delay.bill}(G,L,x)^5,
K.\beta\,\mu\,\operatorname{fiery}(G,x,L)^2,A.\mathrm{shares}\right)
&&\text{for every }u,l,A,\\
&Y.\mathrm{dice.real}\bigl(Y.\mathrm{catastrophe}(o.\xi,K.\beta,v)\bigr)
\leq E^{v.\mathrm{card}}
&&\text{for every finite }v:\operatorname{WarningAt}(c,f),\\
&\left[\forall i\in v,\
Y.\mathrm{detect}(Y.\mathrm{liftA}(K.\beta,z),W,o.a,K,l,i)\neq0\right]\\
&\qquad\Longrightarrow
z\in Y.\mathrm{catastrophe}(o.\xi,K.\beta,v)
&&\text{for every }l,z.
\end{aligned}
\]

Its joint optional `Sales` bound uses
\[
\operatorname{rates}\bigl(k,y,E\,\operatorname{topStorm}(S.\mathrm{patch})\bigr)
\]
with complete lengths
\[
\operatorname{Sum.elim}\bigl(
\operatorname{Raw.forcedExtra}(K),
\operatorname{Sum.elim}(\operatorname{exCharge}(T,K),0)
\bigr),
\]
support exponent \(R.\mathrm{relative}\), length reserve \(R.\varepsilon\), and total \(R.\mathrm{goal}(L,x)\).

Sources: [OptionCost.lean — Target, costs](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/OptionCost.lean); [Issue.lean — GrantBodies, Invoices, issue](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Issue.lean).

## 2. Exact scales and the source rate

\[
\begin{aligned}
\operatorname{radiusB}(x)&=\left\lceil(\log x)^2\right\rceil_{\mathbb N},\\
\operatorname{betaF}(G,x,L)&=x+G.\mathrm{slopeConstant}\log L.\mathrm{val},\\
\operatorname{temp}(x)&=(\sqrt{x})^{-1}\exp((\log\log x)^2),\\
\operatorname{fiery}(G,x,L)&=\operatorname{temp}(\operatorname{betaF}(G,x,L)),\\
\operatorname{Delay.fineMonitor}(G,L,x)
&=\exp((\log\log\operatorname{betaF}(G,x,L))^2),\\
\operatorname{Delay.bill}(G,L,x)
&=1+\operatorname{radiusB}(x)+(\log\operatorname{betaF}(G,x,L))^2.
\end{aligned}
\]

The source `Rate G L a w` means exactly
\[
\forall v>a,\quad
\forall^{\mathrm{eventual}}x\to+\infty,\qquad
|w(x)|\leq\operatorname{betaF}(G,x,L)^v.
\]
It does not assert this inequality at \(v=a\). The strict reserve pays numerical constants and finite sums.

For fixed \(d\in\mathbb N,D\geq0,e>0\), `Delay.monitor_pays` proves
\[
D\,\operatorname{Delay.bill}(G,L,x)^d
\leq\operatorname{Delay.fineMonitor}(G,L,x)^e
\]
eventually. The source uses
\[
C=D7^d,\quad v=\log\operatorname{betaF}(G,x,L),\quad w=\log v.
\]
On a common tail,
\[
\operatorname{Delay.bill}(G,L,x)\leq7v^2,\quad
w\geq1,\quad w\geq(C+2d)/e,
\]
hence
\[
D\operatorname{Delay.bill}(G,L,x)^d
\leq C e^{2dw}
\leq e^{C+2dw}
\leq e^{ew^2}
=\operatorname{Delay.fineMonitor}(G,L,x)^e.
\]
Also, for every \(a>0,e>0\) and requested real \(k\), `Rate.monitor_cutoff` proves
\[
\operatorname{Rate}\left(
G,L,k,\ x\mapsto
\exp[-a\operatorname{Delay.fineMonitor}(G,L,x)^e]\right).
\]

Sources: [Pressure/Seeds.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Pressure/Seeds.lean); [Numerics.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Numerics.lean); [Delay.lean — small_bill, monitor_pays](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Delay.lean).

## 3. The physical energy grant behind the packet

### 3.1 Actual sector and receipt

`A : Stores S` contains finite fine-plaquette records `costs`, coarse-bond records `aisles`, and coarse-site `flags`. The source counts records:
\[
A.\mathrm{shares}
=A.\mathrm{costs.card}+A.\mathrm{aisles.card}+A.\mathrm{flags.card}.
\]
`Plot A U k V x W` retains the actual fine field \(U\), choices \(k\), and coarse field \(V\). In \(A.\mathrm{dome}(5\operatorname{radiusB}(x))\), its fine selection thresholds are
\[
\operatorname{fiery}(G,x,S.\mathrm{patch}.L)/4
\leq\operatorname{toll}(U,p)
\quad(p\in A.\mathrm{costs}),
\]
\[
\operatorname{toll}(U,p)
\leq\operatorname{fiery}(G,x,S.\mathrm{patch}.L)/2
\quad(p\notin A.\mathrm{costs}),
\]
and its noise thresholds are
\[
W\operatorname{fiery}(G,x,S.\mathrm{patch}.L)
\leq\operatorname{wire}(S.\mathrm{prediction}(U,k),V,b)
\quad(b\in A.\mathrm{aisles}),
\]
\[
\operatorname{wire}(S.\mathrm{prediction}(U,k),V,b)
\leq2W\operatorname{fiery}(G,x,S.\mathrm{patch}.L)
\quad(b\notin A.\mathrm{aisles}).
\]
The domain is precisely each record whose `startPos` or `pinPos` meets that halo. Flags agree there with `RG.flags (temp x) V`; the actual frame mass is positive. `SliceSet S F U` fixes every tree bond of \(F\) to the group identity.

The source receipt is
\[
\begin{aligned}
&\operatorname{PointCharge}(T,x,W,\mu)\\
&\Longleftrightarrow
\forall F,A,U,k,V,\quad
\operatorname{SliceSet}(S,F,U)\land\operatorname{Plot}(A,U,k,V,x,W)\\
&\qquad\Longrightarrow
\mu\operatorname{fiery}(G,x,S.\mathrm{patch}.L)^2A.\mathrm{shares}
\leq A.\mathrm{assessed}(T,x,U,S.\mathrm{prediction}(U,k),V).
\end{aligned}
\]

### 3.2 The explicit positive grant and finite cancellation

The supplying chain is
\[
\operatorname{Next.Fluctuations.grants}(P)
=\operatorname{Integrated.pressure\_grants}(\operatorname{bare},P),
\]
where `Integrated.pressure_grants` calls `Bid.issues` with
`Work.E01.answer`, `Work.E02.answer`, `Work.E03.answer`,
`Work.E04.answer`, `Work.E05.answer`, `Work.E06.answer`,
`Work.E07.answer`, `Work.E08.answer`, `Work.E09.answer`,
and `bare`. These are source suppliers; `Teller` itself does not assume the grant.

`Work.E09.answer` first chooses \(L\) so that
\[
C/L.\mathrm{val}^2\leq P.\mathrm{top.clip.linear}/4,
\]
then \(W\) so that
\[
W\geq1,\qquad C\leq P.\mathrm{bind.penalty}\,W/16.
\]
The `Seals` input supplies \(d>0\) after \(L,W\). It defines
\[
m=\min\left(
\min(P.\mathrm{top.clip.linear}/8,d),
\min(P.\mathrm{bind.penalty}/32,P.\mathrm{below.clip.direct}/64)
\right)>0
\]
and issues \(m/2\).

Here \(t=\operatorname{fiery}(G,x,L)\) and \(Q=S.\mathrm{prediction}(U,k)\) are the source local bindings in `bank/assemble`; \(S.\mathrm{patch}.L=L\). All following inequalities keep the same \(A,U,Q,V\). The finite budget lemmas give
\[
\begin{aligned}
&A.\mathrm{tally}(T,x,U,V)\\
&\geq mt^2A.\mathrm{costs.card}
+mt\operatorname{largeT}(G,x,L)(A.\mathrm{spend}(U,Q,V,x)).\mathrm{costs.card}\\
&\qquad+(C/L.\mathrm{val}^2)t
\sum_{i\in A.\mathrm{swell}(U,t)}\operatorname{toll}(U,i),\\
&A.\mathrm{talli}(T,x,Q,V)\\
&\geq mt^2A.\mathrm{aisles.card}
+mt\operatorname{largeT}(G,x,L)(A.\mathrm{spend}(U,Q,V,x)).\mathrm{aisles.card}\\
&\qquad+Ct\sum_{i\in A.\mathrm{aisles}}\operatorname{wire}(Q,V,i),\\
&A.\mathrm{tallc}(T,x,V)\\
&\geq4mt^2
(A.\mathrm{tides}(V,x,\operatorname{temp}(x))
\setminus A.\mathrm{tides}(V,x,\delta)).\mathrm{card}\\
&\qquad-T.\mathrm{low.linear}\operatorname{temp}(x)
\sum_{i\in A.\mathrm{tides}(V,x,\delta)}\operatorname{toll}(V,i)
-B\operatorname{temp}(x)^4A.\mathrm{outs}(x).\mathrm{card}.
\end{aligned}
\]

For the fine estimate, the two counts satisfy
\[
t\,|A.\mathrm{swell}(U,t)|
\leq\sum_{i\in A.\mathrm{swell}(U,t)}\operatorname{toll}(U,i),
\]
\[
\operatorname{largeT}(G,x,L)
|A.\mathrm{swell}(U,\operatorname{largeT}(G,x,L))|
\leq\sum_{i\in A.\mathrm{swell}(U,t)}\operatorname{toll}(U,i),
\]
and \(2m+C/L.\mathrm{val}^2\leq T.\mathrm{high.linear}/2\).
For noise,
\[
t^2A.\mathrm{aisles.card}
\leq\sum_{i\in A.\mathrm{aisles}}\operatorname{wire}(Q,V,i)^2,
\]
\[
t\operatorname{largeT}(G,x,L)(A.\mathrm{spend}(U,Q,V,x)).\mathrm{aisles.card}
\leq\sum_{i\in A.\mathrm{aisles}}\operatorname{wire}(Q,V,i)^2,
\]
and
\[
Ct\operatorname{wire}(Q,V,i)
\leq(S.\mathrm{kernel.penalty}/16)\operatorname{wire}(Q,V,i)^2.
\]
The coarse estimate partitions the actual `outs` into tolls at most
\(\operatorname{temp}(x)\), between \(\operatorname{temp}(x)\) and \(\delta\),
and greater than \(\delta\), retaining all three `Crowds` bounds.

The `Lapse` estimate cancels the two linear fine/noise fees and the third-range coarse fee, at cost
\[
Zt^2\operatorname{radiusB}(x)^4
(A.\mathrm{spend}(U,Q,V,x)).\mathrm{shares}.
\]
The `Payments` estimate gives
\[
\begin{aligned}
A.\mathrm{flags.card}\leq4\bigl(&
(A.\mathrm{tides}(V,x,\operatorname{temp}(x))
\setminus A.\mathrm{tides}(V,x,\delta)).\mathrm{card}\\
&+K(A.\mathrm{spend}(U,Q,V,x)).\mathrm{shares}\bigr).
\end{aligned}
\]
The source `spend` has empty flags, so its shares are exactly its cost and aisle counts. Also \(A.\mathrm{talln}(T,x,V)\geq0\). Splitting the \(L,D\) rows into `hit` and its actual complement, and applying `Belly` with \(\varepsilon=m/4\), yields
\[
\begin{aligned}
&A.\mathrm{assessed}(T,x,U,Q,V)\\
&\geq mt^2A.\mathrm{shares}\\
&\quad+
\left[mt\operatorname{largeT}(G,x,L)
-(4mK+Z\operatorname{radiusB}(x)^4)t^2\right]
(A.\mathrm{spend}(U,Q,V,x)).\mathrm{shares}\\
&\quad-B\operatorname{temp}(x)^4A.\mathrm{outs}(x).\mathrm{card}
-\frac m4t^2A.\mathrm{shares}.
\end{aligned}
\]
On one common tail, `bank` supplies
\[
\begin{gathered}
(4mK+Z\operatorname{radiusB}(x)^4)t^2
\leq mt\operatorname{largeT}(G,x,L),\\
B\operatorname{temp}(x)^4K\operatorname{radiusB}(x)^4
\leq(m/4)t^2,\\
A.\mathrm{outs}(x).\mathrm{card}
\leq K\operatorname{radiusB}(x)^4A.\mathrm{shares}.
\end{gathered}
\]
Thus
\[
A.\mathrm{assessed}(T,x,U,Q,V)
\geq(m-m/4-m/4)t^2A.\mathrm{shares}
=(m/2)t^2A.\mathrm{shares}.
\]
All \(Z,B,K,d,m\) are fixed before this tail. No live-period factor enters its threshold.

### 3.3 The actual unhit-row calculation

`Next.Fluctuations.bare` supplies the separate `Bid.EBare` argument. In the source local notation,
\[
\operatorname{loss}(A,C,t,h,e)
=2(At)(Che)+(At)(C(At)e).
\]
`interior_cost` bounds the actual row defects after the local gauge furnished by `Stitches`:
\[
\|lGap\|\leq Che,\qquad
\|dGap\|\leq C(At)e,\qquad
\|T.\mathrm{vision}\|\leq At.
\]
The exact source two-term \(L,D\) identities and the inner-product inequality give
\[
T.\mathrm{workL}+T.\mathrm{workD}
\geq-2(At)(Che)-(At)(C(At)e).
\]
The source bindings in `delayed` are
\[
\begin{aligned}
h(x)&=\operatorname{stitchCost}(G,L,D,x)
=D\operatorname{radiusB}(x)^{10}\operatorname{largeT}(G,x,L),\\
e(x)&=\operatorname{widen}(\operatorname{till}(x),h(x),\tau),\\
t(x)&=\operatorname{fiery}(G,x,L).
\end{aligned}
\]
This \(D>0\) is the real coefficient in the source lemma, not a patch.
`radius_stitch_errors` gives
\[
\operatorname{radiusB}(x)^4e(x)\longrightarrow0,\qquad
\operatorname{radiusB}(x)^4h(x)e(x)/t(x)\longrightarrow0.
\]
The full normalization is
\[
\begin{aligned}
&N\operatorname{radiusB}(x)^4
\operatorname{loss}(A,C,t(x),h(x),e(x))\\
&=\left[
2NAC\,\frac{\operatorname{radiusB}(x)^4h(x)e(x)}{t(x)}
+NA^2C\operatorname{radiusB}(x)^4e(x)
\right]t(x)^2\\
&\leq\varepsilon t(x)^2.
\end{aligned}
\]
The number of unhit rows is at most
\(N\operatorname{radiusB}(x)^4A.\mathrm{shares}\), so their full sum is at least
\[
-\varepsilon t(x)^2A.\mathrm{shares}.
\]
The proof fixes the patch by its \(L,J\) data and delays until
\[
3\operatorname{till}(x)+4+\operatorname{predReach}(S.\mathrm{patch})
\leq2\operatorname{radiusB}(x)/5.
\]
All tests and gauge covariances retain the original \(U,V,k\). The proof bodies of `bare`, `interior_cost`, and the displayed scale calculation were inspected. The global chart estimate and E01–E08 producers remain imported analytic work (§11).

Finally, `Grant.order` takes the same positive grant before any halo, polynomial expense, or cap:
\[
\begin{aligned}
&\exists n\ \forall L\geq n\
\forall^{\mathrm{eventual}}W\
\exists\mu>0\
\forall l,d\in\mathbb N\
\forall u,a,D,z\in\mathbb R,\\
&u>0,\ a\geq0,\ D\geq0,\ z<2
\Longrightarrow
\forall^{\mathrm{eventual}}x:\quad
\operatorname{PointCharge}\ \text{and the delayed numerical purchases}.
\end{aligned}
\]
Later packet and optional expenses do not reselect \(\mu\).

Sources: [Seeds.lean — Stores, Plot, Funds, Grants](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Pressure/Seeds.lean); [Oriented.lean — PointCharge](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/SECTOR_MEASURE/Oriented.lean); [Next/FLUCTUATIONS/Grants.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FLUCTUATIONS/Grants.lean); [Bid/Energy.lean — EBare, issues](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Energy.lean); [Work/E09.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/E09.lean); [Work/E09/Budget.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/E09/Budget.lean); [Bare.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FLUCTUATIONS/Bare.lean); [Interior.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FLUCTUATIONS/Interior.lean); [Scales.lean — radius_stitch_errors](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FLUCTUATIONS/Scales.lean); [AbsoluteSums/Grants.lean — order](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Grants.lean).


## 4. The common Haar and Gaussian variables

Fix `S : StepData c f`, `T : Tube G S`, `F : Forest S.ratio`, and `X : Coat T F`. The coat retains `seeds, x, χ, width, V, k, Y`; \(Y:F.\mathrm{Slice}(G)\) is the unfixed tree-slice field. Its source fields include
\[
X.t=\operatorname{fiery}(G,X.x,S.\mathrm{patch}.L),\quad
X.B=\operatorname{radiusB}(X.x),\quad
X.\mathrm{Hot}=\operatorname{active}(F,X.\mathrm{seeds},X.B).
\]
`X.input u` drapes the same free-bond field: the active bonds use the increment of the actual replica of \(X.V\), the frozen bonds use \(X.Y\), and the tree bonds are fixed by \(F\).

The source window and covariance are
\[
\begin{aligned}
X.\mathrm{kernelA}&=X.\mathrm{shutter.pad}(X.\mathrm{plate}),\\
X.\mathrm{driftM}&=-X.\mathrm{kernelA}^{\mathsf T}X.\mathrm{linearBill},\\
X.\mu&=\operatorname{erect}(G,X.\mathrm{driftM}),\\
X.\mathrm{relating}
&=\tfrac12\left(X.\mathrm{shutter.pad}(X.\mathrm{plate})
+X.\mathrm{shutter.pad}(X.\mathrm{plate})^{\mathsf T}\right),\\
X.\mathrm{dice}
&=\operatorname{multivariateGaussian}(0,X.\mathrm{relating}),\\
X.\mathrm{liftA}(\beta,z)
&=X.\mu+(\sqrt{\beta})^{-1}\mathbin{\bullet}X.\mathrm{atmos}(z).
\end{aligned}
\]
`X.atmos z` is exactly `erect G (WithLp.ofLp z)` in the source. The covariance is the displayed symmetrized finite-window construction; the source does not replace it with an unrestricted inverse.

The full measure in the `Cash` estimate is
\[
\left(\operatorname{Measure.pi}_{e:F.\mathrm{Free}}G.\mathrm{probHaar}\right)
\mathbin{\mathrm{prod}}
\operatorname{multivariateGaussian}(0,X.\mathrm{relating})
=(F.\mathrm{order}(G))\mathbin{\mathrm{prod}}X.\mathrm{dice}.
\]
Both factors have mass one. `X.wrapY Y` changes precisely the frozen slice. Its `plate`, window covariance, and Gaussian law remain those displayed above; its mean and factors are evaluated at the same \(Y\). Every body factor reads one common \((Y,z)\).

For `Rotator P L η r Q Y X`, the source has \(X.\mathrm{relating}\) positive definite and
\[
\operatorname{dotProduct}(v,X.\mathrm{relating}\,v)
\leq\operatorname{payE}(\eta,r,Q,\operatorname{tubularPrice}(G,L))
\operatorname{dotProduct}(v,v)
\]
for every real vector \(v\). The price is
\[
\begin{aligned}
\operatorname{band}(\eta,r,Q)&=\eta\min(1,(r/2)/Q),\\
\operatorname{retain}(\eta,r,Q)&=\operatorname{band}(\eta,r,Q)/3,\\
\operatorname{payInv}(r)&=\min(1,r/2)^{-1},\\
\operatorname{payE}(\eta,r,Q,m)
&=\operatorname{price0}(\operatorname{band}(\eta,r,Q)
-2\operatorname{retain}(\eta,r,Q))\,m\,\operatorname{payInv}(r).
\end{aligned}
\]
This uses `Allow.mate` and `Control.top` on the actual window.
`shoots` chooses \(\eta=P.\mathrm{top.width}/2\), \(r=\min(k,1)\), \(Q=Y^2+1\) from fixed row price and coercivity, then delays the window error to obtain positive definiteness. The upstream coercivity and weighted inverse estimates remain explicit suppliers (§11).

Sources: [Coat.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Coat.lean); [Shutter.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Shutter.lean); [Resolvent.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Resolvent.lean); [PressureC.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/PressureC.lean); [DriftB.lean — wrapY, airwards](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/DriftB.lean); [Tree/Cut.lean — order](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Tree/Cut.lean).

## 5. Simultaneous warnings, including shared witnesses

### 5.1 The correlated Gaussian calculation

The source `Poll` parameters are finite index types \(\iota,\kappa\), a positive semidefinite real matrix \(A\), and \(M\) satisfying
\[
\operatorname{dotProduct}(v,Av)\leq M\operatorname{dotProduct}(v,v)
\quad\text{for every }v.
\]
Its measure is \(\operatorname{sweep}(A)=\operatorname{multivariateGaussian}(0,A)\).
`shading` computes
\[
\int \exp(s\langle v,z\rangle)\,d\operatorname{sweep}(A)(z)
=\exp\left(\tfrac{s^2}{2}\operatorname{dotProduct}(v,Av)\right).
\]
For the source signed vector `sound X u` on a finite coordinate set \(X\), `audible` gives
\[
\operatorname{dotProduct}(\operatorname{sound}(X,u),\operatorname{sound}(X,u))
=X.\mathrm{card}.
\]
The event in `orthant` implies
\[
\langle\operatorname{sound}(X,u),z\rangle\geq tX.\mathrm{card}.
\]
For every \(s\geq0\), exponential Markov and the covariance bound yield
\[
\operatorname{sweep}(A).\mathrm{real}\{z:\forall i\in X,\ t\leq\operatorname{sound}(X,u)(i)z(i)\}
\leq\exp[(-st+Ms^2/2)X.\mathrm{card}].
\]
The exact \(2^{X.\mathrm{card}}\) sign assignments give
\[
\operatorname{sweep}(A).\mathrm{real}\{z:\forall i\in X,\ t\leq|z(i)|\}
\leq2^{X.\mathrm{card}}\exp[(-st+Ms^2/2)X.\mathrm{card}].
\]
There is no diagonal-covariance hypothesis.

### 5.2 Several warnings can use one Gaussian coordinate

The source maps \(o:\kappa\to\operatorname{Site}(c)\) and
\(g:\iota\to\operatorname{Site}(c)\) satisfy
\(\operatorname{Census}(m,o)\) and \(\operatorname{Census}(p,g)\). For finite \(X\),
\[
\operatorname{Crash}(o,g,t,X,D)
=\{z:\forall i\in X,\ \exists j,\
\operatorname{separation}(o(i),g(j))\leq D,\quad t\leq|z(j)|\}.
\]
For one source witness choice \(F\), let \(V\) be its image, as in `count_for`.
The exact estimates are
\[
V.\mathrm{card}\leq X.\mathrm{card}
\leq V.\mathrm{card}\operatorname{ballCost}(D)m,
\]
\[
\#\{\text{witness choices}\}
\leq(\operatorname{ballCost}(D)p)^{X.\mathrm{card}},
\qquad \operatorname{ballCost}(D)=(D+D+1)^4.
\]
Under
\[
H\geq0,\qquad M/2+H\operatorname{ballCost}(D)m\leq t,
\]
`rectangle` with \(s=1\) gives exponent
\[
(-t+M/2)V.\mathrm{card}
\leq-H\operatorname{ballCost}(D)mV.\mathrm{card}
\leq-HX.\mathrm{card}.
\]
Also \(2^{V.\mathrm{card}}\leq2^{X.\mathrm{card}}\).
Summing the witness choices therefore gives
\[
\boxed{
\operatorname{sweep}(A).\mathrm{real}
(\operatorname{Crash}(o,g,t,X,D))
\leq(\operatorname{ballCost}(D)p\,2e^{-H})^{X.\mathrm{card}}.
}
\]
This holds for every finite \(X\), including the empty set, and allows shared witnesses. Positive semidefiniteness suffices in this lemma.

### 5.3 The physical threshold and exact alarm price

For the actual coat,
\[
X.\mathrm{catastrophe}(\xi,\beta,v)
=\operatorname{Crash}\left(
\operatorname{shouting}(S),\operatorname{along}(S),
\xi X.t(\operatorname{gStep}(\beta))^{-1},v,2X.B\right).
\]
The two census constants are
\[
\operatorname{tubularPrice}(G,L)
=L.\mathrm{val}^4|\mathrm{Axis}|\,|G.\mathrm{ColorIndex}|,
\]
\[
\begin{aligned}
\operatorname{warning\_count}(L)
&=L.\mathrm{val}^4|\mathrm{PlaqAxes}|\\
&\quad+\bigl(|\mathrm{Axis}|+(|\mathrm{Axis}|+(1+L.\mathrm{val}^4))\bigr)
+\operatorname{Itinerary.density}(L),\\
\operatorname{Itinerary.density}(L)&=L.\mathrm{val}^4|\mathrm{Axis}|.
\end{aligned}
\]
For actual `Intake P T x R`,
\[
\tfrac12\operatorname{betaF}(G,x,L)\leq R.\beta
\leq2\operatorname{betaF}(G,x,L).
\]
The exact square-root comparison in `charge_area` is
\[
\tfrac12\sqrt{\operatorname{betaF}(G,x,L)}\leq\sqrt{R.\beta},
\]
which gives
\[
\tfrac12\operatorname{Delay.fineMonitor}(G,L,x)
\leq X.t(\operatorname{gStep}(R.\beta))^{-1}.
\]

The local bindings of `alarm_bills` are
\[
\begin{gathered}
p(x)=\operatorname{Delay.fineMonitor}(G,L,x),\quad
H(x)=p(x)^{1/2},\quad B(x)=\operatorname{radiusB}(x),\quad
\varepsilon=\xi/4,\\
u=\operatorname{tubularPrice}(G,L),\quad
W=\operatorname{warning\_count}(L),\quad
M=\operatorname{payE}(\eta,r,Q,u),\quad
V(x)=\operatorname{ballCost}(2B(x)),\\
E(x)=V(x)u\,2\exp[-\varepsilon H(x)].
\end{gathered}
\]
This local \(W\) is the warning census, not the sector noise threshold.
The two payments obtained from `monitor_pays` are
\[
V(x)W\leq H(x),\qquad |M|/\varepsilon\leq p(x).
\]
Thus
\[
M/2\leq\varepsilon p(x),\qquad
\varepsilon H(x)V(x)W\leq\varepsilon p(x),
\]
and
\[
M/2+\varepsilon H(x)V(x)W
\leq2\varepsilon p(x)
=\xi p(x)/2
\leq\xi X.t(\operatorname{gStep}(R.\beta))^{-1}.
\]
This is the premise of `shattered` with its \(H\) equal to \(\varepsilon H(x)\).
Hence
\[
\boxed{
\begin{aligned}
&X.\mathrm{dice.real}
(X.\mathrm{catastrophe}(\xi,R.\beta,v))\\
&\leq\left[
2\operatorname{ballCost}(2\operatorname{radiusB}(x))
\operatorname{tubularPrice}(G,L)
\exp\left(-\frac{\xi}{4}
\operatorname{Delay.fineMonitor}(G,L,x)^{1/2}\right)
\right]^{v.\mathrm{card}}.
\end{aligned}}
\]
`alarm_bills` proves \(\operatorname{Rate}(G,L,k,E)\) for every requested real \(k\).
The tail is uniform over all admissible \(c,f,S,T,F,X,R,v\) with fixed rotator parameters. Its census constants depend on \(L\); its covariance price depends on \(\eta,r,Q\).

Sources: [Many.lean — shading, audible, orthant, rectangle](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Many.lean); [Crash.lean — count_for, shattered](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Crash.lean); [ResponsePrice.lean — charge_area, alarm_bills](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/ResponsePrice.lean); [FieldCount.lean — tubularPrice, entering, count_near](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/FieldCount.lean).

## 6. Why a nonzero warning forces that joint event

The source warning type is
\[
\operatorname{WarningAt}(c,f)
=(\mathrm{Cell}(f)\oplus\mathrm{Bond}(c)\oplus\mathrm{Bond}(c)
\oplus\mathrm{Site}(c)\oplus\mathrm{Site}(f))
\oplus\mathrm{Bond}(f).
\]
The first five channels use `mayor`: its actual `rawStorm` reads respectively fine cutoff, noise cutoff, pin mass, site mass, and the forced-activity eligibility charge. A mandatory warning is zero; otherwise
\[
X.\mathrm{mayor}
=X.\mathrm{enforce}(2a)\,(X.\mathrm{rawStorm}-1)
\]
on its source district. The final channel uses
\[
X.\mathrm{aura}(u,a,i)=X.\mathrm{cone}(a,u,i)-1
\]
when its bond is active and outside the seed halo of radius \(304X.B\), and is zero otherwise. The exact formulas in the source carry their district, \(W,R,l\), and \(u\) arguments; none is resampled.

With the source patch \(D\),
\[
\operatorname{topStorm}(D)=1+|D.\mathrm{FrameTag}|+|D.\mathrm{Points}|,
\qquad
|X.\mathrm{detect}(u,W,a,R,l,i)|
\leq\operatorname{topStorm}(D).
\]
The pointwise amplitude bound does not include the probability factor.

The post-\(L,W,D\) source choices satisfy
\[
a=\max(C+1,\gamma K),\quad C>0,\quad \xi>0,\quad
|G.\mathrm{ColorIndex}|\xi\leq1.
\]
The `GrantBodies.safety` conclusion retains
\[
\forall i,\quad \|X.\mu(i)\|\leq C X.t.
\]
For each coarse site outside the \(30X.B\) seed halo, `ready` says that a watch at radius \(X.B\) forces
\[
\operatorname{siteMass}=1,\quad
\operatorname{toll}<X.t/4,\quad
\operatorname{pinMass}=1,\quad
\operatorname{wire}<W X.t
\]
on all corresponding actual records. Its pre-\(L\) `Goals` use
\[
\frac{2}{\sqrt{P.\mathrm{top.clip.direct}}}
(A/L.\mathrm{val}^2+\tau)<\frac14,\qquad
\frac{2}{\sqrt{P.\mathrm{bind.penalty}}}(A+\tau)<W.
\]
The proof chooses \(\tau=\sqrt{P.\mathrm{top.clip.direct}}/32\), then its \(L\) lower bound, then the \(W\) tail. The positive source constant is \(\operatorname{Coat.scale}=\sqrt{|\operatorname{Signed}|^{-1}}\). The local choice in `ready` is
\[
c_0=|G.\mathrm{ColorIndex}|,\quad
f=c_0(\operatorname{Coat.scale}^{-1}|Y|)3,\quad
\xi=\min((c_0+1)^{-1},\tau/(f+1)).
\]
This pays the coordinate fluctuation, pressure-mean error, and nonlinear stroke error with the three \(\tau/3\) allowances in the source proof.

`watch_turn` passes a radius \(2X.B\) watch to every required nearby radius \(X.B\) watch.
`Guards.blowing` then proves that all five `rawStorm` channels equal one outside the mandatory sector, including the actual forced-activity charge. Thus `mayor=0`.
For the remaining bond channel, `watch_bonds` gives
\[
\|X.\mathrm{liftA}(R.\beta,z)(i)\|
\leq(C+|G.\mathrm{ColorIndex}|\xi)X.t
\leq aX.t.
\]
The exact plateau identity `premiere` gives \(\operatorname{cone}=1\), hence \(\operatorname{aura}=0\).
Therefore
\[
X.\mathrm{detect}\neq0
\Longrightarrow
\neg X.\mathrm{watch}(\operatorname{shouting}(S,i),\xi,R.\beta,2X.B,z).
\]
`shocks` applies this implication simultaneously to every member of an arbitrary finite warning set, giving precisely the `catastrophe` event of §5.

Sources: [Alert.lean — rawStorm, mayor, aura, fires_at](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Alert.lean); [Peak.lean — watch_bonds, scopes, ready](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Peak.lean); [Guards.lean — blowing](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Guards.lean); [Issue.lean — final safety application](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Issue.lean).

## 7. Packet factors: energy, chart normalization, and all sector weights

### 7.1 Exact factor before bounding it

Fix the same \(S,T,F,X\), an actual representation \(R:\mathrm{Rep}(G,f)\), a chart ratio `Ñ : ChartRatio G`, \(l:\operatorname{Finset}(\mathbb N)\), real \(W,a\), \(A:\mathrm{Stores}(S)\), and \(u:\operatorname{Directions}(G,f)\). In the following formulas the source identifier \(\mathrm{Ñ}\) is used directly.

\[
\operatorname{measure\_g}(\mathrm{Ñ},R.\beta)
=\mathrm{Ñ.scale}
\left(\sqrt{2\pi}\,(\sqrt{R.\beta})^{-1}\right)^{|G.\mathrm{ColorIndex}|}.
\]
The actual frozen free-bond count is
\[
X.\mathrm{pens}(A)
=\{i\in\operatorname{visit}(A,10X.B):i\notin F.\mathrm{trunks}\}.
\]
The source nonnegative far energy is
\[
X.\mathrm{far\_bills}(A)
=\operatorname{Oriented.averaged}
\left(s\mapsto
\sum_{p\in\operatorname{posted}(\operatorname{turnStore}(s,A),200X.B)}
X.\mathrm{extracted}(X.\mu,s,p)\right)\geq0.
\]
Its exact logarithm is
\[
\begin{aligned}
&X.\mathrm{steamLog}(R,\mathrm{Ñ},a,A,u)\\
&=-R.\beta\,[X.\mathrm{quoteNear}(A,u)+X.\mathrm{far\_bills}(A)]\\
&\quad+\sum_{i\in\operatorname{visit}(A,200X.B)}X.\mathrm{condensation}(i)\\
&\quad+\sum_{j\in X.\mathrm{plaza}(A.\mathrm{dome}(304X.B))}
 X.\mathrm{gentry}(\mathrm{Ñ},a,u,j)\\
&\quad-X.\mathrm{pens}(A).\mathrm{card}
 \log\operatorname{measure\_g}(\mathrm{Ñ},R.\beta).
\end{aligned}
\]
Writing \(U=X.\mathrm{input}(u)\), exactly as in the definition,
\[
\begin{aligned}
&X.\mathrm{steam}(R,\mathrm{Ñ},l,W,a,A,u)\\
&=\exp(X.\mathrm{steamLog}(R,\mathrm{Ñ},a,A,u))\\
&\quad\cdot\operatorname{Contract.order}
(R,l,\operatorname{vias}(S,A,300X.B),U)\\
&\quad\cdot\operatorname{tickets}(A,300X.B,U,X.k)\\
&\quad\cdot\operatorname{profiles}(A,X.\chi,300X.B,X.x,W,U,X.k,X.V)\\
&\quad\cdot X.\mathrm{enforce}(a,u,X.\mathrm{plaza}(A.\mathrm{dome}(304X.B))).
\end{aligned}
\]
The packet factor equals this expression if `X.existSeeds A 300` holds, and equals zero otherwise. That condition means
\[
A.\mathrm{place}\subseteq X.\mathrm{seeds.place},\qquad
\forall i\in A.\mathrm{dome}(300X.B),\
(i\in A.\mathrm{flags}\Longleftrightarrow
 i\in\operatorname{RG.flags}(\operatorname{temp}(X.x),X.V)).
\]
No connectivity assumption is needed for this pointwise packet bound. Connectivity is imposed later by `vertex`.

The site and pin factors retain the original sampling normalization:
\[
\operatorname{siteMass}(U,k,i)
=|S.\mathrm{patch.FrameTag}|\,
S.\mathrm{patch.frameMass}
(S.\mathrm{kernel},\operatorname{expandAt}(S.\mathrm{ratio.embed}(i),U),k.1(i)),
\]
\[
\operatorname{pinMass}(U,k,b)
=|S.\mathrm{patch.Points}|\,
S.\mathrm{patch.predictorMass}
(S.\mathrm{kernel},S.\mathrm{connector}(U,k.1,b),k.2(b)).
\]
Their exact global identity is
\[
S.\mathrm{likelihood}(U,k)
=|S.\mathrm{Choices}|^{-1}
\left(\prod_i\operatorname{siteMass}(U,k,i)\right)
\left(\prod_b\operatorname{pinMass}(U,k,b)\right).
\]
The factor \(|S.\mathrm{Choices}|^{-1}\) belongs to the actual uniform choice average. The fixed-\(k\) `Cash` integral does not itself perform that average.

### 7.2 From the same grant to the assigned halo energy

The source `Tags.Wide` keeps the positive frame masses, both threshold sides, and the exact flags on its stated halo. `Wide.rotate` transports all these tests together. `Wide.bought` applies the same `PointCharge` in each orientation and averages it:
\[
\mu X.t^2A.\mathrm{shares}
\leq\operatorname{meanEnergy}(A,T,X.x,X.\mathrm{input}(u),X.k,X.V).
\]
It does not choose an energy grant separately for each orientation.

`AssignedPrice.expenses` compares the source posted core \(2X.B\) with the actual assigned halo \(200X.B\). If every added debit is at least \(-E\), then
\[
\begin{aligned}
&(\operatorname{turnStore}(s,A)).\mathrm{assessed}
(T,X.x,\operatorname{pull}(s,0,X.\mathrm{input}(u)),\\
&\qquad S.\mathrm{prediction}
(\operatorname{pull}(s,0,X.\mathrm{input}(u)),\operatorname{choice}(s,X.k)),
\operatorname{pull}(s,0,X.V))\\
&\quad-E\,\operatorname{ballCost}(200X.B+1)
 \operatorname{Census.spots}(S.\mathrm{patch}.L)A.\mathrm{shares}\\
&\leq X.\mathrm{assigned}(A,u,s).
\end{aligned}
\]
The shell cardinal bound is part of the proof, and is uniform in the period.

The annulus producer supplies a nonnegative price \(Y(x)\) with
\(\operatorname{Rate}(G,L,-3/2,Y)\). `earns` defines the source price
\[
E(x)=Y(x)\operatorname{ballCost}(200\operatorname{radiusB}(x)+1)
\operatorname{Census.spots}(L),
\]
which still has \(\operatorname{Rate}(G,L,-3/2,E)\).
Under `Wide` on \(300X.B\), `Controlled` on \(304X.B\), the actual shell access, all-\(V\) `Maximum`, and the same `PointCharge`, averaging the preceding inequality gives
\[
\boxed{
(\mu X.t^2-E(x))A.\mathrm{shares}\leq X.\mathrm{quoteNear}(A,u).
}
\]
The `annulus` proof uses `turn_debit` to retain the actual kept paths and uses `fosters` to obtain its `Grafted` field. Its `light_costs` price is the sum of four source prices: `soft_bills` and `letters_LD` have rate \(-3/2\); `letters_N` and `letters_C` have rate \(-2\), which the proof weakens to \(-3/2\). Their nonlinear bodies are the explicit remaining frontier.

### 7.3 Every normalization expense is retained

`steam_le` uses the ranges of the actual eligibility charge, profiles, and guard, and the ticket bound, giving
\[
|X.\mathrm{steam}(R,\mathrm{Ñ},l,W,a,A,u)|
\leq
\exp\left(X.\mathrm{steamLog}(R,\mathrm{Ñ},a,A,u)
+\operatorname{tollFee}(S.\mathrm{patch},300X.B)A.\mathrm{shares}\right).
\]
The Gaussian-chart normalization has the exact logarithm
\[
\begin{aligned}
-\log\operatorname{measure\_g}(\mathrm{Ñ},\beta)
&=-\log\mathrm{Ñ.scale}
-|G.\mathrm{ColorIndex}|\log\sqrt{2\pi}\\
&\quad+\frac{|G.\mathrm{ColorIndex}|}{2}\log\beta.
\end{aligned}
\]
The source local constants in `scaled` are
\[
A=\sqrt{2\pi},\quad B=|G.\mathrm{ColorIndex}|,\quad
C=|\log\mathrm{Ñ.scale}|+B(|\log A|+|\log2|)+B.
\]
For every \(0<\beta\leq2\operatorname{betaF}(G,x,L)\), on a common tail,
\[
-\log\operatorname{measure\_g}(\mathrm{Ñ},\beta)
\leq(1+C)\operatorname{Delay.bill}(G,L,x).
\]
This does not suppress either the chart scale or the factor \(\sqrt{2\pi}\).

With \(C,Q,K\geq0\) the local constants in `aftermath`,
\[
|X.\mathrm{gentry}(\mathrm{Ñ},a,u,i)|\leq C,\quad
|X.\mathrm{condensation}(i)|\leq Q,\quad
-\log\operatorname{measure\_g}(\mathrm{Ñ},R.\beta)\leq K,
\]
the source bound is
\[
\begin{aligned}
X.\mathrm{steamLog}(R,\mathrm{Ñ},a,A,u)
&\leq-R.\beta X.\mathrm{quoteNear}(A,u)\\
&\quad+\bigl[
Q\operatorname{swept}(S.\mathrm{patch}.L,200X.B+2)\\
&\qquad+C\operatorname{swept}(S.\mathrm{patch}.L,304X.B+2)\\
&\qquad+K\operatorname{swept}(S.\mathrm{patch}.L,10X.B+2)
\bigr]A.\mathrm{shares},
\end{aligned}
\]
where
\[
\operatorname{swept}(L,d)=\operatorname{ballCost}(d)L.\mathrm{val}^4|\mathrm{Axis}|.
\]
Only the already proved nonnegative `far_bills` term is dropped from this upper bound.

In `upkeep`, its source constants are \(A>0\) from `scaled`, \(K>0\) from `ticket_cost`, and \(M,N,Z>0\) from the three sweep counts \(200,304,10\). With the same rotator parameters,
\[
V=|G.\mathrm{ColorIndex}|(Q+1)
\operatorname{payE}(\eta,r,Q,\operatorname{tubularPrice}(G,L)),\qquad
U=|V|M+N+AZ+K.
\]
The source delays \(|X.\mathrm{gentry}|\leq1\), keeps
\(|X.\mathrm{condensation}|\leq|V|\), and bounds the chart deficit by
\(A\operatorname{Delay.bill}(G,L,x)\). The full arithmetic is
\[
\begin{aligned}
&|V|M\operatorname{Delay.bill}(G,L,x)^4
+N\operatorname{Delay.bill}(G,L,x)^4\\
&\quad+AZ\operatorname{Delay.bill}(G,L,x)^5
+K\operatorname{Delay.bill}(G,L,x)^4\\
&\leq(|V|M+N+AZ+K)\operatorname{Delay.bill}(G,L,x)^5
=U\operatorname{Delay.bill}(G,L,x)^5,
\end{aligned}
\]
because \(\operatorname{Delay.bill}\geq1\). This yields the exact `upkeep` conclusion
\[
\begin{aligned}
&X.\mathrm{steamLog}(R,\mathrm{Ñ},a,A,u)
+\operatorname{tollFee}(D,300X.B)A.\mathrm{shares}\\
&\leq-R.\beta X.\mathrm{quoteNear}(A,u)
+U\operatorname{Delay.bill}(G,L,x)^5A.\mathrm{shares}.
\end{aligned}
\]

In `steam_prices`, its \(K>0\) denotes this returned upkeep constant.
The pointwise nonzero packet supplies `Wide` through its profiles and tickets,
and `Controlled` through its guard. The chosen control is
\[
H(x)=2a\operatorname{fiery}(G,x,L),
\]
and \(\gamma k\leq a\) pays the required shell control.
The source `earns` price satisfies
\[
2\operatorname{betaF}(G,x,L)E(x)\leq1
\]
eventually, since its rate is \(-3/2\). Thus
\[
R.\beta E(x)\leq1\leq\operatorname{Delay.bill}(G,L,x)^5.
\]
Every exponent is then retained in
\[
\begin{aligned}
|X.\mathrm{Pack}(R,\mathrm{Ñ},l,W,a,A,u)|
&\leq\exp\left[
\left(-R.\beta\mu X.t^2+R.\beta E(x)
+K\operatorname{Delay.bill}(G,L,x)^5\right)A.\mathrm{shares}\right]\\
&\leq\exp\left[
\left((1+K)\operatorname{Delay.bill}(G,L,x)^5
-R.\beta\mu X.t^2\right)A.\mathrm{shares}\right].
\end{aligned}
\]
The source chooses \(C=1+K\), and
\[
\operatorname{Packets.income}(C,\mathrm{spend},\mathrm{gain},m)
=C\exp[(\mathrm{spend}-\mathrm{gain})m].
\]
Consequently its issued packet estimate is exactly
\[
\boxed{
|X.\mathrm{Pack}(R,\mathrm{Ñ},l,W,a,A,u)|
\leq\operatorname{Packets.income}
(1,C\operatorname{Delay.bill}(G,L,x)^5,R.\beta\mu X.t^2,A.\mathrm{shares}).
}
\]
When `existSeeds` fails, or `steam=0`, the corresponding source branch proves this directly. The constants are uniform in packet size, \(l,u\), and admissible periods; their dependence on fixed \(P,D,L,W,\mathrm{Ñ},a,\eta,r,Q,Y,\gamma,k,\mu\) is retained.

Sources: [Sector.lean — likelihood_all, Wide, bought](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Sector.lean); [AssignedPrice.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/AssignedPrice.lean); [Annulus.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Annulus.lean); [Steam.lean — definitions, steam_le, aftermath, scaled](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Steam.lean); [Revenue.lean — upkeep, steam_prices](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Revenue.lean); [Charge.lean — income](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Charge.lean).

## 8. Complete forced and logarithmic factors

### 8.1 The original six logarithmic channels

The source keeps the disjoint addressed type
\[
\operatorname{Raw.LogLetter}(c,f)
=\mathbb N\oplus\operatorname{Trans}(f)
\oplus\operatorname{Trans}(f)\oplus\operatorname{Trans}(f)
\oplus\operatorname{Pairs}(f)\oplus\operatorname{Pairs}(c),
\]
where
\[
\operatorname{Trans}(n)=\operatorname{Signed}\times\operatorname{Site}(n)\times\mathbb N,\qquad
\operatorname{Pairs}(n)=\operatorname{Signed}\times\operatorname{PlaqAxes}
\times\operatorname{Site}(n)\times(\mathbb N\times\mathbb N).
\]
Its \(\operatorname{orientation}=|\operatorname{Signed}|^{-1}\) is positive and at most one.

In `Raw.expo T x R U V`, \(U,V\) are the same actual fields in every channel:

| Channel | Exact source factor |
|---|---|
| Regular occurrence | \(-R.\mathrm{activities.regularOccurrence}(R.p,i,U)\) |
| Cubic | \(\operatorname{translateValue}(R.p,R.\mathrm{path.cubic},-\operatorname{orientation}R.\beta,U,i)\) |
| Quartic | \(\operatorname{translateValue}(R.p,R.\mathrm{path.quartic},-\operatorname{orientation}R.\beta,U,i)\) |
| Loop | \(\operatorname{translateValue}(R.p,R.\mathrm{path.loop},-\operatorname{orientation},U,i)\) |
| Fine pair tail | \(\operatorname{pairValue}(R.\mathrm{path},R.\mathrm{clip},R.p.\mathrm{threshold},\operatorname{till}(x),1,-\operatorname{orientation}R.\beta,U,i)\) |
| Coarse pair tail | \(\operatorname{pairValue}(T.\mathrm{down},T.\mathrm{low},\operatorname{temp}(x),\operatorname{till}(x),S.\mathrm{patch}.L.\mathrm{val},+\operatorname{orientation}R.\beta,V,i)\) |

In particular the loop factor has no extra \(R.\beta\); the coarse tail has the displayed positive sign. The actual complete sum is
\[
\begin{aligned}
&\operatorname{HasSum}(\operatorname{Raw.expo}(T,x,R,U,V),\\
&\qquad-\operatorname{averaged}
(s\mapsto\operatorname{reduced}(R,\operatorname{till}(x),\operatorname{pull}(s,0,U)))\\
&\qquad-R.\mathrm{activities.additive}(R.p,U)
+R.\beta\operatorname{Raw.outTail}(T,x,V)).
\end{aligned}
\]
The companion identity is
\[
\operatorname{sieve}(T,\beta,x,V)
=\operatorname{Raw.stone}(T,\beta,x,V)
\exp[\beta\operatorname{Raw.outTail}(T,x,V)],
\]
where `stone_full` identifies `stone` with the complete oriented output base. Thus the coarse tail restores the full output action.

The actual gas and guarded logarithms are
\[
\begin{aligned}
X.\mathrm{bag}(R,a,u,i)
&=R.\mathrm{activities.K}(i,X.\mathrm{input}(u))\\
&\quad\cdot X.\mathrm{enforce}
(2a,u,X.\mathrm{plaza}(\operatorname{Raw.forcedFoot}(S.\mathrm{ratio},0,X.B,R,i))),\\
X.\mathrm{inhale}(R,a,u,i)
&=\operatorname{Raw.expo}(T,X.x,R,X.\mathrm{input}(u),X.V,i)\\
&\quad\cdot X.\mathrm{enforce}
(2a,u,X.\mathrm{plaza}(\operatorname{Raw.space}(T,0,X.B,R,i))).
\end{aligned}
\]
The \(0\) here is only the guard's access footprint. Pricing uses the prescribed larger halo \(l\), including all true path lengths and forced supports.

### 8.2 Quadratic, determinant, and local scalar pieces

The source adds
\[
\operatorname{ChainIndex}(f)
=\operatorname{Ledger}(f,3)\oplus\operatorname{Ledger}(f,3)
\oplus\operatorname{Ledger}(f,1)\oplus\operatorname{Bond}(f)
\oplus\operatorname{Ledger}(f,2)
\]
and
\[
\operatorname{LogIndex}(c,f)
=\operatorname{Raw.LogLetter}(c,f)\oplus\operatorname{Miniature}(c,f)
\oplus\operatorname{ChainIndex}(f).
\]
The five chain factors in `X.fuel a β z` are
\[
-\tfrac12\operatorname{ArmA}(X.\mathrm{shutter},X.\mathrm{plate},i),\qquad
+\tfrac12\operatorname{ArmA}(X.\mathrm{shutter},X.\mathrm{blank.plate},i),
\]
\[
+\tfrac12\operatorname{ArmS}(X.\mathrm{shutter},X.\mathrm{plate},i),\qquad
X.\mathrm{qfirst}(\beta,z,a,i),\qquad X.\mathrm{chain}(\beta,z,a,i).
\]
The complete expression is
\[
\begin{aligned}
X.\mathrm{farLog}(R,a,\mathrm{Ñ},z)
=\operatorname{Sum.elim}\bigl(&X.\mathrm{inhale}(R,a,X.\mathrm{liftA}(R.\beta,z)),\\
&\operatorname{Sum.elim}(
X.\mathrm{Short}(X.\mathrm{liftA}(R.\beta,z),\mathrm{Ñ},R.\beta,a),
X.\mathrm{fuel}(a,R.\beta,z))\bigr),
\end{aligned}
\]
\[
X.\mathrm{raiseAir}(R,a,\mathrm{Ñ},z,i)
=\exp[X.\mathrm{farLog}(R,a,\mathrm{Ñ},z,i)]-1.
\]
The source `roadway` is the disjoint sum of `Raw.space`, `sleeve`, and `basisFoot`; `exCharge` retains the corresponding `Raw.extra`, zero local charge, and ledger length. Equal supports do not identify distinct addresses.

### 8.3 Exact budget propagation

The source `Sales B a ε X w e γ` asserts \(w(i)\geq0\) and the summable rooted hit bound whose terms are
\[
w(i)\exp\left(2\varepsilon e(i)+a\operatorname{coverNumber}(B,X(i))\right).
\]
Every site-rooted sum is at most \(\gamma\). This includes the length and spatial reserves.

`inherit_bills` chooses a pre-\(L\) integer from \(P,l,a,\varepsilon\) under
\[
\varepsilon>0,\quad a\geq0,\quad
4\varepsilon<P.\mathrm{top.supportExponent},\quad
8\varepsilon<P.\mathrm{top.width},\quad
8\varepsilon<P.\mathrm{below.width}.
\]
For every \(r>-1/2\) and every real \(r'\), it then delays \(x\) before all admissible \(c,f,S,T,R\) and supplies:

- one complete six-channel weight dominating \(|\operatorname{Raw.expo}(T,x,R,U,V,i)|\) for every \(U,V,i\), with `Sales` bound \(\operatorname{betaF}(G,x,L)^r\);
- a forced weight dominating \(|R.\mathrm{activities.K}(i,U)|\) for every \(i,U\), with bound \(\operatorname{betaF}(G,x,L)^{r'}\).

The proof fixes \(-1/2<s<r\) and pays all six channels separately:
\[
6\operatorname{betaF}(G,x,L)^s
\leq\operatorname{betaF}(G,x,L)^r
\]
eventually. In `atoms_meet`, a degree \(k\) term with coefficient rate \(u\) and family rate \(v\) is available at every exponent strictly larger than \(u-k/2+v\). The cubic, quartic, and loop exponents in this application are respectively bounded using \(1-3/2=-1/2\), \(1-4/2=-1\), and \(0-2/2+0=-1\). Here `loopBill G L x = 2 * Delay.fineMonitor G L x`, and `loopBill_rate` has exponent zero. Both pair-tail channels retain the true pair lengths and can be delayed to every requested power.

`dynasty` prices all five determinant/linear/quadratic chains from the actual `Port`: original rotator, blank rotator, every rinsed gauge, and the actual manifest. It uses `Itinerary.quoted` and `sellers`. `minute` prices all `Short` channels. Its source rate calculation is
\[
E+C\operatorname{fiery}(G,x,L)
+2\operatorname{betaF}(G,x,L)(J+A^2),
\]
where the returned rates are
\[
\operatorname{Rate}(G,L,-1/2,E),\quad
\operatorname{Rate}(G,L,-3/2,J),\quad
\operatorname{Rate}(G,L,-1,A).
\]
Here \(A(x)\) is the pressure-mean price local to `minute`, not the earlier fixed maximum constant. Since \(A^2\) has rate \(-2\), the combined displayed price has rate \(-1/2\). The proof keeps the actual remote field term, condensation, and chart term.

In `recommends`, take \(-1/2<b<0\), choose \(-1/2<s<b\), and retain its local prices \(X(x),N(x)\) for chains and local scalars. It defines
\[
T(x)=\operatorname{betaF}(G,x,L)^s+(X(x)+N(x)).
\]
The complete disjoint raw weight `b0` has a `Sales` bound \(T(x)\), and the source delays until
\[
T(x)\leq1,\qquad 2T(x)\leq\operatorname{betaF}(G,x,L)^b.
\]
Every logarithmic footprint is nonempty, so `Sales.atom` implies
\[
0\leq b0(i)\leq T(x)\leq1.
\]
The source inequality `Raw.mayer_abs`,
\[
|r|\leq w\leq1,\quad |\xi|\leq1
\Longrightarrow |e^{r\xi}-1|\leq2w,
\]
applied with \(\xi=1\), permits the same final weight \(y=2b0\) to dominate both \(|\mathrm{farLog}|\) and \(|\mathrm{raiseAir}|\). Its `Sales` cost is at most
\(2T(x)\leq\operatorname{betaF}(G,x,L)^b\).
The pointwise bound is proved for every actual coat; the auxiliary `dum` coat only supplies the common numerical `Sales` certificate.

Sources: [Inherited.lean — expo, income, full_sieve, space, extra](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Inherited.lean); [Receiving.lean — inherit_bills, mayer_abs](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Receiving.lean); [Depot.lean — complete factors, dynasty, minorizes](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Depot.lean); [Narrow.lean — minute](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Narrow.lean); [Weights.lean — Sales, atom](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Weights.lean); [Quotation.lean — recommends](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Quotation.lean).

## 9. Assembly of the actual invoice

The source `issue` first obtains pre-\(L\) bounds from `Grant.order`,
`Coat.scopes`, and `recommends`, and uses their sum as its final integer.
After choosing \(L,W,\mu,D\), it obtains shell access and the actual rotator, then
`tends_val` supplies the mean cap and a rate \(-1\) error. It sets
\[
a=\max(C+1,\gamma K),
\]
chooses \(\xi\) through `ready`, obtains the packet constant through
`steam_prices`, and picks
\[
-\tfrac12<s<R.\mathrm{rate}<0.
\]
It asks `alarm_bills` for the rate \(s\) price \(q\), and asks
`recommends` for both the forced and logarithmic prices at exponent \(s\).

The warning support payment is explicit in `exponent_fee`. In that lemma's
source bindings, for fixed \(l,a,\varepsilon,b,t\) and
\(\operatorname{Rate}(G,L,b,E)\), its returned function is
\[
\begin{aligned}
W(x)=&
\operatorname{ballCost}((l+1)\operatorname{radiusB}(x))
\operatorname{warning\_count}(L)\\
&\quad\cdot tE(x)\exp[a\operatorname{ballCost}(l+1)].
\end{aligned}
\]
It has \(\operatorname{Rate}(G,L,b,W)\). Every warning support is within
distance \(lB+1\leq(l+1)B\) of its actual `shouting` site when \(B>0\).
For the target, the substitution is
\[
l=R.\mathrm{halo},\quad a=R.\mathrm{relative},\quad
t=\operatorname{topStorm}(D),\quad E=q,\quad b=s.
\]
The returned price is the function named \(T\) in `issue`.
The complete disjoint-alphabet payment is
\[
\operatorname{betaF}(G,x,L)^s+
\left(\operatorname{betaF}(G,x,L)^s+T(x)\right)
\leq\operatorname{betaF}(G,x,L)^{R.\mathrm{rate}}
\]
on the common tail, since all three summands have rate \(s<R.\mathrm{rate}\).
Thus warning probability, warning amplitude, spatial inventory, forced supports,
and true logarithmic lengths are all paid before the `Sales` conclusion.

The same filter intersection retains the actual `Room`, funds, maximum bound,
shell access, rotators for \(X\), \(X.\mathrm{blank}\), and every \(X.\mathrm{rinse}(z)\),
mean cap, safety plateaux, and `Stamp T`. In particular,
\[
\operatorname{scraps}(\eta,r,Q,\operatorname{tubularPrice}(G,L),B)<1,
\quad
Q\operatorname{distPay}(\eta,r,Q,\operatorname{tubularPrice}(G,L),B)<1.
\]
These are fixed-parameter tail estimates; they are not assumed for an arbitrary
small coupling window.

The numerical `Buy` conclusion is obtained separately from `Target.pay_for`.
The target's actual parameters are
\[
\begin{aligned}
&\mathrm{cap}=1,\quad \mathrm{extraSeed}=0,\quad
\mathrm{spendSeed}=C\operatorname{Delay.bill}(G,L,x)^5,\\
&\mathrm{gain}=\beta\mu\operatorname{fiery}(G,x,L)^2,\quad
\mathrm{optionalHit}=\operatorname{betaF}(G,x,L)^{R.\mathrm{rate}},\\
&\mathrm{reserveTree}=R.\delta,\quad
\mathrm{reservePoly}=R.\varepsilon,\quad \mathrm{exponent}=R.\mathrm{exp}.
\end{aligned}
\]
In the source local notation \(M=\operatorname{hatWin}(G,L,\mu/2,1/2,x)\),
\[
M=\frac{\mu}{4}\operatorname{Delay.fineMonitor}(G,L,x)^2,
\qquad 2M\leq\mathrm{gain}.
\]
The other exact fields are
\[
\begin{aligned}
\mathrm{markSeed}&=M,\\
\mathrm{packetRatio}&=\exp(-M/2),\\
\mathrm{rootHit}&=\exp(-M/4)+\operatorname{betaF}(G,x,L)^{R.\mathrm{rate}},\\
\mathrm{q}&=1/2.
\end{aligned}
\]
`Delay.fits` pays the prescribed spend using this half-grant reserve.
The two inequalities
\[
e^{-M/4}\leq\frac{R.\delta}{16\operatorname{ballCost}(B)},\qquad
\operatorname{betaF}(G,x,L)^{R.\mathrm{rate}}
\leq\frac{R.\delta}{16\operatorname{ballCost}(B)}
\]
give
\[
\frac{4\operatorname{ballCost}(B)\mathrm{rootHit}}{R.\delta}\leq\frac12.
\]
This numerical purchase uses the same \(\mu\) that paid the physical packet.

Sources: [Issue.lean — issue](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Issue.lean); [OptionCost.lean — ratesCombine, exponent_fee, pay_for](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/OptionCost.lean); [Buy.lean — quote, quoted](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Buy.lean).

## 10. The complete sector integral supplied to connected summation

`Cash.circulates` performs no new estimate: it destructs the actual
`Invoices.vapors` witness and packages the same numbers and proofs into
`Cash`.

Fix
\[
H:\operatorname{Cash}(W,x,\mu,L,R,o,C,T,I),
\quad X:\operatorname{Coat}(T,F),
\]
with \(X.x=x\), \(X.\mathrm{width}=o.K\), and \(X.\mathrm{manifest}\).
The source `k : Finset ℕ` is the held forced-selection set.
A source molecule \(p\) is a finite set of `Head S`, the disjoint sum of packets
and the full optional alphabet. Its finite warning subset is `blaze p`.
The complete body is
\[
\begin{aligned}
&X.\mathrm{body}(I,R.\mathrm{table},W,o.a,k,R.\mathrm{halo},p,(Y,z))\\
&=\prod_{i\in p}
(X.\mathrm{wrapY}(Y)).\mathrm{vertex}
(I,R.\mathrm{table},W,o.a,k,R.\mathrm{halo},z,i).
\end{aligned}
\]
The four `vertex` cases are:

| Address | Actual factor at the same \((Y,z)\) |
|---|---|
| Packet \(A\) | \((X.\mathrm{wrapY}(Y)).\mathrm{Pack}(I,R.\mathrm{table},k,W,o.a,A,(X.\mathrm{wrapY}(Y)).\mathrm{liftA}(I.\beta,z))\), when the source `Packets.connected` test holds; zero otherwise |
| Forced address \(i\) | \((X.\mathrm{wrapY}(Y)).\mathrm{bag}(I,o.a,(X.\mathrm{wrapY}(Y)).\mathrm{liftA}(I.\beta,z),i)\) |
| Logarithmic address \(i\) | \((X.\mathrm{wrapY}(Y)).\mathrm{raiseAir}(I,o.a,R.\mathrm{table},z,i)\) |
| Warning address \(i\) | \((X.\mathrm{wrapY}(Y)).\mathrm{detect}((X.\mathrm{wrapY}(Y)).\mathrm{liftA}(I.\beta,z),W,o.a,I,k,i)\) |

`H.fair` uses the actual packet bound, \(H.v\) for forced addresses, \(H.w\)
for logarithmic addresses, and \(\operatorname{topStorm}(S.\mathrm{patch})\)
for warnings. `H.text` changes only the warning entry to
\(H.\mathrm{alarms}\operatorname{topStorm}(S.\mathrm{patch})\).
The exact product identity is
\[
\prod_{i\in p}H.\mathrm{text}(i)
=H.\mathrm{alarms}^{(\operatorname{blaze}(p)).\mathrm{card}}
\prod_{i\in p}H.\mathrm{fair}(i).
\]
Every `fair` entry is nonnegative.

The pointwise bound `every` is
\[
|X.\mathrm{body}(I,R.\mathrm{table},W,o.a,k,R.\mathrm{halo},p,(Y,z))|
\leq\prod_{i\in p}H.\mathrm{fair}(i).
\]
The nonzero implication `lease` is
\[
X.\mathrm{body}(I,R.\mathrm{table},W,o.a,k,R.\mathrm{halo},p,(Y,z))\neq0
\Longrightarrow
z\in X.\mathrm{catastrophe}(o.\xi,I.\beta,\operatorname{blaze}(p)).
\]
This holds uniformly for every frozen slice \(Y\); the covariance and catastrophe
event remain the same while the mean and input factors use that \(Y\).

`body_b` supplies measurability using the actual intake, local chart ratio,
and shell access. The constant `fair` majorant on the probability product
measure gives integrability. Combining both pointwise statements with the
indicator of the same catastrophe event gives
\[
\begin{aligned}
&\int_{F.\mathrm{Slice}(G)\times\operatorname{Air}(f,G)}
\left\|X.\mathrm{body}(I,R.\mathrm{table},W,o.a,k,R.\mathrm{halo},p,(Y,z))\right\|\\
&\hspace{35mm}d\bigl((F.\mathrm{order}(G))\mathbin{\mathrm{prod}}X.\mathrm{dice}\bigr)(Y,z)\\
&\leq X.\mathrm{dice.real}
\bigl(X.\mathrm{catastrophe}(o.\xi,I.\beta,\operatorname{blaze}(p))\bigr)
\prod_{i\in p}H.\mathrm{fair}(i)\\
&\leq H.\mathrm{alarms}^{(\operatorname{blaze}(p)).\mathrm{card}}
\prod_{i\in p}H.\mathrm{fair}(i)\\
&=\prod_{i\in p}H.\mathrm{text}(i).
\end{aligned}
\]
The Haar integral of the event bound contributes exactly one. No additional
Gaussian normalization or factorization over individual warnings is used.

This is the physical fixed-sector estimate consumed by connected activity
summation. It permits overlapping supports and shared warning witnesses.
A molecule is a finite set of distinct addresses; repetition of an integrated
molecule in the subsequent Mayer logarithm is a separate combinatorial and
analytic problem. This estimate does not charge a repeated warning address
multiple independent probability factors.

Sources: [Batch.lean — vertex, body, Cash, circulates](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Batch.lean); [Weaving.lean — combined, every, lease, integrated, statements](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Weaving.lean).

## 11. Inspection boundaries and uniformity ledger

The accompanying registry distinguishes definitions/contracts read,
statements and proof bodies directly inspected, and imported analytic contracts
whose bodies are not expanded here. It does not turn a lexical match into
semantic proof verification. Its checker does not invoke Lean.

| Source supplier | What is reconstructed here | What remains imported |
|---|---|---|
| `Poll.shading → orthant → rectangle → shattered` | Gaussian moment-generating function, exact sign count, shared-witness cardinality, full simultaneous bound | Mathlib Gaussian covariance/moment-generating-function and exponential-Markov theorems |
| `Allow.initial/primal/mate → Control.top → shoots` | Exact finite-window covariance, bound actually used by `alarm_bills`, positivity/parameter order | The Green weighted inverse/Schur proofs; upstream row and frame coercivity estimates |
| `Bid.issues → Work.E09.answer` | Fine/noise/coarse budgets, actual flag expenditure, two \(m/4\) losses, grant \(m/2\) | Work E01–E08 analytic/geometric producers; the scalar scale limits used by `bank` |
| `Next.Fluctuations.bare` | Full two-defect loss, normalized delayed error, unhit-row count, exact period-independent tail | `global_chart_cost`, `extend_interior`, `gauge_gaps`, `local_gaps`, and the underlying scale estimates |
| `ready → blowing → shocks` | Plateau margins and simultaneous nonzero-to-catastrophe implication | `strokes`, `pressure_mean`, `marks_here`, and `Work.E05.curvature_lower` |
| `annulus → earns → steam_prices` | Same orientation-averaged grant, annulus cardinal payment, complete normalization, \(C=1+K\) packet bound | `soft_bills`, `letters_N`, `letters_C`, `letters_LD`; chart/condensation suppliers |
| `inherit_bills → dynasty/minorizes → recommends` | All six raw channels, actual forced field, five chain channels, scalar pieces, both path tails, reserve arithmetic, common `farLog/raiseAir` weight | The atom/path-series estimates, `Itinerary.quoted`, `sellers`, and their nonlinear inputs |
| `Target.issue → Invoices.vapors → Cash.circulates → statements` | Common parameter choice, full optional payment, full fixed-sector measure and integrability, exact finite-word integral bound | The separate global optical identity, connected summation, and repeated-polymer Mayer logarithm |

| Quantity or quantifier | Uniformity actually supplied |
|---|---|
| Grant \(\mu>0\) | Chosen after \(L,W\), before patch request and every later expense; valid for all actual fields, choices, trees, and stores satisfying the original tests |
| Delay in \(x\) for the issued target | Chosen before \(c,f,S,T,I,F,X\) and every finite word; may depend on fixed \(P,R,L,W,D,o,C\) |
| Periods | All satisfying `Works`, including \(100(1+\operatorname{radiusB}(x))\leq c.\mathrm{val}\); no bound claimed for excluded small periods |
| Warning set | Every finite set; empty set, overlapping supports, and repeated use of a Gaussian witness are covered |
| Packet | Every finite store, arbitrary size, and every \(l,u\); disconnected stores are included in the pointwise price, with connectivity added by the consumer |
| Frozen field | All \(Y:F.\mathrm{Slice}(G)\), in one Haar integral, with unchanged covariance and actual \(Y\)-dependent mean/factors |
| Coupling | Every actual representation in the intake band; the same \(\beta\) enters normalization, event threshold, and packet gain |
| Scale \(L\), noise threshold \(W\) | Chosen in the source order; no joint-uniform limit as both vary is asserted |
| Repeated polymers | Not covered by the distinct-address probability product; the subsequent `log_hit_tail` supplier must be checked separately |

The mathematical conclusion of this unit is the displayed `Cash.statements`
inequality, with its full source hypotheses and the named imported suppliers.
It is a deeper reproduction of the large-field invoice, not a declaration that
the full October construction has now been independently understood or verified.

Source registry: `large_field_source_registry.json`. The accompanying lexical/hash check passes **71 files, 465 declarations, 71 original-archive comparisons, and 115 supplier references**: 223 definitions/contracts, 209 directly inspected statements/proof bodies, and 33 explicitly unexpanded imported contracts. These counts describe inspection and file identity, not complete analytic proof reproduction.
