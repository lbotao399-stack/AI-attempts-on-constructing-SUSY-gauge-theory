# Nonlinear packet payment in the October construction

Author: OpenAI ChatGPT, GPT-6 Astra Pro, agent `/root/replay_recovery`, under
Li Botao. Research input: PR #114
`42404cfdde804e3fbac854066dbb43e9c1c7cae3`.

All source references below are to
[`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`](https://github.com/yang-mills-group/YM/tree/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission).
`source_inventory.json` records the exact file hashes and declaration lines.
Function names and local letters are those of the cited source. This is a
handwritten reconstruction. The official complete Lean replay remains a
separate acceptance gate.

## 1. Physical normalization and quantifiers

The source uses the full real color space `G.Color`. Its normalization is

\[
\langle v,w\rangle_{\mathbb R}
=-\frac{\operatorname{Re}\operatorname{Tr}
  (G.\operatorname{colorMat}(v)G.\operatorname{colorMat}(w))}
 {G.\operatorname{repDim}},
\qquad
\|G.\operatorname{colorMat}(v)\|_{\mathrm F}^{2}
=G.\operatorname{repDim}\,\|v\|^{2}.
\]

Here the subscript on the matrix norm denotes the Frobenius norm. No color
component is removed. These are `Gauge.trace_color` and `Gauge.colorMat_norm`
in [Colors.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Colors.lean).

`G`, `P`, `D`, and `L` are the source gauge, teller, patch shape, and block side.
They are chosen before the eventual coupling threshold. The source predicate
`Rate G L a w` means exactly

\[
\forall v>a,\quad
\exists\text{ a coupling threshold},\quad
\forall x\text{ above it},\quad
|w(x)|\le\operatorname{betaF}(G,x,L)^v.
\]

That threshold is independent of the finite periods `c`, `f`, which are
quantified afterward. No estimate at the boundary exponent `a` follows from
`Rate` alone. See [Numerics.lean, `Rate`](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Numerics.lean).

`Room P S T x` includes the actual funding data, positive threshold, volume
room `100*(1+radiusB x) ≤ c.val`, the predictor and path reach bound, and both
fine and coarse exponential path guards. `Clean` and `Grafted` are additional
conditions on the actual local `V`, `U`, and displacement. They do not follow
from an abstract stationary cancellation. Their use is explicit below.

## 2. Exact nonlinear squares

In [Remainder.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Remainder.lean),
the existing functions are

\[
\begin{aligned}
\operatorname{flaw}(u)
 &=\frac{G.\operatorname{chord}(u)^2-\|G.\operatorname{curvature}(u)\|^2}{2},\\
\operatorname{bill}(T,x,U,k,V,p)
 &=\operatorname{entryCost}(T,\operatorname{till}(x),U,k,V,p)
   -\operatorname{guide}(T,x,V,p),\\
\operatorname{request}(T,x,k,V,p)
 &=\operatorname{baseStroke}(T,x,k,V,p)
   -\operatorname{guide}(T,x,V,p),\\
\operatorname{reply}(T,x,V,k,u,p)
 &=\operatorname{request}(T,x,k,V,p)
   +\operatorname{straightened}(T,\operatorname{till}(x),V,u,p).
\end{aligned}
\]

For an accepted fine cell `p`, both hypotheses
`toll U p ≤ fiery G x S.patch.L` and the actual `PathData.kept` selector are
required. Then `crown_split` and `splitF` give the exact identity

\[
\begin{aligned}
T.\operatorname{workF}&(\operatorname{till}(x),U,V,
  \operatorname{fiery}(G,x,S.\operatorname{patch}.L),
  \operatorname{temp}(x),p)\\
 &=T.\operatorname{high}.\operatorname{direct}
     \operatorname{flaw}(\operatorname{faceValue}(U,p))
   +\sum_{i:\operatorname{Bool}}
     \frac{\|\operatorname{bill}(T,x,U,k,V,\operatorname{inl}(p,i))\|^2}{2}.
\end{aligned}
\]

There are **two** full vector squares in the Boolean sum. For a coarse bond,
`splitI` gives, without that additional fine-cell selector,

\[
\begin{aligned}
T.\operatorname{workI}&(\operatorname{till}(x),S.\operatorname{prediction}(U,k),
 V,\operatorname{temp}(x),p)\\
 &=S.\operatorname{kernel}.\operatorname{penalty}\,
   \operatorname{flaw}\!\left(V(p)S.\operatorname{prediction}(U,k)(p)^{-1}\right)
   +\frac{\|\operatorname{bill}(T,x,U,k,V,\operatorname{inr}(p))\|^2}{2}.
\end{aligned}
\]

These identities use

\[
\|v-w\|^2=\|v\|^2-2\langle v,w\rangle_{\mathbb R}+\|w\|^2.
\]

The curvature defect is nonnegative because the source proves
`||G.curvature u|| ≤ G.chord u`.

## 3. The actual affine remainder

The source lemma `PatchCap.strokes` supplies nonnegative functions `M` and `E`,
with `Rate -1/2` and `Rate -1` respectively, such that on the actual clean and
grafted stencil

\[
\begin{aligned}
\|\operatorname{entryCost}\|&\le M(x),\\
\|\operatorname{entryCost}
 -\operatorname{baseStroke}-\operatorname{straightened}\|&\le E(x).
\end{aligned}
\]

All arguments are exactly those in the preceding identities. The first
inequality bounds the actual nonlinear row; the second bounds its affine
error. Subtracting the **same** `guide` yields

\[
\|\operatorname{bill}-\operatorname{reply}\|\le E(x).
\]

`Maximum A T x V` and `paysGuide` give

\[
\|\operatorname{guide}\|\le A\operatorname{fiery}(G,x,L),
\qquad
\|\operatorname{bill}\|\le m(x)
 :=M(x)+A\operatorname{fiery}(G,x,L).
\]

The displayed `m` is the existing local name in `soft_bills`.
For the source lemma `ticket_sq`, `v,w` are full color vectors, and `h,r`
are their stated nonnegative upper bounds. Reverse triangle and triangle
inequalities give

\[
\begin{aligned}
\big|\|v\|-\|w\|\big|&\le\|v-w\|\le r,\\
\|w\|&\le\|v\|+r\le h+r,\\
\left|\frac{\|v\|^2}{2}-\frac{\|w\|^2}{2}\right|
 &=\frac{\big|\|v\|-\|w\|\big|(\|v\|+\|w\|)}{2}
 \le\frac{r(2h+r)}2.
\end{aligned}
\]

Consequently the existing source function

\[
Z(x)=\frac{E(x)(2m(x)+E(x))}{2}
\]

pays for each squared residual. The fine row costs `2*Z`; the noise row
costs `Z`. [PatchCap.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/PatchCap.lean)
also supplies `marks_here`, which places the actual fine plaquette and
predictor mismatch inside the curvature window.

The source's positive `J,δ` come from `Work.E05.curvature_lower`:

\[
G.\operatorname{chord}(u)\le\delta
\ \Longrightarrow\ 
\begin{cases}
G.\operatorname{chord}(u)^2-JG.\operatorname{chord}(u)^4
 \le\|G.\operatorname{curvature}(u)\|^2,\\
\dfrac34G.\operatorname{chord}(u)^2
 \le\|G.\operatorname{curvature}(u)\|^2.
\end{cases}
\]

With the existing `a=P.top.clip.direct>0`, `b=P.bind.penalty>0`, its witness is

\[
\begin{aligned}
X(x)&=a\frac J2\left(\frac2{\sqrt a}M(x)\right)^4
      =\frac{8J}{a}M(x)^4,\\
Y(x)&=b\frac J2\left(\frac2{\sqrt b}M(x)\right)^4
      =\frac{8J}{b}M(x)^4,\\
F(x)&=X(x)+Y(x)+2Z(x).
\end{aligned}
\]

The fine-row difference is bounded by `X+2Z`; the noise-row difference by
`Y+Z`. Each is bounded by `F`. The exact refinement proved in
[quantitative_improvements.md](quantitative_improvements.md) replaces these
by `X/9+2Z`, `Y/9+Z`, and the common witness `X/9+Y/9+2Z`.
Both quartic functions have `Rate -2`; `Z` and the common witness have
`Rate -3/2`. The leading quadratic residual has not been divided by 9.

## 4. Every annulus row is paid

[Outer.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Outer.lean)
retains the coarse and defect rows:

| Row family | Source payment | Source power predicate |
|---|---|---|
| Fine plaquette and predictor-noise rows | `soft_bills` above | `Rate -3/2` |
| `N` rows | `letters_N`: `e(x)^2/2` | `Rate -2` |
| Coarse `C` rows | `letters_C`: `(P.below.clip.direct*K/2)*(2*fiery)^4` | `Rate -2` |
| `L` and `D` mismatch rows together | `letters_LD`: `2*M(x)+V(x)` in that lemma's local notation | `Rate -3/2` |

The letters `M,V` in `letters_LD` are its own source-local functions; they
are not the `M` in `strokes`. Precisely, the source uses

\[
\begin{aligned}
t(x)&=\operatorname{fiery}(G,x,L),&d(x)&=A t(x),\\
e(x)&=\operatorname{widen}(\operatorname{till}(x),W(x),\tau),\\
M(x)&=d(x)C W(x)e(x),&V(x)&=d(x)C d(x)e(x).
\end{aligned}
\]

There are two `L` inner products, each costing `M`, and two `D` inner products,
each costing `V/2`; their total is exactly `2M+V`. They use the same actual
`U,V,k`, including the actual predictor. Their color inner products are
bounded without changing the vector space.

In [Annulus.lean, `light_costs`](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Annulus.lean),
the four source functions `E₁,E₂,E₃,E₄` from this table are added:

\[
E(x)=E_1(x)+E_2(x)+E_3(x)+E_4(x)\ge0.
\]

For every physical `Spot`, `-E ≤ light`. The two-sided bound `|light| ≤ E`
for fine and noise spots requires `selected`. At an unselected fine or noise
spot the extracted square is zero and the remaining nonlinear energy is
nonnegative; only the one-sided statement is needed. Claiming a two-sided
bound there would be an error.

For a spot inside `Z.dome (200*X.B)` and outside `Z.dome (2*X.B)`, the same
`Tags.Wide` through radius `300*X.B`, `Controlled` through `304*X.B`, and
`ShellAccess` imply the required clean and grafted stencil. `turn_debit` then
proves **equality** of the actual debit and the light expression. Thus

\[
-E(x)\le X.\operatorname{debit}(u,s,p)
\]

on the entire annulus, for every signed orientation `s`. Threshold equality
is allowed in `splitF`. The actual kept-path selector is proved from `Wide`
and `Room.laneU`; it is not erased by fiat.

## 5. Multiplicity and the same point charge

The source `Stores.shares` counts fine cost records, coarse bond records, and
flag records separately. Coincident locations do not identify these records.
`Census.spots` retains every row type:

\[
\operatorname{spots}(L)
=L.\operatorname{val}^{4}\#\operatorname{PlaqAxes}
 +\#\operatorname{Axis}+\#\operatorname{PlaqAxes}+\#\operatorname{Gain}.
\]

For every store `Z`, including disconnected stores,

\[
\#\operatorname{posted}(Z,d)
\le Z.\operatorname{shares}\,
   \operatorname{ballCost}(d+1)\operatorname{spots}(L).
\]

The source's `d` here is the halo-radius argument. In
[`AssignedPrice.expenses`](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/AssignedPrice.lean),
the `200*X.B` posted set is partitioned into its `2*X.B` core and its set
difference. Summing the previous lower bound over that exact difference gives

\[
\begin{aligned}
&(\operatorname{turnStore}(s,Z)).\operatorname{assessed}
 (T,X.x,\operatorname{pull}(s,0,X.\operatorname{input}(u)),
 S.\operatorname{prediction}(\operatorname{pull}(s,0,X.\operatorname{input}(u)),
 \operatorname{choice}(s,X.k)),\operatorname{pull}(s,0,X.V))\\
&\quad-E(x)\operatorname{ballCost}(200X.B+1)
       \operatorname{spots}(L)Z.\operatorname{shares}
\le X.\operatorname{assigned}(Z,u,s).
\end{aligned}
\]

`PointCharge T x W κ` quantifies over **every** forest, store, and actual
configuration, and requires both `SliceSet` and `Plot` before asserting

\[
\kappa\operatorname{fiery}(G,x,S.\operatorname{patch}.L)^2
  Z.\operatorname{shares}
\le Z.\operatorname{assessed}(T,x,U,S.\operatorname{prediction}(U,k),V).
\]

The same receipt is applied after turning the same forest and tag array.
`turnStore` preserves `shares`. The source orientation average is

\[
\operatorname{averaged}(F)=\frac1{\#\operatorname{Signed}}
\sum_{s:\operatorname{Signed}}F(s).
\]

Hence averaging energies introduces **no** extra orientation factor and
does not replace them by averaged densities. `Tags.Wide.bought` and
`AssignedPrice.earns` give, using that lemma's existing `E`,

\[
\bigl(\kappa X.t^2-E(x)\bigr)Z.\operatorname{shares}
\le X.\operatorname{quoteNear}(Z,u),
\quad
E(x)=Y(x)\operatorname{ballCost}(200\operatorname{radiusB}(x)+1)
       \operatorname{spots}(L).
\]

Here `Y` is the annulus witness in `earns`; `E` is nonnegative with
`Rate -3/2`. The same inequality follows with the smaller annulus witness
when the refinement is propagated, since every downstream use is monotone.

The actual producer is
[`Oriented.points_grant`](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/SECTOR_MEASURE/Oriented.lean):
first a lower block side is chosen; for each permitted fixed `L`, sufficiently
large `W` supplies one positive `κ`; afterward sufficiently large `x` supplies
the charge uniformly in `c,f,S,T` with the stated room and funding data.
It invokes `Next.Fluctuations.grants`, which is
`Integrated.pressure_grants Next.Fluctuations.bare P`. The last argument is
the actual unaffected-defect producer; it has not been assumed away.

## 6. Full packet and normalization

The packet in [Revenue.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Revenue.lean)
is zero if `existSeeds A 300` fails. Otherwise it is the following complete
product from [Steam.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Steam.lean):

\[
\begin{aligned}
X.\operatorname{steam}(R,\text{Ñ},l,W,a,A,u)
={}&\exp\bigl(X.\operatorname{steamLog}(R,\text{Ñ},a,A,u)\bigr)\\
&\times\operatorname{Contract.order}
 (R,l,\operatorname{vias}(S,A,300X.B),X.\operatorname{input}(u))\\
&\times\operatorname{tickets}(A,300X.B,X.\operatorname{input}(u),X.k)\\
&\times\operatorname{profiles}(A,X.\chi,300X.B,X.x,W,
 X.\operatorname{input}(u),X.k,X.V)\\
&\times X.\operatorname{enforce}
 (a,u,X.\operatorname{plaza}(A.\operatorname{dome}(304X.B))).
\end{aligned}
\]

The displayed chart argument is the source's `Ñ`; it is a fixed `ChartRatio`
with `LocalRatio Ñ`. The input finite set `l`, predictor tags, profiles,
contract, and complete guard product are all present. The logarithm is

\[
\begin{aligned}
X.\operatorname{steamLog}
={}&-R.\operatorname{beta}\cdot 
   (X.\operatorname{quoteNear}(A,u)+X.\operatorname{far\_bills}(A))\\
&+\sum_{i\in\operatorname{visit}(A,200X.B)}X.\operatorname{condensation}(i)\\
&+\sum_{j\in X.\operatorname{plaza}(A.\operatorname{dome}(304X.B))}
 X.\operatorname{gentry}(\text{Ñ},a,u,j)\\
&-\#X.\operatorname{pens}(A)\log\operatorname{measure\_g}(\text{Ñ},R.\operatorname{beta}),\\
\operatorname{measure\_g}(\text{Ñ},\beta)
={}&\text{Ñ}.\operatorname{scale}
 \left(\frac{\sqrt{2\pi}}{\sqrt\beta}\right)^{\#G.\operatorname{ColorIndex}}.
\end{aligned}
\]

`far_bills` is nonnegative. The tag normalization remains exact:

\[
S.\operatorname{likelihood}(U,k)
=\frac1{\#S.\operatorname{Choices}}
  \left(\prod_i\operatorname{siteMass}(U,k,i)\right)
  \left(\prod_b\operatorname{pinMass}(U,k,b)\right).
\]

Thus tag cardinalities are charged once on the packet's physical footprint.
The contract, profiles, and guard product lie between zero and one. The
ticket product has its own exponential upper bound, giving

\[
|X.\operatorname{steam}|
\le\exp\left(X.\operatorname{steamLog}
 +\operatorname{tollFee}(D,300X.B)A.\operatorname{shares}\right).
\]

`Steam.scaled` retains the Gaussian chart normalization exactly before
bounding it:

\[
-\log\operatorname{measure\_g}(\text{Ñ},\beta)
=-\log\text{Ñ}.\operatorname{scale}
 -\#G.\operatorname{ColorIndex}\log\sqrt{2\pi}
 +\frac{\#G.\operatorname{ColorIndex}}2\log\beta.
\]

For `0<β≤2*betaF`, this costs a fixed constant times `Delay.bill`.
Every condensation, chart, and free-frozen-coordinate sum is charged only on
its actual halo. `Census.width_bound` provides the explicit witnesses

\[
\operatorname{ballCost}(d\operatorname{radiusB}(x)+e)
\le(2d+2e+1)^4\operatorname{Delay.bill}(G,L,x)^4.
\]

The scalar constants used here are

| Halo | Constant |
|---|---:|
| Annulus: `200*radiusB+1` | `403^4 = 26376683281` |
| Fine tag: `300*radiusB+1` | `603^4 = 132211504881` |
| Predictor tag: `300*radiusB+2` | `605^4 = 133974300625` |
| Condensation sweep: `200*radiusB+2` | `405^4 = 26904200625` |
| Chart sweep: `304*radiusB+2` | `613^4 = 141202341361` |
| Free-coordinate sweep: `10*radiusB+2` | `25^4 = 390625` |

The verifier checks these integer powers. The chart term is a fourth-power
footprint times a first-power normalization bill; this is the source of the
fifth power. `Revenue.upkeep` proves

\[
X.\operatorname{steamLog}
+\operatorname{tollFee}(D,300X.B)A.\operatorname{shares}
\le-R.\operatorname{beta}\cdot X.\operatorname{quoteNear}(A,u)
+K\operatorname{Delay.bill}(G,L,x)^5 A.\operatorname{shares}.
\]

## 7. Packet suppression and all hypotheses

`Revenue.steam_prices` uses `w(x)=2a*fiery(G,x,L)`. On a nonzero packet,
the actual profile factors supply `Wide`, the guard product supplies
`Controlled`, and `γ*k≤a` supplies the `ShellAccess` radius budget. If the
packet vanishes, the bound follows directly from nonnegativity of its right
side. No nonvanishing factor is postulated.

`Intake.window` gives

\[
\frac{\operatorname{betaF}(G,x,L)}2
\le R.\operatorname{beta}\le2\operatorname{betaF}(G,x,L).
\]

Since the preceding `E` has `Rate -3/2`, the product
`2*betaF*E` has `Rate -1/2`; it is eventually at most `1`, and
`1≤Delay.bill^5`. Therefore

\[
\begin{aligned}
|X.\operatorname{Pack}|&\le
\exp\left[
 \left((K+1)\operatorname{Delay.bill}(G,L,x)^5
       -R.\operatorname{beta}\,\mu X.t^2\right)
 A.\operatorname{shares}\right].
\end{aligned}
\]

This is exactly the source theorem, with its existential constant `C=1+K`.
The theorem is uniform over the periods only **after** all these fixed data
and conditions have been supplied:

| Input | Required source condition |
|---|---|
| Fixed patch and kernel | `D.Branches P.bind G`, `S.patch=D`, `S.patch.L=L` |
| Chart ratio | `LocalRatio Ñ` |
| Positive budgets | `a>0`, `A>0`, `W>0` |
| Two actual stationary packets | `Rotator P L η r Q Y X` and the same predicate for `X.blank` |
| Width and shell chart | `X.width=k`, `ShellAccess S G X.x W k γ`, `γ*k≤a` |
| Energy credit | The same `PointCharge T X.x W μ` |
| Complete maximum estimate | `∀ V, Maximum A T X.x V` |
| Incoming representation | `Intake P T X.x R`, including funding, physical path matching, complete lawful bounds, support exponent, sizes, and coupling window |
| Quantification | Every store `A`, finite set `l`, and full displacement `u` |

`Rotator` itself retains `Torch`, `Allow`, `Control.Price`, `Y>0`, `Room`,
the `distPay` cap, and positive definiteness of the actual `X.relating`.
Both copies are needed in `postedBase`; a single stationary witness does
not replace them.

For positive `μ`, the new explicit scalar threshold in
[quantitative_improvements.md](quantitative_improvements.md) yields

\[
|X.\operatorname{Pack}|
\le\exp\!\left[-\frac12R.\operatorname{beta}\,\mu X.t^2
 A.\operatorname{shares}\right]
\le\exp\!\left[-\frac\mu4
 e^{2(\log\log\operatorname{betaF}(G,x,L))^2}
 A.\operatorname{shares}\right].
\]

## 8. Remaining analytic imports

The reconstruction expands the nonlinear square, every annulus row, physical
multiplicity, same-charge average, and complete packet normalization. The
following are still imported analytic producers, not re-proved here:

| Producer | Imported content |
|---|---|
| `Work.E05.curvature_lower` | Gauge-dependent local quartic curvature control |
| `PatchCap.layered`, `Accuracy.within`, `PatchCap.strokes` | Actual local flattening, affine accuracy, and true predictor chart |
| `PatchCap.marks_here` | Actual tagged plaquette and predictor mismatch enter the same small chart |
| `Next.Fluctuations.interior_cost`, `Bare.bare` | Full unaffected `L,D` defects and their delayed payment |
| `Integrated.pressure_grants`, `Oriented.points_grant` | Positive common point charge from the complete energy-service chain |
| `Coat.charges`, `Coat.energized`, `Shutter.shoots` | Construction of the two actual `Rotator` inputs |
| `Steam.scaled`, `Peak.germ_charge`, `Coat.postedBase` | Chart and stationary normalization estimates used by upkeep |

The following question is a genuinely separate analytic target: derive the
uniform positive lower bound behind `Coat.energized` for the complete
`X.relating`, retaining its physical boundary and source data. Neither the
factor-of-nine refinement nor the scalar absorption theorem answers it.
The sibling continuation independently reconstructs next-activity assembly.
The joint catastrophe/packet integral remains a separate analytic input with
all hypotheses retained from the preceding PR #114 audit. Its complete source
coefficient majorants do not supply new field derivatives; the deeper
physical field-derivative suppliers are still imported in that assembly.
