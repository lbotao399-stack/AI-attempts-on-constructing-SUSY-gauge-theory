# Correlated large-field warnings and the physical closure suppliers

Task: `october-pure-reproduction`, [Issue 112](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112). Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `closure_audit`, 25 November 2026. Immediate project input: PR 113 at `b2ba9e673f985dfd852b977a58725540593ff1a6`; the original task's main input is `682f6360f0271a86f725d44f710d76970e974520`. Pure Wilson Yang–Mills only; no scientific score change.

Source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, `submissions/openai-20261028/submission/`, identical inspected files in the original archive `OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

**Reconstructed calculation:** the full Gaussian moment bound, the combinatorial treatment of overlapping warning neighborhoods, and the physical threshold substitution in `Coat.alarm_bills`. This reconstructs a previously imported analytic part of `Target.Invoices.vapors`. It neither assumes independence of warnings nor removes a field or warning species.

**Source audit:** actual intake, stationary, packet, logarithmic and scheduling suppliers are identified separately below. Their full transitive analytic proofs have not all been reconstructed here. This document is not a fresh compiler or Comparator verification.

## 1. Which physical object is being bounded

The source fixes one `X : Coat T F`, with one coarse configuration, one forest, one tag assignment and one sector geometry. Its Gaussian variable is the complete `Air f G = EuclideanSpace ℝ (Tubular f G)`. The source's literal objects are

\[
\begin{aligned}
X.\mathrm{relating}
 &=X.\mathrm{shutter.frameMean}(X.\mathrm{plate}),\\
X.\mathrm{dice}
 &=\operatorname{multivariateGaussian}(0,X.\mathrm{relating}),\\
X.\mathrm{liftA}(\beta,z)
 &=X.\mu+\mathrm{gStep}(\beta)\,X.\mathrm{atmos}(z),\\
\mathrm{gStep}(\beta)&=(\sqrt\beta)^{-1}.
\end{aligned}
\]

`X.relating` is the actual covariance used by this sector representation. In `Window.frameMean` it is the symmetric average of the two specified window-inverse matrices. No claim here replaces it by the full inverse of `X.plate`: `Window.Allow.drift` separately controls that difference. `X.dice` is a normalized probability measure. [`Shutter.lean`, `PressureC.lean`, `Peak.lean`][shutter]

`WarningAt c f` retains all six source categories:

\[
\mathrm{Cell}(f)\ \oplus\ \mathrm{Bond}(c)\ \oplus\
\mathrm{Bond}(c)\ \oplus\ \mathrm{Site}(c)\ \oplus\
\mathrm{Site}(f)\ \oplus\ \mathrm{Bond}(f).
\]

They represent fine-face masks, noise masks, bond tags, site tags, inherited fine flags and the final field-cone complement. The first five appear in `Panic`; the last is `aura`. Their complete combined factor is `detect`. For every address and configuration,

\[
|X.\mathrm{detect}(u,W,a,R,l,i)|
\leq \mathrm{topStorm}(S.\mathrm{patch}),
\]

where the source defines

\[
\mathrm{topStorm}(D)
 =1+|D.\mathrm{FrameTag}|+|D.\mathrm{Points}|.
\]

This amplitude bound is `fires_at`. It is distinct from the probability estimate. [`Alert.lean`][alert]

For an address set `v`, the event `X.catastrophe ξ β v` says that **every** warning in `v` has a large Gaussian coordinate within the prescribed radius:

\[
\forall i\in v,\quad
\exists j:\mathrm{Tubular}(f,G),\quad
\mathrm{separation}(\mathrm{shouting}(S,i),\mathrm{along}(S,j))
 \leq2X.B,
\qquad
\xi X.t\,\mathrm{gStep}(\beta)^{-1}\leq |z(j)|.
\]

Several warnings may select the same coordinate. The next two sections retain this possibility. [`ResponsePrice.lean`][response]

## 2. The joint Gaussian bound

In `Poll.rectangle`, `A` is a positive semidefinite covariance, `X` is a finite set of its coordinate indices, and `M` is an upper quadratic-form constant:

\[
\langle v,Av\rangle\leq M\langle v,v\rangle
\quad\text{for every }v.
\]

The centered Gaussian identity used in `Poll.shading` is

\[
\int \exp\bigl(s\langle v,z\rangle\bigr)
\,d\operatorname{sweep}(A)(z)
=\exp\left(\frac{s^2}{2}\langle v,Av\rangle\right).
\]

Here `sweep A` is exactly `multivariateGaussian 0 A`. Positive semidefiniteness permits degenerate covariance; diagonal covariance or independence is not required. The source obtains this identity from the Gaussian law of the continuous linear functional and its covariance. [`Many.lean`, `shading`][many]

For each sign assignment `u : X → Bool`, the source vector `sound X u` has the chosen sign on `X` and is zero outside `X`; therefore

\[
\langle\mathrm{sound}(X,u),\mathrm{sound}(X,u)\rangle=|X|.
\]

On the corresponding orthant event, the tested linear functional is at least `t|X|`. For every `s ≥ 0`, exponential Markov gives

\[
\begin{aligned}
&\operatorname{sweep}(A)
 \{z:\forall i\in X,\ t\leq\mathrm{sound}(X,u)(i)z(i)\}\\
&\leq
 e^{-st|X|}
 \int e^{s\langle\mathrm{sound}(X,u),z\rangle}
 \ d\operatorname{sweep}(A)(z)\\
&\leq
 \exp\left[\left(-st+\frac{Ms^2}{2}\right)|X|\right].
\end{aligned}
\]

The absolute-value event is contained in the union of its `2^{|X|}` sign events. Thus the exact source inequality is

\[
\boxed{
\operatorname{sweep}(A)
 \{z:\forall i\in X,\ t\leq|z(i)|\}
\leq 2^{|X|}
 \exp\left[\left(-st+\frac{Ms^2}{2}\right)|X|\right].
}
\]

For `X = ∅`, both the event probability and the right-hand side equal `1`. No independence hypothesis was introduced. [`Many.lean`, `orthant`, `rectangle`][many]

## 3. Pay for overlapping neighborhoods exactly

`Census p g` means that, for every set of coarse sites, the number of coordinate indices whose assigned site lies there is bounded by `p` times its cardinality. `Census m o` gives the corresponding bound for warning addresses. The four-dimensional ball bound is

\[
\mathrm{ballCost}(D)=(2D+1)^4.
\]

Consequently each warning has at most `ballCost(D) p` possible nearby coordinate witnesses, and each coordinate is near at most `ballCost(D) m` warnings. These statements hold on a periodic torus, including a ball that wraps around it. [`Census.lean`, `FieldCount.count_near`, `Animals.lean`][census]

The source's `F` chooses one coordinate witness for each member of `X`. Its set of distinct chosen coordinates is the source's `U F`. Direct counting gives

\[
|U(F)|\leq|X|,
\qquad
|X|\leq|U(F)|\,\mathrm{ballCost}(D)m.
\]

The second inequality follows by covering `X` with the warning-neighborhoods of the coordinates in `U F`; overlaps only decrease the union cardinality. The number of possible choices `F` is bounded by

\[
\prod_{i\in X}|\mathrm{withinH}(g,o(i),D)|
\leq\bigl(\mathrm{ballCost}(D)p\bigr)^{|X|}.
\]

Let the source's `H ≥ 0` satisfy

\[
\frac M2+H\,\mathrm{ballCost}(D)m\leq t.
\]

Apply Section 2 at `s = 1` to `U F`. The precise exponent calculation is

\[
\begin{aligned}
&\left(-t+\frac M2\right)|U(F)|+H|X|\\
&=-|U(F)|
 \left(t-\frac M2-H\,\mathrm{ballCost}(D)m\right)\\
&\quad-H\left(|U(F)|\,\mathrm{ballCost}(D)m-|X|\right)
\leq0.
\end{aligned}
\]

Since `|U(F)| ≤ |X|`, the sign factor is bounded by `2^{|X|}`. Summing over all witness choices gives

\[
\boxed{
\operatorname{sweep}(A)
 \bigl(\mathrm{Crash}(o,g,t,X,D)\bigr)
\leq
\left[2\,\mathrm{ballCost}(D)p\,e^{-H}\right]^{|X|}.
}
\]

This is `Poll.shattered`, including every multiplicity and the empty set. The power counts distinct warning addresses, even when their coordinate witnesses coincide. A product of separately estimated warning probabilities would not justify this bound. [`Crash.lean`, `count_for`, `shattered`][crash]

## 4. The physical covariance supplies the Gaussian hypothesis

`Rotator P L η r Q Y X` includes the same actual `X.plate` weighted matrix bound and its coercive lower bound in `scale : Allow ...`, together with `fullC : PosDef X.relating`.

The source's `Allow.mate` supplies a weighted row-and-column bound for `X.relating` with constant

\[
M=\mathrm{payE}(\eta,r,Q,\mathrm{tubularPrice}(G,L)).
\]

`Control.top` applies the Schur quadratic-form inequality to these two bounds. Thus

\[
\langle v,X.\mathrm{relating}\,v\rangle
\leq M\langle v,v\rangle.
\]

For completeness, `payE` is the source expression

\[
\begin{aligned}
\mathrm{dim}(r,Q)&=\min\left(1,\frac{r}{2Q}\right),\\
\mathrm{band}(\eta,r,Q)&=\eta\,\mathrm{dim}(r,Q),\\
\mathrm{retain}(\eta,r,Q)&=\frac13\mathrm{band}(\eta,r,Q),\\
\mathrm{payInv}(r)&=\min(1,r/2)^{-1},\\
\mathrm{price0}(\eta)&=
\sum_{n=0}^{\infty}(2n+1)^4e^{-\eta n},\\
\mathrm{payE}(\eta,r,Q,m)&=
\mathrm{price0}\bigl(\mathrm{band}(\eta,r,Q)
-2\mathrm{retain}(\eta,r,Q)\bigr)
\,m\,\mathrm{payInv}(r).
\end{aligned}
\]

The argument of `price0` is positive by `Allow.weather`, so `Census.summons` establishes its summability. `M` depends on the fixed group, block length and previously chosen matrix parameters, not the torus volume. The actual `Rotator` supplier is `shoots`; it uses `Coat.charges`, `Coat.energized`, and the exponentially small covariance-window error. Their deeper stationary/coercivity proofs are imported here. [`Resolvent.lean`, `PressureC.lean`, `Control.lean`, `Shutter.lean`][resolvent]

## 5. Substitute the actual coupling and threshold

Use exactly the local names of `Coat.alarm_bills`:

\[
\begin{aligned}
p(x)&=\mathrm{Delay.fineMonitor}(G,L,x)
 =\exp\left[\log^2\log\bigl(\mathrm{betaF}(G,x,L)\bigr)\right],\\
H(x)&=p(x)^{1/2},\qquad
B(x)=\mathrm{radiusB}(x)=\lceil\log^2x\rceil,\\
\varepsilon&=\xi/4,\\
u&=\mathrm{tubularPrice}(G,L)
 =(L.\mathrm{val})^4|\mathrm{Axis}|\,|G.\mathrm{ColorIndex}|,\\
W&=\mathrm{warning\_count}(L)\\
 &=(L.\mathrm{val})^4|\mathrm{PlaqAxes}|
 +\bigl(|\mathrm{Axis}|+(|\mathrm{Axis}|+(1+(L.\mathrm{val})^4))\bigr)
 +(L.\mathrm{val})^4|\mathrm{Axis}|,\\
M&=\mathrm{payE}(\eta,r,Q,u),\\
V(x)&=\mathrm{ballCost}(2B(x))=(4B(x)+1)^4,\\
E(x)&=2V(x)u\exp\bigl(-\varepsilon H(x)\bigr).
\end{aligned}
\]

`W` in this proof is the warning occupancy, not the unrelated blocking-penalty parameter called `W` in `Target.issue`. `p(x)` here is the fine monitor, not the coordinate multiplicity `p` of Section 3. These are literal local identifiers in different source declarations.

The source defines `Axis = Fin 4` and `PlaqAxes = {(i,j) : i < j}`. Their cardinalities are `4` and `6`, so the complete multiplicities are

\[
u=4(L.\mathrm{val})^4|G.\mathrm{ColorIndex}|,
\qquad W=11(L.\mathrm{val})^4+9.
\]

These equalities count all six warning categories; there is no division by the number of sites. [`Space/Index.lean`, `Lattice/Faces.lean`][indices]

The admitted actual coupling has the lower band bound

\[
R.\beta\geq\frac12\,\mathrm{betaF}(G,x,L)>0.
\]

Since

\[
X.t=\frac{p(x)}{\sqrt{\mathrm{betaF}(G,x,L)}},
\]

`Coat.charge_area` gives the deliberately weaker but sufficient estimate

\[
X.t\,\mathrm{gStep}(R.\beta)^{-1}
=p(x)\sqrt{\frac{R.\beta}{\mathrm{betaF}(G,x,L)}}
\geq\frac{p(x)}2.
\]

The actual warning threshold is therefore at least `ξp(x)/2`.

`Census.width_bound` and `Delay.monitor_pays` supply, beyond one fixed threshold in `x`,

\[
V(x)W\leq H(x),
\qquad
\frac{|M|}{\varepsilon}\leq p(x).
\]

The first can use the explicit choice `A = 5^4 = 625` from `width_bound G L 2 0`, because

\[
V(x)=(4B(x)+1)^4
\leq625\,\mathrm{Delay.bill}(G,L,x)^4.
\]

The source does not need this numerical substitution; its existential `A` is the same explicit value from that proof. The second bound implies `M/2 ≤ εp(x)`; the source leaves this extra factor of two unused. Also,

\[
\varepsilon H(x)V(x)W
\leq\varepsilon H(x)^2
=\varepsilon p(x).
\]

Together,

\[
\frac M2+\varepsilon H(x)V(x)W
\leq2\varepsilon p(x)
=\frac{\xi p(x)}2
\leq\xi X.t\,\mathrm{gStep}(R.\beta)^{-1}.
\]

Section 3 applies with coordinate occupancy `u`, warning occupancy `W`, radius `2X.B`, and exponent parameter `εH(x)`. It yields, for every finite warning set,

\[
\boxed{
X.\mathrm{dice.real}
 \bigl(X.\mathrm{catastrophe}(\xi,R.\beta,v)\bigr)
\leq
\left[
2(4\mathrm{radiusB}(x)+1)^4\,
\mathrm{tubularPrice}(G,L)
\exp\left(-\frac\xi4\,
\mathrm{Delay.fineMonitor}(G,L,x)^{1/2}\right)
\right]^{|v|}.
}
\]

The quantifier is one eventual threshold followed by **all** periods, fine/coarse lattice sizes, sectors satisfying the stated `Rotator` and `Intake` hypotheses, admitted couplings, and finite warning sets. [`ResponsePrice.lean`, `alarm_bills`][response]

That threshold depends on the fixed group, block length, matrix parameters and positive `ξ` (and the exponent requested for a `Rate` bound), while the physical use also requires the same `Stamp`, sector `manifest`, `Room` and previously purchased grant parameters; the statement does not cover arbitrary unadmitted sectors or arbitrary schedules.

Substituting all elementary definitions into the single-warning price gives the exact formula

\[
\boxed{
\begin{aligned}
E(x)={}&8(L.\mathrm{val})^4|G.\mathrm{ColorIndex}|
\left(4\lceil\log^2x\rceil+1\right)^4\\
&\times\exp\!\left[
-\frac\xi4\exp\!\left(
\frac12\log^2\log\bigl(x+G.\mathrm{slopeConstant}\log(L.\mathrm{val})\bigr)
\right)\right].
\end{aligned}
}
\]

The formula is used in the purchased regime where the fine hatted coupling is greater than one. [`Pressure/Seeds.lean`][seeds]

### Exact meaning of the eventual smallness

The source defines, without a hidden constant,

\[
\mathrm{Rate}(G,L,k,E)
\iff
\forall r>k,\ \exists x_0,\ \forall x\geq x_0,
\quad |E(x)|\leq\mathrm{betaF}(G,x,L)^r.
\]

`alarm_bills` proves this property for every fixed real `k`. Its displayed formula for `E` is independent of `k`; the threshold can depend on the exponent requested. It does not give one finite threshold that works for every exponent simultaneously. The proof combines `Rate.monitor_cutoff` with `Census.width_rate`. [`Numerics.lean`][numerics]

The growth fact in `Delay.monitor_pays` can itself be seen directly. In its own source notation, after `v = log(betaF)` and `w = log v`, the bound `bill ≤ 7v²` reduces the requested inequality to

\[
D\,\mathrm{bill}^{d}
\leq C e^{2dw}
\leq e^{C+2dw}
\leq e^{ew^2}
=\mathrm{fineMonitor}^{e},
\]

where `C = D7^d`, `D ≥ 0`, `e > 0`, `w ≥ 1`, and `w ≥ (C+2d)/e`. The last inequality follows from

\[
ew^2\geq(C+2d)w\geq C+2dw.
\]

These explicit conditions are chosen after fixed `L` and before the volume variables. [`Delay.lean`, `monitor_pays`][delay]

## 6. Why a nonzero physical warning lies in that event

The probabilistic estimate is useful only if the actual warning product is supported on the event. `Target.issue` proves that implication using the same `Coat`, the same `Intake`, and the same `Stamp`.

For an address in `Panic`, `Guards.blowing` proves that `watch` makes its `mayor` factor zero. Mandatory addresses already have zero `mayor` by definition. For the others, `Coat.ready` supplies the following exact plateau properties at every relevant site:

\[
\begin{aligned}
\mathrm{Tags.siteMass}(U,X.k,i)&=1,\\
\mathrm{toll}(U,p)&<X.t/4,\\
\mathrm{Tags.pinMass}(U,X.k,(i,j))&=1,\\
\mathrm{wire}(S.\mathrm{prediction}(U,X.k),X.V,(i,j))&<WX.t.
\end{aligned}
\]

These give all five `rawStorm` factors the value `1`; the inherited-flag factor uses the actual input temperature equality in `Intake.received`. Thus `rawStorm − 1 = 0`. The larger `2X.B` watch neighborhood contains the `X.B` neighborhoods used for these plateaus; `watch_turn` proves the containment using the triangle inequality. [`Guards.lean`, `Peak.lean`][guards]

For the remaining `aura` address, `watch_bonds` gives

\[
\|X.\mathrm{liftA}(\beta,z)(i)\|
\leq\left(o.\mathrm{cap}+|G.\mathrm{ColorIndex}|\xi\right)X.t
\leq(o.\mathrm{cap}+1)X.t
\leq o.aX.t.
\]

The last two inequalities are the actual `GrantBodies.safety` fields. `premiere` therefore gives `cone = 1`, hence `aura = 0`. Contraposition for each address followed by `Coat.shocks` yields

\[
\bigl(\forall i\in v,
X.\mathrm{detect}(X.\mathrm{liftA}(R.\beta,z),W,o.a,R,l,i)\ne0\bigr)
\Longrightarrow
z\in X.\mathrm{catastrophe}(o.\xi,R.\beta,v).
\]

This is not an inference from the warning amplitude bound. It uses the stationary geometry and the exact mask plateau identities. The deeper producers of `Coat.ready`, namely `pressure_mean`, `marks_here`, and `strokes`, remain imported physical estimates in this note. [`Issue.lean`, final proof block][issue]

## 7. The complete molecule integral uses one event

In `Cash.statements`, a molecule `p` contains packet, inherited forced, logarithmic and warning letters. The source's `blaze p` is its full set of warning addresses. `Cash.every` bounds the whole integrand by `∏ fair`, while `Cash.lease` places its nonzero support inside the single joint catastrophe event. Consequently

\[
\begin{aligned}
&\int_{F.\mathrm{Slice}(G)\times\mathrm{Air}(f,G)}
\left|X.\mathrm{body}(I,R.\mathrm{table},W,o.a,k,R.\mathrm{halo},p,(Y,z))\right|
\,d\bigl((F.\mathrm{order}(G))\times X.\mathrm{dice}\bigr)(Y,z)\\
&\leq X.\mathrm{dice.real}
\bigl(X.\mathrm{catastrophe}(o.\xi,I.\beta,\mathrm{blaze}(p))\bigr)
\prod_{i\in p}H.\mathrm{fair}(i)\\
&\leq H.\mathrm{alarms}^{|\mathrm{blaze}(p)|}
\prod_{i\in p}H.\mathrm{fair}(i)
=\prod_{i\in p}H.\mathrm{text}(i).
\end{aligned}
\]

`F.order G` is a probability measure, so its integral of the constant majorant is unchanged. Measurability, integrability and the indicator-set step are explicit in `Weaving.lean`. Each warning contributes its amplitude `topStorm` and its share of the **joint** probability price. The product of final prices is obtained after this joint integration; it is not a factorization of the measure into independent warnings. [`Weaving.lean`][weaving]

## 8. Audit of the rest of `Target.issue.vapors`

`Target.issue` supplies three distinct analytic types of expenditure and combines them only after their physical identities are fixed.

| Part of `Invoices.vapors` | Actual source supplier | Status in this note |
|---|---|---|
| Inherited forced letters, `bag` | `Quotation.recommends`, using `Raw.inherit_bills` | Source interface and proof assembly inspected; deeper inherited-support bounds imported |
| Both `farLog` and `raiseAir` | The same `Quotation.recommends`, using `dynasty`, `minorizes` and `Raw.mayer_abs` | Their factor of `2` and common address majorant inspected; nonlinear remainder producers imported |
| Packet factors `Pack` | `Revenue.steam_prices` | Source assembly inspected; uses actual `PointCharge`, `Maximum`, `ShellAccess`, `Intake` and energy grants |
| Joint warning probability and support implication | `alarm_bills`, `ready`, `blowing`, `shocks` | Gaussian/counting/threshold calculation reconstructed above; stationary plateau producer explicitly imported |
| Weighted optional-letter sum | `OptionCost.exponent_fee`, `ratesCombine` | Exact arithmetic and quantifier order inspected |
| Actual `Cash` | `Cash.circulates` | Reuses the same `Invoices` witness, with no extra estimate assumption |

The packet estimate retains its actual energy payment:

\[
|X.\mathrm{Pack}(R,\text{Ñ},l,W,a,A,u)|
\leq\mathrm{Packets.income}
\left(1,\ C\,\mathrm{Delay.bill}(G,L,x)^5,
 R.\beta\,\mu X.t^2,\ A.\mathrm{shares}\right)
=\exp\!\left[
\left(C\,\mathrm{Delay.bill}(G,L,x)^5-R.\beta\,\mu X.t^2\right)
 A.\mathrm{shares}\right].
\]

The `income` expression is the exact source function; `Ñ` is its existing chart-ratio argument. `steam_prices` derives this bound before integration, including chart/Haar and tag expenses. It requires the joint `PointCharge` obtained from the same `P,T`. No part of the warning proof replaces that energy grant. [`Revenue.lean`][revenue]

The relative support exponent used by the optional inventory is exactly

\[
R.\mathrm{relative}=R.\mathrm{exp}+2R.\varepsilon+R.\delta.
\]

For the warning support, `exponent_fee` takes the displayed `E(x)` and gives the total site price

\[
\mathrm{ballCost}\bigl((R.\mathrm{halo}+1)B(x)\bigr)
\,\mathrm{warning\_count}(L)
\left(\mathrm{topStorm}(D)E(x)
e^{R.\mathrm{relative}\,\mathrm{ballCost}(R.\mathrm{halo}+1)}\right).
\]

All support and address multiplicities are paid before a connected-cluster estimate is applied. For the local source exponent `s` chosen with

\[
-\frac12<s<R.\mathrm{rate}<0,
\]

`recommends` is called with both its logarithmic target and its inherited forced target equal to `s`. The complete optional sum is therefore bounded by

\[
\mathrm{betaF}(G,x,L)^s+
\mathrm{betaF}(G,x,L)^s+T(x),
\]

where `T` is exactly the support-priced warning expression above. `Rate.add`, `Rate.power`, and `Rate(G,L,s,T)` imply that this sum is eventually at most

\[
\mathrm{betaF}(G,x,L)^{R.\mathrm{rate}}
=R.\mathrm{goal}(L,x).
\]

The strict reserve `s < R.rate` is essential. The source's `Rate 0` predicate alone would not imply decay, and a bound at exponent `s` does not allow payment at that same exponent without reserve. [`Issue.lean`, `OptionCost.lean`, `Numerics.lean`][option]

## 9. Where the physical `Ready` comes from

The abstract repeated-address Mayer theorem takes a `Ready` hypothesis. In the physical chain this is supplied, not left as a new assumption at the final application.

1. `Threshold.goods` and `Threshold.gross` derive the small/large molecule hit bounds from `Cash.charged`. They preserve the original `ThinP` and `ThickP` labels and their complete `unionP` supports.
2. `Target.certify` proves the necessary numerical bounds using the strict negative `Q.rate` and the source's `Rate` calculus. The literal merge-scale definition is `Q.mergeScale = 20 * Q.overture`.
3. `Cash.anew` combines these two parts into `Cash.Renewed` for **every actual `Cash`** at the purchased coupling threshold.
4. `Target.quotesTogether` obtains that same `Cash` from `Target.issue` through `circulates` and applies `anew`.

The exact `Renewed` fields include

\[
\begin{aligned}
&\mathrm{Ready}\bigl(H.\mathrm{smallAt},\mathrm{radiusB}(\alpha),
 H.\mathrm{thinPay}(j),a+\delta',Q.\mathrm{overture}(L,\mu,\alpha,j),
 \delta,1/2\bigr),\\
&\mathrm{Ac.Hit}\bigl(H.\mathrm{largeAt},\mathrm{radiusB}(\alpha),
 H.\mathrm{broadPay}(j),a+\delta',Q.\mathrm{quantum}(L,\mu,\alpha,0,j,1,0)\bigr),\\
&\mathrm{degreePrice}\bigl(\mathrm{radiusB}(\alpha),
 Q.\mathrm{mergeScale}(L,\mu,\alpha,j),\delta'\bigr)\leq\frac12,\\
&Q.\mathrm{mergeScale}(L,\mu,\alpha,j)\leq\frac12,\\
&0\leq a,\qquad0<\delta',\qquad a+\delta'+\delta\leq Q.\mathrm{exp}.
\end{aligned}
\]

`δ` is positive in `anew` and in the resulting `Ready` field. This audit does not infer the original `Cash.charged` molecule construction merely from these numerical inequalities: its full connected packet/optional summation remains an explicit source supplier. [`Threshold.lean`, `Fire.lean`, `IssuePlan.lean`][fire]

## 10. The quantifier order survives the actual scale calendar

`Target.issue` has the following logical order:

\[
\begin{gathered}
\exists n,\quad\forall L\geq n,\quad
\forall\text{ sufficiently large }W,\quad\exists\mu>0,\\
\forall\text{ admitted patch }D,\quad
\exists o,C\geq0,\quad\forall\text{ sufficiently large }x,\\
\forall c,f,S,T,\quad
\mathrm{Works}(P,L,x,S,T)\Longrightarrow
\bigl[\mathrm{GrantBodies}\ \wedge\\
\forall K,\quad\mathrm{Intake}(P,T,x,K)
\Longrightarrow\mathrm{Stamp}(T)
\Longrightarrow\mathrm{Invoices}(W,x,\mu,L,R,o,C,T,K)\bigr].
\end{gathered}
\]

The original statement additionally requires `S.patch = D`. The threshold in `x` is selected before `c,f,S,T,K`, giving uniformity over volume and configurations. It may depend on `L`, the stage, the target derivative order, and earlier geometric parameters. This is not one fixed numerical threshold valid for all block lengths or all derivative orders.

`IssuePlan.Planning.exists_floors` first chooses simultaneous monotone lower bounds for the stagewise block lengths. `Planning.waits` then chooses simultaneous width bounds and, after the widths are fixed, one monotone coupling-entry threshold. Its finite stage-transition maxima precede the actual cutoff/volume/history queries. `Purchase.consumes` retains the actual choices of `μ`, `c`, and `o`.

At a particular selected step, `Wall.Planning.testing` uses the purchased calendar and its actual geometric lower bound

\[
100\bigl(1+\mathrm{radiusB}(x)\bigr)
\leq\mathrm{side}(m,n).
\]

`Wall.Planning.walls` then supplies:

- the exact `Application.intake_at` from the same `Lives` and incoming actual coupling band;
- the exact `Stamp` from `plan.crossings`, `plan.stack`, the same high/low beds, sworn symmetries, attachments and coercive floors;
- the corresponding `Cash` and `Cash.Renewed`, together with the requested smallness at the actual fine hatted coupling.

The clock equality is literal:

\[
\mathrm{hatBeta}(m+1)
=\mathrm{betaF}\bigl(G,\mathrm{hatBeta}(m),
 (\mathrm{clock.op}(m,n)).\mathrm{patch.L}\bigr).
\]

Consequently no fresh post-hoc constants are chosen after looking at a bad volume or a particular warning set. The supplied calendar must still be one of the actually purchased calendars. This source chain does not say that an arbitrary schedule or an arbitrary one-step output automatically meets the next input band. Full surviving-history selection remains the separate shooting argument. [`Intake.lean`, `IssuePlan.lean`, `Wall.lean`, `Opera.lean`][wall]

## 11. Scope, checks and next frontier

The useful closure mechanism established here is the sequence: common physical covariance and masks; exact joint rare-event bound; full molecule integral bound; full support-weighted inventory; actual `Ready`/forced-hit certificates bought before the scale calendar. A one-site probability bound or a finite-volume maximum cannot replace these statements.

`verify_closure_audit.py` checks the registered source-file hashes against the original `SOURCES.sha256`, verifies the listed declaration tokens, optionally compares the second archive, and exhaustively checks the finite witness-overlap combinatorics on all bipartite neighborhood graphs with at most three warnings and four coordinates. It uses exact integers. This finite enumeration is a regression check for the overlap-counting step; the all-volume proof is the argument in Section 3. The script is not a Lean proof checker and does not establish the analytic estimates.

The remaining independently unread analytic frontier is explicit: `Coat.charges`/`Coat.energized` and their complete stationary suppliers; the nonlinear producers `pressure_mean`, `marks_here`, `strokes`; the full packet grant in `Revenue.earns`/`PointCharge`; inherited and logarithmic activity estimates beneath `Quotation.recommends`; and the complete `Cash.charged` construction. The present derivation closes the Gaussian and overlap portion of the earlier `Invoices.vapors` frontier. It does not certify every member of that frontier or a full fresh October replay.

[many]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Many.lean
[crash]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Crash.lean
[response]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/ResponsePrice.lean
[shutter]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Shutter.lean
[alert]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Alert.lean
[census]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/FieldCount.lean
[resolvent]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Resolvent.lean
[numerics]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Numerics.lean
[delay]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Delay.lean
[guards]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Guards.lean
[issue]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Issue.lean
[weaving]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Weaving.lean
[revenue]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Revenue.lean
[option]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/OptionCost.lean
[fire]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Fire.lean
[wall]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Wall.lean
[indices]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Space/Index.lean
[seeds]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Pressure/Seeds.lean
