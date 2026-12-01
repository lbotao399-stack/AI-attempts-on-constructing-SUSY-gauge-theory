# The complete local nonlinear defects and the unhit-row energy loss

Task [#112][task], `october-pure-reproduction`. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, root. Date: 25 November 2026.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.
Source: committee `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
original `OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

This unit expands the local analytic input to `Next.Fluctuations.bare`:
`Charts`, `Kernel`, `Slots`, `Prediction`, `Linear`, `Global`,
`Covariance`, `Locality`, `Interior`, and `Scales`. It retains the
actual fine field, coarse field, predictor tags, winding paths and
bounded cutoff data. The geometric `Stitches` producer and the global
`Maximum` producer remain stated inputs. This is a derivation from
inspected source proofs, separate from the official compiler replay.

## 1. Exact objects and the estimate to be supplied

The source uses `S : StepData c f` for one blocking step and
`T : Tube G S` for its complete fine, noise and coarse row data.
`G.Color` is the entire real color space. `Twin c` is the source's
two-channel plaquette index set. For a kernel `F` whose entries are
bounded linear maps on `G.Color`, `zip F` applies the kernel and
`unzip F` applies its Hilbert adjoint. All formulas below retain those
full maps and color-valued inputs.

For a path cutoff `R`, fine configuration `U`, predictor `Q`, and
coarse configuration `V`, the source definitions are

\[
\begin{aligned}
\operatorname{lGap}(T,R,U,Q,V,i)
={}&\operatorname{unzip}(T.\Phi(R,V),T.Xf(R,U),i)\\
&+\operatorname{unzip}(T.\Phi'(R,V),Z(S,Q,V),i)
-T.Xn(R,V,i),\\[1mm]
\operatorname{dGap}(T,R,V,w,i)
={}&w(i)
-\operatorname{unzip}\!\left(T.\Phi(R,V),
       \operatorname{zip}(T.\Phi(R,V),w),i\right)\\
&-\operatorname{unzip}\!\left(T.\Phi'(R,V),
       \operatorname{zip}(T.\Phi'(R,V),w),i\right)\\
&-\operatorname{unzip}\!\left(T.N(R,V),
       \operatorname{zip}(T.N(R,V),w),i\right).
\end{aligned}
\tag{1}
\]

Here `w : Twin c → G.Color` is arbitrary. In the final energy estimate
it is the actual `T.vision R (temp x) V`, including its cutoff tests.
The defect proof needs only its norm bound.

`P : Teller G` fixes the two stages, kernel choices and row bounds.
For a fixed patch `D` with `D.Branches P.bind G`, `interior_cost`
supplies positive `C,τ,r` before all periods, tubes, fields, tags and
cutoffs. Assume `S.patch = D` and `P.Funds S T`. If the source gauge
makes the original links at most `0 ≤ h ≤ r`
in chord distance on the halo

\[
3R+4+\operatorname{predReach}(S.\mathrm{patch})\leq d,
\]

then

\[
\boxed{
\begin{aligned}
\|\operatorname{lGap}
(T,R,U,S.\mathrm{prediction}(U,k),V,i)\|
&\leq Ch\bigl((1+R)h+e^{-\tau R}\bigr),\\
\|\operatorname{dGap}(T,R,V,w,i)\|
&\leq Cq\bigl((1+R)h+e^{-\tau R}\bigr)
\quad\text{if }\ \forall j,\ \|w(j)\|\leq q,\ q\geq0.
\end{aligned}}
\tag{2}
\]

The source calls the common parenthesis
`widen R h τ = (1+R)*h + exp(-τ*R)`.
The constants are chosen after the fixed patch; no claim of a common
constant as its block factor varies is made. [Definitions][defs]
· [Actual local theorem][interior] · [Funds and cutoff band][seeds]

## 2. Exact local chart estimates on full color vectors

### 2.1 Analytic input and its quantitative remainder

`chart_quadratic_cost` starts with the source's real analytic map `f`
at zero and its full directional derivative `L`. Its analytic series
supplies positive `D,r` with

\[
\|f(a)-f(0)-L(a)\|\leq D\|a\|^2
\qquad(\|a\|\leq r).
\]

The source's continuous derivative is `J = fderiv ℝ f 0`.
Uniqueness of directional derivatives gives `J(a)=L(a)` for every
full vector `a`. Therefore

\[
\|L(a)\|\leq\|J\|\,\|a\|,
\]

and the single returned constant is exactly `max D ‖J‖`.
`chart_linear_cost` supplies the corresponding first-order norm
bound at any center `x₀`. These use the supplied analytic structures
of the compact gauge group and the pinned real analytic series
theorems. They do not choose an analytic chart on a whole arbitrary
configuration.

### 2.2 The logarithm and the chord

The source normalization is

\[
G.\mathrm{colorScale}\,G.\mathrm{chord}(u)
=\|G.\mathrm{mat}(u)-1\|,
\qquad G.\mathrm{colorScale}>0.
\]

In `log_chart_cost`, the local analytic bound has constants `D,r`
and the inverse-chart neighborhood has radius `s`. The source chooses

\[
C=D\,G.\mathrm{colorScale},
\qquad
\delta=\frac{\min(r,s)}{G.\mathrm{colorScale}}.
\]

Thus `G.chord u ≤ δ` implies both

\[
G.\mathrm{lieExp}(G.\mathrm{plog}(G.\mathrm{mat}(u)))=u,
\qquad
\|G.\mathrm{plog}(G.\mathrm{mat}(u))\|
\leq C\,G.\mathrm{chord}(u).
\tag{3}
\]

For `chord_chart_cost`, applying the linear estimate to
`a ↦ G.mat (G.lieExp a)` gives the returned constant
`D/G.colorScale` and radius `r`:

\[
G.\mathrm{chord}(G.\mathrm{lieExp}(a))
\leq \frac{D}{G.\mathrm{colorScale}}\|a\|.
\tag{4}
\]

### 2.3 Transport pays the actual path length

The local matrix bindings in `adjoint_norm_sub` are
`U = G.mat u`, `X = G.colorMat x`, and `V = star U`.
The exact matrix identity is

\[
UXV-X=(U-1)XV+X(V-1).
\]

Unitary invariance of the matrix norm and `‖V-1‖=‖U-1‖` give

\[
\|UXV-X\|
\leq2\|U-1\|\,\|X\|.
\]

Dividing by the positive color normalization yields

\[
\boxed{
\|G.\mathrm{adjoint}(u)x-x\|
\leq2G.\mathrm{colorScale}\,G.\mathrm{chord}(u)\,\|x\|.}
\tag{5}
\]

Induction over the exact walk `w`, using chord subadditivity and
invariance under inversion, gives

\[
\forall i,\ G.\mathrm{chord}(W(i))\leq h
\quad\Longrightarrow\quad
G.\mathrm{chord}(\operatorname{travel}(W,x,w))
\leq w.\mathrm{length}\,h.
\tag{6}
\]

Repeated bonds and winding walks are counted by their actual lengths.

`face_chart_cost` differentiates the complete plaquette group word.
Its derivative is `Work.F03.faceCurl`, and its zero value is zero.
The same four-link function applies at every plaquette on every torus,
so the returned positive `A,r` satisfy

\[
\|\operatorname{faceCurl}(p,a)\|\leq A\|a\|,
\qquad
\|G.\mathrm{curvature}(\operatorname{faceValue}(\operatorname{represent}(a),p))
-\operatorname{faceCurl}(p,a)\|
\leq A\|a\|^2
\tag{7}
\]

on the same norm ball, including periodic coincidences among the
plaquette links. [All chart proofs][charts]

## 3. Full path sums, including the terms removed by the cutoff

For one source slot, `slot_within` uses the local bounds `A,B,h`
from (4), (7). Its transported curvature and its linear value obey

\[
\begin{aligned}
&\|s.\mathrm{atSite}(W,q)
-\operatorname{faceCurl}(\operatorname{slotFace}(s,q),a)\|\\
&\leq Ah^2+(2G.\mathrm{colorScale}BRh)(Ah)\\
&=Ah^2(1+2G.\mathrm{colorScale}BR)\\
&\leq A(1+2G.\mathrm{colorScale}B)h\,
       \operatorname{widen}(R,h,\tau).
\end{aligned}
\tag{8}
\]

The retained-slot premise is `s.length*d ≤ R`, with `d ≥ 1`.
For a removed slot, the inequality reverses. With `σ ≥ 0` and
`d > 0`, its exact payment is

\[
\frac{\sigma R}{d}\leq\sigma s.\mathrm{length},
\qquad
1\leq e^{\sigma s.\mathrm{length}}e^{-(\sigma/d)R}
\leq e^{\sigma s.\mathrm{length}}
       \operatorname{widen}(R,h,\sigma/d).
\tag{9}
\]

The complete `PathData.Bounds` receipt sums absolute coefficients
with this true-length exponential. `sum_path_cost` first proves
absolute summability and then bounds the entire sum; subtraction of
the full linear path series is justified by both summability receipts.

For source stage `m`, `x_chart_cost` chooses

\[
\begin{aligned}
J&=A(1+2G.\mathrm{colorScale}B),\\
Y&=\sqrt{m.\mathrm{clip.direct}}\,A,\\
C&=Y+m.\mathrm{paths}\,J.
\end{aligned}
\]

The two complete channels are consequently bounded together by

\[
\begin{aligned}
\|\operatorname{xLin}(m.\mathrm{clip},P,a,i)\|&\leq Ch,\\
\|\operatorname{plotted}(P,m.\mathrm{clip},R,d,
                   \operatorname{represent}(a),i)
-\operatorname{xLin}(m.\mathrm{clip},P,a,i)\|
&\leq Ch\operatorname{widen}(R,h,m.\mathrm{width}/d).
\end{aligned}
\tag{10}
\]

Its radius is the minimum of the plaquette and chord radii. Fine
rows use `d=1`; coarse rows use `d=S.patch.L.val`. [Path sum proof][slots]

## 4. The transported kernels and their period-independent row bounds

`Both F C` means that every row and every adjoint row of the full
operator kernel has absolute norm sum at most `C`.
`NearFlat F E C u` keeps three receipts: `Both F C`, `Both E C`,
and `Both (F-E) (C*u)`.

The source `anchored_of_terms` counts the cover terms before
periodization. For each fixed cover displacement and output type,
exactly one torus position satisfies the required wrapping equation.
After the justified interchange of the finite torus sum and the
absolute cover sum, the row and column costs are respectively

\[
|\beta|A,\qquad |\alpha|A.
\]

Thus `covered_prices` can use the common cost
`(|α|+|β|)Aδ`. Here `α,β` are precisely the source's finite
kernel type sets; their cardinalities do not contain the physical
torus volume. [Cover counting][e03]

In `routed_price`, the assumptions are

\[
K.\mathrm{strip}(\eta,A),\quad
\eta,D>0,\quad A,C,h\geq0,\quad d\geq1,
\]

\[
(w(i,u).\mathrm{length})d\leq D(1+\operatorname{size}(u)),
\qquad \forall e,\ G.\mathrm{chord}(W(e))\leq Ch.
\]

For retained paths, (5), (6) bound the transport difference by
`2*G.colorScale*C*R*h` times the scalar coefficient. For removed
paths,

\[
\frac{\eta R}{D}\leq\eta+\eta\operatorname{size}(u)
\quad\Longrightarrow\quad
1\leq e^\eta e^{-(\eta/D)R}e^{\eta\operatorname{size}(u)}.
\tag{11}
\]

Both cases are therefore paid by the exact common constant

\[
\operatorname{bothPrice}(G,\alpha,\beta,A,\eta,C)
=(|\alpha|+|\beta|)A
  (1+2G.\mathrm{colorScale}C+e^\eta),
\tag{12}
\]

with loss `widen R h (η/D)`. The uncut scalar kernel, the cut
transported kernel, and their complete difference are all included.

For the actual fine-to-coarse route, the source proves

\[
\begin{aligned}
\operatorname{size}(L.\mathrm{val}\,u-\operatorname{lift}(z))
&\leq L.\mathrm{val}\operatorname{size}(u)+4L.\mathrm{val}\\
&\leq5L.\mathrm{val}(1+\operatorname{size}(u)).
\end{aligned}
\tag{13}
\]

It chooses `elasticity L = 5*L.val` for all three kernel families.
`kernel_chart_cost` uses

\[
A=\max\!\left(\max(0,E),\frac{E}{L.\mathrm{val}^2}\right),
\qquad \tau=\frac{\eta}{5L.\mathrm{val}},
\]

and the maximum of one and the three actual values of (12).
The `Deep` input supplies the fine row's `E/L.val²` bound and the
other two row bounds `E`. The result supplies `NearFlat` for
`T.Φ`, `T.Φ'`, and `T.N`, simultaneously for all periods and cuts,
including zero cut and degenerate periods. [Full kernel proof][kernel]

## 5. The actual predictor has one fixed-patch quadratic bound

In this section, `P : Patch` and `K : KernelChoices` are the
local binders of `Prediction.lean`, with `P.Branches K G`.
They fix the patch and kernel choices before the physical periods.
The source `S` has `S.patch = P` and `S.kernel = K`.

The source `zTest S k i` evaluates the real nonlinear noise field
using `S.prediction`, with the original frame and predictor tags `k`.
Its derivative is `zLin`, obtained from the actual derivative
`Push.prices`. In particular, the derivative uses the source's
`probe S`, including its fixed-root term.

For one fixed torus, `fixed_z_price` applies (the complete) analytic
quadratic bound to each element of the finite set
`S.Choices × Bond c`. With its local returned constants `d(j),s(j)`,
the shared cost and radius are exactly

\[
1+\sum_j d(j),\qquad \min_j s(j)>0.
\tag{14}
\]

The source then removes dependence on the variable torus by an
exact local read. `predSites P i` is the finite cover stencil of
all frame paths, the shifted frame paths and the straight predictor
bond paths. Its coordinate maximum is the source's nonnegative
integer `M`. The reference coarse side is

\[
c_0.\mathrm{val}=2M+2>1.
\]

Every point of that stencil satisfies

\[
\operatorname{lift}(\operatorname{wrap}(c_0P.L,x))=x.
\]

`transplant_z` copies every required actual link and both endpoint
frame tags into that fixed stencil. The predictor tag is also the
actual one. For its source pair `u₀` and tag array `k₀`,

\[
\|u_0\|\leq\|u\|,
\qquad
\forall v\in\mathbb R,\quad
\operatorname{zTest}(S,k,(x,i),v\mathbin{\bullet}u)
=\operatorname{zTest}(S_0,k_0,(0,i),v\mathbin{\bullet}u_0).
\tag{15}
\]

This equality includes the complete nonlinear function along the
line. At `v=1` it gives equality of the nonlinear reads; uniqueness
of derivatives at `v=0` gives equality of their full linear reads.
Applying (14) on the fixed reference torus proves

\[
\begin{aligned}
\|\operatorname{zLin}(S,u.1,u.2,i)\|&\leq C\|u\|,\\
\|\operatorname{zTest}(S,k,i,u)
-\operatorname{zLin}(S,u.1,u.2,i)\|
&\leq C\|u\|^2\qquad(\|u\|\leq r).
\end{aligned}
\tag{16}
\]

The same `C,r` precede every physical period, all its tags and every
bond. Physical periodic coincidences are copied into the stencil
through the actual input. This argument estimates the original read;
it does not change the period in the physical Wilson measure.
The branch-certificate and `Push.prices` producers remain inputs.
[Predictor proof][prediction]

## 6. Full linear cancellation and the exact nonlinear remainder

### 6.1 The identities used before estimating

`Funds.tilts` supplies one common `Towers.Roll` receipt and the
two path-to-metric attachments. Its whole-color consequences are

\[
\begin{aligned}
&\operatorname{unzip}(\operatorname{flatF}(T),
                      \operatorname{xLin}(T.\mathrm{high},T.\mathrm{up},a),i)\\
&\quad+\operatorname{unzip}(\operatorname{flatI}(T),
                          \operatorname{zLin}(S,a,b),i)
-\operatorname{xLin}(T.\mathrm{low},T.\mathrm{down},b,i)=0,
\end{aligned}
\tag{17}
\]

and, for every full `w`,

\[
\begin{aligned}
w(i)={}&\operatorname{unzip}(\operatorname{flatF}(T),
                 \operatorname{zip}(\operatorname{flatF}(T),w),i)\\
&+\operatorname{unzip}(\operatorname{flatI}(T),
                 \operatorname{zip}(\operatorname{flatI}(T),w),i)\\
&+\operatorname{unzip}(\operatorname{flatN}(T),
                 \operatorname{zip}(\operatorname{flatN}(T),w),i).
\end{aligned}
\tag{18}
\]

The source proves (17) with the exact `Roll.orthogonal` and
`Roll.n` identities. The extra gradient in `probe S` is multiplied
by the full exterior derivative, and the consecutive exterior
derivatives compose to zero. The proof imposes no closedness condition
on `a` or `b`. Equation (18) is `Roll.m` acting on arbitrary
two-channel color data, so it includes every direction of `w`.
The underlying common metric and `Roll` construction are supplied
inputs, studied separately. [Complete linear identities][linear]

### 6.2 The two exact subtraction identities

Use the local symbols of `Global.unzip_cost`: `NearFlat F E C b`
and `InputCost f t C h b`, where

\[
\forall j,\quad \|t(j)\|\leq Ch,
\qquad \|f(j)-t(j)\|\leq Chb.
\]

The full operator identity is

\[
\operatorname{unzip}(F,f)-\operatorname{unzip}(E,t)
=\operatorname{unzip}(F,f-t)
+\operatorname{unzip}(F-E,t).
\]

The absolute column bounds give

\[
\|\operatorname{unzip}(F,f,i)-\operatorname{unzip}(E,t,i)\|
\leq C(Chb)+(Cb)(Ch)=2C^2hb.
\tag{19}
\]

For arbitrary `w` with norm bound `q`, the row bounds give

\[
\|\operatorname{zip}(E,w,j)\|\leq Cq,
\qquad
\|\operatorname{zip}(F,w,j)-\operatorname{zip}(E,w,j)\|
\leq Cbq.
\]

Using (19) with those actual inputs gives

\[
\begin{aligned}
&\|\operatorname{unzip}(F,\operatorname{zip}(F,w),i)
-\operatorname{unzip}(E,\operatorname{zip}(E,w),i)\|\\
&\leq2C^2qb.
\end{aligned}
\tag{20}
\]

Both comparisons retain all kernel factors and complete inputs.
[Row and column norm proof][columns] · [Exact subtractions][global]

### 6.3 The common global chart constant

In `global_chart_cost`, the four suppliers return `C₁,C₂,C₃,C₄`
and radii `r₁,r₂,r₃,r₄`. They are the fine path, coarse path,
predictor and kernel constants. The source chooses

\[
\begin{aligned}
C&=\max(\max(C_1,C_2),\max(C_3,C_4)),\\
r&=\min(\min(r_1,r_2),\min(r_3,r_4)),\\
p&=\min\left(\tau,\min\left(P.\mathrm{top.width},
                   \frac{P.\mathrm{below.width}}{D.L.\mathrm{val}}\right)\right)>0.
\end{aligned}
\]

Here `τ` is the kernel supplier's rate. Monotonicity in the rate
and `h ≤ widen R h p` place all three input remainders and all
three kernel differences under the same loss.

Subtracting (17) from the actual `lGap` and applying (19) twice
and (10) once gives exactly

\[
\begin{aligned}
\|\operatorname{lGap}\|
&\leq (2C^2+2C^2+C)h\operatorname{widen}(R,h,p)\\
&=(4C^2+C)h\operatorname{widen}(R,h,p)\\
&\leq(6C^2+C)h\operatorname{widen}(R,h,p).
\end{aligned}
\tag{21}
\]

Subtracting (18) and applying (20) to all three kernels gives

\[
\begin{aligned}
\|\operatorname{dGap}\|
&\leq(2C^2+2C^2+2C^2)q\operatorname{widen}(R,h,p)\\
&=6C^2q\operatorname{widen}(R,h,p)\\
&\leq(6C^2+C)q\operatorname{widen}(R,h,p).
\end{aligned}
\tag{22}
\]

The returned common constant is therefore `6*C^2+C`, with the
displayed radius and rate. No volume factor enters. [Global proof][global]

## 7. Return the estimate to the original local fields

### 7.1 Exact gauge covariance with the same tags

For the source gauge `z`, use its local fields

\[
U'=\operatorname{gauge}(z\circ S.\mathrm{ratio.parent},U),
\qquad V'=\operatorname{gauge}(z,V).
\]

`pred_gauge` retains the actual tag array `k`:

\[
S.\mathrm{prediction}(U',k)
=\operatorname{gauge}(z,S.\mathrm{prediction}(U,k)).
\tag{23}
\]

The transport endpoints cancel in each complete kernel entry.
Adjoint preservation of the real inner product gives the corresponding
identity for `unzip`; absolute summability justifies transport through
the path sums. Thus `gauge_gaps` proves

\[
\begin{aligned}
\operatorname{lGap}(T,R,U',S.\mathrm{prediction}(U',k),V',i)
&=G.\mathrm{adjoint}(z(i.1.1))
  \operatorname{lGap}(T,R,U,S.\mathrm{prediction}(U,k),V,i),\\
\operatorname{dGap}\!\left(T,R,V',
  \operatorname{turnData}(z,(\text{fun }j:\operatorname{Twin}(c)\mapsto j.1.1),w),i\right)
&=G.\mathrm{adjoint}(z(i.1.1))\operatorname{dGap}(T,R,V,w,i).
\end{aligned}
\tag{24}
\]

The source's `turnData` applies the adjoint action at each input's
actual base point. Its norm agrees with the original norm. The formula
holds for every `w`. [Covariance proof][covariance]

### 7.2 Locality includes every transported read

`AgreeNear` means exact equality of all actual bonds whose base point
lies in the specified halo, using the fine parent map or the coarse
identity map as appropriate. `travel_near` follows by induction on
the actual walk. `plotted_near` needs radius `R+4` to include the
transported plaquette. Each of the three cut kernels has radius `R`
for its coefficient read and vanishes beyond its stated incidence band.
Their adjoint compositions need radius `2R`.

The source's single sufficient halo

\[
3R+4+\operatorname{predReach}(S.\mathrm{patch})
\]

contains these paths, endpoint neighborhoods and the actual predictor
stencil. Consequently `local_gaps` preserves the complete `lGap`
and `dGap` at the anchor when fields agree there. Its `dGap`
statement keeps the operand `w` literally identical during comparison.
There is no regularity assumption on the cutoff indicators in `w`.
[Exact locality][locality]

### 7.3 The auxiliary chart extension and its full cost

By (3), `extend_interior` returns global logarithmic fields `a,b`
whose `represent a, represent b` agree exactly with `U',V'`
on the needed halo, and which satisfy

\[
\|a\|,\|b\|\leq Ah.
\]

The source constructs the logarithm on the halo and sets the
auxiliary logarithm to zero outside. Only the equality on the full
halo is consumed by `local_gaps`; the final defects are still those
of the original physical configurations in (24).

In `interior_cost`, `A,s` are the extension cost and radius, and
`C,τ,r` are the returned global chart constants from (21), (22).
Its source binding is `X=max 1 A`. It chooses

\[
C X^2,\qquad \tau,\qquad \min(s,r/X).
\tag{25}
\]

Indeed `h ≤ r/X` gives `Xh ≤ r`, while `X ≥ 1` gives

\[
\begin{aligned}
\operatorname{widen}(R,Xh,\tau)
&=(1+R)Xh+e^{-\tau R}\\
&\leq X\bigl((1+R)h+e^{-\tau R}\bigr).
\end{aligned}
\]

Thus the two global bounds become

\[
C(Xh)X\operatorname{widen}(R,h,\tau)
=CX^2h\operatorname{widen}(R,h,\tau),
\]

\[
CqX\operatorname{widen}(R,h,\tau)
\leq CX^2q\operatorname{widen}(R,h,\tau).
\]

Using exact locality and the norm-preserving equalities (24)
proves (2) for the original fields. [Full local assembly][interior]

## 8. Pay the full unhit-row loss on the actual scale

On the eventual domain `x > 1` and `betaF G x L > 1`, the exact source
scales are

\[
\begin{aligned}
\operatorname{radiusB}(x)&=\left\lceil(\log x)^2\right\rceil,\\
\operatorname{till}(x)&=\left\lfloor\operatorname{radiusB}(x)/100000\right\rfloor,\\
\operatorname{betaF}(G,x,L)&=x+G.\mathrm{slopeConstant}\log L.\mathrm{val},\\
\operatorname{fiery}(G,x,L)
&=\frac{\exp[(\log\log\operatorname{betaF}(G,x,L))^2]}
        {\sqrt{\operatorname{betaF}(G,x,L)}},\\
\operatorname{largeT}(G,x,L)&=\operatorname{betaF}(G,x,L)^{-49/100}
\quad\text{when }\operatorname{betaF}(G,x,L)>0,\\
\operatorname{stitchCost}(G,L,D,x)
&=D\operatorname{radiusB}(x)^{10}\operatorname{largeT}(G,x,L).
\end{aligned}
\tag{26}
\]

Every limit below holds at fixed `G,L,D,τ`, with `D,τ>0`.
The shift in `betaF` is fixed. The exact cover estimate gives,
for every positive real `r` and nonnegative integer `n`,

\[
\lim_{x\to\infty}
\frac{\operatorname{radiusB}(x)^n}{\operatorname{betaF}(G,x,L)^r}=0.
\tag{27}
\]

Its source proof bounds the ceiling by `2(log x)^2` once `log x ≥ 1`
and applies the logarithmic-power limit; `radiusB_shift` transports
the same statement through the fixed additive shift. This statement
is a zero limit with quantified positive exponent, not an equality
of the two scales. [Exact scale proofs][e09scales]

Since the exponential in `fiery` is at least one,

\[
\operatorname{fiery}(G,x,L)
\geq\operatorname{betaF}(G,x,L)^{-1/2}.
\]

The powers needed for the quadratic loss are therefore

\[
\begin{aligned}
\frac{\operatorname{largeT}(G,x,L)^2}{\operatorname{fiery}(G,x,L)}
&\leq\operatorname{betaF}(G,x,L)^{-49/100-49/100+1/2}\\
&=\operatorname{betaF}(G,x,L)^{-48/100}.
\end{aligned}
\tag{28}
\]

The tail estimate has an explicit sufficient threshold. In its
source local bindings, `k=G.slopeConstant*log L.val` and `b=log x`.
For sufficiently large `x` with

\[
x>2,\quad x>k,\quad\operatorname{betaF}(G,x,L)>0,
\quad b>200000/\tau+100000,
\]

one has

\[
\log\operatorname{betaF}(G,x,L)\leq2b,
\qquad b^2\leq100000\operatorname{till}(x)+100000.
\]

Moreover `τb ≥ 200000+100000τ` and `b ≥ 1`, so

\[
\begin{aligned}
\tau\operatorname{till}(x)
&\geq\frac{\tau b^2}{100000}-\tau\\
&\geq2b+\tau(b-1)\geq2b
\geq\log\operatorname{betaF}(G,x,L).
\end{aligned}
\]

Consequently

\[
e^{-\tau\operatorname{till}(x)}
\leq\operatorname{betaF}(G,x,L)^{-1},
\qquad
\frac{e^{-\tau\operatorname{till}(x)}}{\operatorname{fiery}(G,x,L)}
\leq\operatorname{betaF}(G,x,L)^{-1/2}.
\tag{29}
\]

The source local names in `delayed` are

\[
t(x)=\operatorname{fiery}(G,x,L),\quad
h(x)=\operatorname{stitchCost}(G,L,D,x),\quad
e(x)=\operatorname{widen}(\operatorname{till}(x),h(x),\tau).
\]

Equations (27)–(29), and `till x ≤ radiusB x`, imply separately

\[
\lim_{x\to\infty}\operatorname{radiusB}(x)^n e(x)=0,
\qquad
\lim_{x\to\infty}
\frac{\operatorname{radiusB}(x)^n h(x)e(x)}{t(x)}=0.
\tag{30}
\]

For the second limit, the source retains both the square of the
stitch cost and the exponential tail. The two square terms have
numerators `D² radiusB^(n+20)` and `D² radiusB^(n+21)` with the
positive denominator exponent `48/100` in (28). The tail term is
`h(x)` times the quantity in (29) multiplied by `radiusB^n`.
Each of the displayed quantities has limit zero by (27).
[Both scale limits][scales]

## 9. The exact energy inequality and its quantifiers

The source input `Maximum A T x V`, with `S.patch.L = L`,
bounds the actual complete cutoff field
`T.vision (till x) (temp x) V` by `A*t(x)`.
Here `t(x),h(x),e(x)` retain the bindings in §8:
the cutoff argument is `temp x`, whereas `t(x)=fiery G x L`
is the norm scale. The two defect norms in (2) then have costs
`C*h(x)*e(x)` and `C*(A*t(x))*e(x)`. For each source
`i : Cell c`, the energy has two plaquette
channels; its quadratic contribution has the exact factor one half.
Cauchy--Schwarz therefore gives

\[
\begin{aligned}
&T.\mathrm{workL}\!\left(\operatorname{till}(x),U,
  S.\mathrm{prediction}(U,k),V,\operatorname{temp}(x),i\right)\\
&\quad+T.\mathrm{workD}\!\left(\operatorname{till}(x),V,
  \operatorname{temp}(x),i\right)\\
&\geq-\left[
  2(A\,t(x))(C\,h(x)e(x))
  +(A\,t(x))(C(A\,t(x))e(x))\right],\\
\operatorname{loss}(A,C,t,h,e)
&=2ACthe+A^2Ct^2e.
\end{aligned}
\tag{31}
\]

The source unhit set is exactly
`Y.outs x \ Y.hit U (S.prediction U k) V x`.
The supplied geometric count bounds its cardinality by
`N*radiusB(x)^4*Y.shares`. The complete normalized loss is

\[
\begin{aligned}
&N\operatorname{radiusB}(x)^4
\operatorname{loss}(A,C,t(x),h(x),e(x))\\
&=\left[
2NAC\frac{\operatorname{radiusB}(x)^4h(x)e(x)}{t(x)}
+NA^2C\operatorname{radiusB}(x)^4e(x)
\right]t(x)^2.
\end{aligned}
\tag{32}
\]

By (30), for every `ε>0` a common sufficiently large `x` makes
the bracket at most `ε`. The same delay makes `h(x)` lie inside
the local chart radius and ensures

\[
3\operatorname{till}(x)+4+\operatorname{predReach}(S.\mathrm{patch})
\leq2\operatorname{radiusB}(x)/5.
\]

The supplied `Stitches` gauge is consequently valid on the whole
required halo. Summing (31) over the actual unhit set gives

\[
\boxed{
\begin{aligned}
&\operatorname{talll}\!\left(
T,x,U,S.\mathrm{prediction}(U,k),V,
Y.\mathrm{outs}(x)\setminus
Y.\mathrm{hit}(U,S.\mathrm{prediction}(U,k),V,x)
\right)\\
&\geq-\varepsilon\operatorname{fiery}(G,x,L)^2Y.\mathrm{shares}.
\end{aligned}}
\tag{33}
\]

`bare : Bid.EBare` has the exact order: supplied `E03,E04`,
then `G,P,L,W` with `W>0`, then the actual `Stitches P L W`,
then `ε>0`, then a cutoff tail valid before every admissible period,
step, tube, forest, store, original field and tag choice. Those data
must still satisfy `P.Funds`, the source `SliceSet` and `Plot`
conditions, and `100(1+radiusB x) ≤ c.val`.

The patch is fixed by `L` and `P.j`; `patch_unique` justifies using
one chart constant on this entire tail. An ineligible branch is handled
by its missing patch certificate. The complete conclusion is `Belly`,
with all its original field and geometric tests.
[Actual energy interface][energy] · [Entire `bare` proof][bare]

## Inspection boundary

The source bodies deriving the local chart, transport, cut-tail,
fixed-patch predictor transfer, whole linear cancellation, kernel
subtraction, gauge covariance, exact locality, local extension, scale
payment and final `bare` assembly were read. The calculations above
reproduce their full displayed constants and loss terms.

The following inputs are retained at their actual contracts:

| Input | Remaining producer work |
|---|---|
| Gauge-group analytic charts and curvature derivative | The concrete gauge realization and its analytic records; this unit uses their stated full-vector properties. |
| `P.Funds` | Construction of the common metric, `Deep`, `Attached`, and full `Towers.Roll` receipts. |
| `D.Branches` and `Push.prices` | The nonlinear minimizing-frame branch and exact predictor derivative producer. |
| `Stitches P L W` | The geometric `E08` construction of one common coarse gauge on each actual unhit halo. |
| `E04` and `Work.E01.answer` | The complete cutoff-field maximum and store-count producers. |
| Large-field packet use | The same-grant `Work.E09` assembly and subsequent packet arithmetic are in the separate large-field derivation. |

This closes the four local analytic inputs named in that unit's
`bare` boundary: `global_chart_cost`, `extend_interior`, `gauge_gaps`,
and `local_gaps`. It does not declare the entire E01–E08 chain complete.
The source registry is a lexical/hash record, not a compiler or semantic
proof check. The original Lean source remains unchanged.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[defs]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Defs.lean
[charts]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Charts.lean
[slots]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Slots.lean
[kernel]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Kernel.lean
[prediction]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Prediction.lean
[linear]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Linear.lean
[global]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Global.lean
[covariance]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Covariance.lean
[locality]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Locality.lean
[interior]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Interior.lean
[scales]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Scales.lean
[bare]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Bare.lean
[seeds]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pressure/Seeds.lean
[energy]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Bid/Energy.lean
[e03]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/E03.lean
[columns]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/E07/Columns.lean
[e09scales]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/E09/Scales.lean
