# The actual one-loop supplier: coefficient, full quadratic form, and final history

Task [#112][task], `october-pure-reproduction`. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `ym_proof_understanding`. Date: 25 November 2026. Project input: `682f6360f0271a86f725d44f710d76970e974520`.

**Result.** The active October construction obtains its coefficient from `Next/STATIONARY/OneLoop/MomentumIntegral.lean`, through `Stationary.pouring`. The enhanced ultraviolet history calls that same supplier through `Reward.office` and `Reward.ceilings`. The coefficient used in the finite-volume Hessian estimate survives into the very `Kin` used by `Directed.links`. The single coefficient test determines the complete leading momentum quadratic form through `TributeColor.vanish`; the remaining kernel is retained in the actual loop paths.

This is a source audit with the explicit calculations below. It is not a Lean replay or a reconstruction of every imported analytic estimate. The separate registry records exact declaration tokens, their files and hashes, and which proof bodies were read. All source references below are pinned to committee commit `b379615f559643d30b49fb2e05e1efb83d755fc8`. Registered original files are compared with archive commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

## 1. The quantity that the final history must supply

The source's `R,T : PathData G` retain their entire row, loop, cubic and quartic families. For a step `S : StepData c f`, a forest `F : Forest S.ratio`, a branch `ρ : fieldDir G c 1 → AxisChart G F`, and the physical Haar chart density `A : ChartRatio G`, `PCalc/Loop.lean` defines

\[
\begin{aligned}
\mathrm{thermal}\ F\ t\ p\ R\ \rho\ A\ u
={}&
\mathrm{loop}\ R
  \bigl(\mathrm{lifting}\ F\ (\mathrm{represent}\ u)\ (\rho u)\bigr)\\
&+\frac12\log\det
  \bigl(\mathrm{hessian}\ F\ t\ p\ R\ u\ (\rho u)\bigr)
-\log\prod_{i:F.\mathrm{Free}} A.J(\rho u\,i),\\
\mathrm{draft}\ \alpha\ T\ q\ u
={}&
\alpha\,\mathrm{secondTerm}\ q\ T\ (\mathrm{represent}\ u)
+\mathrm{loop}\ T\ (\mathrm{represent}\ u).
\end{aligned}
\]

`FiniteBound F R T p q α A ρ Θ γ Λ` requires the determinant to be positive in a neighborhood of zero for **every** `t : S.Choices`, analyticity of both displayed functions at zero, and the following bound. For every `t`, every `i,j : Site c` and every two full complex amplitudes
`σ,τ : TypeFace 1 → G.ColorIndex → ℂ` with
`∀ x y, ‖σ x y‖ ≤ 1` and `∀ x y, ‖τ x y‖ ≤ 1`,

\[
\begin{aligned}
\Bigl|
&\mathrm{iteratedFDeriv}\ \mathbb R\ 2\
  (\mathrm{thermal}\ F\ t\ p\ R\ \rho\ A)\ 0\
  ![\mathrm{wave}\ i\ \sigma,\mathrm{wave}\ j\ \tau]\\
&-\mathrm{iteratedFDeriv}\ \mathbb R\ 2\
  (\mathrm{draft}\ \alpha\ T\ q)\ 0\
  ![\mathrm{wave}\ i\ \sigma,\mathrm{wave}\ j\ \tau]
\Bigr|
\le
\operatorname{card}(\mathrm{Site}\ c)\,
\Theta\Lambda\,e^{-\gamma c.\mathrm{val}}.
\end{aligned}
\tag{1}
\]

There is no condition `i+j=0` in (1). The source's `wave` is a real field obtained from the full complex amplitude; the proof handles both signs of each momentum. The counting factor is exactly
`cents c = Fintype.card (Site c) = c.val^4`. [FiniteBound][loop] · [Counting][site]

For `M : Kin C O`, `Kin.Planned Q` requires, for every `N,m` with `m<N`,

\[
\left|M.\mathrm{alpha}\ N\ m
 +G.\mathrm{slopeConstant}
     \log(a.S.\mathrm{block}\ m).\mathrm{val}\right|+1
\le (a.\mathrm{params}(m+1)).\mathrm{drift}.
\tag{2}
\]

Its `retains` field supplies (1) for every period and forest of that same history, with
`Θ = Q.Γ (a.clock.J (m+1))`,
`γ = Q.c (a.clock.J (m+1))` and
`Λ = a.clock.loopCap (m+1)`.
The stronger `FullPaths.allPeriods` first supplies `Λ=1`. Its construction enlarges this to `Kin.Planned.retains` using
`1 ≤ a.clock.loopCap (m+1)`. [Plan][loop] · [FullPaths][recurse]

## 2. Normalization and the complete finite-volume input

The source uses `Tensor.coeff f 2 0 = (2!)⁻¹ • iteratedFDeriv ℝ 2 f 0`. For `f : Picture G 1`,
`pressLens f i a b` is the source kernel on real momentum, with the two indicated direction labels and the full color pair `i`; `speedy` evaluates its homogeneous Taylor coefficient on a repeated direction. Thus the actual definition is

\[
\mathrm{alphaPay}\ i\ f
=2\,\operatorname{Re}
 \bigl(\mathrm{leapTip}\ f\ (\mathrm{step}\ 0)\ 1\ ![i,i]\bigr).
\tag{3}
\]

The factor two cancels the quadratic Taylor factorial in this extraction. For every analytic metric row `B : FaceRow` satisfying `B.read 0=1`, `tip_fuel` proves

\[
\mathrm{leapTip}\ (\mathrm{slots}\ B\ G)
  \ (\mathrm{step}\ 0)\ 1\ ![i,i]=\frac12,
\qquad
\mathrm{alphaPay}\ i\ (\mathrm{slots}\ B\ G)=1.
\tag{4}
\]

The second equality follows from the first and (3). `slots` uses the source's complete curvature kernel `dcross B` and the factor `1/2`. [Taylor coefficient][homogeneous] · [Normalization][leading]

`Stationary.pouring` proves `Fluent G` for `G.Simple`. Its quantified input is

\[
\forall\,\sigma,\varepsilon,C,Z,\tau,A\in\mathbb R,\quad
0<\sigma,\ 0<\varepsilon,\ 0\le C,\ 0\le Z,\ 0<\tau,\ 0\le A.
\]

It returns `HorizCalc G σ ε C Z τ A`. That contract chooses
`L_min : ℕ` and `D : ℝ`, with `0≤D`, **before** the block side. It then accepts every side `L` satisfying `L_min≤L.val` and `Odd L.val`, every sequence `m : ℕ→Side` with `(m i).val→∞`, and every actual `B,p,R,Λ` satisfying

| Actual input | Required contract |
|---|---|
| Complete path family | `R.Bounds p τ A Λ` |
| Same metric bed | `Attached B R` |
| Uniform metric | `B.metric.strip σ C` |
| Clip size | `p.direct≤Z` |
| Every torus side | `∀ n, Floor B p n ε C` |
| The actual period sequence | `∀ i, Bid.Sworn B (m i) G` |

For these data it produces a single `Y : Picture G 1`, real `v,E` and `e : ℕ→ℝ` such that

\[
\begin{gathered}
e\longrightarrow0,\qquad
\forall i,j,\ \mathrm{Firm}\ v\ E\ (Y\,i\,j),\\
\forall i,\quad
\mathrm{Recorded}\ Y\
  (\mathrm{PoleTest}\ p\ R\ (\mathrm{inch}\ L)
      \ (n:=m\,i))\
  (\mathrm{cents}(m\,i)\,e\,i),\\
\forall i:G.\mathrm{ColorIndex},\qquad
\left|\mathrm{alphaPay}\ i\ Y
  +G.\mathrm{slopeConstant}\log L.\mathrm{val}\right|\le D.
\end{gathered}
\tag{5}
\]

The contract places no bound on `Λ` beyond the actual `R.Bounds` input. `v,E,e,Y` may depend on `L` and the actual data; `D` does not. In `pouring`, `L_min=1`. [HorizCalc][transition] · [pouring][planned]

The proof first obtains the Wilson jar `H` from `vintageWilson` and the actual correction jar `T` from `saunter`. The latter is bound to
`intended p R − WilsonQ G (m i)` for every `i`. It combines them as
`F := T.combine H`, `X := F.cast`, and uses `Jar.sequelQ` to obtain the ticket for the same full `fineFlare p R`. `gemF` then supplies the actual determinant/ghost observable `PoleTest`. This is how the physical paths enter (5); a free-standing continuum kernel is not substituted for them. [Jar inputs][lattice]

With `y := inch L` and `G' := amena y G X`, `HouseWord.done` supplies positive `z` and nonnegative `K` with the needed analytic strip. `profit` gives exactly

\[
Y=\mathrm{profitable}\ G',
\qquad
v=z/2,\qquad E=K,\qquad
e\,i=\mathrm{royalty}\ z\ K\
      e^{-(z/4)(m\,i).\mathrm{val}},
\tag{6}
\]

\[
\mathrm{royalty}\ \sigma\ A
=A\left(2\frac{1+\sigma/4}{\sigma/4}\right)^{
  \operatorname{card}(\mathrm{Axis})}.
\tag{7}
\]

`mesh_tend` gives `e→0`. The qualitative strip chosen earlier is
`min σ (min w (y*(1/128)))`; it is allowed to shrink with `L`. The scheduled rates used later come from different, pre-block estimates. [Fourier normalization and finite mesh bound][fourier]

## 3. Why the remainder in (5) is bounded before choosing the block

Here `Gaia` is the source's four-dimensional Euclidean momentum space,
`exileE : Gaia ≃ᵐ Track` its measure-preserving coordinate identification, and
`boundsEarth` the preimage of the half-open cube `(-π,π]^4`. The normalization is

\[
\mathrm{cartWeight}=(2\pi)^{-4}.
\]

For the actual `Award G` named `F`, `polar_clock` proves

\[
\mathrm{alphaPay}\ b\ (\mathrm{profitable}\ F)
=\mathrm{cartWeight}
\int_{\mathrm{boundsEarth}}
\operatorname{Re}\bigl(\mathrm{keelRay}\ F\ b
                  \ (\mathrm{exileE}\ x)\bigr)\,dx.
\tag{8}
\]

This uses the whole torus Fourier coefficient and the Taylor normalization above. The exact coefficient integral `poleSpin` supplies

\[
\mathrm{cartWeight}
\int_{\mathrm{orbShell}\ \mu}
 \mathrm{poleVec}\ G\ (\mathrm{exileE}\ x)\,dx
=-G.\mathrm{slopeConstant}\log\mu^{-1},
\qquad 0<\mu\le1,
\tag{9}
\]

where the source defines
`G.slopeConstant = 11*G.casimir/(24*π^2)`.
The direct determinant and angular calculation leading to (9) is the companion calculation; this note audits its actual caller and the uniform remainder. [MomentumIntegral][momentum] · [Slope normalization][colors]

`astronomy` supplies nonnegative constants `A,D` uniformly over **every** `Orion` with fixed jar fees, metric bounds and positive floor. `Orion` includes the actual small correction jar, its `soft 3` property, the complete `HouseWord` and every `0<μ≤1` allowed by that record. `Waves1` and `Waves2` mean

\[
\begin{aligned}
&\forall k,\quad \mathrm{FrontBox}\ k
\ \Longrightarrow\
\|\mathrm{keelRay}\ F\ b\ k\|
\le\frac{A}{(\mathrm{flay}\ k+\mu)^4},\\
&\forall k,\quad \mathrm{FrontBox}\ k,\ \mu\le\mathrm{flay}\ k
\ \Longrightarrow\
\|\mathrm{keelRay}\ F\ b\ k-\mathrm{poleVec}\ G\ k\|
\le \frac{D}{(\mathrm{flay}\ k)^3}
    +\frac{D\mu^2}{(\mathrm{flay}\ k)^6}.
\end{aligned}
\tag{10}
\]

`flay k` is the Euclidean norm, including when `Track` is presented with its own ambient function-space norm. The two norms must not be silently identified. [Uniform comparison][bubbles] · [flay][propagators]

`absoluteGeode` splits the complete cube into the disjoint sets
`closedBall 0 μ`, `orbShell μ = closedBall 0 1 \ closedBall 0 μ` and
`boundsEarth \ closedBall 0 1`. Its three estimates are

\[
\begin{aligned}
\left\|\int_{\mathrm{closedBall}\ 0\ \mu}
 \operatorname{Re}(\mathrm{keelRay}\ F\ b\ (\mathrm{exileE}\ x))\,dx\right\|
&\le \frac A{\mu^4}\frac{\pi^2\mu^4}{2}
=\frac{A\pi^2}{2},\\
\left\|\int_{\mathrm{boundsEarth}\setminus\mathrm{closedBall}\ 0\ 1}
 \operatorname{Re}(\mathrm{keelRay}\ F\ b\ (\mathrm{exileE}\ x))\,dx\right\|
&\le A\,\mathrm{volume.real}(\mathrm{boundsEarth}),\\
\left\|\int_{\mathrm{orbShell}\ \mu}
 \left(\operatorname{Re}(\mathrm{keelRay}\ F\ b\
                         (\mathrm{exileE}\ x))
       -\mathrm{poleVec}\ G\ (\mathrm{exileE}\ x)\right)\,dx\right\|
&\le
2D\pi^2(1-\mu)+D\pi^2(1-\mu^2)\\
&\le D(2\pi^2+\pi^2).
\end{aligned}
\tag{11}
\]

In particular the singular comparison error has a finite bound independent of `μ` after integration:

\[
D\mu^2\int_{\mathrm{orbShell}\ \mu}\|x\|^{-6}\,dx
=D\mu^2\,2\pi^2\frac{\mu^{-2}-1}{2}
=D\pi^2(1-\mu^2).
\tag{12}
\]

No part of the cube has been discarded. Combining (8), (9) and (11) gives

\[
\begin{aligned}
\mathrm{costZone}\ A\ D
&=\frac{A\pi^2}{2}
  +A\,\mathrm{volume.real}(\mathrm{boundsEarth})
  +D(2\pi^2+\pi^2),\\
\left|\mathrm{alphaPay}\ b\ (\mathrm{profitable}\ F)
      +G.\mathrm{slopeConstant}\log\mu^{-1}\right|
&\le \mathrm{cartWeight}\,\mathrm{costZone}\ A\ D.
\end{aligned}
\tag{13}
\]

In `pouring` the names for these two comparison constants are `a,b` and the result is
`D := cartWeight * costZone a b`. They are chosen by `astronomy` before `L`. Substitution `μ=inch L=(L.val)⁻¹` gives (5). [absoluteGeode][momentum] · [Actual choice order][planned]

The proof body of `astronomy` obtains its constants by applying `Rally.register` and `Rally.shell` once to the family of **all** admissible `Orion` inputs. `Rally.shell` combines vector and ghost estimates with the source's exact half factors; its final constant is

\[
\max\bigl(u r+x r+A+B,\ A+B+v+y\bigr).
\tag{14}
\]

Here `A,B` are the two `haloControl` bounds, `u,v,x,y` the two pairs of `tadControl` bounds, and `r=1+2π` bounds the momentum scale. Its algebra replaces
`(u*a+x*a+A+B)/a^3 + (A+B+v+y)*w^2/a^6` by the corresponding expression with (14), using `0<a≤r`. The bodies of `haloControl` and `tadControl` were inspected; their deeper analytic inverse and derivative estimates remain imported at this note's boundary. [Rally.shell][bubbles]

## 4. From the fine coefficient to the actual stationary determinant

The `α` eventually returned by `transition_cap` and by the active `Reward.ceilings` is the actual

\[
\alpha=
\mathrm{alphaPay}\ i\
 \bigl(\mathrm{profitable}
       (\mathrm{medalCue}\ M''\ r.\mathrm{penalty}\ Y')\bigr).
\tag{15}
\]

Here `M'' := arriving Φ`, `Y' := RippleF V' Φ` and
`Φ := moonlit G X V.A0` use the actual `Armada`, tower `V` and path family `R` from `Scud`. The `TicketPost` is built with the actual forests, stationary branches and installed matrices. Its `Recorded` receipt is for the corresponding `honorarium`, not a replacement branch. [Transition][transition] · [Enhanced transition][heal]

`quoting` provides the full finite-period error for (15). Its source parameters are `η`, `D`, `F`, `A`, `Ξ` and the patch `P`:

\[
\begin{aligned}
\mathrm{feast}\ G\ J\ F\ A\ \Xi\ k\ E
&=2\,\mathrm{tapeCost}\ G\ E\
     (\mathrm{mealCap}\ G\ J\ F\ A\ \Xi\ k),\\
\mathrm{tapeCost}\ G\ F\ x
&=\bigl(\operatorname{card}(\mathrm{Loc}\ G\ 0)
       +\operatorname{card}(\mathrm{Loc}\ G\ 1)\bigr)
  (F\cdot x+F\cdot x\cdot F\cdot x),\\
c&=P.L.\mathrm{val}^{4}\,
    \mathrm{feast}\ G\ P.J\ F\ A\ \Xi\ K.\mathrm{penalty}\ D.
\end{aligned}
\tag{16}
\]

For every period `j` it gives

\[
\begin{aligned}
\mathrm{Recorded}\ 
&\bigl(\mathrm{profitable}
       (\mathrm{medalCue}\ M\ K.\mathrm{penalty}\ Y)\bigr)\\
&\bigl(\mathrm{honorarium}\ (X.\mathrm{tree}\ j)\
     (Q.\mathrm{tags}\ j)\ (\mathrm{inch}\ P.L)\
     p\ R\ (X.\mathrm{graph}\ j)\bigr)\\
&\bigl(\mathrm{cents}(m\,j)\,
       \mathrm{royalty}\ (\eta/2)\ c\,
       e^{-(\eta/8)(m\,j).\mathrm{val}}\bigr).
\end{aligned}
\tag{17}
\]

It also proves the same-kernel coefficient comparison

\[
\begin{aligned}
\bigl|&
\mathrm{alphaPay}\ i\
  (\mathrm{profitable}(\mathrm{medalCue}\ M\ K.\mathrm{penalty}\ Y))\\
&-\mathrm{alphaPay}\ i\
  (\mathrm{profitable}(\mathrm{rankCue}\ M\ Y))\bigr|\\
&\le
\mathrm{biteCost}\ (\eta/2)\
 \bigl(\mathrm{reserveCost}\ G\ D\
   (\mathrm{mealCap}\ G\ P.J\ F\ A\ \Xi\ K.\mathrm{penalty})\
   (\mathrm{barkPay}\ G\ P.J\ F\ A\ K.\mathrm{penalty})\bigr),
\end{aligned}
\tag{18}
\]

\[
\begin{aligned}
\mathrm{biteCost}\ \sigma\ A
&=\frac{A/(\sigma/2/2)}{\sigma/2/4}
  \|\mathrm{axes}(\mathrm{step}\ 0:\mathrm{Track})\|^2,\\
\mathrm{reserveCost}\ G\ F\ x\ k
&=F\cdot k\cdot F\cdot x+F\cdot k\\
&\quad+
 \bigl((F\cdot k\cdot F\cdot x+F\cdot k)\cdot F
       +F\cdot x\cdot(F\cdot k\cdot F)\bigr)\cdot x
 +F\cdot x\cdot F\cdot k.
\end{aligned}
\tag{19}
\]

`boundedTip` obtains (19) from two Cauchy estimates; `quoting` uses
`drift_tip` to replace the medal coefficient by the core coefficient and then bounds the core-minus-rank correction. The denominators in (19) are literal. They are independent of `P.L`. The named `mealCap` and `barkPay` are the imported paid bounds of the indicated film families. [quoting and boundedTip][hessian] · [Film costs][rank]

`pole_reduced` then proves the exact equality

\[
\mathrm{alphaPay}\ i\
   (\mathrm{profitable}(\mathrm{rankCue}\ M\ Y))
=\mathrm{alphaPay}\ i\ \pi X
\tag{20}
\]

for any `πX` supplied by (5) on the **fine** sequence `n` of that `Armada`. The proof passes the actual finite-volume identities to the common analytic kernel by `carry_plan`. In `fine_alpha` the central alias has two factors `μ` from the stationary maps and two from the quadratic momentum coefficient; its counting normalization is

\[
P.L.\mathrm{val}^{4}
\bigl((\mathrm{inch}\ P.L)^2(\mathrm{inch}\ P.L)^2\bigr)
=P.L.\mathrm{val}^{4}(P.L.\mathrm{val}^{-1})^4
=1.
\tag{21}
\]

All noncentral aliases have `Rays 4` by `high_halo` and the two Ward contractions. The central difference has `Rays 3` by `canonicalGap`. `rays_jet` therefore equates the complete second Taylor derivatives before the test (3). No factor of the block side is left in (20). [fine_alpha and pole_reduced][hessian]

Combining (18), (20) and (5) is the actual triangle inequality used in both transition bodies. Their local `N` is the `HorizCalc` coefficient remainder, and their chosen drift price is

\[
\begin{aligned}
d={}&
\left|\mathrm{biteCost}\ (b/2)\
 \bigl(\mathrm{reserveCost}\ G\ E\
    (\mathrm{mealCap}\ G\ J\ F\ Y\ \Xi\ r.\mathrm{penalty})\
    (\mathrm{barkPay}\ G\ J\ F\ Y\ r.\mathrm{penalty})\bigr)\right|
+N+1,\\
\left|\alpha+G.\mathrm{slopeConstant}\log X.L.\mathrm{val}\right|+1
&\le d.
\end{aligned}
\tag{22}
\]

The absolute value around `biteCost` is retained exactly as in the source.

## 5. The Ward and symmetry argument supplies the complete leading form

`Pointwise` means analyticity at zero, covariance under every signed lattice permutation, invariance under constant gauge transformations, and the local gauge identity `force`. `campaign` proves these properties for the actual `victory`, `honorarium` and inherited `burnished` functions. `point_receipt` passes them through the finite-volume `Recorded` bounds to `TributeColor`. Its `Features.wall` contains the Ward contractions on every leg, `paint` the full gauge-invariant color tensor, `born` the reality identity, and its additional fields the exchange and signed symmetry identities. [Physical symmetry][symmetry] · [Pointwise][classical] · [Ward transfer][ward] · [Features][pathways]

The actual normalization step in `reach_symbol` and `Reward.chooseSym` uses the already existing source names

\[
a:=\mathrm{alphaPay}\ i\ f,\qquad
p:=f-(a:\mathbb C)\mathbin{\bullet}\mathrm{slots}\ R\ G.
\]

The input metric satisfies `R.read 0=1`. By (4), reality of the degree-two value and `subtract_fee`,

\[
\begin{aligned}
\mathrm{leapTip}\ p\ (\mathrm{step}\ 0)\ 1\ ![i,i]
&=\mathrm{leapTip}\ f\ (\mathrm{step}\ 0)\ 1\ ![i,i]
  -a\left(\frac12\right)\\
&=\operatorname{Re}
  \bigl(\mathrm{leapTip}\ f\ (\mathrm{step}\ 0)\ 1\ ![i,i]\bigr)
 -2\operatorname{Re}
  \bigl(\mathrm{leapTip}\ f\ (\mathrm{step}\ 0)\ 1\ ![i,i]\bigr)
  \left(\frac12\right)\\
&=0.
\end{aligned}
\tag{23}
\]

The proof constructs a **fresh** `TributeColor p` from the actual finite-volume functions `U i − a • T i`. It does not assume that the sampled cancellation itself is the full Ward identity. The inspected proof chain is:

| Declaration in `Films/LeadingRay.lean` | What the proof establishes |
|---|---|
| `precipice`, `paired_rule` | The leading Taylor tensor obeys both Ward contractions. |
| `crop_edict` | Both Ward identities plus unsigned permutations kill its constant and linear momentum derivatives. |
| `iris_resonant`, `iris_detect`, `true_tone` | A real symmetric invariant color bilinear form is a scalar multiple of the full color inner product; vanishing at the source's normalized color test kills that whole form. The nontrivial theorem used here is `Gauge.invariant_scalar` for `G.Simple`. |
| `multiform`, `rite_axis` | Signed reflections, direction permutations and polarization carry (23) to the entire degree-two momentum tensor. |
| `vanish` | Simultaneous inversion kills the degree-three tensor as well. |

The last declaration gives `∀ j b, Rays 4 (p j b ∘ axes)`. For these analytic kernels, the exact `rays_jet` equivalence gives the useful complete statement

\[
\boxed{
\begin{gathered}
\forall j:\mathrm{Ink}\ G\ 2,\quad
\forall b:\mathrm{Run}\ 2,\quad
\forall k\in\mathbb N,\quad k<4,\\
\mathrm{iteratedFDeriv}\ \mathbb R\ k\
\left(
  \bigl(f-(\mathrm{alphaPay}\ i\ f:\mathbb C)
          \mathbin{\bullet}\mathrm{slots}\ R\ G\bigr)\ j\ b
  \circ\mathrm{axes}
\right)\ 0=0.
\end{gathered}}
\tag{24}
\]

The symbols `j,b` range over the whole source family; (24) is an equality of complete multilinear derivatives. It does not assert equality of the two kernels at arbitrary nonzero momentum. [Complete cancellation][leading] · [Exact jet equivalence][jets]

The remaining analytic kernel is retained. `reach_symbol` and `chooseSym` apply `veins` to the complete `p+g`, where the inherited-loop kernel `g` already has `Rays 4`. They produce the complete loop atom family, with the moment conditions `Bs`, and the aperture receipt for
`U i − a • T i + W i`.
`color_pipe`, or the active `colorReady`, attaches those loops and the cubic and quartic families to the same coarse metric:
`T = emitBase G C (issue g) (issue wq) (issue e)` in the strengthened version. [Full path output][curvature] · [Strengthened output][choices]

Finally `draft_pipe` converts that aperture into (1). Its exact conversion constant is

\[
\mathrm{waveBank}\ G
=2\,\operatorname{card}(\mathrm{Loc}\ G\ 1)^2.
\tag{25}
\]

The factor two restores the second derivative from the Taylor coefficient.
The four combinations of the two real-wave signs each carry `(1/2)^2` and sum to one. Consequently an aperture of size `cents c*ε` yields a complete Hessian discrepancy bounded by
`cents c * waveBank G * ε`.
`draft_pipe` then uses
`waveBank G*ε ≤ Θ*Ω*exp(-y*c.val)`.
This proves every wave test in (1), including unequal and nonopposite momenta. [All-wave conversion][curvature]

## 6. Exact pre-block and post-block payment order

For fixed `G,i,hS,r,J,ε,w,D,Z,δ,C,Z'`,
`transition_cap` first produces `κ,s`, with `κ≥0` and `s>0`, before learning the input width `τ` and path cost `A`. The active `Reward.ceilings` has the same initial ordering and also accepts an arbitrary positive `pace` after `κ,s`.

The inspected choices are as follows. Each identifier is local to the transition proof; in particular `N` in this table is the coefficient remainder from `HorizCalc`.

| Stage | Exact choice |
|---|---|
| Before `τ,A,pace,L` | `F := cabinTicket G D`; `honored` produces `w₀,b,Y,E` with positive widths and paid film bounds. |
| Before `τ,A,pace,L` | `setWest` produces `a,c`. |
| Before `τ,A,pace,L` | `t := min (min (surfHeight 2 b) (surfHeight 3 b)) (min (surfHeight 1 w₀) (b/2/2))`. |
| Before `τ,A,pace,L` | `M := 1+(a+1)/6+((c+1)+3*((a+1)*(E*(a+1))))/24`. |
| Before `τ,A,pace,L` | `color_pipe` or `colorReady` produces `s,k,l`; `κ := max (M*k) (rowPrice δ C)`. |
| After `τ,A,pace`, before `L` | `HorizCalc` gives `L,N`; `setWest`, `tideMark` and `bequest` give `t₀,S₀,T₀,t',K,tL,C₀`. |
| Before `L` | `Ξ := feeHead (fun n => roundBay G (n+1) (Shirley n) K w₀ ((ruffle D)^(n+2)))`. |
| Before `L` | `d` is (22), `γ := b/2/4` and the minimum side is `max L W`. |
| Functions chosen before their side argument | `P u := u.val^4 * feast G J F Y Ξ r.penalty E`. |
| Functions chosen before their side argument | `β u := abs (waveBank G * royalty (b/2) (P u))`. |
| Functions chosen before their side argument | `B := bedCharge (min t δ) C`; `Λ₀ u := 2*((P u+(d+abs (G.slopeConstant*log u.val))*B)*l)`. |

The side `X.L` is then allowed to be any sufficiently large admissible side. The actual period error is

\[
f\,i=
\mathrm{royalty}\ (b/2)\ (P\,X.L)\,
e^{-(b/8)(m\,i).\mathrm{val}},
\qquad
R_0=(\mathrm{inch}\ X.L)^2(\Lambda C_0).
\tag{26}
\]

The output loop budget requested by `colorReady` is

\[
\bigl(P\,X.L+|\alpha|B+R_0\bigr)l.
\tag{27}
\]

In the basic transition `Λ/2≤Λ'` and
`(inch X.L)^2*C₀*l≤1/4` pay the inherited term. In the active transition, `age_control` is called with `pace⁻¹`, so its actual output implies

\[
(\mathrm{inch}\ X.L)^2 C_0 l\,\mathrm{pace}^{-1}
\le\frac14
\quad\Longrightarrow\quad
(\mathrm{inch}\ X.L)^2 C_0l
\le\frac{\mathrm{pace}}4
\le\frac{\mathrm{pace}}2.
\tag{28}
\]

With `Λ≥0`, `pace*Λ≤Λ'`, `Λ₀ X.L≤Λ'` and (22), `relaxCap` proves

\[
\begin{aligned}
|\alpha|&\le d+
  |G.\mathrm{slopeConstant}\log X.L.\mathrm{val}|,\\
(P\,X.L+|\alpha|B)l&\le\Lambda'/2,\\
R_0l&\le(\mathrm{pace}/2)\Lambda\le\Lambda'/2,\\
\bigl(P\,X.L+|\alpha|B+R_0\bigr)l&\le\Lambda'.
\end{aligned}
\tag{29}
\]

The inherited loop family is paid, not set to zero. The enhanced return has the same `α`, all periods, all tags and the same finite-bound gate. [cap_invoice][transition] · [relaxCap and ceilings][heal]

`Reward.owned` simultaneously prices adjacent stage pairs `j=i` and `j=i+1`. It takes minima of the two output widths and rates, and maxima of their costs and side thresholds. Thus no future adjacent transition is inserted after the current width is fixed.

`Reward.office` makes the next choices before the sheet's block sequence is supplied. With its source parameters `0<ε≤1`,

\[
\begin{aligned}
Z\,i&=\mathrm{overhead}\ G\ (\sigma\,i),&
\delta\,i&=\frac{\varepsilon}{4Z\,i},\\
t0\,i&=\min(\sigma\,i/3,\ B.\alpha\,i/3),&
c\,i&=4A\,i/\varepsilon+1,\\
D\,i&=\max\!\left(
 \max(A\,i,\mathrm{rowPrice}\ (B.\alpha\,i)\ (\mathrm{pacesE}\ B\ i)),
 c\,i\,Z\,i\right).
\end{aligned}
\tag{30}
\]

It requests `pace i=δ i/2` and later returns half the rates produced by `owned`.
Only after `L : Rolls s` does it choose the shell thresholds using
`waits_up (F i (L.L i)) (y i) 1`. For every sufficiently large actual side `n`,

\[
F\,i\,(L.L\,i)e^{-y\,i\,n.\mathrm{val}}
\le e^{-(y\,i/2)n.\mathrm{val}}
\le Q.\Gamma\,i\,e^{-Q.c\,i\,n.\mathrm{val}},
\tag{31}
\]

provided `1≤Q.Γ i` and `Q.c i≤y i/2`.
The `betaEntry` thresholds are chosen after the protection exponents. Their `clocks` requirements supply
`1≤loopCap m`, `loopCap (m+1)/2≤loopCap m` and the actual `Λ₀` costs. Equation (31) changes the common finite-volume amplitude through later shell waits; it does not enlarge the pre-block rate. [office and owned][clocks] · [clocks and waits_up][recurse]

## 7. The active strengthened route preserves the very same coefficient

| Actual source declaration | Supplier-to-consumer fact checked in its body |
|---|---|
| `UVExtension.Case.Wing.sailsV` | Calls `Reward.office G hG O K g … (Stationary.pouring G hG)` before buying the final sheet and block sequence. |
| `Reward.owned → Reward.ceilings` | Uses (18), (20) and (5) to produce (22) for the actual stationary coefficient. |
| `Reward.bought` | Applies the priced transition on the actual horizon, transfers the estimate from its chosen forest to **every** forest, and returns `Courtesy.bubble` with the same `α`. |
| `Reward.fieldArray` | Decreasing induction chooses paths, coefficients and stationary branches together. Its `FullPaths.linked.kinetic` is exactly `Bubble.earns` from those steps. |
| `Reward.turning → Reward.ticket` | Adds convergence properties to that very `Kin` while returning its existing `FullPaths`. It does not replace `alpha`. |
| `UVExtension.Case.brines` | Invokes `Change.engine` and returns `v.alpha=kin.alpha` along with the revised top path and its `Planned` proof. |
| `Change.engine` | Constructs `Kin.mk K.alpha (revised K) f` and inserts the original `h.kinetic` verbatim. |
| `Conveyor.layer` | Retains `k.alpha=u.alpha` with the same original `u : Kin W (chart G)` and its `FullPaths`. |
| `Progress.DirectedRecipe.prepared` | Places the supplied `k` and its supplied `k.Planned` directly into `Directed.kin` and `Directed.support`. |
| `Directed.links` | Combines `Move.δ` with that exact `support.kinetic`. |

The earlier `Stationary.geared → under_contract → plowed` route and the `FullVolume.Canvas` variant use the same analytic coefficient supplier, but the table identifies the stronger `UVExtension` route actually retaining the ultraviolet limits. The historical `Joint.Invoices` and retired loop-coefficient interfaces are not substituted for this producer chain. [Active Wing][wing] · [Budget][budget] · [History induction][tides] · [Retained limits][lights] · [Top revision][engine] · [Directed constructor][recipe]

For completeness, the endpoint algebra uses only the two actual receipts. For `m<N` and `h : B.Move N m p u v`,

\[
\begin{aligned}
v.\beta-u.\beta
-G.\mathrm{slopeConstant}\log(B.a.S.\mathrm{block}\ m).\mathrm{val}
={}&-\bigl(u.\beta-v.\beta-B.\mathrm{kin}.\alpha\ N\ m\bigr)\\
&-\bigl(B.\mathrm{kin}.\alpha\ N\ m+
G.\mathrm{slopeConstant}\log(B.a.S.\mathrm{block}\ m).\mathrm{val}\bigr).
\end{aligned}
\]

Taking absolute values gives the `Recipe.Relays.drift` bound

\[
\begin{aligned}
\left|v.\beta-u.\beta
-G.\mathrm{slopeConstant}\log(B.a.S.\mathrm{block}\ m).\mathrm{val}\right|
&\le1+
\left|B.\mathrm{kin}.\alpha\ N\ m+
G.\mathrm{slopeConstant}\log(B.a.S.\mathrm{block}\ m).\mathrm{val}\right|\\
&\le(B.a.\mathrm{params}(m+1)).\mathrm{drift}.
\end{aligned}
\tag{32}
\]

The separate scalar reset argument supplies `Move.δ`. This note establishes the coefficient receipt with which it is combined. [Directed.links][band] · [Relays][criteria]

## 8. Exact boundary of this reconstruction

The following proof bodies were read for their mathematical content: `absoluteGeode`; the assembly in `pouring`; `astronomy` and `Rally.shell`; `quoting` and `pole_reduced`; the full `fine_alpha` normalization; `subtract_fee`, `crop_edict`, `iris_resonant`, `rite_axis` and `vanish`; `reach_symbol/chooseSym`; `color_pipe/colorReady`; `live_wave` and `draft_pipe`; the actual `transition_cap/ceilings` bodies; and the active history and preservation adapters in the table.

The elementary integral bounds (11)–(13), the exact normalization (21), the cancellation (23)–(24), the paid-budget algebra (28)–(31), and the final sign calculation (32) were reconstructed above. The direct angular coefficient calculation is handled separately.

The following analytic producers remain imported at the stated boundary:

- The inverse and derivative estimates consumed by the inspected `Fleet.haloControl` and `Fleet.tadControl` bodies that produce (10).
- The inverse/strip estimates consumed by the inspected `HouseWord.done` body; `honored` and `gifts_real`; the deeper inputs of the inspected `drift_tip` body: the complete priced analytic input behind (17)–(18).
- `greyson`, `jig`, `tideMark` and `setWest`: the full path-to-vertex and higher-jet estimates.
- The complete atom reconstruction estimates consumed by the inspected `veins` body; the signed gauge-transport estimates consumed by `campaign`.
- The ultraviolet compactness/contraction producers below `Reward.turning`, and the nonlinear producer of `Move.δ`.

The finite-dimensional `Gauge.invariant_scalar` argument is derived in full
in [the coefficient companion](one_loop_coefficient_derivation.md), section 3.
Reading an adapter body does not discharge all of its deeper estimates. The registry's `statement_and_proof_body_read` status means exactly that; it never means kernel verification or complete transitive reproduction.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[loop]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PCalc/Loop.lean
[site]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lattice/Site.lean
[homogeneous]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Analysis/Homogeneous.lean
[leading]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Films/LeadingRay.lean
[transition]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Level/Transition.lean
[planned]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/FullPlanned.lean
[lattice]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Lattice.lean
[fourier]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/Fourier.lean
[momentum]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean
[colors]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Colors.lean
[bubbles]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean
[propagators]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Propagators.lean
[hessian]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/HessianMatch.lean
[rank]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Films/RankColor.lean
[curvature]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/Curvature.lean
[classical]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Shape/ClassicalMatch.lean
[pathways]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Lift/Pathways.lean
[symmetry]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Joint/Symmetry.lean
[ward]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Lift/Ward.lean
[jets]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Infrastructure/Jets.lean
[heal]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVExtension/Reward/Heal.lean
[choices]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVExtension/Reward/Choices.lean
[clocks]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVExtension/Reward/Clocks.lean
[recurse]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Level/Recurse.lean
[budget]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVExtension/Reward/Budget.lean
[tides]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVExtension/Reward/Tides.lean
[lights]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVExtension/Reward/Lights.lean
[wing]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVExtension/Case/Wing.lean
[engine]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extra/WILSON_STARTUP/Engine.lean
[recipe]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Progress/DIRECTED_RECIPE/Recipe.lean
[band]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PCalc/Band.lean
[criteria]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shoot/Criteria.lean
