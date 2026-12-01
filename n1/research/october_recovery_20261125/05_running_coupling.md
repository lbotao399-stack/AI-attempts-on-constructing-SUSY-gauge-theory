# 05. Flow of the marginal coupling and calibration of the bare coupling (October pure Yang-Mills)

Paths: `S/` = `submissions/openai-20261028/submission/`, `R/` = `submissions/openai-20261028/` (review package), `A` = assessment text `assessment1.txt`.
Tags: FORMAL = transcribed from a Lean statement; DERIVED = reading of definitions/proof bodies (files named); ASSESSMENT = assessment text.
Usage status ("used"/"outside"/"headline") is quoted from `S/verification/declaration-usage.tsv`.

## 0. Notation

| symbol | Lean | pointer |
|---|---|---|
| $L_m\ge 3$ odd, block ratio of step $m{+}1\to m$ | `Schedule.block m` | `S/YM/Lattice/Scale.lean:28-31` |
| $a_m=\big(\prod_{k<m}L_k\big)^{-1}$, $a_0=1$ | `Schedule.a`, `a_zero` | `Scale.lean:99,101` |
| $t_m=\log a_m^{-1}$, $t_{m+1}=t_m+\log L_m$ | `Schedule.scale`, `scale_succ` | `Scale.lean:115,124` |
| side $n_{m,p}=P_p\prod_{k<m}L_k$, $a_m n_{m,p}=P_p$ | `Schedule.side`, `span_side` | `Scale.lean:67,169` |
| $C_G$ | `Gauge.casimir` | `S/YM/Gauge/Colors.lean:180` |
| $s_G=\dfrac{11\,C_G}{24\pi^2}$ | `Gauge.slopeConstant` | `Colors.lean:184` |
| $b_0=\dfrac{11\,C_G}{48\pi^2}$, $2b_0=s_G$ | `Pert.Asymptotics.b0`, `b0_normalizes` | `S/YM/Pert/Asymptotics/RawAxis.lean:13-14` |
| $\bar\beta>0$ reference coupling | `Calendar.bar`, `bar_pos` | `S/YM/RG/History.lean:67-68` |
| $\hat\beta_m=\bar\beta+s_G t_m$ | `Calendar.hatBeta` | `History.lean:79` |
| $\beta_{N,p}(m)$, $0\le m\le N$ | `History.β N p m := (A.rep N p m).beta` | `History.lean:211` |
| bare coupling $\beta_{N,p}=\beta_{N,p}(N)$ | `Family.beta N p := C.path.β N p N` | `S/YM/Source/Construction.lean:38` |
| $J(m)$ stage index, $J$ monotone, $J(m{+}1)\le J(m)+1$, $J\to\infty$ | `Calendar.J`, `Fits.mono/stepSlow/deep` | `History.lean:72,101-103` |
| $\delta_j\ge 0$ stage drift allowance | `Stage.drift`, `drift_ge` | `History.lean:52,61` |

Index direction: $m=N$ finest (spacing $a_N$, bare Wilson law), $m=0$ coarsest (spacing $1$).

## 1. Casimir and slope

FORMAL `S/YM/Gauge/Colors.lean:71-72` (`trace_color`): $-\mathrm{Re}\,\mathrm{tr}(X_cX_d)=D\,\langle c,d\rangle$ for $c,d\in$ `G.Color`, $X_c=$ `colorMat c`, $D=$ `repDim`.

FORMAL `Colors.lean:180-184`:
```lean
def casimir : ℝ :=
  let b := EuclideanSpace.basisFun G.ColorIndex ℝ;
  -(∑ i : G.ColorIndex, LinearMap.trace ℝ G.Color (G.ad (b i) ∘ₗ G.ad (b i))) / G.lieDim
def slopeConstant : ℝ := 11 * G.casimir / (24 * Real.pi ^ 2)
```
FORMAL `S/YM/Gauge/Casimir.lean:140` (`trace_adjoint`, hyp. `G.Simple`): $-\mathrm{tr}(\mathrm{ad}_x\mathrm{ad}_y)=C_G\langle x,y\rangle$.
FORMAL `Casimir.lean:160,174`: `G.Simple` $\Rightarrow$ $0<C_G$, $0<s_G$.

ASSESSMENT §3 eq.(2), §4 eq.(3): $\langle X,Y\rangle_{\mathfrak g}=-m^{-1}\mathrm{Re\,Tr}(XY)$, action $\frac{1}{2g^2}\sum_{\mu<\nu}\|F_{\mu\nu}\|^2_{\mathfrak g}$, lattice weight $\exp[-\beta\sum_\square(1-\frac1m\mathrm{Re\,Tr}\,U_\square)]$, "$\beta=1/g_0^2$".

DERIVED (own arithmetic from `trace_color`, `casimir`, `colorMat_ad` (`Colors.lean:152`: `colorMat (ad c d) = colorMat c * colorMat d - colorMat d * colorMat c`); no Lean lemma evaluating $C_G$ for a concrete group was found: `grep casimir` over the top-level files `S/*.lean` returns only `HierarchyBridge.lean:19` and `TraceBridge.lean:28`, both `YM.Gauge.casimir_pos`; `S/ConcreteSU2.lean` has no occurrence): $G=SU(N)\subset U(N)$, $X=i\theta^aT^a$, $\mathrm{tr}\,T^aT^b=\tfrac12\delta^{ab}$: $\langle X,X\rangle=|\theta|^2/(2N)$, $-\mathrm{tr}\,\mathrm{ad}_X^2=N|\theta|^2$, hence $C_G=2N^2$, $s_G=\dfrac{11N^2}{12\pi^2}$; $N=2$: $s_G=\dfrac{11}{3\pi^2}$ ($\beta=4/g^2_{\rm std}$).

FORMAL `R/checks/ImportedAFGauge.lean:85-86` (review group's independent convention): `betaZero G := 11/3 * G.casimirAdj` in $\mu\,dg/d\mu=-b_0g^3/(16\pi^2)$, $C_2(\mathrm{adj})=n$ for $SU(n)$.

## 2. Represented effective density and the marginal coupling

FORMAL `S/YM/RG/History.lean:165-179`:
```lean
structure Rep (G : Gauge) (n : Side) where
  path : PathData G
  clip : Clip
  activities : Activities G n
  p : BudgetPoint
  beta : ℝ
  v : ℝ
def exponent (U : Config G n) : ℝ :=
  R.v * Fintype.card (Site n) - R.path.inChannels R.clip R.p R.beta U - R.activities.additive R.p U
def eval (U : Config G n) := Real.exp (R.exponent U) * R.activities.gas R.p U
```
FORMAL `S/YM/RG/PathActions.lean:150-154,236-242`: `PathData` $=(\mathrm{row},\mathrm{loop},\mathrm{cubic},\mathrm{quartic})$;
$$\mathrm{principal}(\beta,U)=\beta\Big[\sum_{f}\mathrm{baseTerm}(U,f)+\sum_x\big(\mathrm{cubic}+\mathrm{quartic}\big)(U,x)\Big]+\sum_x\mathrm{loop}(U,x),\qquad \mathrm{inChannels}(\beta,U)=\frac{1}{|\mathrm{Signed}|}\sum_{s\in\mathrm{Signed}}\mathrm{principal}(\beta,s^*U).$$
FORMAL `PathActions.lean:218-224`: $\mathrm{baseTerm}(U,f)=\mathrm{clipped}(\chi(U_f))+\mathbf 1_{\rm kept}\,\tfrac12\|\ell(U,f)\|^2$, $\mathrm{clipped}(s)=c_{\rm dir}s^2/2$ for $s\le\theta$ (else $c_{\rm lin}\theta s$), $\chi=$ `G.chord` (`S/YM/Gauge/MatrixGroup.lean:115`), $\ell(U,f)=\sum_i r_i\,\mathrm{Ad}_{\rm path_i}(\mathrm{curvature\ slot}_i)$ (`ell`, `Slot.eval`, `PathActions.lean:52-53,187-190`).
FORMAL `S/YM/Push/BETA_TRANSPORT/Curve.lean:22-27` (`kinetic`, `channels_split`): $\mathrm{inChannels}(\beta,U)=\beta\,\mathrm{kinetic}(U)+\mathrm{inChannels}(0,U)$.

Normalization conditions fixing what $\beta$ means (FORMAL `PathActions.lean:158-169`, required by `Bounds.metric`, `Bounds.loop_normal`, `:181,185`):
```lean
def metric_zero (c : Clip) : Prop := ∀ i j : PlaqAxes,
    (if i=j then c.direct else 0) + (∑ k, R.symbol0 k i * R.symbol0 k j) = if i=j then 1 else 0
def loop_jets : Prop := ∀ i x, (∑' k, R.loop_coeff i x k) = 0 ∧ ∀ l : Axis,
    (∑' k, R.loop_coeff i x k *
      ((((R.loop k).leg 1).offset l - ((R.loop k).leg 0).offset l : ℤ) : ℝ)) = 0
```
DERIVED (`History.lean:25-33` docstring + the two definitions): $\beta$ is the scalar multiplying the quadratic curvature form whose zero-momentum symbol is the identity (`metric_zero`); the $\beta^0$ quadratic kernel `loop` has vanishing zeroth and first lattice moments (`loop_jets`).

Top level (FORMAL `S/YM/PCalc/Loop.lean:100-102`, `Kin.Planned.peak`, `.initial`): for $j\le4$ the $j$-jets at $0$ of $x\mapsto\mathrm{mainTerm}(\mathrm{path}_{N,N};\exp x)$ and $x\mapsto$ `Wilson.energy`$(\exp x)$ coincide; all loop coefficients of $\mathrm{path}_{N,N}$ vanish.
FORMAL `History.lean:237` (`Selected.starts`): $v_{N,p}(N)=0$, $\mathrm{eval}_{N,p,N}=$ `bare`$(\beta_{N,p}(N))$, `bare β U = exp(-β * energy U)` (`S/YM/Wilson/Law.lean:58`), `energy U = ∑_p price(U_p)`, `price u = 1 - Re tr(u)/repDim` (`Law.lean:29`, `MatrixGroup.lean:112`).

## 3. One RG step

### 3.1 Kernel and exact transfer

FORMAL `S/YM/RG/Block.lean:53-80`: for $c=n_{m,p}$, $f=n_{m+1,p}$,
$$\mathrm{density}_\beta(U,V)=\sum_{t\in\mathrm{Choices}}\mathrm{likelihood}(U,t)\prod_{b}\frac{e^{-\beta\kappa\,\mathrm{price}(V_b\,Q_t(U)_b^{-1})}}{Z_\beta},\qquad (\mathrm{push}_\beta F)(V)=\int \mathrm{density}_\beta(U,V)\,F(U)\,d\mathrm{Haar}^{\otimes}(U),$$
$Q_t(U)=$ `prediction U t`, $\kappa=$ `kernel.penalty`.
FORMAL `Block.lean:158-163,203` (`IsKernel`, `isKernel`; hyp. `S.patch.Branches S.kernel G`): $\mathrm{density}_\beta\ge0$, jointly measurable, bounded, $\mathrm{density}_\beta(U,\cdot)$ integrable, $\int \mathrm{density}_\beta(U,V)\,d\mathrm{prior}(V)=1$. `S/YM/RG/Push.lean:37` (`push_integral`; hyp. `S.IsKernel β G`, `Integrable F (prior G f)`, target space complete): $\int \mathrm{push}_\beta F\,d\mathrm{prior}_c=\int F\,d\mathrm{prior}_f$.

FORMAL `History.lean:223-226`:
```lean
def Transfer (N p m : ℕ) :=
  let C := A.levels.clock
  (A.rep N p m).eval = (C.op m p).push (A.β N p (m+1)) (A.rep N p (m+1)).eval ∧
  |A.β N p (m+1) - A.β N p m - G.slopeConstant*Real.log (A.S.block m).val| ≤
    (C.params (m+1)).drift
```
$$\mathrm{eval}_{m}=\mathrm{push}_{\beta(m+1)}\,\mathrm{eval}_{m+1},\qquad \big|\beta(m{+}1)-\beta(m)-s_G\log L_m\big|\le\delta_{J(m+1)}.\tag{T}$$
FORMAL `History.lean:242` (`partition_eq`): `Selected`, $m\le N$ $\Rightarrow$ $\int\mathrm{eval}_{N,p,m}\,d\mathrm{prior}=$ `partition G (side N p) (β N p N)`.

### 3.2 Tree-level part of the map

Fluctuation chart (FORMAL `S/YM/PCalc/Chart.lean:35,56-60,78-83`): coarse field $V=\exp x$ (`represent`), fine field $U=$ `lifting B V b` $=\exp(b)\cdot$`replica g V` on the free bonds of a block forest $B$, $b\in$ `AxisChart G B`;
$$\mathrm{tested}_{t}(x,b)=\mathrm{mainTerm}_{p}(R;U)+\kappa\sum_e\mathrm{price}\big(V_e\,Q_t(U)_e^{-1}\big).$$
FORMAL `Chart.lean:24-32`: `quadratic p R U` $=\sum_f\big(c_{\rm dir}\,\mathrm{price}(U_f)+\tfrac12\|\ell(U,f)\|^2\big)$; `mainTerm` $=\langle$quadratic+cubic+quartic$\rangle_{\rm Signed}$; `secondTerm` $=\langle$quadratic$\rangle_{\rm Signed}$; `loop` $=\langle$loop atoms$\rangle_{\rm Signed}$ (all unmasked).
FORMAL `Chart.lean:88-110`:
- `Critical B p R ρ`: $\rho(0)=0$, $\rho$ analytic at $0$, and for all $t$: $(x,b)\mapsto\mathrm{tested}_t(x,b)$ analytic at $(0,0)$ and $\partial_b\mathrm{tested}_t(x,b)|_{b=\rho(x)}=0$ for $x$ near $0$.
- `PriceGap B p R η`: $\partial_b^2\mathrm{tested}_r(0,\cdot)|_0[v,v]\ge\eta\sum_i\|v_i\|^2$.
- `ClassicalMatch B p q R T ρ`: $\forall j\le4,\ \forall t$: $j$-jet at $0$ of $x\mapsto\mathrm{tested}_t(x,\rho(x))$ equals $j$-jet at $0$ of $x\mapsto\mathrm{mainTerm}_q(T;\exp x)$.

### 3.3 One-loop part of the map

FORMAL `S/YM/PCalc/Loop.lean:42-51`:
```lean
def thermal (F : Forest S.ratio) (t : S.Choices) (p : Clip) (R : PathData G)
    (ρ : fieldDir G c 1 → AxisChart G F) (A : ChartRatio G) (u : fieldDir G c 1) : ℝ :=
    loop R (lifting F (represent u) (ρ u)) + (1/2) * Real.log (hessian F t p R u (ρ u)).det -
        Real.log (∏ i : F.Free, A.J (ρ u i))
def draft (α : ℝ) (R : PathData G) (p : Clip) (u : fieldDir G c 1) := α*secondTerm p R (represent u)+loop R (represent u)
```
`hessian` $=\partial_b^2\mathrm{tested}$ in the frame of `Key F G`; `A.J` $=$ Haar density in the exponential chart (`LocalRatio.actual`, `Loop.lean:36-37`).
FORMAL `Loop.lean:62-71` (`FiniteBound F R T p q α A ρ Θ γ Λ`): $\det\mathrm{hessian}>0$ near $0$; `thermal`, `draft α T q` analytic at $0$; for plane waves $W=(\mathrm{wave}_i\sigma,\mathrm{wave}_j\tau)$, $\|\sigma\|,\|\tau\|\le1$:
$$\Big|D^2\mathrm{thermal}(0)[W]-D^2\big(\alpha\,\mathrm{secondTerm}_q(T)+\mathrm{loop}(T)\big)(0)[W]\Big|\le|\mathrm{Site}\,c|\,\Theta\,\Lambda\,e^{-\gamma c}.$$
FORMAL `Loop.lean:93-115` (`Kin.Planned M Q`), for the selected data `Kin = (alpha N m, path N m, stationary N m p F)`:
- `gap`, `critical`, `classicalPart` ($m<N$): `PriceGap`, `Critical`∧`Guessed`, `ClassicalMatch` from $\mathrm{path}_{N,m+1}$ to $\mathrm{path}_{N,m}$;
- `retains` ($m<N$): `FiniteBound F (path N (m+1)) (path N m) … (alpha N m) O (stationary …) (Q.Γ j) (Q.c j) (loopCap (m+1))`;
- `kinetic`:
```lean
  kinetic N m : m < N → |M.alpha N m + G.slopeConstant*Real.log (a.S.block m).val| + 1 ≤ (a.params (m+1)).drift
```
$$|\alpha_{N,m}+s_G\log L_m|+1\le\delta_{J(m+1)}.\tag{K}$$
DERIVED (`Chart.lean`, `Loop.lean`, `PathActions.lean`): `Kin` (`Loop.lean:74-77`) is data $(\alpha_{N,m},\mathrm{path}_{N,m},\mathrm{stationary})$ and `Planned` a predicate on it; the relation between $(\beta(m{+}1);\mathrm{path}_{N,m+1})$ and $(\beta(m);\mathrm{path}_{N,m})$ consists of the constraints: (a) `classicalPart`: for $j\le4$ the $j$-th derivatives at $0$ of the stationary value $x\mapsto\mathrm{tested}_t(x,\rho(x))$ ($\mathrm{mainTerm}+\mathrm{penalty}$, 3.2) and of $x\mapsto\mathrm{mainTerm}_q(\mathrm{path}_{N,m};\exp x)$ coincide; (b) `retains`: the inequality `FiniteBound.wave_price`, i.e. the second derivatives at $0$ of $\mathrm{loop}+\tfrac12\log\det\mathrm{Hess}-\log\prod J$ and of $\alpha_{N,m}\,\mathrm{secondTerm}_q(\mathrm{path}_{N,m})+\mathrm{loop}(\mathrm{path}_{N,m})$ differ on plane-wave pairs by at most $|\mathrm{Site}\,c|\,\Gamma_j\,\mathrm{loopCap}(m{+}1)\,e^{-c_j\,n_{m,p}}$ (not an identity); (c) `cap`: `Bounds` incl. `metric_zero`, `loop_jets`; (d) (K) for $\alpha_{N,m}$, the scalar carried into $\beta$ (3.4). No clause determines $(\mathrm{row},\mathrm{cubic},\mathrm{quartic},\mathrm{loop})$ uniquely (`PathActions.lean:25-26`).

### 3.4 Scalar reset: definition of $\beta(m)$ from $\beta(m+1)$

FORMAL `S/YM/UVNext/COUPLING_RESET/Reset.lean:50-67`: for $H:\mathbb R\times\mathrm{Config}\to\mathbb R$ (pushed density along a parameter $x$), probe configuration $V$:
$$\mathrm{contrast}(H,V,x)=\log H_x(\mathbf 1)-\log H_x(V),\qquad \mathrm{scalar}(H,x)=\frac{\log H_x(\mathbf 1)}{|\mathrm{Site}|},$$
$$\mathrm{residual}(x,d)=(\mathrm{base}(x)+d)\,\mathrm{kinetic}(V)+\mathrm{inChannels}(0,V)+\mathrm{add}(V;x,d)-\mathrm{contrast}(H,V,x),$$
`trial base x d v` $=$ `Rep` with `beta = base x + d`, scalar `v`; `install` uses $v=\mathrm{scalar}(H,x)$.
FORMAL `S/YM/UVNext/COUPLING_RESET/Advance.lean:47,51`: `target Q x := (op m p).push (Q x).beta (Q x).eval`, `predictor B N Q x := (Q x).beta + B.kin.alpha N m`.
FORMAL `S/YM/UVNext/COUPLING_RESET/Root.lean:27-31,36-38,54,60,80`:
```lean
structure Response (s t : Set ℝ) (μ : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  margin : 0 < μ
  gain : ∀ x ∈ s, ∀ a ∈ t, ∀ b ∈ t, a ≤ b → μ*(b-a) ≤ F x b - F x a
  dial : ∀ x ∈ s, ContinuousOn (F x) t
  transport : ∀ a ∈ t, ContinuousOn (fun x => F x a) s
```
`Response.balance_solve`: $0\le r$, `Response s [-r,r] μ F`, $|F(x,0)|\le\mu r$ on $s$ $\Rightarrow$ $\exists d$, $F(x,d(x))=0$ for $x\in s$, $d(s)\subseteq[-r,r]$, $d$ continuous on $s$ (`Response.inverse`: $|b-a|\le|F(x,b)-F(x,a)|/\mu$; existence by `intermediate_value_Icc`).
FORMAL `Advance.lean:78-86` (`Income`): hypotheses `pos : ∀ x∈s, 0 < target Q x 1 ∧ 0 < target Q x V`; `surplus`: $|\mathrm{predictor}(x)\,\mathrm{kinetic}(V)+\mathrm{inChannels}(0,V)-\mathrm{contrast}(\mathrm{target}\,Q,V,x)|\le|\mathrm{Site}|\cdot\mathrm{funds}$; `slow`; `catalog`.
FORMAL `Advance.lean:55-57` (`Usable η N m p V`): `flags threshold V = ∅` and $|\mathrm{Site}|\,\eta_{J(m)}\theta_m^2\le\mathrm{kinetic}(V)$.
FORMAL `Advance.lean:157-161` (`correct`; status used): `PricedReset`, `Usable`, `Income`, `Curve (budget (m+1)) Q s`, `Lives` $\Rightarrow$ $\exists d$: `Response s window (kinetic(V)/2) residual`, `Zeroes`, `ContinuousOn d s`, `Curve (budget m) T s`, and $T_x.\mathrm{eval}(\mathbf 1)=\mathrm{target}_x(\mathbf 1)$, $T_x.\mathrm{eval}(V)=\mathrm{target}_x(V)$, $T=$ `install (target Q) (predictor) d`.
FORMAL `Advance.lean:175-178` (`advance`; status used, immediate user `AnalyticBridge.VerifiedReset.Return.reset`): additionally $m<N$ and `Remainder` (fields `shape : ShapeControl`, `forced`, `recipe`; `Advance.lean:97-103`) $\Rightarrow$ $\exists d$, `Curve (budget m) T s ∧ ∀ x∈s, B.Move N m p (T x) (Q x) ∧ |d x| ≤ width`.
(`width ≤ 1`: `q.unit`, `Advance.lean:189`.)
$$\beta(m)=\beta(m{+}1)+\alpha_{N,m}+d,\qquad |d|\le\mathrm{width}\le1,\qquad v(m)=\frac{\log(\mathrm{push}_{\beta(m+1)}\mathrm{eval}_{m+1})(\mathbf 1)}{|\mathrm{Site}_m|}.$$
FORMAL `S/YM/PCalc/Band.lean:49-55` (`Directed.Move N m p u v`): `ident : u.eval = (op m p).push v.beta v.eval`; `step`; `bundle`; `forced`; `δ : |u.beta - v.beta - B.kin.alpha N m| ≤ 1`.
FORMAL `Band.lean:57-63` (`links`): `Move` + (K) $\Rightarrow$ `Relays` with `drift : |v.beta-u.beta-s_G log L_m| ≤ drift`, i.e. (T).

## 4. The one-loop coefficient

### 4.1 Lattice quantity

FORMAL `S/YM/Next/STATIONARY/Spectral/AuxReferences.lean:46,138`: `fineMag := (1/2)*Real.log (rankAux U p R μ).det - Real.log (grenade μ U).det`; `PoleTest x := fineMag (input G n x) p R μ`.
FORMAL `S/YM/Next/STATIONARY/Loops/Fourier.lean:427-431,446,453` (`Award`, `Awards`, `Ticket.award : Ticket F U → IsUnit (U 0).det → Awards F.figure (fun z => Real.log (U z).det)`, `profitable`).
FORMAL `S/YM/Next/STATIONARY/OneLoop/Lattice.lean:324-333`:
```lean
def quarry : KindG G := (matina G).rear.pay (matina G)
def coring : KindG G := (quarry G).plus (chisel G μ)
def granary (T : KindF G) := T.plus ((matina G).pay (matina G).rear)
def massif (T : KindF G) : KindF G := (granary G T).plus (graniteF G μ)
def amena (G : Gauge) (S : KindF G) : Award G := ((↑(1/2:ℝ)):ℂ) • (massif G μ S).figure-(coring G μ).figure
```
FORMAL `S/YM/Next/STATIONARY/Films/LeadingRay.lean:442,699`: `leapTip f u v x := speedy (pressLens f x v v) 2 u`; `alphaPay i f := 2*(leapTip f (step 0) 1 ![i,i]).re`.
FORMAL `S/YM/Next/STATIONARY/OneLoop/Bubbles.lean:154-155`: `strolls p k := (1/2)*flareY 2 (fun t => p (axes (t • step 0)) (axes k))`, `keelRay u b := strolls (u (coord 1,b) (coord 1,b))`; `flareY n u := iteratedFDeriv ℝ n u 0 1` (`OneLoop/Weights.lean:16`).
FORMAL `S/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean:23-28,136` (`polar_clock`; hyp. `∀ i j, Firm σ C (starTrack (F i j))`):
$$\alpha^{\rm lat}_b(F):=\texttt{alphaPay}\ b\ (\texttt{profitable}\ F)=\frac{1}{(2\pi)^4}\int_{(-\pi,\pi]^4}\mathrm{Re}\,\kappa_F^b(k)\,d^4k,\qquad \kappa_F^b(k)=\tfrac12\,\partial_t^2\big|_{t=0}F_{(1,b),(1,b)}(te_0;k).$$
DERIVED (`Lattice.lean:324-333`, `AuxReferences.lean:46`, `Fourier.lean:427-453`, `OneLoop/Leading.lean:132-133` `ghostC`, `vectorC`; docstring `Bubbles.lean:4-7`): $F=$ `amena μ G X` $=\tfrac12(\text{vector fluctuation figure})-(\text{ghost figure})$, the second field derivative of $\tfrac12\log\det(\text{vector Hessian})-\log\det(\text{ghost operator})$ with regulator $\mu$; external momentum along axis $0$, both external legs polarized along axis $1$ with the same colour $b$.

### 4.2 Continuum integrand

FORMAL `OneLoop/Leading.lean:132-133`: `ghostC p k a b x y := -(2*tachy k a+tachy p a)* tintX b x y`; `vectorC p k a b i j x y := deer i j* ghostC p k a b x y + 2*(tachy p j*deer i a-tachy p i*deer j a)* tintX b x y`; `tachy p i = I*p_i`, `tintX b` $=$ matrix of $\mathrm{ad}(e_b)$ (`OneLoop/WilsonVertices.lean:480-488`).
FORMAL `Bubbles.lean:14` (`tintTrace`, hyp. `G.Simple`): $\mathrm{tr}(\mathrm{ad}_{e_b}\mathrm{ad}_{e_b})=-C_G$.
FORMAL `Bubbles.lean:125,127` (`poleVec`, `haloRate`; hyp. of `haloRate`: `G.Simple`, $0<|k|$ with $k=$ `S.lens i`, `S.boost i = step 0`, `S.mark i = (coord 1,b)`; `halo_ghost` $=$ `haloC S hurr`, `halo_vector` $=$ `haloC S herr`, `OneLoop/Leading.lean:251-252`):
$$P_G(k)=4C_G\Big(\frac{k_1^2}{|k|^6}-\frac{4k_1^2k_0^2}{|k|^8}-\frac{1}{|k|^4}\Big),\qquad \partial_t^2\mathrm{tr}\,\mathrm{halo}_{\rm ghost}(t)\big|_0-\tfrac12\,\partial_t^2\mathrm{tr}\,\mathrm{halo}_{\rm vector}(t)\big|_0=2P_G(k).$$
FORMAL `Bubbles.lean:276-279` (`Waves1`, `Waves2`, `astronomy`; hyp. `V.fees η C`, `V.grey`, `0<ε`, `0<η`, `G.Simple`): $\exists A,D\ge0$ such that for every `p : Orion V η D ε A` (regulator $\mu=$ `p.μ`, colour `p.a`, $\kappa=$ `keelRay (amena p.μ G (p.l.combine V).cast) p.a`):
$$|\kappa(k)|\le\frac{A}{(|k|+\mu)^4}\ (k\in[-\pi,\pi]^4),\qquad |\kappa(k)-P_G(k)|\le\frac{D}{|k|^3}+\frac{D\mu^2}{|k|^6}\ (k\in[-\pi,\pi]^4,\ \mu\le|k|).$$

### 4.3 Integrals

FORMAL `MomentumIntegral.lean:174,200,270,282,292` on the shell $\{\mu<|k|\le1\}\subset\mathbb R^4$, $0<\mu\le1$:
$$\int\frac{d^4k}{|k|^4}=2\pi^2\log\mu^{-1},\qquad \int\frac{k_i^2}{|k|^6}=\frac14\int\frac{1}{|k|^4},\qquad \int\frac{k_i^4}{|k|^8}=3\int\frac{k_i^2k_j^2}{|k|^8},\qquad \int\frac{k_i^2k_j^2}{|k|^8}=\frac1{24}\int\frac1{|k|^4}\ (i\ne j).$$
FORMAL `MomentumIntegral.lean:326` (`poleSpin`):
```lean
lemma poleSpin (h : 0<μ) (he : μ≤1) : cartWeight*(∫ x in orbShell μ,poleVec G (exileE x))= -G.slopeConstant*Real.log μ⁻¹
```
$$\frac{1}{(2\pi)^4}\int_{\mu<|k|\le1}P_G=\frac{4C_G}{16\pi^4}\Big(\frac14-\frac4{24}-1\Big)2\pi^2\log\mu^{-1}=-\frac{11C_G}{24\pi^2}\log\mu^{-1}.$$
FORMAL `MomentumIntegral.lean:344-347` (`costZone`, `absoluteGeode`; hyp. `Firm`, $A,D\ge0$, $0<\mu\le1$, `Waves1 A μ`, `Waves2 D μ`):
$$\big|\alpha^{\rm lat}_b+s_G\log\mu^{-1}\big|\le\frac{1}{(2\pi)^4}\Big(A\frac{\pi^2}{2}+A\,\mathrm{vol}\big((-\pi,\pi]^4\big)+3\pi^2D\Big).$$
DERIVED (proof body `:346-409`): split $(-\pi,\pi]^4=\{|k|\le\mu\}\cup\{\mu<|k|\le1\}\cup\{|k|>1\}$; first and third by `Waves1`, shell by `Waves2` and `peel_p` (`:204`).

### 4.4 Passage to the step data

FORMAL `S/YM/Next/STATIONARY/Level/Transition.lean:20-23`:
```lean
def HorizCalc (G : Gauge) (σ ε C Z τ A : ℝ) := ∃ L_min : ℕ, ∃ D : ℝ, 0≤D ∧ ∀ L : Side,L_min ≤ L.val → Odd L.val →
    ∀ (m : ℕ→Side), Tendsto (fun i => (m i).val) atTop atTop → ∀ (B : Bed) (p : Clip) (R : PathData G) Λ, R.Bounds p τ A Λ → Attached B R → B.metric.strip σ C → p.direct ≤ Z → (∀ n,Floor B p n ε C) → (∀ i,Bid.Sworn B (m i) G) →
      ∃ Y : Picture G 1, ∃ v E : ℝ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ i j, Firm v E (Y i j)) ∧ (∀ i, Recorded Y (PoleTest p R (inch L) (n:=m i)) (cents (m i)*e i)) ∧ ∀ i,
          |alphaPay i Y + G.slopeConstant*Real.log L.val| ≤ D
```
Quantifier order: $\exists L_{\min},\exists D\ \forall L\ \forall(\text{volumes }m_i\to\infty)\ \forall(\text{path data})\ \exists Y$; $D$ independent of $L$; regulator $\mu=$ `inch L` $=1/L$.
FORMAL `Level/Recurse.lean:115`, `FullPlanned.lean:17` (`Fluent G := ∀ σ ε C Z τ A, … → HorizCalc G σ ε C Z τ A`; `pouring : G.Simple → Fluent G`; status used). In the proof: $L_{\min}=1$, $D=$ `cartWeight*costZone a b` with $a,b$ from `astronomy` (`FullPlanned.lean:24-27,50-51`).
FORMAL `Level/Transition.lean:86-91,93` (`Transition`, `transition_cap`): given `HorizCalc`, $\exists d,\gamma,u,\dots$ such that each admissible step has $Y$ (new `PathData`), $\alpha$ with `Y.row = rowPath T`, `|α+s_G log P.L|+1 ≤ d`, `ClassicalMatch`, `FiniteBound … α …`.
FORMAL `Level/Recurse.lean:170-171,301-304`, `FullPlanned.lean:59-66` (`Bubble.earns`, `FullPaths.linked : K.Planned Q`, `geared`; status used): $\exists U:$ `Kin W Y`, `FullPaths U Q`, whence (K). Quantifier chain of `geared` (hyp. `G.Simple`, `B : MapPrices`, `K : KernelChoices`, $B_0\ge0$): $\exists\sigma>0,A\ge0\ \forall\tau,A'$ ($0<\tau\le\sigma$, $A\le A'$; all $\mathbb N\to\mathbb R$) $\exists d\ge0,\gamma>0,u\ \forall s$ (`Sheet`, `s.kernel = K`, `Buys s τ A' d u B₀`) $\forall L$ (`Rolls s`) $\exists V,\eta$ (`BudgetGap s L B η`) $\forall\Theta\ \exists\Delta\ \forall D,T,M$ ($\Delta\le$ `D.betaEntry`, $V\le$ `D.shells`) $\forall Q$ (`Q.η = η`, $1\le$ `Q.Γ`, `Q.c` $\le\gamma$) $\forall a$ (`Paid M a`) $\forall X,W$ (`Craft.Rack a B X`, `Bid.Retained W X`) $\forall Y$ (`LocalRatio Y`) $\exists U$.
DERIVED: $\delta_j$ is a field of the stage profile fixed before the block sizes (`Stage.drift`, `History.lean:43-52` "Chosen before `L`"; `Buys.gradient : d j ≤ (s.profile j).drift`, `Recurse.lean:360-363`); block sizes are then chosen by `Rolls.exists_rolls` (`S/YM/Price/Intent.lean:79`) so that (`Large.kick`, `Large.slow`, `Intent.lean:43-44`)
$$\frac{\delta_j}{\log L_j}\le\frac{s_G}{4},\qquad \frac{\delta_j}{\log L_j}\le\frac1{j^2}\qquad(j\ge\texttt{first}).$$

### 4.5 `S/YM/Push/LOOP_COEFFICIENT`

DERIVED (`declaration-usage.tsv`): 3877 of 3889 declarations of modules `YM.Push.LOOP_COEFFICIENT.*` have status `outside`; the 12 used are in `Frequency`, `Tangent`, `LogDet`, `Joint` (none carries the slope).
FORMAL `S/YM/Push/LOOP_COEFFICIENT/ContinuumTrace.lean:87`: `annular G k := 4 * G.casimir * (k 1^2 / ‖k‖^6 - 4*(k 1^2*k 0^2 / ‖k‖^8) - 1/‖k‖^4)` (same integrand as `poleVec`).
FORMAL `LOOP_COEFFICIENT/History/Approvals.lean:25-26` (`Permitted`, outside), `History/Ledger.lean:33-34` (`edge`, outside): contain `|α + G.slopeConstant * Real.log (a.S.block m).val|+1 ≤ drift`.
DERIVED: `LOOP_COEFFICIENT/Annulus.lean:22-34`: `Accuracy` is defined, its namespace section contains no lemma.

## 5. Determination of the bare coupling

### 5.1 Target and bands

FORMAL `History.lean:234-240`:
```lean
structure Selected : Prop where
  path_shared (N p q m : ℕ) : m ≤ N → (A.rep N p m).path = (A.rep N q m).path
  represents (N p m : ℕ) : m ≤ N → A.Conv N p m
  starts (N p : ℕ) : (A.rep N p N).v = 0 ∧ (A.rep N p N).eval = bare (A.β N p N)
  steps (N p m : ℕ) : m < N → A.Transfer N p m
  reaches (N p : ℕ) : A.β N p 0 = A.levels.clock.bar
  running : A.Running
```
FORMAL `History.lean:218` (`Conv.band`): $\beta_{N,p}(m)\in[\hat\beta_m/2,\,2\hat\beta_m]$.
FORMAL `S/YM/Shoot/Reach.lean:57-61`: $\mathrm{floor}_m=\bar\beta+\tfrac{s_G}{2}t_m$, $\mathrm{ceil}_m=\bar\beta+2s_Gt_m$; `limits` (hyp. `G.Simple`): $[\mathrm{floor}_m,\mathrm{ceil}_m]\subseteq[\hat\beta_m/2,2\hat\beta_m]$.
FORMAL `Reach.lean:70-71`: `Drifting a := ∀ i, (a.params (i+1)).drift / Real.log (a.S.block i).val ≤ G.slopeConstant/4`; `Drifting.pay` (`:73`): `Paid B a → Drifting a`.
FORMAL `S/YM/Price/Intent.lean:123-128,148`: $\bar\beta=$ `Bar.value`, `1 < value`, `betaEntry first ≤ value`, $\forall x\ge\bar\beta$: $x^{-1/2}e^{(\log\log x)^2}\le1$.

### 5.2 Inputs of the shooting

FORMAL `S/YM/Shoot/Criteria.lean:51-56` (`Curve P T X`): $x\mapsto T_x.\beta$, $x\mapsto T_x.v$ continuous on $X$; address lists constant on $X$; $\forall\varepsilon>0$, $x\in X$: `deviation P (T x).activities (T y).activities ε` for $y\to x$ in $X$.
FORMAL `Criteria.lean:88-91,93-96,99-106`:
```lean
structure Issues (N p) : Prop where
  initial : ∃ F, Curve (a.budget N) (n:=a.S.side N p) F (band a N) ∧
      ∀ β∈band a N,(F β).beta=β ∧ Lives R N N p (F β) ∧ R.Starter N p (F β)
  advances (m : ℕ) : m < N →
    ∀ l u : ℝ, l ≤ u → ∀ Q, Curve (a.budget (m+1)) Q (Icc l u) →
      (∀ x∈ Icc l u, Lives R N (m+1) p (Q x) ∧ (Q x).beta ∈ band a (m+1)) →
      ∃ T, Curve (a.budget m) T (Icc l u) ∧
        ∀ x∈ Icc l u,Lives R N m p (T x) ∧ R.Relays N m p (T x) (Q x)
```
`Starter`: `u.v=0`, `u.eval = bare u.beta`, `inits : R.first N p u`. `Relays`: `link` (exact push identity), `drift` (T), `continues : R.next N m p u v`.

### 5.3 Argument

FORMAL `Reach.lean:18-20` (`narrow`): $x\le y$, $f$ continuous on $[x,y]$, $f(x)\le d\le u\le f(y)$ $\Rightarrow$ $\exists z\in[x,y],w\in[z,y]$: $f(z)=d$, $f(w)=u$, $f([z,w])\subseteq[d,u]$. Proof: `intermediate_value_Icc`, $w=\inf f^{-1}(u)$, $z=\sup\,([x,w]\cap f^{-1}(d))$.
FORMAL `Reach.lean:81-82` (`gates`; hyp. `Relays N i p u v`, `G.Simple`, `Drifting a`):
$$v.\beta=\mathrm{floor}_{i+1}\Rightarrow u.\beta<\mathrm{floor}_i,\qquad v.\beta=\mathrm{ceil}_{i+1}\Rightarrow \mathrm{ceil}_i<u.\beta.$$
DERIVED (proof `:83-90`): $u.\beta\le v.\beta-s_G\log L_i+\delta\le\bar\beta+\tfrac{s_G}{2}t_i-\tfrac{s_G}{4}\log L_i$; $u.\beta\ge v.\beta-s_G\log L_i-\delta\ge\bar\beta+2s_Gt_i+\tfrac{3s_G}{4}\log L_i$; uses $s_G>0$, $\log L_i>0$.
FORMAL `Reach.lean:112-116` (`steps`; hyp. `R.Issues N p`, `G.Simple`, `Drifting a`, $m\le N$):
$$\exists\,l\le u,\ \exists F:\mathbb R\to\mathrm{Trail}:\ \forall x\in[l,u]\ \mathrm{Competes}\,R\,p\,N\,m\,(F_x);\ \mathrm{Curve}\,(x\mapsto F_x(m))\,[l,u];\ F_l(m).\beta=\mathrm{floor}_m,\ F_u(m).\beta=\mathrm{ceil}_m.$$
DERIVED (proof `:117-154`): downward induction $m=N,N-1,\dots$ (`Nat.decreasingInduction`). Base: parameter $x=$ bare coupling on $[\mathrm{floor}_N,\mathrm{ceil}_N]$ (`Issues.initial`, `(F β).beta=β`). Step: `Issues.advances` gives the level-$i$ curve on the current interval; `gates` at both endpoints; `narrow` applied to $x\mapsto T_x.\beta$ yields a subinterval $[o,e]\subseteq[l,u]$ mapped into $[\mathrm{floor}_i,\mathrm{ceil}_i]$ with endpoint values $\mathrm{floor}_i$ at $o$, $\mathrm{ceil}_i$ at $e$.
FORMAL `Reach.lean:156-157` (`successful`): $\exists T$, `Competes R p N 0 T ∧ (T 0).beta = a.clock.bar` (left endpoint at $m=0$; $\mathrm{floor}_0=\bar\beta$).
FORMAL `S/YM/Shoot/Race.lean:67-68` (`races`; status used, immediate user `PhysicalNext.Repeat.Graces.winnow`): `G.Simple`, `∀ N p, R.Issues N p`, `Drifting a` $\Rightarrow$ `∃ T, R.Stays T ∧ (R.make T).Selected`.
FORMAL `S/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Graces/Eagles.lean:33-47` (`winnow`; hyp. `g : G.Simple`, `R : Factor A` (`:18`); statement `∃ V : Bolt A, Nest R V`): `races` applied to the recipe with `next := Move ∧ Protected ∧ Accurate`, `first := bake.first ∧ HasSlots` (`:35-36`), `Issues` supplied by `hops R` and `faces R` (`:40-45`), `Accurate` rewritten in the proof (`:45`) as $|u.\beta-\mathrm{predictor}|\le\mathrm{width}$; output `Bolt A` (`S/YM/Org/Input.lean:57-62`: `program`, `history`, `sticks`, `choice : Selected`, `moves`).
FORMAL `Band.lean:92-93` (`Directed.holding`, outside; same statement from `Directed.Program`).

### 5.4 Properties of the determination

DERIVED (`Reach.lean`, `Race.lean`, `Root.lean`, `Reset.lean:127-135`, `Advance.lean:157-173`):
- condition imposed at the coarse end: $\beta_{N,p}(0)=\bar\beta$ for all $N,p$; unknown: $\beta_{N,p}(N)$; each $(N,p)$ shot separately (`choose f hf hZ using fun N p => successful …`, `Race.lean:69`).
- existence: intermediate value theorem on a one-parameter family; continuity of $x\mapsto\beta_x(m)$ supplied by `Curve.beta`, which at each step comes from `Response.continuous` (strict monotonicity in the correction $d$ with slope $\mu=\mathrm{kinetic}(V)/2$).
- uniqueness of $\beta_{N,p}$: not stated. `PathActions.lean:25-26`: "Existential; no uniqueness of fitted representations as functions is claimed or used." Monotonicity of $\beta(0)$ in the bare coupling: not stated (`Reset.lean:127-129`: "do not ask for monotonicity in incoming bare beta").
- no contraction mapping is used.
- localization: the statements of `steps`, `successful`, `races` export only `Competes.prices` / `Conv.band`, i.e. $\beta_{N,p}(m)\in[\hat\beta_m/2,\,2\hat\beta_m]$ ($m\le N$). Inside the proof of `steps` the shooting parameter is the bare coupling, $(F_x(N)).\beta=x\in[\mathrm{floor}_N,\mathrm{ceil}_N]=[\bar\beta+\tfrac{s_G}{2}t_N,\ \bar\beta+2s_Gt_N]$ (`Reach.lean:119-130`; level-$N$ entry untouched by `update` at $i<N$, `:138,144`); this is not part of the conclusion (`successful` is existential, `races` uses `choose`). Exported bounds on $\beta_{N,p}(N)$: `Running` (§6) and, for any sequence with $\beta(0)=\bar\beta$ and (T) under `Drifting`, `Camp.traces` with $\delta=0$: $|\beta(m)-\hat\beta_m|\le\tfrac{s_G}{4}t_m$ (§6).

## 6. Running statements and remainders

FORMAL `History.lean:229-230`: `Running := ∀ ε>0, ∀ᶠ m in atTop, ∀ N p, m ≤ N → |A.β N p m - hatBeta m| ≤ ε * A.S.scale m`.
FORMAL `Race.lean:23-24` (`trajectory`): `(∀ i j, H.β i j 0 = bar)`, `(∀ N p j, j<N → H.Transfer N p j)` $\Rightarrow$ `H.Running`.
DERIVED (proof `:25-49`; uses `Fits.driftSmall`, `History.lean:114`, `Fits.deep`): for $i\le N$
$$|\beta_{N,p}(i)-\hat\beta_i|\le\sum_{k<i}\delta_{J(k+1)},\qquad \delta_{J(k+1)}\le\frac{\log L_k}{J(k+1)^2},\qquad J\to\infty\ \Rightarrow\ \sum_{k<i}\delta_{J(k+1)}=o(t_i),$$
uniformly in $N\ge i$ and $p$.
FORMAL `S/YM/UVExtension/Camp/Motto.lean:25` (`traces`; hyp. `Drifting`, $|\beta_0-\bar\beta|\le\delta$, (T) for $i<N$): $|\beta_m-\hat\beta_m|\le\delta+\tfrac{s_G}{4}t_m$, $m\le N$.
FORMAL `RawAxis.lean:15-16` (`zeroUp_bound`; hyp. `C.Makes`, $\varepsilon>0$): $\forall^{\infty}m\ \forall N,p,\ m\le N$: $|\beta_{N,p}(m)/t_m-2b_0|<\varepsilon$.
FORMAL `S/ChallengeSpec.lean:13-14`, `S/HierarchyBridge.lean:16-23` (`WilsonRegularity.running`, `regular`; hyp. of `regular`: `g.IsSimple`, `C.Makes`; the structure field asserts only $\exists s>0$; witness slope $2b_0$ in the proof, `:18`; $\mathrm{mesh}_N=a_N$, `S/PublicWilson.lean:50`, `S/WilsonBridge.lean:20-25`):
$$\exists s>0\ \forall\varepsilon>0\ \forall^\infty N\ \forall p:\ \Big|\frac{\beta_{N,p}}{\log(\mathrm{mesh}_N)^{-1}}-s\Big|<\varepsilon,\qquad s=\frac{11C_G}{24\pi^2}.$$
FORMAL `RawAxis.lean:35-36` (`regulatorRun C N p m := (√(β N p m))⁻¹`; `comparison`, status headline; hyp. `C.Makes`, `G.Simple`, $\forall^\infty i,\ i\le N_i$, $k_i$ arbitrary):
$$\frac{\sqrt{\log a_i^{-1}}}{\sqrt{\beta_{N_i,k_i}(i)}}\xrightarrow[i\to\infty]{}\frac{1}{\sqrt{2b_0}}.$$
FORMAL `S/YM/PertExtension/Running.lean:40-41,59,66,130,145,165` (`extraction` used; `discrete`, `gLedger`, `ratio`, `vanishes` outside). `extraction` (hyp. `C.Makes`): $\forall f$ (`Order`) $\exists g$ (`Order`) $\exists B:\mathbb N\to\mathbb R\ \forall m$: `(f.refine g).limits (fun _ => True) (fun N p => β N p m) (B m)`, i.e. along the refined mesh sequence $\lim_j\beta_{N_j,p}(m)=v_m(p)$ for every $p$ and along the refined period sequence $\lim_kv_m(p_k)=B(m)$ (`S/YM/Extraction/Orders.lean:61-64`); subsequential (compactness of the band, `compact_diag`, `:27-36`), no convergence of the full sequence. Under the hypothesis `isLimit C f B` (`:59`; `Tendsto (β · · m) f.fuse (𝓝 (B m))` for all $m$), `C.Makes` (and `G.Simple` for `ratio`, `vanishes`): $B(m)/t_m\to2b_0$; $g(\mu):=B(m(\mu))^{-1/2}$, $m(\mu)=\min\{m:\log\mu\le t_m\}$; $g(\mu)\,(2b_0\log\mu)^{1/2}\to1$; $g(\mu)\to0$ ($\mu\to\infty$). `close_mesh` (`:95`) uses `Fits.mesh` $=$ `Gentle`: $\log L_m/t_m\to0$.
FORMAL `R/checks/CommonScaleAudit.lean:67-76` (`calibrated_reset`, from `Spec.Final.calibration`): $\exists\alpha:\mathbb N\to\mathbb N\to\mathbb R$, $\forall N,m,p,\ m<N$: $|\beta_{N,p}(m)-\beta_{N,p}(m{+}1)-\alpha_{N,m}|\le1$ ($\alpha$ independent of $p$).

Not asserted (DERIVED from the cited docstrings): two-loop coefficient or any $O(1)$ control of $\beta_{N,p}(m)-\hat\beta_m$ (`History.lean:31-33` "do not infer any usual beta-function claim beyond `Running`"; `R/checks/AcceptanceSpec.lean:19,130` "two-loop/all-orders matching … not clauses"); `KernelUVAsymptoticallyFree` (with $b_1/b_0^2=102/121$, `R/checks/ImportedAFSpecification.lean:27-38`) is defined and not proved in `R/checks/AFSourceBridge.lean` (only `kernelUVPowerLaw`, `:62-67`, and `leading_all_directions`, `:48-50`, limit $3\dim G/\pi^4$); convergence along other spacing sequences; independence of $p$ of $\beta_{N,p}$.

## 7. Common scale and calibration statements

FORMAL `S/YM/Spec/Closed.lean:58-61`:
```lean
def Calibrated (C : Family G) : Prop :=
    ∃ (S : Sheet G) (D : Rolls S) (T : Protection D) (W : Delays T) (Y : Bar W) (I : Wait Y)
        (O : ChartRatio G) (K : MapPrices) (P : PostCost D) (B : Directed G I O K P) (F : ℕ → ∀ p, Trail B.a p),
      B.bake.Stays F ∧ C.path=B.bake.make F ∧ ∀ N m p, m<N → B.Move N m p (F N p m) (F N p (m+1))
```
`Spec.Final.calibration : Calibrated C` (`Closed.lean:65`); `YangMills.constructed` returns `C.Makes ∧ WilsonRegularity (wilsonFamily C) ∧ … Spec.Calibrated C` (`S/Construction.lean:16-27`).

FORMAL `R/checks/CommonScaleAudit.lean` (namespace `YMReview.CommonScale`; `C : Family G`, `h : C.Makes`):

| line | name | statement |
|---|---|---|
| 14 | `reference_spacing` | `C.S.a 0 = 1` |
| 16 | `physical_side` | $a_N\,n_{N,p}=P_p$ |
| 23 | `reference_coupling` | $\beta_{N,p}(0)=\bar\beta$ |
| 27 | `same_reference_coupling` | $\beta_{N,p}(0)=\beta_{M,q}(0)$ |
| 31 | `positive_common_reference` | $\exists\beta_{\rm ref}>0\ \forall N,p:\ \beta_{N,p}(0)=\beta_{\rm ref}$ |
| 36 | `shared_kinetic_paths` | $m\le N\Rightarrow$ `(rep N p m).path = (rep N q m).path` |
| 40 | `normalized_kinetic_metric` | $m\le N\Rightarrow$ `metric_zero` of `(rep N p m).path` |
| 44 | `normalized_loop_jets` | $m\le N\Rightarrow$ `loop_jets` |
| 48 | `normalized_regular_remainders` | $m\le N\Rightarrow$ `RegularFamily` (incl. `E i 1 = 0`) |
| 52 | `reference_insertion` | $\mathrm{ref}(d)\le N\Rightarrow$ `((factory d N p).entries (ref d) (terminal.symm v)).x = v` |
| 57 | `same_insertion_readout` | equality of the previous readout for $(N,p)$, $(M,q)$ |
| 67 | `calibrated_reset` | §6 |

File header (`:3-5`): "These statements concern the submitted RG normalization, not an independently defined observable coupling, a scheme-independent Lambda, or IR uniqueness."
FORMAL `S/YM/Source/Construction.lean:62,65-67` (`Makes.calibrated`, `Family.normalized`): source of `reference_insertion`.
FORMAL `R/checks/AcceptanceSpec.lean:34-59` (`LatticeAndScale`): fields `finite_law` (`MeasurePreserving configEquiv (ymMeasure … (C.beta N p/(g.n+1)) …) (wilsonLaw g (C.side N p) (C.beta N p) probHaar)`), `reference_spacing`, `physical_side`, `common_coupling`, `shared_kinetic_paths`, `insertion_readout`, `calibrated_reset`; $\beta_{\rm submission}=D\,\beta_{\rm lgt}$ (`R/docs/examples/LatticeAndScale-20261028.lean:47,55-59`).

Positive lattice probe. FORMAL `R/checks/TwoPointPhysicalObservable.lean:133-137,139-148` (`MassLimit`, `mass_limit`; hyp. `G.Simple`, `Integration.ManuscriptTraceTests.Tests F hG`, full-UV/ordered limit):
```lean
def MassLimit : Prop :=
  ∃ (t : Test 2) (M : ℝ), 0 < M ∧
    (Order.mk Sequence.full o.per).limits (fun p => suitable C.S p t)
      (fun N p => NonzeroScale.massMagnitude 8
        (Order.smears C N p (Trace.unlabel (center F)) t)) M
```
$$\exists t,\ M>0:\quad \lim_{k}\lim_{N\to\infty}\big|C_{N,p(k)}(\Theta,\Theta;t)\big|^{1/8}=M,\qquad \texttt{massMagnitude}\ D\ z=\|z\|^{1/D}.$$
FORMAL `TwoPointPhysicalObservable.lean:44-56,58-79,81-98` (`phaseValue_nonneg`, `phaseValue_continuous_and_average`, `unselected_positive_of_selected`): per-phase value $\ge0$ (via `Trace.gram_value`), continuity in the phase, barycenter identity, phase measure of full support $\Rightarrow$ $0<\mathrm{Re}\,S^{\rm mix}_2(\Theta,\Theta;r)$ from $0<\mathrm{Re}\,S^{\xi^*}_2(\Theta,\Theta;r)$.
FORMAL `:100-112` (`selected_positive_somewhere`): from the leading trace law (`h.shortDistance`, `h.positive`).
`R/docs/examples/LatticeAndScale-20261028.lean:147-148`: "not a canonical, phase-independent intrinsic scale … not a spectral mass, a mass gap, or a convergence rate."

## 8. Assessment statements

ASSESSMENT §4.3, Theorem 4.1 eq.(7): $\lim_{N\to\infty}\sup_p\big|\beta_{N,p}/\log(a_N^{-1})-11C_{\mathfrak g}/(24\pi^2)\big|=0$; pointer `YangMills.WilsonRegularity.running`.
ASSESSMENT §4.3: "The proof defines an explicit RG map for the leading (marginal) terms in the action, following the general approach of Balaban but with many improvements such as a gauge fixing invariant under discrete lattice symmetries. This agrees with the standard one-loop RG, and bounds on the irrelevant terms are shown to propagate through this map."; "there is no universality result for the types of sequences of spacings".
ASSESSMENT §7.4: $b_0=11C_{\mathfrak g}/(48\pi^2)$; $g_W(r)$ := inverse square root of the normalized action coefficient after blocking to the first lattice spacing below $r$, $N\to\infty$, subsequential $p$; Theorem 7.2: $g_W(r)>0$, $\log(1/r)\,g_W(r)^2\to1/(2b_0)$ ($r\downarrow0$); "does not prove $g_W(r)$ is independent of the subsequential infinite-volume limit"; a second coupling from separated continuum correlations with ratio to $g_W$ tending to one.
ASSESSMENT §11 [A5]: (1) $a(0)=1$; (2) $\beta_{N,p}(0)=\beta_{\rm ref}>0$; (3) kinetic normalization (identity quadratic coefficient); (4) insertion normalization at level $r(d)$ for $N\ge r(d)$; eq.(23) $\lim_k\lim_N|C_{N,p(q(k))}(\Theta,\Theta;f)|^{1/8}=|S_2^{\rm mix}(\Theta,\Theta;f)|^{1/8}>0$.
ASSESSMENT appendix (`YangMills.WilsonRegularity.running`): "$b_*=2b_0=11C_{\mathfrak g}/(24\pi^2)$"; pointers `YM.Pert.Asymptotics.b0; YM.Gauge.casimir`.
DERIVED: Theorem 7.2 corresponds to `PertExtension.Running.ratio` (status outside) and to the headline `Pert.Asymptotics.comparison`; the Lean statement of the second (correlation-defined) coupling and of its ratio to $g_W$ was not located (see Not read).

## 9. Dependence on the pure-gauge measure

(i) Positivity of the Boltzmann weight / probability law.
- `S/YM/Wilson/Law.lean:58-59,76,87-89`: `bare_pos`, `partition_pos`, `IsProbabilityMeasure (law G n β)`.
- `S/YM/RG/Block.lean:53-80,158-163,165`: `penaltyWeight = exp(…)`, `likelihood_pos`, `density_positive`, `IsKernel.positive`, `.total`; `S/YM/RG/Push.lean:37` `push_integral`; `History.lean:158,242` `transition_mass`, `partition_eq`.
- `History.lean:176-179`: density represented as `exp(exponent) * gas` with real `exponent`.
- `S/YM/UVNext/COUPLING_RESET/Reset.lean:50-51,94,99-101`: `contrast`, `scalar` are `Real.log` of the pushed density at $\mathbf 1$ and at $V$; `eval_install`, `passes` require `0 < H x 1`, `0 < H x V`. `Advance.lean:81` `Income.pos`.
- `S/YM/PCalc/Loop.lean:32,36-37,46-49,64`: `LocalRatio.pos`, `.actual` (Haar density $>0$ in the exponential chart), `thermal` uses `Real.log det`, `FiniteBound.branch : 0 < det hessian`. `S/YM/PCalc/Chart.lean:100` `PriceGap` (positive-definite Hessian). `S/YM/Next/STATIONARY/Spectral/AuxReferences.lean:46` `fineMag` (`Real.log` of two determinants).
- `S/YM/Push/BETA_TRANSPORT/Curve.lean:12-13`: "No positivity assumed for a general lawful Rep on an arbitrary input band."
- `R/checks/TwoPointPhysicalObservable.lean:81-98`: `IsProbabilityMeasure`/`IsOpenPosMeasure` of the phase measure, `integral_pos_of_integrable_nonneg_nonzero`.

(ii) Absence of Grassmann variables.
- `S/YM/Wilson/Law.lean:55`: `prior G n := Measure.pi (fun _ => G.probHaar)` on `Config G n` (link variables only); `S/PublicWilson.lean:29-33` `wilsonLaw`.
- `S/YM/RG/PathActions.lean:37-53,84-86,150-154`: all terms of `PathData` are polynomials in Ad-transported curvature slots.
- `S/YM/RG/Block.lean:77-79`: `push` integrates over `Config G f` only. `S/YM/PCalc/Chart.lean:56-60`: fluctuation variables `AxisChart G B := B.Free → G.Color`.
- `S/YM/PCalc/Loop.lean:46-49`, `S/YM/Next/STATIONARY/OneLoop/Lattice.lean:333`, `OneLoop/Bubbles.lean:125-127`: one-loop input $=\tfrac12\log\det(\text{vector})-\log\det(\text{ghost})$ (+ Haar Jacobian); `poleVec` contains exactly these two contributions.
- `S/YM/RG/History.lean:165-171`: `Rep` has fields `path, clip, activities, p, beta, v` only.

(iii) Reflection positivity of a bosonic measure.
- Not used in §§2-6 (no occurrence in the files read for the coupling flow).
- `R/checks/TwoPointPhysicalObservable.lean:44-56` (`phaseValue_nonneg` via `OS.schwinger_ready`, `Trace.gram_value`): positive probe.

(iv) Specific coupling slope.
- Definition: `S/YM/Gauge/Colors.lean:184`. Sign $s_G>0$: `Casimir.lean:174`; used in `Reach.lean:60-68` (`limits`), `:81-90` (`gates`), `Intent.lean:53-77` (`Rolls.eventually_large`, `:72`), `RawAxis.lean:42`, `PertExtension/Running.lean:146,168`.
- Value: `History.lean:79` (`hatBeta`), `:225` (`Transfer`), `Reach.lean:57-58,71` (`floorBeta`, `ceilBeta`, `Drifting`), `Intent.lean:43` (`Large.kick`), `Loop.lean:110` (`kinetic`), `Level/Transition.lean:23,90` (`HorizCalc`, `Transition`), `Level/Recurse.lean:171` (`Bubble.earns`), `Further/PHYSICAL_PERIOD_LIMIT_F933/Issuer.lean:80` (`Sensors.readout`), `OneLoop/MomentumIntegral.lean:326,338,347` (`poleSpin`: `unfold Gauge.slopeConstant cartWeight; field_simp; ring`), `RawAxis.lean:13`, `S/HierarchyBridge.lean:18`.
- Numerical origin: coefficients $\tfrac14,\tfrac1{24},1$ in `MomentumIntegral.lean:270,292,200` and the prefactors $4C_G,\,1,\,-4,\,-1$ of `poleVec` (`Bubbles.lean:125`), from `ghostC`/`vectorC` (`OneLoop/Leading.lean:132-133`) and `tintTrace` (`Bubbles.lean:14`).

(v) Absence of a relevant parameter.
- `History.lean:165-171`: scalars of `Rep` are `beta`, `v`; `PathActions.lean:161-169`: `metric_zero`, `loop_jets` remove the remaining zero-momentum quadratic freedom.
- `Reset.lean:43-58`, header docstring `:13` ("Recover the two scalars"): reset solves for one real correction $d$ (+ $v$) using one probe configuration $V$; `Root.lean:27-31,60` one-dimensional `Response`/`intermediate_value_Icc`.
- `Reach.lean:18-49,112-159`: shooting parameter $x\in\mathbb R$, `narrow` and `intermediate_value_Icc` on intervals; `Criteria.lean:51-56` `Curve` indexed by a subset of $\mathbb R$; `Criteria.lean:63` single band per level.
- `History.lean:234-240`: `Selected.reaches` is a single scalar condition; `Calendar` (`:64-73`) carries the single reference number `bar`.

(vi) Restriction to gauge-invariant bosonic observables.
- `PathActions.lean:99,179`: `Atom.Invariant`, `Bounds.invariant`; `S/YM/RG/Activities.lean:78` `ForcedFamily.sym : GaugeInvariant (A.K i)`; `History.lean:126-128` `BlockControl.gauge`; `:122-125` `BlockControl.symmetric` (signed lattice symmetries); `PathActions.lean:240-242` average over `Signed`.
- `S/YM/Source/Construction.lean:104` `Family.invariant` (insertions gauge invariant); `S/ChallengeSpec.lean:16-18` `WilsonRegularity.invariant`.
- `Reset.lean:50-51`, `Advance.lean:55-57`: reset probes are values of the density at configurations $\mathbf 1$ and $V$ (functions of link variables).
- `R/checks/TwoPointPhysicalObservable.lean:133-137`: probe uses `Trace.unlabel (center F)` (centered trace field, degree 4).

## Not read

- `S/YM/AnalyticBridge/VERIFIED_RESET_STEP/*` (32 files), `S/YM/AnalyticBridge/RESET_INCOME_PORT/*`: producers of `Income`, `Remainder`, `PricedReset`, `Usable` on the actual trajectory (only `rg` hits `Advance.lean:39`, `Downstream.lean:71`, `Income.lean:51`).
- Producer of `Directed.Program` / `Recipe.Issues` on the actual family beyond `Graces/Eagles.lean:20-47`; `faces`, `Spring`, `hops` internals; `S/YM/UVExtension/Case.sailsV`, `PhysicalNext.ThroughLaunch.sailsV` (immediate users of `pouring`, `geared`).
- `S/YM/Next/STATIONARY/OneLoop/{Lattice,Propagators,Weights,WilsonVertices}.lean` bodies (lattice propagators/vertices; `Rally.register`, `Rally.shell`, `Fleet`, `HouseWord.done`, `saunter`, `vintageWilson` only by statement); `Level/SliceGate.lean`; `Level/Recurse.lean:200-393` proofs; `Loops/*`, `Films/*`, `Spectral/*` except the cited definitions.
- `S/YM/Further/PHYSICAL_PERIOD_LIMIT_F933/*` except `Issuer.lean:1-215`; relation between `Issuer.expedition` (hyp. `Sensors`) and `Stationary.geared` in the used chain.
- `S/YM/Push/LOOP_COEFFICIENT/*` except `ContinuumTrace.lean:1-90`, `Annulus.lean`, `History/{Approvals,Ledger,Invoice}.lean`, outlines of `OneLoop.lean`, `Coefficient.lean`, `Emit.lean`.
- `S/YM/Push/BETA_TRANSPORT/*` except `Curve.lean:1-30`.
- `S/YM/RG05Readout/*`: only headers of `Weave/Bare.lean`, `Offsets/Predict.lean`, `Grants/Price.lean` and `module-usage.tsv` counts (134 of 2640 declarations used); by the headers it concerns insertion readout, not the coupling.
- `S/YM/Pert/*` except `Asymptotics/RawAxis.lean`, `FirstTarget.lean`, `Position/Four.lean:1-70`, `Parity/End.lean`; in particular `Pert/Construction.lean`, `Weak.lean`, `Deeper.lean`, `Lifted.lean`, `Pert/Position/Crest.lean` (`finite_leading`), `Parity/EvenLow.lean` (`low_read`), and any Lean statement of the correlation-defined coupling of assessment §7.4.
- `S/YM/PertExtension/*` except `Running.lean` (headers only for `TopCalibration`, `BarePrescription`, `BareChart`, `Normalized`, `Uniform`, `Series`, `PTBills`, `Aspiration`).
- `S/YM/TraceExtension/Chart/Nectar.lean:61`, `Link/Rad.lean:87` (`4*d2 G/G.slopeConstant=-1`), `Slate/Pony.lean:58` (`Loft.landPay G/12 = -G.slopeConstant`): seen only as `rg` hits.
- `S/YM/Price/Intent.lean:160-end` (`Paid.run` etc.), `S/YM/Price/Waits.lean`, `S/YM/PREC/Stacks.lean` (`Horizon`, `Towers`, `MapPrices`, `Attached`), `S/YM/RG/{Masks,Patch,Measurable,Bounded}.lean`, `S/YM/RG/Activities.lean` bodies.
- `R/checks/NonzeroPhysicalObservable.lean` (only `:19-25,80-93` via `rg`), `R/checks/CombinedAcceptance.lean` (only `:25-38,104`), `R/checks/LGTWilsonBridge.lean`, `R/docs/examples/OctoberChain.lean`, `R/evidence/`, `R/verification/`.
- Assessment sections other than §3 (conventions), §4 (to 4.3), §7.2 (end)-§7.4, §11, appendix entry `WilsonRegularity`.
- Project main checkout (`lattice-susy-4d`): not consulted.

## Pointer check (separate agent)

Method: each cited file opened at the cited lines (`sed -n`, `grep -n`); usage status read from `S/verification/declaration-usage.tsv`. Verdicts: CONFIRMED / CORRECTED (text above edited in place) / NOT FOUND. No item was NOT FOUND.

| # | item (section) | pointer opened | verdict | remark / correction |
|---|---|---|---|---|
| 1 | `casimir`, `slopeConstant`, `trace_color`, `trace_adjoint`, `casimir_pos`, `slopeConstant_pos` (§1) | `Colors.lean:71,180,184`; `Casimir.lean:140,160,174` | CONFIRMED | hyp. `G.Simple` on the three `Casimir.lean` statements as stated. |
| 2 | $C_G=2N^2$, $s_G=11N^2/(12\pi^2)$ for $SU(N)$ (§1, DERIVED) | `Colors.lean:71-72,136-154` | CORRECTED | arithmetic confirmed (uses `colorMat_ad`, `Colors.lean:152`, pointer added). The parenthetical "`rg casimir` over top-level files returns nothing" was false: hits `HierarchyBridge.lean:19`, `TraceBridge.lean:28` (both `casimir_pos`); no concrete evaluation of $C_G$ found (`ConcreteSU2.lean`: no occurrence). |
| 3 | `Rep`, `exponent`, `eval` (§2) | `History.lean:165-178` | CONFIRMED | |
| 4 | `principal`, `inChannels`, `baseTerm`, `clipped`, `metric_zero`, `loop_jets`, `Bounds.metric/loop_normal` (§2) | `PathActions.lean:158-169,181,185,218-224,236-242` | CONFIRMED | |
| 5 | `kinetic`, `channels_split` (§2) | `Push/BETA_TRANSPORT/Curve.lean:22-27` | CONFIRMED | |
| 6 | `Kin.Planned.peak`, `.initial`; `Selected.starts`; `bare`, `energy`, `price` (§2) | `Loop.lean:100-102`; `History.lean:237`; `Law.lean:29,58`; `MatrixGroup.lean:112` | CONFIRMED | |
| 7 | `density`, `push`, `IsKernel`, `isKernel`, `push_integral` (§3.1) | `Block.lean:53-79,158-163,203`; `Push.lean:37-39` | CORRECTED | dropped hypotheses added: `isKernel` needs `S.patch.Branches S.kernel G`; `push_integral` needs `S.IsKernel β G` and `Integrable F (prior G f)`. |
| 8 | `Transfer` (T), `partition_eq` (§3.1) | `History.lean:223-226,242-243` | CONFIRMED | index order $\beta(m{+}1)-\beta(m)-s_G\log L_m$, bound `(C.params (m+1)).drift` $=\delta_{J(m+1)}$. |
| 9 | `tested`, `quadratic`, `mainTerm`, `Critical`, `PriceGap`, `ClassicalMatch` (§3.2) | `Chart.lean:24-32,78-84,88-91,100-101,105-109` | CORRECTED | `Critical` also requires joint analyticity of `uncurry (tested B t p R)` at $0$ (`:90`); added. Rest confirmed. |
| 10 | `thermal`, `draft`, `FiniteBound`, `Kin.Planned` incl. `kinetic` (K) (§3.3) | `Loop.lean:42-51,62-71,93-115` | CONFIRMED | (K) at `:110`, hyp. $m<N$. |
| 11 | DERIVED summary of the map of leading terms (§3.3) | `Loop.lean:62-77,93-115`; `Chart.lean:105-109` | CORRECTED | "fixed by" was stronger than the Lean content: `Kin` is data and `Planned` a predicate; `classicalPart` is equality of derivatives of order $\le4$ at $0$ only; `retains` is the inequality `wave_price` with right side $\lvert\mathrm{Site}\,c\rvert\,\Theta\Lambda e^{-\gamma c}$, not an identity; no uniqueness clause. Rewritten. |
| 12 | `contrast`, `scalar`, `residual`, `trial`, `install` (§3.4) | `Reset.lean:50-67` | CONFIRMED | `leg = kinetic`, `background = inChannels 0` (`:60-61`). |
| 13 | `Response`, `Zeroes`, `Response.continuous`, `solve`, `balance_solve` (§3.4) | `Root.lean:27-31,36-38,54,60,80-81` | CORRECTED | dropped hypothesis $0\le r$ of `balance_solve` added. |
| 14 | `Usable`, `Income`, `correct`, `advance`, `width ≤ 1` (§3.4) | `Advance.lean:55-58,78-85,157-162,175-178,189` | CORRECTED | `advance` has the additional hypothesis $m<N$ (`:175`); added, with the three fields of `Remainder` (`:97-103`). `correct`, `Income`, `Usable` confirmed; all four are conditional on `PricedReset`, `Usable`, `Income` (and `Remainder`), whose producers are listed under Not read. |
| 15 | `Directed.Move`, `links`, `holding` (§3.4, §5.3) | `Band.lean:49-55,57-63,92-93` | CONFIRMED | `links` has hyp. $m<N$; `holding` status `outside`. |
| 16 | `poleVec`, `haloRate`, `tintTrace`, `ghostC`, `vectorC` (§4.2) | `Bubbles.lean:14,125,127`; `Leading.lean:132-133,251-252` | CORRECTED | `haloRate` hypotheses were omitted (`G.Simple`, `0 < flay (S.lens i)`, `S.boost i = step 0`, `S.mark i = (coord 1,b)`); added. Assignment ghost $=$ `hurr`, vector $=$ `herr` checked at `Leading.lean:251-252`. |
| 17 | `Waves1`, `Waves2`, `astronomy` (§4.2) | `Bubbles.lean:276-280` | CORRECTED | `Waves2` also carries `FrontBox k` ($\lvert k_i\rvert\le\pi$, `Spectral/Slabs.lean:253`); domain added to the second bound; quantified object is `p : Orion V η D ε A`. $A,D$ independent of `p` (hence of $\mu$): confirmed. |
| 18 | shell integrals, `poleSpin` (§4.3) | `MomentumIntegral.lean:174,200,270,282,292,326` | CONFIRMED | hyp. $0<\mu\le1$; arithmetic $4C_G(\tfrac14-\tfrac16-1)\cdot2\pi^2/(2\pi)^4=-11C_G/(24\pi^2)$ rechecked. |
| 19 | `polar_clock`, `costZone`, `absoluteGeode` (§4.1, §4.3) | `MomentumIntegral.lean:136,344,346-347` | CONFIRMED | hyp. `Firm`, $A,D\ge0$, $0<\mu\le1$, `Waves1 A μ`, `Waves2 D μ`. |
| 20 | `HorizCalc`, quantifier order; `Fluent`; `pouring` with $L_{\min}=1$, $D=$ `cartWeight*costZone a b` (§4.4) | `Level/Transition.lean:20-23`; `Level/Recurse.lean:115`; `FullPlanned.lean:17-27,50-52` | CONFIRMED | $\exists L_{\min}\,\exists D\ge0\ \forall L\ \forall(m_i\to\infty)\ \forall B,p,R,\Lambda\ \exists Y,v,E,e$; $D$ fixed before $L$ and before the volume sequence; it depends on $(\sigma,\varepsilon,C,Z,\tau,A)$. `pouring` hyp. `G.Simple`; status used. |
| 21 | `Transition`, `transition_cap`, `Bubble.earns`, `FullPaths.linked`, `geared` (§4.4) | `Level/Transition.lean:86-95`; `Level/Recurse.lean:170-171,301-302`; `FullPlanned.lean:59-66` | CORRECTED | `geared` was paraphrased by its last clause only; it is a conditional interface. Full quantifier chain and hypotheses (`Buys`, `Paid`, `Craft.Rack`, `Bid.Retained`, `LocalRatio`, …) added. |
| 22 | `Large.kick`, `Large.slow`, `Rolls.exists_rolls`, `Bar`, `Paid.bar` (§4.4, §5.1) | `Price/Intent.lean:43-44,79,123-127,148` | CONFIRMED | `kick`, `slow` hold for $j\ge$ `first` only, as stated. |
| 23 | `Selected`, `Conv.band`, `Running` (§5.1, §6) | `History.lean:218,229-230,234-240` | CONFIRMED | `Running`: $\forall\varepsilon>0\ \forall^\infty m\ \forall N,p\ (m\le N)$; uniform in $N$ and $p$. |
| 24 | `floorBeta`, `ceilBeta`, `limits`, `Drifting`, `Drifting.pay` (§5.1) | `Reach.lean:57-61,70-74` | CONFIRMED | |
| 25 | `Curve`, `Relays`, `Starter`, `Issues` (§5.2) | `Criteria.lean:51-57,88-106` | CORRECTED | `Starter` has a third field `inits : R.first N p u` (`:96`); added. `Issues` is a hypothesis ("Per-period readiness, actual producer needed", `:98`). |
| 26 | `narrow`, `gates`, `steps`, `successful` (§5.3) | `Reach.lean:18-20,81-82,112-116,156-157` | CORRECTED | `narrow`: hypothesis $x\le y$ added. `gates` (incl. DERIVED inequalities), `steps`, `successful` confirmed. |
| 27 | `trajectory`, `races` (§5.3, §6) | `Race.lean:23-24,67-68` | CONFIRMED | `races` conditional on `∀ N p, R.Issues N p` and `Drifting a` (`Race.lean:6`: "No claims that an Issues for any family exists"); status used, immediate user `winnow`. DERIVED bound $\sum_{k<i}\delta_{J(k+1)}$ confirmed (`βCost`, `:19-21,26-33`). |
| 28 | `winnow`, `Bolt` (§5.3) | `Graces/Eagles.lean:18,33-50`; `Org/Input.lean:57-62` | CORRECTED | hypotheses `g : G.Simple` and `R : Factor A` were omitted; conclusion is `∃ V : Bolt A, Nest R V`; `first` is also strengthened (`:36`). Added. |
| 29 | localization of $\beta_{N,p}(N)$ (§5.4, DERIVED) | `Reach.lean:112-159`; `Race.lean:67-82`; `UVExtension/Camp/Motto.lean:25` | CORRECTED | the interval $[\mathrm{floor}_N,\mathrm{ceil}_N]$ is not in the conclusion of `steps`/`successful`/`races` (only the band $[\hat\beta/2,2\hat\beta]$ is exported); it holds inside the proof of `steps`. Rewritten with the exported bounds. |
| 30 | `Camp.traces` (§6) | `UVExtension/Camp/Motto.lean:22-25` | CONFIRMED | hyp. `Drifting T`, $\lvert\beta_0-\bar\beta\rvert\le\delta$, (T) for $i<N$, $m\le N$. |
| 31 | `b0`, `b0_normalizes`, `zeroUp_bound`, `regulatorRun`, `comparison` (§0, §6) | `Pert/Asymptotics/RawAxis.lean:13-16,35-36` | CONFIRMED | `comparison` status headline; hyp. `C.Makes`, `G.Simple`, $\forall^\infty i,\ i\le N_i$. |
| 32 | `WilsonRegularity.running`, `regular` (§6) | `S/ChallengeSpec.lean:12-14`; `S/HierarchyBridge.lean:16-23` | CORRECTED | hypotheses of `regular` (`g.IsSimple`, `C.Makes`) added; the structure field asserts $\exists s>0$ only, the value $2b_0$ is the witness in the proof. Quantifier order $\exists s\,\forall\varepsilon\,\forall^\infty N\,\forall p$ confirmed. |
| 33 | `extraction`, `isLimit`, `discrete`, `gLedger`, `ratio`, `vanishes`, `close_mesh` (§6) | `PertExtension/Running.lean:27-41,59,66,86-95,130,145,165` | CORRECTED | `extraction` is subsequential: $\forall f\,\exists g\,\exists B$ with iterated limits along `f.refine g`; `discrete`/`ratio`/`vanishes` are conditional on `isLimit C f B`. Statement added. Usage statuses confirmed. |
| 34 | `Calibrated`, `Final.calibration`, `constructed` (§7) | `Spec/Closed.lean:58-61,65`; `S/Construction.lean:15-31` | CONFIRMED | `constructed` (headline): hyp. `g.IsSimple`, $0<b$; `Spec.Calibrated C` sits inside $\forall p\,\exists q,S,F,\dots$ (`:24`). |
| 35 | `CommonScaleAudit` table, `calibrated_reset` (§6, §7) | `R/checks/CommonScaleAudit.lean:14-79` | CONFIRMED | lines 14, 16 need no `C.Makes`; `calibrated_reset` needs `F : Spec.Final C o S` instead. |
| 36 | `LatticeAndScale`, `MassLimit`, `mass_limit`, `KernelUVAsymptoticallyFree` (§6, §7) | `R/checks/AcceptanceSpec.lean:34-59`; `R/checks/TwoPointPhysicalObservable.lean:44-56,81-112,133-147`; `R/checks/ImportedAFSpecification.lean:27-38`; `R/checks/AFSourceBridge.lean:48-67` | CONFIRMED | $102/121$ is `betaOne_div_betaZero_sq` in `R/checks/ImportedAFGauge.lean` (the cited definition refers to `G.betaOne / G.betaZero ^ 2`). `mass_limit` conditional on `Integration.ManuscriptTraceTests.Tests F hG` and `Ordered C S`, as stated. |
| 37 | `LOOP_COEFFICIENT` usage counts, `annular`, `Permitted`, `edge`, `Accuracy` (§4.5) | `declaration-usage.tsv`; `ContinuumTrace.lean:87`; `History/Approvals.lean:25-26`; `History/Ledger.lean:33-34`; `Annulus.lean:22-34` | CONFIRMED | 3889 rows, 3877 `outside`, 12 `used` (5 in `Frequency`, 4 in `Tangent`, 2 in `LogDet`, 1 in `Joint`). |
| 38 | §9(i) pointer `Income.pos` | `Advance.lean:81` | CORRECTED | line 80 is `catalog`; `pos` is at `:81`. |

Checked 38, confirmed 22, corrected 16, not found 0.

Not read by the checker: the producers of `Factor A`, `Income`, `Remainder`, `PricedReset`, `Usable` on the constructed family (`S/YM/AnalyticBridge/*`, `Mallow/Pediment.lean` `faces`), the proof bodies of `astronomy`, `absoluteGeode` beyond the statement, `transition_cap`, `under_contract`, `Nonperturbative.existence`; assessment text other than the lines matched by `grep` for §4.3, §7.4 and the appendix entry `WilsonRegularity.running`.
