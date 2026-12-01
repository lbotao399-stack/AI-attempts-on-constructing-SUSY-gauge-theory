# 03 — Norms, analyticity domains and inductive hypotheses of the ultraviolet iteration (October submission)

Issue #85 (october-recovery). Read-only recovery; no build tool was run.

Path conventions. `YM/...`, `verification/...` are relative to `submissions/openai-20261028/submission/`. `checks/...`, `docs/...` are relative to `submissions/openai-20261028/`. "Assessment §x" refers to the plain-text extraction `assessment1.txt`. Line numbers are those of the files as read on 2026-11-24.

Tags. FORMAL = transcribed from a Lean statement or definition. DERIVED = reading of definitions/proof terms (files named). ASSESSMENT = from the assessment text.

Usage status quoted as "used/outside" is the `status` column of `verification/declaration-usage.tsv` (one `headline_witness` per declaration; the table does not list all headlines that reach a declaration).

---

## 0. Index conventions

FORMAL (`YM/Lattice/Scale.lean:28-181`, `YM/RG/History.lean:64-95`).

- `Schedule`: block sizes $L_m=$ `block m` (odd, $\ge 3$), periods $P_p=$ `period p` ($4\mid P_p$, strictly increasing).
- $D_0=1$, $D_{m+1}=D_mL_m$ (`denominator`); $a_m=D_m^{-1}$ (`a`); $s_m=\log a_m^{-1}$ (`scale`), $s_{m+1}=s_m+\log L_m$ (`scale_succ`, l.124).
- Torus side at level $m$, volume $p$: $n_{m,p}=P_pD_m$ (`side`); $a_m n_{m,p}=P_p$ (`span_side`, l.169).
- Level $m=N$: bare lattice. One RG step: $m+1\to m$ (fine to coarse), operator `Calendar.op m p : StepData (side m p) (side (m+1) p)` (`History.lean:88`). After $k$ steps from cutoff $N$ the level is $m=N-k$. Level $0$: $a_0=1$.
- `Gentle`: $\log L_m/s_m\to 0$ (`Scale.lean:129`).
- $b_\ast :=$ `G.slopeConstant` $=11\,C/(24\pi^2)$, $C=$ `G.casimir` (`YM/Gauge/Colors.lean:184`).

ASSESSMENT (§4.3, eq. (7); Appendix entry `YangMills.WilsonRegularity.running`): $b_\ast =2b_0=11C_{\mathfrak g}/(24\pi^2)$.

---

## 1. Field space, small-field region, derivatives

FORMAL (`YM/Wilson/Law.lean:24-55`, `YM/Gauge/MatrixGroup.lean:112-115`, `YM/RG/Masks.lean`).

- `Config G n` $=$ maps (oriented links of $(\mathbb Z/n)^4$) $\to G$ (`Law.lean:24`). `prior G n` $=\prod_e$ Haar probability (`Law.lean:55`).
- $\mathrm{price}(u)=1-\mathrm{Re}\,\mathrm{tr}\,u/\dim$; $\mathrm{chord}(u)=\|u-1\|_F/\sqrt{\dim}$ (`MatrixGroup.lean:112,115`).
- `flags t U` $=\{x:\ \exists$ plaquette $p\ni x,\ t<\mathrm{chord}(U_p)\}$ (`Masks.lean:34`).
- `Healthy t X U` $:\iff X\cap\mathrm{flags}_t(U)=\emptyset$ (l.41). `masked t X F` $=\mathbf 1_{\mathrm{Healthy}_t(X,\cdot)}F$ (l.70).
- `UsesFinal t X F`: $F(U)=F(V)$ whenever $U,V$ agree on links in $X$ and $X\cap\mathrm{flags}_t(U)=X\cap\mathrm{flags}_t(V)$ (l.84).
- `Directions G n` $=$ links $\to\mathfrak g$ (`G.Color`); `increment U A` $=(e\mapsto \exp(A_e)U_e)$ (l.115-118).
- `leftDerivs F [] U = F U`; `leftDerivs F (A::l) U` $=\frac{d}{dt}\big|_{0}$ `leftDerivs F l (increment U (tA))` (l.120-123).

FORMAL (`Masks.lean:125-167`):

```lean
structure BudgetPoint where
  power : ℕ
  order : ℕ
  supportExponent : ℝ
  B : ℕ
  threshold : ℝ
  power_ge : 2 ≤ power
  order_ge : 6 ≤ order
  exponent_pos : 0 < supportExponent
  B_pos : 0 < B
  threshold_pos : 0 < threshold
  threshold_le : threshold ≤ 1
```

Write $\mathsf p=(q,r,\kappa,B,t)$ for (power, order, supportExponent, B, threshold).

- `dirBound o A` $:\iff \forall e=(x,\mu):\ \|A_e\|\le t\,(1+\mathrm{sep}(x,o))^{q}$ (l.141).
- `mass X c` $=e^{\kappa\,\mathrm{cov}_B(X)}\,c$ (l.144), $\mathrm{cov}_B(X)=$ `coverNumber B X` $=$ least $|D|$ with $X\subseteq\mathrm{halo}_B(D)$ and $\mathrm{halo}_B(D)$ connected for the relation $\mathrm{sep}\le 1$ (`YM/Lattice/Support.lean:43-71`).
- `Regular X F` (l.154): $F$ local on $X$, Borel, gauge invariant; for every $U$ with $\mathrm{Healthy}_t(X,U)$: $v\mapsto F(\mathrm{increment}\,U\,v)$ is $C^{r}$ at $0$, and `leftDerivs` are genuine derivatives for lists of length $<r$.
- `supBounds o X F c` (l.164):
$$c\ge 0\ \wedge\ \forall U\ \mathrm{Healthy}_t(X,U),\ \forall l,\ |l|\le r,\ (\forall A\in l,\ \mathrm{dirBound}(o,A))\ \Rightarrow\ \|\mathrm{leftDerivs}\,F\,l\,U\|\le c .$$

DERIVED (`Masks.lean`, `Activities.lean`, `History.lean`): the regularity clause of the inductive hypothesis is real, finite order ($r\ge 6$), on the closed small-field set, in ordered left-increment directions of polynomially growing size $t(1+\mathrm{sep})^{q}$. No complex extension of the link variables occurs in `BudgetPoint.Regular`, `supBounds`, `Activities.Valid`, `Rep.Lawful`.

---

## 2. Irrelevant part: activities and their norms

FORMAL (`YM/RG/Activities.lean:30-132`).

- `RegularAddress n` $=(o\in X)$; `ForcedAddress G n` $=(Y\supseteq I\ne\emptyset,\ \mathrm{extraTest})$; `eligible t U` $:\iff Y\cap\mathrm{flags}_t(U)=I\wedge\mathrm{extraTest}(U)$ (l.37-56).
- `SumBudget f c` $:\iff f\ge 0\wedge f$ summable $\wedge\sum f\le c$ (l.59).
- `Activities G n`: sequences $(o_i\in X_i)_{i\in\mathbb N}$, $(Y_i,I_i,\mathrm{test}_i)_{i\in\mathbb N}$, $E_i,K_i:\mathrm{Config}\to\mathbb R$ (l.62).
- `IsAffineDirection o u` $:\iff\exists a_\mu,d_{\mu\nu}\in\mathfrak g:\ u_{(x,\mu)}=a_\mu+\sum_\nu \mathrm{lift}(x-o)_\nu\,d_{\mu\nu}$ (l.30). `logHessian F x y` $=D^2\big(A\mapsto F(\exp A)\big)(0)[x,y]$ (l.34).
- `RegularFamily` (l.70): $\forall i$: `Regular X_i E_i`; $E_i(\mathbf 1)=0$; if `Nonwrapping X_i o_i` ($10\,\mathrm{sep}(x,o_i)<n\ \forall x\in X_i$, `Support.lean:80`) then $\mathrm{logHessian}(E_i)(x,y)=0$ for all affine $x,y$.
- `ForcedFamily` (l.77): $K_i$ gauge invariant, measurable, `UsesFinal t Y_i K_i`; tests gauge invariant, measurable, `UsesFinal`; $K_i(U)\neq 0\Rightarrow$ `eligible`.
- `Moves s b` (l.87): for each signed permutation $s$ and site $b$, permutations of both label sets with $X_{\pi i}=\mathrm{affine}_{s,b}X_i$, $E_{\pi i}=E_i\circ\mathrm{pull}_{s,b}$, same for $(Y,I,\mathrm{test},K)$.

Norms (l.98-104):

```lean
def EBound (budget : ℝ) := ∃ b : ℕ → ℝ,
  (∀ i, p.supBounds (A.reg i).site (A.reg i).support (A.E i) (b i)) ∧
  ∀ x : Site n, SumBudget (fun i => if (A.reg i).site = x then p.mass (A.reg i).support (b i) else 0) budget

def KBound (budget : ℝ) := ∃ b : ℕ → ℝ,
  (∀ i, (0 ≤ b i) ∧ ∀ U, ‖A.K i U‖ ≤ b i) ∧
  ∀ x : Site n, SumBudget (fun i => if x ∈ (A.forced i).support then p.mass (A.forced i).support (b i) else 0) budget
```

$$\|E\|_{\mathsf p}\le\delta:\ \exists b_i:\ \mathrm{supBounds}(o_i,X_i,E_i,b_i),\quad \sup_x\sum_{i:\,o_i=x}e^{\kappa\,\mathrm{cov}_B(X_i)}b_i\le\delta .$$
$$\|K\|_{\mathsf p}\le w:\ \exists b_i\ge 0:\ \sup_U|K_i(U)|\le b_i,\quad \sup_x\sum_{i:\,x\in Y_i}e^{\kappa\,\mathrm{cov}_B(Y_i)}b_i\le w .$$

- `Valid δ w` (l.106) $:=$ `RegularFamily` $\wedge$ `ForcedFamily` $\wedge\ \forall s,b$ `Nonempty (Moves s b)` $\wedge$ `EBound δ` $\wedge$ `KBound w`.
- `admissible U b` (l.114): $(Y_i)_{i\in b}$ pairwise disjoint and $\bigcup_{i\in b}I_i=\mathrm{flags}_t(U)$.
- `gas U` $=\sum_{b\subset\mathbb N\ \mathrm{finite}}\mathbf 1_{\mathrm{admissible}(U,b)}\prod_{i\in b}K_i(U)$ (l.125-129); `additive U` $=\sum_i\mathbf 1_{\mathrm{Healthy}_t(X_i,U)}E_i(U)$ (l.131-132); `gas_one`: $\mathrm{flags}_t(U)=\emptyset\Rightarrow\mathrm{gas}(U)=1$ (l.135).
- Absolute convergence from the caps: `gasSeries`, `ESeries` (`YM/RG/ActivityBounds.lean:56,76`).

Polymer hit norm and tree bound. FORMAL (`YM/Ac/Tree.lean:12,89`).

- `Ac.Hit X M f a γ` $:\iff\forall x:\ \mathrm{SumBudget}\big(i\mapsto \mathbf 1_{x\in X_i}f_i\,e^{a\,\mathrm{cov}_M(X_i)},\ \gamma\big)$.
- `Ac.forest`: $a\ge0$, $f\ge0$, `Hit X M f (a+1) γ`, $(2M+1)^4\gamma\le1$, $\gamma\ge0$ $\Rightarrow$ $\forall x$:
$$\sum_{s\ \mathrm{finite,\ connected\ (Spark)},\ x\in\bigcup_{i\in s}X_i} e^{a\,\mathrm{cov}_M(\bigcup_{i\in s}X_i)}\prod_{i\in s}f_i\ \le\ e^{\gamma}-1 .$$
- `Bid.quote κ γ` $=e^{-\kappa}(e^{\gamma}-1)$ (`YM/Bid/Kitchen.lean:18`). `Payments.Rates B w a b κ` (`YM/Progress/DIRECTED_RECIPE/Tender.lean:33`): $\kappa,a\ge0$, $0\le b\le1$, $(2B+1)^4(e^{\kappa}a+2b)\le1$, $\mathrm{quote}(\kappa,e^{\kappa}a+2b)\le w$.
- `Ingredients X d P δ w` $:=\exists\kappa,\gamma,u$: `Digests X d P δ u` $\wedge$ `X.Buys d P κ γ` $\wedge\ \mathrm{quote}(\kappa,\gamma)\le w$ (`.../Batch.lean:32`; `Digests`, `Buys` at `YM/Ovens/Coffee.lean:81,94`, `Buys.margin`: $(2B+1)^4\gamma\le1$, hit exponent $\kappa_{\mathsf p}+1$). `Ingredients.gates`: `(finish W c P X d β v).activities.Valid P δ w` (`Batch.lean:63`, via `Work.H01–H03.answer`).

---

## 3. Leading (marginal) part: path data and its norm

FORMAL (`YM/RG/PathActions.lean:38-244`).

- `Slot` $=(\text{walk }w,\ \text{plaquette axes})$; `Slot.eval U` $=\mathrm{Ad}\big(\mathrm{travel}(U,0,w)\big)\,\mathrm{curvature}\big(U_{(\mathrm{offset},\mathrm{plaq})}\big)$, $\mathrm{curvature}(u)=\mathrm{proj}_{\mathfrak g}\tfrac12(u-u^{-1})$; `length` $=|w|+4$ (l.38-53; `Colors.lean:173`).
- `Atom G k` $=(\text{leg}:\mathrm{Fin}\,k\to\mathrm{Slot},\ \mathrm{coeff})$; `magnitude` $=\sum_b|\mathrm{coeff}\,b|$; `length` $=\sum_i\mathrm{length}(\mathrm{leg}_i)$;
$$\mathrm{budget}_\sigma(a)=\mathrm{magnitude}(a)\,e^{\sigma\,\mathrm{length}(a)}\quad(\text{l.95}).$$
`Invariant`: `poly` invariant under simultaneous $\mathrm{Ad}_u$ (l.99). `placed` $=$ `unmasked` masked on the footprint (l.107).
- `Clip` $=(\mathrm{direct}>0,\ \mathrm{linear}>0,\ \mathrm{linear}<\mathrm{direct}/16,\ \mathrm{relaxation}>0)$ (l.139).
- `PathData G` $=(\mathrm{row}:\mathrm{PlaqAxes}\to\mathbb N\to\mathbb R\times\mathrm{Slot},\ \mathrm{loop}:\mathbb N\to\mathrm{Atom}\,2,\ \mathrm{cubic}:\mathbb N\to\mathrm{Atom}\,3,\ \mathrm{quartic}:\mathbb N\to\mathrm{Atom}\,4)$ (l.150).

```lean
structure Bounds (c : Clip) (σ C Λ : ℝ) : Prop where
  width : 0 < σ
  rows (p : PlaqAxes) : SumBudget (fun i ↦ |(R.row p i).1| * Real.exp (σ * (R.row p i).2.length)) C
  two : SumBudget (fun i ↦ (R.loop i).budget σ) Λ
  three : SumBudget (fun i ↦ (R.cubic i).budget σ) C
  four : SumBudget (fun i ↦ (R.quartic i).budget σ) C
  invariant (i : ℕ) : (R.loop i).Invariant ∧ (R.cubic i).Invariant ∧ (R.quartic i).Invariant
  symTerms (p q : PlaqAxes) : Summable fun k => if (R.row p k).2.plaq = q then (R.row p k).1 else 0
  metric : R.metric_zero c
  loopTerms (i x) : Summable (R.loop_coeff i x) ∧ ∀ l : Axis, ...
  loop_normal : R.loop_jets
```
(l.173-185; `loopTerms` abbreviated.)

- `metric_zero c`: $\mathrm{direct}\,\delta_{ij}+\sum_k s^0_{ki}s^0_{kj}=\delta_{ij}$, $s^0_{ij}=\sum_k\mathbf 1[\mathrm{plaq}(\mathrm{row}_{i,k})=j]\,\mathrm{row}_{i,k}.1$ (l.158-162).
- `loop_jets`: for each pair of plaquette types and colours, $\sum_k\mathrm{loop\_coeff}=0$ and $\sum_k\mathrm{loop\_coeff}\cdot(\mathrm{offset}_1-\mathrm{offset}_0)_l=0$ for every axis $l$ (l.164-170).
- $\ell(U,(x,\pi))=\sum_i r_{\pi,i}\,\mathrm{slot}_{\pi,i}.\mathrm{atSite}(U,x)$ (l.187-190). `kept c t x U` $:\iff\forall p:\ \mathrm{chord}(U_p)\le t\,e^{\mathrm{sep}(x,p)/\mathrm{relaxation}}$ (l.210). `clipped c t s` $=\mathrm{direct}\,s^2/2$ if $s\le t$, else $\mathrm{linear}\,t\,s$ (l.218).
- `baseTerm` $=\mathrm{clipped}(\mathrm{chord}(U_f))+\mathbf 1_{\mathrm{kept}}\|\ell(U,f)\|^2/2$ (l.221).
- `principal c p β U` $=\beta\big[\sum_f\mathrm{baseTerm}+\sum_x(\mathrm{cubic}+\mathrm{quartic}\ \text{series})\big]+\sum_x\mathrm{loop\ series}$ (l.236). `inChannels` $=|\mathrm{Signed}|^{-1}\sum_{s}\mathrm{principal}(\mathrm{pull}_{s,0}U)$ (l.241).

Module docstring (l.18-23): "They do not require the particular Fourier strip estimates by which one hopes to construct the arrays. They *do* require symmetry, width, iteration and remainder budgets in the history."

---

## 4. Analyticity domains

DERIVED summary (files: `Masks.lean`, `Activities.lean`, `PathActions.lean`, `History.lean`, `Laurent/Eval.lean`, `CellFourier/Circulant.lean`, `PREC/Stacks.lean`, `Work/F02.lean`, `Work/F02/Path.lean`, `PCalc/Loop.lean`, `Analytic/*.lean`, `Extra/ITERATION_NO_LOSS/{Radius,ComplexDerivs}.lean`): no analyticity strip in complexified fields enters `History.Conv` / `Shoot.Lives`. Complex domains appear only in the following places.

(a) Momentum strips for translation-invariant kernels. FORMAL.
- `Laurent.strip η` $=\{p\in\mathbb C^\alpha:\ |\mathrm{Im}\,p_i|<\eta\ \forall i\}$ (`YM/Laurent/Eval.lean:43`); `size z` $=\sum_i|z_i|$ (l.34).
- `Laurent.Width η A f` $:\iff\mathrm{SumBudget}\big(z\mapsto e^{\eta\,\mathrm{size}(z)}\|f(z)\|,\ A\big)$ (l.104); `Width.estimate`, `reward`: $\|\mathrm{mode}_p(x)\|\le e^{\eta\,\mathrm{size}\,x}$ for $|\mathrm{Im}\,p_i|\le\eta$ (l.48, 131).
- `Bloch.Row.strip R η A` $:\iff\forall i,j:$ `Laurent.Width η A (R i j)` (`YM/CellFourier/Circulant.lean:26`).
- `Bed.covered M width price`: the five rows (`diagonal, metric, inverse, roots, dual_diag`) satisfy `strip width price` (`YM/PREC/Stacks.lean:53`).
- `Towers.Deep K α C X`: `mn.strip α C`, `o.strip α C`, `mf.strip α (C/L^2)`, and for every list $l$ of axes with $|l|\le X$: `(advanceC L K.A0 l).strip α (C/L^{1+|l|})`, `(advanceC L K.T l).strip α (C/L^{2+|l|})` (`Stacks.lean:111`).
- `Horizon.Suffices M P` (`Stacks.lean:132`): `rows`: `covered (P.α (J m)) (P.Ω (J m))`; `all`: `Floor … (P.η (J m)) (P.Ω (J m))` on every torus; `costs`: `Deep (P.α (J(m+1))) (P.Ω (J(m+1))) (J(m+1)-2)`; `crossings`, `stack`, `top`.

(b) Complex ball in ambient link-matrix variables for canonical atoms. FORMAL (`YM/Work/F02/Path.lean`; module usage 58/61 used, `YM/Work/F02.lean` 13/13 used).
- `Ambient G n` $=$ links $\to M_d(\mathbb C)\times M_d(\mathbb C)$; `physical U` $=(e\mapsto(\mathrm{mat}\,U_e,\mathrm{mat}\,U_e^{-1}))$ (l.23-26).
- `radius σ` $=e^{\sigma/2}-1$ (l.117).
- `atomExt_bound` (l.249): $\sigma>0$, $M\in\overline{B}(\mathrm{physical}\,U,\ e^{\sigma/2}-1)$ $\Rightarrow$ $\|\mathrm{atomExt}\,a\,x\,M\|\le\mathrm{budget}_\sigma(a)\,(\mathrm{slotConst}\,G)^k$.
- `atomExt_series` (`YM/Work/F02.lean:51`): $\sigma>0$, `SumBudget (i ↦ (F i).budget σ) C` $\Rightarrow$ $M\mapsto\sum_i\mathrm{atomExt}(F_i)\,x\,M$ is $\mathbb C$-analytic at `physical U`.
- Consequence used for the hypothesis norm: `Derivs.canonical_regular` (`YM/Extra/ITERATION_NO_LOSS/TermNorm.lean:38`, used): for an invariant atom, `p.Regular (a.footprint x) (fun U => a.unmasked U x)`.

(c) Not reached by any headline (module-usage `0` used): `Disc.Tracks r A F f` (`YM/Extra/ITERATION_NO_LOSS/Radius.lean:66`): $f_x(\mathrm{physical}\,U)=F(U,x)$, $f_x$ analytic on $B(\mathrm{physical}\,U,r)$, $\|f_x\|\le A$ on the closed ball; `Derivs.ExpPrice`, `slice r d = r/(d+1)`, `fee` (`.../ComplexDerivs.lean:21-73`): one slice of the radius per ordered left derivative.

(d) Qualitative real-analytic germs. FORMAL. `FiniteBound.born : ContDiffAt ℝ ω (thermal F t p R ρ A) 0`, `classicalResult` (`YM/PCalc/Loop.lean:62-71`); `LocalRatio.germ` (l.34); `Analytic.param` (real-analytic implicit function theorem with positive vertical Hessian, `YM/Analytic/Implicit.lean:54`), `native_frame_stationary` (`YM/Analytic/Frame.lean:51`). Docstring `Implicit.lean:11-13`: "Gives no uniform radius for `L`, period or prior history."

Docstrings bearing on the choice of norm: `YM/RG/History.lean:22-23` "We don't use contour or perturbative semantics in the target."; `YM/Planned/ATOM_REGULAR_ESTIMATE/Taper.lean` "do not buy one derivative in each step or assume analyticity of the field."

---

## 5. Small parameters and constants

FORMAL (`YM/RG/History.lean:45-118`).

Stage constants (index $j$; chosen before block sizes):

```lean
structure Stage where
  clip : Clip
  order : ℕ
  power : ℕ
  supportExponent : ℝ
  width : ℝ
  paths : ℝ
  drift : ℝ
  columns : ℝ
  order_ge : 6 ≤ order
  power_ge : 2 ≤ power
  price_pos : 0 < supportExponent
  width_pos : 0 < width
  paths_pos : 0 < paths
  slow_selector : 12 ≤ clip.relaxation * width
```
(remaining fields, l.60-61: `columns_ge : 1 ≤ columns`, `drift_ge : 0 ≤ drift`.)

`Calendar G` $=(\text{schedule},\ \text{kernel},\ \bar\beta=\mathrm{bar}>0,\ \mathrm{stage}:\mathbb N\to\mathrm{Stage},\ \mathrm{factor},\ \theta:\mathbb N\to\mathbb R,\ J:\mathbb N\to\mathbb N,\ J\ge4)$. `params m := stage (J m)`. Level-$m$ quantities (l.79-86):

| Lean | definition |
|---|---|
| `hatBeta m` | $\hat\beta_m=\bar\beta+b_\ast s_m$ |
| `hatCoupling m` | $\hat g_m=\hat\beta_m^{-1/2}$ |
| `monitor m` | $M_m=\exp\big((\log\log\hat\beta_m)^2\big)$ |
| `coverSize m` | $B_m=\lceil(\log\hat\beta_m)^2\rceil$ |
| `threshold m` | $t_m=\hat g_mM_m$ |
| `allowance m` | $\delta_m=\hat g_m^{11/5}$ |
| `forcedAllowance m` | $w_m=\exp(-M_m^{1/5})$ |
| `loopCap m` | $\Lambda_m=2M_m^{\theta_{J(m)}}$ |

`Levels.budget m` $=\mathsf p_m=(q_{J(m)},r_{J(m)},\kappa_{J(m)},B_m,t_m)$ (l.141).

`Calendar.Fits` (l.97-118), all fields: `mesh` (Gentle); `sameFactor`: `factor (J (m+1)) = block m`; `monotoneL`; `mono`: $J$ monotone; `stepSlow`: $J(m+1)\le J(m)+1$; `deep`: $J\to\infty$; `deepOrder`, `deepPower`, `deepExp`: $m\mapsto r_{J(m)},q_{J(m)},\kappa_{J(m)}$ monotone; `delayed`: $\hat\beta_m>1$; `smallField`: $t_m\le1$; `sizeT`: $100(B_m+1)\le n_{m,p}$; `fitsPatch`: $100((J(m+1)+3)L_m+1)\le n_{m+1,p}$; `thetaRange`: $0<\theta_{J(m)}\le 1/J(m)$; `thetaMono`; `driftSmall`: $d_{J(m+1)}/\log L_m\le J(m+1)^{-2}$; `logCost`: $\log(1+C+\sigma^{-1}+\mathrm{columns}+\mathrm{relaxation}+\kappa)_{J(m+1)}/\log L_m\le J(m+1)^{-2}$.

`BlockControl m p` (l.120): `branches`; `symmetric`: density invariant under $(U,V)\mapsto(\mathrm{pull}_{s,\mathrm{embed}\,b}U,\mathrm{pull}_{s,b}V)$; `gauge`: density invariant under $(U,V)\mapsto(g\cdot U,(g\circ\mathrm{embed})\cdot V)$. `Levels G` $=(\mathrm{clock},\ \mathrm{fits},\ \mathrm{blocks})$ (l.131).

Order in which constants are fixed. FORMAL (`YM/Price/Intent.lean:26-166`): `Sheet` (kernel, `has : ∀ P : Patch, P.Branches kernel G` (l.28), stage profile $j\mapsto$ Stage, `first`$\ge4$, monotone order/power/exponent, `floorL`) $\to$ `Rolls` (block sizes $L_j$, `grow`: $j\mapsto L_j$ monotone, with `Large p j (L j)`: odd, $\ge3$, $\ge\mathrm{floorL}_j$, and, each under the hypothesis `p.first ≤ j` (l.43-45): `kick`: $d_j/\log L_j\le b_\ast /4$, `slow`: $d_j/\log L_j\le j^{-2}$, `fits`) $\to$ `Protection` ($\theta_j>0$; $\theta_j\le1/j$ for `p.first ≤ j` (l.91); antitone) $\to$ `Delays` (`betaEntry`, `scaleEntry`, `shells`, `growth`) $\to$ `Bar` (value $>1$, `threshold`: $x\ge\mathrm{value}\Rightarrow x^{-1/2}e^{(\log\log x)^2}\le1$) $\to$ `Wait` $\to$ `Paid B a` for `a : Levels G` (l.145: `bar`, `stage`, `lengths`, `theta`, `pays m : betaEntry (J (m+1)) ≤ hatBeta m`, `volume`, `run`, …). Existence: `Rolls.exists_rolls (p) (h : G.Simple) : Nonempty (Rolls p)` (l.79), `Protection.exists_margin` (l.98; for every $\alpha>0$ a `Protection` with $\theta\le\alpha$), `Bar.exists_above` (`YM/Price/Length.lean:19`).

Numerical relations among the small parameters. FORMAL.
- `Scales.unforced_threshold`: $x>1\Rightarrow\hat g(x)^{11/5}\le t(x)^2$ (`YM/Extra/ITERATION_NO_LOSS/Margins.lean:81`; outside).
- `late_cubic C`: $\forall^\infty x:\ C\,t(x)^3\le\hat g(x)^{11/5}$ (`YM/UVNext/COUPLING_RESET/Precision.lean:71`).
- `Deployment.clock_eqns`: identification of the `Calendar` quantities with `Instrument.plain` ($\mathrm{plain.P}=M$, $\mathrm{plain.t}=t$, $\mathrm{plain.w}=w$, $\delta E=\delta$, `cover`$=B$) (`YM/Next/SCHEDULE/Calling.lean:21`; `Dues.lean:52-64`).

---

## 6. Represented effective density

FORMAL (`YM/RG/History.lean:165-183`).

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
structure Lawful (σ C Λ δ w : ℝ) : Prop where
  paths : R.path.Bounds R.clip σ C Λ
  labels : R.activities.Valid R.p δ w
```

$$\mathrm{eval}(U)=\exp\Big(v\,|\Lambda|-S^{\mathrm{ch}}_{\mathrm{path},\mathrm{clip},\mathsf p,\beta}(U)-\sum_i\mathbf 1_{\mathrm{Healthy}_t(X_i,U)}E_i(U)\Big)\cdot\sum_{b\ \mathrm{admissible}}\prod_{i\in b}K_i(U).$$

`Rep.envelope`: `Lawful` $\Rightarrow$ `eval` measurable and bounded (l.195).

RG map. FORMAL (`YM/RG/Block.lean:22-203`). `StepData c f` $=(\mathrm{patch},\mathrm{kernel},\ f=c\cdot L)$; `density β U V` $=\sum_t\mathrm{likelihood}(U,t)\,\mathrm{noise}_\beta(\mathrm{prediction}(U,t),V)$, $\mathrm{noise}_\beta(Q,V)=\prod_b Z_\beta^{-1}\exp(-\beta\,\mathrm{penalty}\,\mathrm{price}(V_bQ_b^{-1}))$ (l.53-72); `push β F V` $=\int\mathrm{density}_\beta(U,V)\,F(U)\,d\,\mathrm{prior}(U)$ (l.77); `IsKernel`: density $\ge0$, measurable, bounded, $\int\mathrm{density}_\beta(U,\cdot)\,d\,\mathrm{prior}=1$ (l.158); `isKernel (h : S.patch.Branches S.kernel G) (β) : S.IsKernel β G` (l.203); `push_integral`: `S.IsKernel β G`, $F$ integrable for `prior G f` (values in a complete normed space) $\Rightarrow$ $\int\mathrm{push}_\beta F\,d\,\mathrm{prior}_c=\int F\,d\,\mathrm{prior}_f$ (`YM/RG/Push.lean:37`).

---

## 7. Inductive hypothesis after $k=N-m$ steps

FORMAL (`YM/RG/History.lean:204-221`). `History G` $=(\mathrm{levels},\ \mathrm{rep}:(N,p,m)\mapsto\mathrm{Rep}\,G\,(n_{m,p}))$; $\beta_{N,p}(m):=$ `(rep N p m).beta`.

```lean
structure Conv (N p m : ℕ) : Prop where
  vac : (A.rep N p m).p = A.levels.budget m
  clip : (A.rep N p m).clip = (A.levels.params m).clip
  good : (A.rep N p m).Lawful (A.levels.params m).width (A.levels.params m).paths
    (A.levels.clock.loopCap m) (A.levels.clock.allowance m) (A.levels.clock.forcedAllowance m)
  band : A.β N p m ∈ Set.Icc (A.levels.clock.hatBeta m / 2) (2 * A.levels.clock.hatBeta m)
```

Statement $\mathcal H(N,p,m)$ ($m\le N$), with $j=J(m)$:
1. $\mathsf p=\mathsf p_m=(q_j,r_j,\kappa_j,B_m,t_m)$, clip $=\mathrm{clip}_j$;
2. `PathData.Bounds` with $(\sigma,C,\Lambda)=(\sigma_j,C_j,\Lambda_m)$ (§3), including `metric_zero`, `loop_jets`, invariance;
3. `Activities.Valid` with $\|E\|_{\mathsf p_m}\le\delta_m=\hat g_m^{11/5}$, $\|K\|_{\mathsf p_m}\le w_m=e^{-M_m^{1/5}}$ (§2), including $E_i(\mathbf 1)=0$, vanishing affine log-Hessian (only for labels with `Nonwrapping X_i o_i`, `Activities.lean:73`), gauge invariance, lattice covariance;
4. $\hat\beta_m/2\le\beta_{N,p}(m)\le2\hat\beta_m$.

Working form with retained genealogy. FORMAL (`YM/Shoot/Criteria.lean:63-78`): `band a m` $=[\hat\beta_m/2,2\hat\beta_m]$; `Recipe a` $=(\mathrm{path},\mathrm{retain},\mathrm{first},\mathrm{next})$;

```lean
structure Lives (R : Recipe a) (N m p) (u : Rep G (a.S.side m p)) : Prop where
  path : u.path=R.path N m
  point : u.p=a.budget m
  clip : u.clip=(a.params m).clip
  valid : u.Lawful (a.params m).width (a.params m).paths (a.clock.loopCap m) (a.clock.allowance m) (a.clock.forcedAllowance m)
  loads : R.retain N m p u
```

Instantiated `retain` in the constructed run. FORMAL (`YM/Progress/DIRECTED_RECIPE/Recipe.lean:86-125`): `recipe k e F r` has `retain N m p := PeriodFuture k e F r N p m`, where

```lean
inductive PeriodFuture ... (N p : ℕ) : (m : ℕ) → Rep G (a.S.side m p) → Prop
  | begin {β X d} : β ∈ band a N → SurfacePay k r N p β X d → PeriodFuture k e F r N p N (fromTop k N p β X d)
  | struck {m} {Q Δ X d} : m < N → PeriodFuture k e F r N p (m+1) Q → Q.beta ∈ band a (m+1) →
      BatchPay k e F r N m p Q Δ X d → PeriodFuture k e F r N p m (receive k N m p Q Δ X d)
```

- `SurfacePay` (l.86): `Ingredients X d (budget N) δ_N w_N`; `(trunk …).eval U * exp(∑ d.logarithm) = bare β U`; permit.
- `BatchPay N m p Q Δ X d` (l.103): `Ingredients X d (budget m) (Echarge e F a m Q.beta) (Kcharge F a m Q.beta)`; `splitting`: $\mathrm{trunk}(\ldots,Q.\beta+\alpha_{N,m}+\Delta,0).\mathrm{eval}(U)\cdot e^{\sum_i\mathrm{logarithm}_i(U)}=\mathrm{push}_{Q.\beta}(Q.\mathrm{eval})(U)/\mathrm{push}_{Q.\beta}(Q.\mathrm{eval})(\mathbf 1)$; `bill`: $t_m^2|\Delta|\le\mathrm{portion}\,e\,F\,a\,m\,Q.\beta$; permit.
- `receive` $=\mathrm{finish}(\mathrm{path}_{N,m},\mathrm{clip},\mathsf p_m,X,d,\ Q.\beta+\alpha_{N,m}+\Delta,\ \mathrm{flatRate})$, `flatRate` $=\log\big(\mathrm{push}_{Q.\beta}(Q.\mathrm{eval})(\mathbf 1)\big)/|\Lambda_{m,p}|$ (l.62-69).
- `Machine.ready : B.bake = recipe B.kin E F (permissions B.a)` (`YM/AnalyticBridge/VERIFIED_RESET_STEP/Downstream.lean:41-43`).

Leading-part plan. FORMAL (`YM/PCalc/Loop.lean:74-116`): `Kin M T` $=(\alpha:(N,m)\mapsto\mathbb R,\ \mathrm{path}:(N,m)\mapsto\mathrm{PathData},\ \mathrm{stationary})$; `Kin.Planned M Q`: `cap N m : m ≤ N → (path N m).Bounds clip_j σ_j C_j Λ_m`; `peak`: jets of order $\le4$ at level $N$ equal those of the Wilson energy; `initial`: loop coefficients at level $N$ vanish; `gap`, `critical`, `classicalPart` (`ClassicalMatch`), `retains` (`FiniteBound` with `thermal` $=\mathrm{loop}+\tfrac12\log\det\mathrm{hessian}-\log\prod J$, l.46) and

```lean
  kinetic N m : m < N → |M.alpha N m + G.slopeConstant*Real.log (a.S.block m).val| + 1 ≤ (a.params (m+1)).drift
```

---

## 8. One step: statement that the hypothesis propagates

### 8.1 Step relation

FORMAL (`YM/RG/History.lean:223-227`):
$$\mathrm{Transfer}(N,p,m):\quad \mathrm{rep}_{N,p,m}.\mathrm{eval}=\mathrm{push}_{\beta_{N,p}(m+1)}\big(\mathrm{rep}_{N,p,m+1}.\mathrm{eval}\big)\ \wedge\ \big|\beta_{N,p}(m+1)-\beta_{N,p}(m)-b_\ast \log L_m\big|\le d_{J(m+1)} .$$
`Recipe.Relays N m p u v` (`YM/Shoot/Criteria.lean:88`): same two clauses for $(u,v)$ plus `R.next N m p u v`.

FORMAL (`YM/PCalc/Band.lean:49-55`):

```lean
structure Move (N m p) (u : Rep G (B.a.S.side m p)) (v : Rep G (B.a.S.side (m+1) p)) : Prop where
  ident : u.eval=(B.a.clock.op m p).push v.beta v.eval
  step : B.bake.next N m p u v
  bundle : Lives B.bake N m p u
  forced :
    u.activities.KBound u.p (Real.exp (-(P.g (B.a.clock.J (m+1)))*(B.a.clock.monitor (m+1))^2))
  δ : |u.beta-v.beta-B.kin.alpha N m| ≤ 1
```
`Directed.links`: `Move` $\wedge$ `Kin.Planned.kinetic` $\Rightarrow$ `Relays` (l.57).

### 8.2 Abstract propagation hypothesis

FORMAL (`YM/Shoot/Criteria.lean:35-106`).
- `deviation P U V δ` (l.44): $\exists c,d$: $\|D_l(U.E_i-V.E_i)\|\le c_i$ on healthy $U$ for lists as in `supBounds`; $\sup|U.K_i-V.K_i|\le d_i$; $\sum_ie^{\kappa\,\mathrm{cov}(X_i)}c_i\le\delta$, $\sum_ie^{\kappa\,\mathrm{cov}(Y_i)}d_i\le\delta$ (sum over all addresses).
- `Curve P T X` (l.51): $x\mapsto(T x).\beta$, $x\mapsto(T x).v$ continuous on $X$; addresses constant on $X$; $\forall\varepsilon>0,\ \forall x\in X,\ \forall^\infty y\to x$ in $X$: `deviation P (T x).activities (T y).activities ε`.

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
`Starter N p u`: $u.v=0$, $u.\mathrm{eval}=\mathrm{bare}(u.\beta)=e^{-u.\beta\,\mathrm{energy}}$, `R.first` (l.93).

Quantifier order of `advances`: $\forall N,p,\ \forall m<N,\ \forall l\le u,\ \forall Q$ (curve at level $m+1$ on $[l,u]$ with, pointwise, `Lives R N (m+1) p (Q x)` and $(Q x).\beta\in$ `band a (m+1)`) $\exists T$ (curve at level $m$ on the same $[l,u]$) with `Lives` at level $m$ and `Relays`. The output is not required to lie in `band a m`.

Relation of the input hypothesis to §7 (`Criteria.lean:74-79` against `History.lean:213-218`): `Lives R N m p u` $\wedge\ u.\beta\in$ `band a m` $\iff$ items 1–4 of $\mathcal H$ for $u$ $\wedge$ `u.path = R.path N m` $\wedge$ `R.retain N m p u`. The input of `advances` is therefore $\mathcal H(N,p,m+1)$ together with the path identity and the recipe predicate `retain` (in the constructed run: `PeriodFuture`, §7), not $\mathcal H(N,p,m+1)$ alone.

### 8.3 Instantiated one-step theorem

FORMAL (`YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Mallow/Pediment.lean:33-58`; both `used`). Context: `X : Metals G`, `D : Rolls X.p`, `A : Alloy X D`, `R : Factor A`.

```lean
lemma faces (h0:l ≤ v) (he:Curve (A.B.a.budget (m+1)) Q (Icc l v))
    (hz: ∀ x∈ Icc l v,Lives A.B.bake N (m+1) n (Q x)∧ (Q x).beta∈band A.B.a (m+1)) (hm:m<N) :
    Nonempty (Spring R N m n l v Q)
lemma core (x : ℝ)(h:x∈I):Collection.Local H.X' (A.B.a.budget m) (H.V' x)
    (forecastE A.B.a m) (forecastK A.B.a m R.scout (Q x).beta)
lemma moves : Curve (A.B.a.budget m) H.result I∧∀ x∈I,A.B.Move N m n (H.result x) (Q x) ∧
    |(H.result x).beta - predictor A.B N Q x| ≤ UVNext.CouplingReset.width A.B.a m R.post ∧
    (A.B.a.budget m).threshold^2 * |(H.result x).beta - predictor A.B N Q x| ≤ forecastE A.B.a m ∧
    (H.result x).v= Collection.vac (H.V' x) (H.τ x)
```
(`core`, `moves` take `H : Spring R N m n l v Q`, `hm : m<N`; `moves` also `g : G.Simple`.) `predictor B N Q x` $=(Q x).\beta+\alpha_{N,m}$ (`YM/UVNext/COUPLING_RESET/Advance.lean:51`).

Constants.
- `forecastE a m` $=\mathrm{credit}(G,\mathrm{params}\,m)\cdot\delta_m$, `credit G S` $=\tfrac1{64}(1+\mathrm{base}\,G\,S)^{-1}$, `authorized`: $\mathrm{credit}\le\tfrac1{64}$, $\mathrm{base}\cdot\mathrm{credit}\le\tfrac1{64}$ (`.../VERIFIED_RESET_STEP/Opening.lean:69`, `Tables.lean:36,44`). `base`, `top` depend on the stage only (`Tables.lean:19-34`, `probe` with $B=1$, $t=1$).
- `forecastK a m A β` $=C\exp\big(-r\,(t_{m+1}/\beta^{-1/2})^2\big)$ with $r>F.\mathrm{rate}$ (`Opening.lean:67`; `Pairing.strong`, `.../DIRECTED_RECIPE/Economy.lean:45`; `Forecast.surplus`, `Currency.lean:24`).
- `Collection.Local X p v H w` (`.../Trays.lean:35`): `smooth`; `family`; `transforms`; `cheap : ∃ u, (∀ i, supBounds … (u i)) ∧ Quotes.early p X.reg u H`; `expensive : ∃ k, (sup bounds) ∧ Ac.Hit (hard supports) p.B k (p.supportExponent+1) w`. `Quotes.early` uses support exponent `preExponent p = p.supportExponent+3` (`.../Quotes.lean:22-24`). `Local.unweighted : (X.read v).EBound p H` (`Trays.lean:71`).

Reading (DERIVED from the three statements and `Trays.lean`, `Opening.lean`): given `R : Factor A`, $G$ simple, $m<N$, $l\le v$: for every curve $Q$ at level $m+1$ on $[l,v]$ with, pointwise, `Lives A.B.bake N (m+1) n (Q x)` (i.e. items 1–3 of $\mathcal H(N,n,m+1)$, `path = A.B.bake.path N (m+1)` and `A.B.bake.retain N (m+1) n (Q x)`, §8.2; `bake.path = kin.path` by `Directed.bases`, `bake.retain = PeriodFuture …` by `Machine.ready`) and $(Q x).\beta\in$ `band (m+1)`, the pre-reset output labels at level $m$ satisfy $\|E^{\mathrm{raw}}\|_{(\kappa_{J(m)}+3)}\le\mathrm{credit}_{J(m)}\,\delta_m$ and a hard hit bound at exponent $\kappa_{J(m)}+1$ with budget `forecastK`; the reset output `H.result x` satisfies `Move`, hence `Lives` at level $m$.

Status of the context variable. FORMAL (`…/Roost/Foundry.lean:26-50`; `…/Roof/Income.lean:20-29`): `Factor A` is a structure whose fields include `pledging : Roof.Sheltered … : Prop`, `inn : WorksIn …`, `floor : AsDivisors A.B.a.S`. `faces` uses `R.pledging`, `R.inn`, `R.settles`, `R.floor` (`Pediment.lean:42-44`); `moves` uses `R.machine = R.pledging.conducts.machine` (`Foundry.lean:57`). The three lemmas are implications from `Factor A`; an inhabitant of `Factor` is produced in §9.4.

### 8.4 Conditional one-step reset

FORMAL (`YM/AnalyticBridge/VERIFIED_RESET_STEP/Advance.lean:65-69`; `used`; module docstring "Main conditional one-step stability at the supplied physical estimates").

Hypotheses in scope: `g : G.Simple`, `hm : m<N`, `hb : Prices B N m p q l H w δ b`, `hx : ∀ x∈l, Local X (budget m) (a x) (H x) (w x)`, `hc : Compared X (budget m) a l`, `hP : PricedReset B.a η q`.

```lean
theorem reset (hW : Testing.Ringing K f W) (bill : Cosmos Z K W f r E)
    (atlas_ : ∀ x∈l, atlas B N T d χ r (Q x) X (a x) (τ x))
    (hq : Honors B N m p l H δ b Q) (hC : Curve (B.a.budget (m+1)) Q l)
    (hQ : ∀ x∈l, Lives B.bake N (m+1) p (Q x) ∧ (Q x).beta∈band B.a (m+1)) :
    let F := result B N Q X a
    Curve (B.a.budget m) F l ∧ ∀ x∈l, let u := (F x).beta - predictor B N Q x
      licensed B N T d χ r (Q x) ∧ B.Move N m p (F x) (Q x) ∧
        |u| ≤ UVNext.CouplingReset.width B.a m q ∧ (B.a.budget m).threshold^2 * |u| ≤ H x ∧
        (F x).v = vac (a x) (τ x)
```

Supporting statements. FORMAL.
- `UVNext.CouplingReset.advance` (`YM/UVNext/COUPLING_RESET/Advance.lean:175`): `PricedReset`, `Usable`, `Income`, `Remainder`, curve and `Lives` at $m+1$ $\Rightarrow\ \exists d$: curve at $m$, `Move`, $|d(x)|\le\mathrm{width}$. `Income.pos : 0 < target Q x 1 ∧ 0 < target Q x V`; `Income.surplus`, `slow` budgets $|\Lambda|\cdot\mathrm{funds}$, `funds a m q = q.cost (J(m+1)) (J m) * δ_m` (l.42, 78-92). `Usable`: probe $V$ with $\mathrm{flags}_{t_m}(V)=\emptyset$ and $|\Lambda|\,\eta_{J(m)}t_m^2\le\mathrm{kinetic}(V)$ (l.55). `PricedReset a η q` $:\iff\forall m$: `Sensor G (params m).clip (params m).paths (η (J m))` $\wedge$ $2(q.\mathrm{cost}_{J(m+1),J(m)}+1)\,\delta_m\le\eta_{J(m)}t_m^2\,q.\mathrm{radius}_{J(m+1),J(m)}$ (`Prices.lean:66-69`; `Sensor` not expanded).
- `Supplier.ports`, `program : PricedReset → Supplier → B.Program` (`.../Stability.lean:54,67`); `Directed.Program` (`YM/PCalc/Band.lean:65`) is `Issues` with `Move` in place of `Lives ∧ Relays`; `Directed.supplies : B.Program → B.bake.Issues N p` (l.74; status outside).
- `Factor.worksNow : A.B.Program` (`…/Roost/Foundry.lean:59`, from `Factor.machine`, `Factor.offering` = `Rain.glazing`, `Factor.originsHere`).

### 8.5 Closure of the constants ("no loss")

FORMAL (`YM/AnalyticBridge/VERIFIED_RESET_STEP/Payment.lean:20-35`; field `cubic` abbreviated):

```lean
def forcing (m : ℕ) := Real.exp (-P.g (B.a.clock.J (m+1)) * B.a.clock.monitor (m+1)^2)
structure Prices (B : Directed G I Z K P) (N m p : ℕ) (q : ResetPrices) (l : Set ℝ) (H w δ b : ℝ → ℝ) : Prop where
  decent : Decent (B.a.params m).clip (B.a.budget m)
  width : Width (B.a.budget m) (B.a.params m).clip (B.a.params m).width
  early : ∀ x∈l,H x ≤ funds B.a m q / 4
  cubic : ...
  fees : ∀ x∈l, let a := B.a.params m; Fees G (B.a.budget m) a.clip a.width a.paths (B.kin.alpha N m) (H x) (w x) (δ x) (b x)
  closes : ∀ x∈l, ∀ A : Activities G (B.a.S.side m p), A.Valid (B.a.budget m) (δ x) (b x) →
    A.Valid (B.a.budget m) (B.a.clock.allowance m) (B.a.clock.forcedAllowance m) ∧ A.KBound (B.a.budget m) (forcing B m)
```

`Time.now` (`Opening.lean:84`; `used`): under `hm : m<N`, `Opened W P A`, `P.g j ≤ (F j i).rate/4` and `credit G (params m) ≤ q.cost j i/4` (with $j=J(m+1)$, $i=J(m)$), `CubicGate D q j' i' x` for all `StepStages j' i'`, $x\ge$ `W.betaEntry j'`, any `E : ℕ → ℕ → Exchange`, and $(Q x).\beta\in$ `band (m+1)` on $s'$: `Prices B N m p q s' (H) (w) (δ) (γ)` holds with
$$H=\mathrm{forecastE}=\mathrm{credit}\cdot\delta_m,\quad w(x)=\mathrm{forecastK},\quad \delta=\mathrm{fraction}=\delta_m/32,\quad \gamma(x)=\mathrm{quoteHard}=\exp\big(-F.\mathrm{rate}\,(t_{m+1}\sqrt{\beta_{m+1}})^2\big),$$
and $H\le\mathrm{portion}$, $\delta\le\mathrm{Echarge}$. The `closes` field is proved from $\delta_m/32\le\delta_m$ (`E_rises`) and $\gamma\le\min\big(e^{-g_{J(m+1)}M_{m+1}^2},\ w_m\big)$ (`K_rises`, `late_force`, l.19).

Numerical content. FORMAL.
- `Fees.regular : regularNeed G p c σ C α H ≤ δ`, `regularNeed = base·H + top·(|α|·t^3)` for `Same S p` (`Investor.lean:21,49`; `Tables.table`, l.50). With $H=\mathrm{credit}\,\delta_m$: $\mathrm{base}\cdot H\le\delta_m/64$; `cash` (`Currency.lean:75`; used): for `A : Forecast F`, $U\ge0$, $c\ge0$: $\forall^\infty x$, with $y=x+c$, $H=\mathrm{credit}\cdot\delta E(x)$, for every `p` with `Same S p`, `p.B = cover x`, `p.threshold = plain.t x`: `Decent` (if `clip.direct ≤ 1`), `Geo.Width p S.clip S.width`, and $\forall e,\ L>0,\ \alpha,\theta,\beta$ with $|\alpha|\le U$, `inBand y β`: $H\le T$, $\delta E(x)/32\le T+\mathrm{bundle}\cdot t(x)^3$, `Fees G p S.clip S.width S.paths α H (A.pair.strong y β) (δE x/32) (exp(-kGoal F y β))`, $T=e.\mathrm{cost}\cdot\mathrm{switch}$. DERIVED (proof body l.108-110): $\mathrm{top}\cdot|\alpha|\,t^3\le\delta E(x)/64$ from `late_cubic (64·top·U)`.
- `Fees.hard : ∃ m κ, softNeed … ≤ m ∧ Payments.Rates p.B γ w m κ` (`Investor.lean:51`).
- `Local.renew` (`Investor.lean:115`; variables `g hx hc hw h` included by l.59, 63, 113-114): `g : G.Simple`, `Local X p v H w`, `R.Bounds c σ C Λ`, `Decent c p`, `Width p c σ`, $20<n$, `Fees G p c σ C α H w δ γ` $\Rightarrow$ `Ingredients (shelves X R p) (fill X R c p v α (delta (X.read v))) p δ γ`; with `Ingredients.gates` this gives `Valid p δ γ` for the reset activities (`Payment.records`, l.67).
- `late_force d c` ($d>0$): $\forall^\infty x,\ \forall F,\ d\le F.\mathrm{rate}/4,\ \forall\beta$ with `inBand (x+c) β`: $e^{-\mathrm{kGoal}(F,x+c,\beta)}\le e^{-d\,M(x+c)^2}$ and $\le w(x)$ (`Opening.lean:19`).
- Recipe invoice. DERIVED (`compatible_ingredients`, `respects`, `Downstream.lean:23-33`: `Ingredients … δ γ` with $\delta\le\mathrm{Echarge}$, $\gamma\le\mathrm{Kcharge}$ is weakened to the `BatchPay` budgets). FORMAL definitions: `portion` $=c\cdot\mathrm{switch}$, `Postage.switch M C L θ x y g` $=(C/L+\tfrac1{16C})\,\delta E(y)+\mathrm{residual}$, `residual` $=\mathrm{bundle}\cdot\big(g^3+g^{-D}(e^{-\mathrm{rate}\,B_x}+e^{-\mathrm{rate}\,M_y^2/(1+B_x)^D})\big)$, `bundle` $=H(1+B_x+M_y+2M_y^{\theta})^{D}$ (`YM/Next/SCHEDULE/Dues.lean:82-94`; `Recipe.lean:47-58`); `Echarge = portion + bundle·t_m^3`; `Kcharge = F.H·exp(-F.rate·(t_{m+1}/gap β)^2)`.
- Same inequalities in the `ITERATION_NO_LOSS` formulation (`Margins.lean`, status outside): `pay_regular` (l.65): $\forall^\infty x$: $\mathrm{poly}\cdot t(x)^3\le\hat g(x)^{11/5}/8$ and $\forall b\in[(x+a)/2,2(x+a)]$: $C\cdot\mathrm{bill}(A,c,k,x,x+a,\theta,b)\le\hat g(x)^{11/5}/8$, `bill` $=\mathrm{poly}\cdot(\hat g(b)^3+\hat g(b)^{-k}\,\mathrm{seeds})$; `pay_forced` (l.88): $0<\gamma\le c/4$ $\Rightarrow$ $\forall^\infty x$: $e^{-\gamma M(x+a)^2}\le e^{-M(x)^{1/5}}$ and $C e^{-c(t(x+a)/\hat g(b))^2}\le e^{-\gamma M(x+a)^2}$ for $b\ge(x+a)/2$.

Meaning of "no loss". DERIVED (files: `History.lean`, `Criteria.lean`, `Payment.lean`, `Opening.lean`, `Downstream.lean`, `Quotes.lean`, `YM/Push/PRICE_COMPILER/Basic.lean`).
1. The constants in the conclusion at level $m$ are $(\sigma_{J(m)},C_{J(m)},\Lambda_m,\delta_m,w_m;\ q_{J(m)},r_{J(m)},\kappa_{J(m)},B_m,t_m)$: functions of $m$ through the calendar only, independent of $N$, $p$ and of the number $N-m$ of steps (`Conv`, `Lives`).
2. `StepStages j i := i ≤ j ∧ j ≤ i+1`, `step_paid : StepStages (J (m+1)) (J m)` (`Basic.lean:27,155`). If $J(m)=J(m+1)$ the derivative order, direction power, support exponent, width $\sigma$, path cap $C$ and clip are identical in hypothesis and conclusion. Docstrings: `Downstream.lean:9` "Even when repeated arbitrarily within a stage"; `Payment.lean:25-26` "Stage transition may hold or decrease the derivative orders at m, not buying by consuming width on each entry"; `Criteria.lean:23-24` "No shrinking exponent through shooting across levels"; `Quotes.lean:10-11` "This is an output *step-local* exponent, not a loan from the NEXT call."
3. Within the step the output is first bounded at exponents $\kappa+3$ (regular) and $\kappa+1$ (hit), then at $\kappa$ after reset and fusion (`preExponent`, `Local.expensive`, `Ac.forest` consuming $a+1\to a$).
4. Margins: regular output $\delta_m/32$ against allowance $\delta_m$; forced output $e^{-g M_{m+1}^2}$ against $w_m=e^{-M_m^{1/5}}$ (retained as `Move.forced`).

---

## 9. Control uniform in the number of steps

### 9.1 Target predicate

FORMAL (`YM/RG/History.lean:229-250`).

```lean
def Running := ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ N p,
    m ≤ N → |A.β N p m - A.levels.clock.hatBeta m| ≤ ε * A.S.scale m
structure Selected : Prop where
  path_shared (N p q m : ℕ) : m ≤ N → (A.rep N p m).path = (A.rep N q m).path
  represents (N p m : ℕ) : m ≤ N → A.Conv N p m
  starts (N p : ℕ) : (A.rep N p N).v = 0 ∧ (A.rep N p N).eval = bare (A.β N p N)
  steps (N p m : ℕ) : m < N → A.Transfer N p m
  reaches (N p : ℕ) : A.β N p 0 = A.levels.clock.bar
  running : A.Running
```
`partition_eq` (l.242): `Selected`, $m\le N$ $\Rightarrow$ $\int\mathrm{rep}_{N,p,m}.\mathrm{eval}\,d\,\mathrm{prior}=\mathrm{partition}(G,n_{N,p},\beta_{N,p}(N))$. `History.nonnegative` (`YM/Vac/Shelter.lean:141`): `Selected`, $m\le N$ $\Rightarrow$ $\mathrm{rep}_{N,p,m}.\mathrm{eval}\ge0$.

### 9.2 Main iteration theorem (abstract form)

FORMAL (`YM/Shoot/Race.lean:67`; `used`, witness `YM.Pert.Parity.parityEndpoint`, immediate user `Graces.winnow`).

```lean
lemma races (h : G.Simple) (H : ∀ N p, R.Issues N p) (hA : Drifting a) :
    ∃ T, R.Stays T ∧ (R.make T).Selected
```
with `Drifting a` $:=\forall i:\ d_{J(i+1)}/\log L_i\le b_\ast /4$ (`YM/Shoot/Reach.lean:70`; `Drifting.pay : Paid B a → Drifting a`, l.73), `Recipe.make R T = ⟨a,T⟩`, `Stays T` $:=\forall N,p$: `Competes R p N 0 (T N p)` (`Race.lean:56-61`), and

```lean
structure Competes (R : Recipe a) (p N m : ℕ) (t : Trail a p) : Prop where
  prices i : m ≤ i → i ≤ N → Lives R N i p (t i) ∧ (t i).beta∈band a i
  fromTop : R.Starter N p (t N)
  persists i : m ≤ i → i < N → R.Relays N i p (t i) (t (i+1))
```
(`Reach.lean:95`).

Statement: $G$ simple; for all $N,p$ the start curve and the one-step propagation of §8.2; $d_{J(i+1)}/\log L_i\le b_\ast /4$ for all $i$. Then there is a family of trajectories $T_{N,p}(m)$ with, for all $N,p$ and all $0\le m\le N$: $\mathcal H(N,p,m)$ with the level-$m$ calendar constants; $T_{N,p}(N).\mathrm{eval}=\mathrm{bare}(\beta_{N,p}(N))$; `Transfer` at every $m<N$; $\beta_{N,p}(0)=\bar\beta$; `Running`.

Components of the proof (FORMAL statements, `Reach.lean`, `Race.lean`).
- `floorBeta a m` $=\bar\beta+\tfrac{b_\ast }{2}s_m$, `ceilBeta a m` $=\bar\beta+2b_\ast s_m$; `limits (a) (h : G.Simple) (i)`: $\mathrm{floor}_i\le\mathrm{ceil}_i$ and $[\mathrm{floor}_i,\mathrm{ceil}_i]\subseteq\mathrm{band}\,a\,i$ (l.57-68; uses `slopeConstant_pos h`, `bar_pos`, $s_i\ge0$).
- `gates` (l.81): `Relays N i p u v`, $G$ simple, `Drifting` $\Rightarrow$ ($v.\beta=\mathrm{floor}_{i+1}\Rightarrow u.\beta<\mathrm{floor}_i$) $\wedge$ ($v.\beta=\mathrm{ceil}_{i+1}\Rightarrow\mathrm{ceil}_i<u.\beta$).
- `narrow` (l.18): $f$ continuous on $[x,y]$, $f(x)\le d\le u\le f(y)$ $\Rightarrow$ $\exists z\le w$ in $[x,y]$: $f(z)=d$, $f(w)=u$, $f([z,w])\subseteq[d,u]$.
- `steps` (l.112): for $m\le N$: $\exists l\le u,\ \exists F:\mathbb R\to\mathrm{Trail}$: $\forall x\in[l,u]$ `Competes R p N m (F x)`; `Curve (budget m) (x ↦ F x m) [l,u]`; $(F\,l\,m).\beta=\mathrm{floor}_m$; $(F\,u\,m).\beta=\mathrm{ceil}_m$. Proof by `Nat.decreasingInduction` from $N$ to $m$.
- `successful` (l.156): $\exists T$: `Competes R p N 0 T` $\wedge$ $(T\,0).\beta=\bar\beta$.
- `trajectory` (`Race.lean:23`): $\beta_{i,j}(0)=\bar\beta$ and `Transfer` for all $j<N$ $\Rightarrow$ `Running`; inner bound $|\beta_{N,p}(i)-\hat\beta_i|\le\sum_{k<i}d_{J(k+1)}$ for $i\le N$, then `Fits.driftSmall`, `Fits.deep`.

### 9.3 Instantiated form

FORMAL (`…/Graces/Eagles.lean:29-33`; `used`).

```lean
structure Nest (V:Bolt A) : Prop where
   born N p : HasSlots (V.history N p N).p (V.history N p N).activities
   held N m p (h: m<N):Protected R N m p (V.history N p m) (V.history N p (m+1)) ∧
     Accurate A.B R.post N m p (V.history N p m) (V.history N p (m+1))
lemma winnow : ∃ V:Bolt A,Nest R V
```
(`winnow` has hypotheses `g : G.Simple`, `R : Factor A`.) `Org.Bolt A` (`YM/Org/Input.lean:57`): `program : A.B.Program`; `history`; `sticks : A.B.bake.Stays history`; `choice : (A.B.bake.make history).Selected`; `moves N m p : m < N → A.B.Move N m p (history N p m) (history N p (m+1))`. `Accurate`: $|u.\beta-v.\beta-\alpha_{N,m}|\le\mathrm{width}$ (`Stability.lean:51`).

DERIVED (`Eagles.lean:33-52`): `winnow` builds a recipe `Y` with `next := Move ∧ Protected ∧ Accurate`, proves `Y.Issues N p` from `hops` (start, l.22) and `faces`/`Spring.moves` (step), and applies `Y.races g hp (Drifting.pay A.B.valid)`.

### 9.4 Existence of `Factor` and `Bolt` on every paid calendar; quantifier order

Scope (FORMAL, same statement): `bally` is an implication from `hG`, `hK`, `hp`, `hQ`, `hQ'`, `he` below, and its innermost block is universally quantified over `a : Levels G` with `Paid W' a` and `AsDivisors a.S`. It contains no assertion that such an `a`, a kernel `K` with `∀ p, p.Branches K G`, or an `Orders` `v` with `Draft v` and `100 ≤ v.supportExp i` exists. Where these are supplied (`constructionRun`, §9.5, §11) was not traced.

FORMAL (`YM/MergeProof/North/Bourse.lean:22`, lemma `Legato.bally`; `used`). Hypotheses: `hG : G.Simple`, `hK : ∀ p : Patch, p.Branches K G`, `hp : ThroughLaunch.Draft v`, `Q` monotone $\ge1$, `he : ∀ i, 100 ≤ v.supportExp i`. Conclusion (prefix):

$\exists$ `s : Sheet G`, `T : MapPrices`, `Y`, `K'`, with `s.kernel = K`, `WithStage s v`; $\exists\tau\ge s.\mathrm{floorL}$, $\forall k\ge\tau$, with `M := currency s T k`: `Nonempty (Rolls M.p)` and $\forall$ `P : Rolls M.p`, $\exists U$, $\forall w\ge U$, $\forall$ `Qt`, `E`, $\exists$ `F : PostCost P`, $\forall\theta_0>0$, $\exists\theta\le\theta_0$ (`Protection P`), $\forall$ `Ht`, `J'`, `T0 : Delays θ`, $\exists V\ge T0$, $\forall V'\ge V$, $\forall$ `D : Bar V'`, `W : Wait D`, $\exists Z\ge W$, $\forall W'\ge Z$, $\forall$ `a : Levels G`, `Paid W' a` $\to$ `AsDivisors a.S` $\to$ $\exists$ `h`, `B : Directed G W' M.O M.K F` with `B.a = a`, $\exists$ `X : Factor (Alloy.mk F θ V' D W' h B)`, … $\exists$ `T` (a `Bolt`) … `Chateau …` $\wedge$ `Stock.Tabs B.a` $\wedge$ `Velour (Family.mk (Issue.trail T) …) …`.

DERIVED (`Bourse.lean:22-62`): inside the proof `obtain ⟨Y,hy⟩:=Graces.winnow hG R` (l.50). `bally` is consumed by `Legato.himalayas` (`YM/MergeProof/North/Bardo.lean:24`).

### 9.5 What the headline retains

FORMAL.
- `Spec.Calibrated C` (`YM/Spec/Closed.lean:58`): $\exists$ `S D T W Y I O K P`, `B : Directed G I O K P`, `F`: `B.bake.Stays F` $\wedge$ `C.path = B.bake.make F` $\wedge$ $\forall N,m,p,\ m<N\to$ `B.Move N m p (F N p m) (F N p (m+1))`. `Spec.Final C f S` has field `calibration : Calibrated C` (l.64-65).
- `Family.Makes` has field `wilson : C.path.Selected` (`YM/Source/Construction.lean:44-45`).
- `FullVolume.Run G` (`YM/FullVolume/Cross.lean:30-48`): fields `kit : Factor alloy`, `T : Bolt alloy`, `makes : (Family.mk (Issue.trail T) …).Makes`; `Run.family := Family.mk (Issue.trail R.T) …`; `Issue.trail V := A.B.bake.make V.history` (`YM/Extra/SOURCE_HISTORIES/Issue.lean:102`).
- `YM.Nonperturbative.continuum` (`YM/Nonperturbative/Continuum.lean:52`): with `R := fundedRun hG hb` (`YM/Independent/ConstructionRun.lean:30`), $\forall p\ \exists q,S$, `F : Final R.family (p.refine q) S`, …
- Review check: `checks/CommonScaleAudit.lean` (`reference_coupling`: $\beta_{N,p}(0)=\bar\beta$ from `h.wilson.reaches`; `normalized_kinetic_metric`, `normalized_loop_jets`, `normalized_regular_remainders` from `h.wilson.represents`; `calibrated_reset`: $|\beta_{N,p}(m)-\beta_{N,p}(m+1)-\alpha_{N,m}|\le1$ from `F.calibration`).

ASSESSMENT (§4.3): "The proof defines an explicit RG map for the leading (marginal) terms in the action, following the general approach of Balaban but with many improvements such as a gauge fixing invariant under discrete lattice symmetries. This agrees with the standard one-loop RG, and bounds on the irrelevant terms are shown to propagate through this map. This leads to parametric bounds on the irrelevant terms in the UV and control of the RG trajectory." ASSESSMENT (§11, items 1–3): $a(0)=1$; $\beta_{N,p}(0)=\beta_{\mathrm{ref}}>0$ for all $N,p$; kinetic normalization. ASSESSMENT (Appendix, `YangMills.WilsonFamily.denominator`): block ratios $b_N\ge3$ odd, nondecreasing, $\log b_N/\log D_N\to0$, "chosen in order to satisfy a rather complicated but explicit inequality in terms of constants appearing in the RG transformation".

---

## 10. Dependence on the pure-gauge measure

Locations only.

(i) Positivity of the Boltzmann weight / probability measure.
- `Wilson.bare_pos`, `partition_pos`, `law` as `withDensity` of an `ENNReal` weight, `IsProbabilityMeasure (law G n β)` (`YM/Wilson/Law.lean:59-98`); `prior` probability (l.55-56).
- Block kernel: `penaltyWeight = exp(-β·penalty·price)`, `penaltyZ_pos`, `likelihood_pos`, `density_positive`, `IsKernel.positive/total`, `noise_mass` (`YM/RG/Block.lean:53-203`); `push_slice`, `push_integrand`, `push_integral` use $0\le\mathrm{density}\le C$ and total mass $1$ (`YM/RG/Push.lean:17-44`).
- `Rep.eval = Real.exp (exponent) * gas` with real exponent (`History.lean:179`); `History.nonnegative` (`YM/Vac/Shelter.lean:141`); `History.partition_eq` (`History.lean:242`).
- Logarithm of the pushed density at the flat configuration: `flatRate = Real.log (push Q.beta Q.eval 1)/|Λ|` (`Recipe.lean:62`); `Income.pos : 0 < target Q x 1 ∧ 0 < target Q x V` (`COUPLING_RESET/Advance.lean:81`); `splits_zero (hp : 0 < target Q x 1)` (`Payment.lean:87`); `actual_eval (hp : 0 < push … 1)` (`Recipe.lean:156`); `Template.realizes … (he.pos x hx).1` (`COUPLING_RESET/Advance.lean:182`).
- Positive Hessian / real Gaussian normalization: `FiniteBound.branch : 0 < det hessian`, `thermal` with $\tfrac12\log\det$ and $\log\prod J$ (`PCalc/Loop.lean:42-66`); `LocalRatio.pos`, `LocalRatio.actual` (Haar density in the exponential chart, l.28-38); `Floor.uniform : Numeric (metric) η A` ($\eta\,v\cdot v\le v\cdot Hv\le A\,v\cdot v$, `PREC/Stacks.lean:58-68`); `Analytic.param` hypothesis `hp` (positive vertical Hessian, `Analytic/Implicit.lean:54-56`).
- Boundedness/integrability by compactness of the group: `bare_integrable`, `continuous_integrable` (`Law.lean:71,101`); `Envelope.integrable … [IsFiniteMeasure μ]` (`YM/RG/Bounded.lean:60`); `Rep.envelope` (`History.lean:195`).
- Real-valued monotone/intermediate-value arguments on the scalar coupling: `narrow`, `gates`, `steps` (`Shoot/Reach.lean:18,81,112`).

(ii) Absence of Grassmann variables.
- `Config G n := Links (Per n) G.El` (`Law.lean:24`); `Rep` consists of `PathData G` (real coefficients, curvature slots), `Activities G n` with `E K : ℕ → Config G n → ℝ`, `beta v : ℝ` (`History.lean:165`; `Activities.lean:62`).
- `StepData.push` integrates over `prior G f` (product Haar) only (`Block.lean:77`); `prediction`, `frames`, `connector` are functions of link variables (l.36-47).
- Start: `Selected.starts : eval = bare (β N p N)` (`History.lean:237`); `Recipe.Starter.raw` (`Criteria.lean:95`); `SurfacePay.matches_raw` (`Recipe.lean:88`).
- Activity algebra uses commutative real products: `gasOccurrence = ∏ i ∈ b, A.K i U` (`Activities.lean:125`); `Ac.forest` with $f\ge0$ (`Ac/Tree.lean:89`); `Dominated`, `SumBudget` absolute sums (`ActivityBounds.lean:12`, `Activities.lean:59`).

(iii) Reflection positivity of a bosonic measure.
- No occurrence of reflection positivity / chessboard in `YM/RG`, `YM/Shoot`, `YM/Price`, `YM/PCalc`, `YM/PREC`, `YM/Ovens`, `YM/Analytic`, `YM/AnalyticBridge`, `YM/AnalyticNext`, `YM/Extra/ITERATION_NO_LOSS`, `YM/UVNext/COUPLING_RESET`, `YM/Progress/DIRECTED_RECIPE`, `YM/MergeProof`, `YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP` (case-insensitive text search for "reflection positiv", "chessboard", "OS positiv"; one hit of the token "RP" in the docstring of `YM/Planned/PRIMARY_INTEGRAL_295/Belays.lean:6`, module-usage 0 used).
- Lattice symmetry (not positivity) is used: `BlockControl.symmetric` (signed permutations and translations `pull s b`, including reflections) and `BlockControl.gauge` (`History.lean:120-128`); `Activities.Moves` (`Activities.lean:87`); `inChannels` average over `Signed` (`PathActions.lean:241`); `bare_pull` (`Law.lean:65`).
- Within `YM/Work`: reflection positivity appears in `YM/Work/B08.lean` (docstring "Reflection positivity after applying any of the characters"), outside the fixed-volume UV iteration.
- ASSESSMENT (§5): reflection positivity, chessboard estimates and transfer-operator representation are used for the infinite-volume compactness step, "taking as input prior estimates obtained through proving the UV convergence".

(iv) Specific coupling slope $b_\ast =11C/(24\pi^2)$.
- Definition `G.slopeConstant` (`Gauge/Colors.lean:184`); `slopeConstant_pos (h : G.Simple)` (`Gauge/Casimir.lean:174`).
- `Calendar.hatBeta` (`History.lean:79`), hence every level-$m$ constant of §5.
- `History.Transfer` (l.226), `Recipe.Relays.drift` (`Criteria.lean:90`), `Kin.Planned.kinetic` (`PCalc/Loop.lean:110`), `alphaBound` (`COUPLING_RESET/Precision.lean:87`).
- Shooting window: `floorBeta`, `ceilBeta`, `limits`, `Drifting`, `gates` (`Shoot/Reach.lean:57-91`); `Large.kick` (`Price/Intent.lean:43`); `trajectory` (`Shoot/Race.lean:23`).
- Scheduling: `betaF` (`Pressure/Seeds.lean:23`), `Bar.bill`, `Bar.enters` (`Price/Length.lean:43,90`), `shop` (`Opening.lean:36`), `block_beta` (`ITERATION_NO_LOSS/Post.lean:68`), `Levels.hat` (`Next/SCHEDULE/Levels.lean:43`).
- `Calibration.determinant_jet`, `thermal_jet` (`ITERATION_NO_LOSS/Determinant.lean:27,47`; used; module docstring "Germ splitting for the fresh (pure determinant/Haar) calculation in RLoops"; statements not expanded).

(v) Absence of a relevant parameter.
- `Rep` carries exactly the scalars `beta` and `v` besides path data and activities (`History.lean:165-171`).
- One-parameter shooting: `Curve` over a real parameter (`Criteria.lean:51`), `Issues.initial` parametrized by $\beta\in\mathrm{band}\,a\,N$ with `Starter.raw : eval = bare u.beta` (l.93-101), `narrow`/`steps`/`successful` (one-dimensional intermediate value theorem; `Reach.lean`), `Selected.reaches : β N p 0 = bar` (`History.lean:239`).
- Two-scalar reset: `Template.install/trial` solved for $(\Delta,v)$ from the two probes $\mathbf 1$ and $V$: `Income.pos`, `Income.surplus`, `Usable` (`COUPLING_RESET/Advance.lean:55-92`), `settled`, `yield_shape` (`Payment.lean:78`, `VERIFIED_RESET_STEP/Advance.lean:25`), `Collection.vac`.
- Normalization conditions that leave no further extracted parameter: `RegularFamily.at_flat`, `RegularFamily.vanish` (`Activities.lean:72-75`); `PathData.metric_zero`, `loop_jets` (`PathActions.lean:161-170`); `Kin.Planned.peak`, `initial` (`PCalc/Loop.lean:100-102`).
- Monotone single-coupling trajectory assumptions: `Fits.delayed`, `Fits.smallField` (`History.lean:107-108`), `Bar.threshold` (`Price/Intent.lean:127`).

(vi) Restriction to gauge-invariant bosonic observables.
- `BudgetPoint.Regular.symmetry : GaugeInvariant F` (`Masks.lean:157`); `ForcedFamily.sym`, `symtest` (`Activities.lean:78-79`); `Atom.Invariant`, `Bounds.invariant` (`PathActions.lean:99,179`); `BlockControl.gauge` (`History.lean:126`); `Fittings.steady`, `Digests.steady` (`Tender.lean:57`, `Ovens/Coffee.lean:85`); `canonical_regular (ha : a.Invariant)` (`TermNorm.lean:38`).
- Observables of the family: `Family.O`, `Family.invariant : GaugeInvariant (C.O N p v o)` (`Source/Construction.lean:42,104`); `Makes.priced` requires `P.Regular` (hence gauge invariance) and `supBounds … (columns * threshold^grade)` for the local sections (l.54-61).
- ASSESSMENT (§4.1): "convergence of correlation functions of certain sequences of gauge-invariant lattice observables".

---

## 11. Not read

- Proof bodies of the fluctuation-integration half of the one step: everything behind `Roof.Sheltered`, `Roof.Embrasure`, `Roof.arches`, `Rain.topped`, `Rain.varnish`, `Rain.sprint`, `Rain.blinking`, `Rain.glazing`, `Zeal`, `Meadow.Budget` (`YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/**` except `Mallow/Pediment.lean`, `Graces/Eagles.lean`, `Roost/Foundry.lean`, head of `Rain/Glazing.lean`). In particular the mechanism by which the input exponent $\kappa_{J(m+1)}$ at cover radius $B_{m+1}$ yields the output exponent $\kappa_{J(m)}+3$ at cover radius $B_m$ was not traced.
- `YM/AnalyticNext/**` (`CONNECTED_ACTIVITY_BOUNDS`, `CONNECTED_ACTIVITY_JETS_E6`, `CONNECTED_LOG_IDENTITY`, `CUBIC_MATCH`, `QUARTIC_MATCH`, `GRID_STOP_ATTENUATION`, `CALENDAR_SCENE_ADAPTER`): not opened.
- `YM/AnalyticBridge/**` other than `VERIFIED_RESET_STEP/{Opening,Downstream,Payment,Advance,Investor,Tables,Trays,Quotes(head),Currency(statements)}.lean`: not opened. Definitions `atlas`, `licensed`, `Compared`, `Catalog`, `Template`, `Honors` (body), `Testing.Ringing`, `Cosmos`, `Prereset`, `Decent`, `Width`, `CubicGate` (beyond its formula), `Sensor`: names seen, definitions not expanded.
- `YM/Planned/**`: only module docstrings of `ATOM_REGULAR_ESTIMATE`; no statements transcribed.
- `YM/MergeProof/**`: only `North/Bourse.lean` (statement and proof skeleton of `bally`) and the statement of `North/Bardo.lean:himalayas`.
- `YM/Work/**`: docstrings only, except `F02.lean`, `F02/Path.lean` (statements quoted in §4); `H01`–`H03` only through their use in `Batch.lean`.
- `YM/Extra/ITERATION_NO_LOSS`: read `Production`, `Planned`, `TermNorm`, `Scales`, `Margins`, `Mechanism`, head of `Post`, parts of `ComplexDerivs`, `Radius`; other modules docstrings only. `Rates`, `Before`, `Warm`, `GapQuote`, `Ticket`, `OnShell` not expanded. Per module-usage most of this directory is outside the headline closure (e.g. `Mechanism` 0/43, `Pre` 0/122, `Gates` 0/49).
- `YM/Extra/WILSON_STARTUP/**` (start of the induction: representation of `bare β` with `Lawful` constants at level $N$): not opened; only the interface `Issues.initial`, `SurfacePay`, `hops`, `Use.Origins` was read.
- Proof of `Kin.Planned` for the constructed family (classical matching, one-loop determinant, derivation of `kinetic` with the value $11C/(24\pi^2)$): not traced.
- Chain from `constructionRun` to `races`: `R2I.RG05Joint.selectRunWithTreasuryPeriod_preselected_quote_orders_postnumeric` (statement read, `YM/Integration/NativePreselectedPostnumericPeriodRun.lean:99`), `engageWithCustodyMetals`, `FullVolume.Run.ramp`: proofs not read. That `YM.Nonperturbative.continuum` reaches `races` is supported here only by the type of `FullVolume.Run` (fields `kit : Factor alloy`, `T : Bolt alloy`) and by `Final.calibration`; `declaration-usage.tsv` lists `races` with witness `YM.Pert.Parity.parityEndpoint`.
- `YM/RG/Patch.lean` beyond l.75, `YM/RG/Measurable.lean`, `YM/Gauge/*` beyond the definitions cited, `YM/Bid/*`, `YM/Pressure/*` beyond `Seeds.lean:1-80`, `YM/Tree/*`, `YM/Cells/*`.
- `checks/*.lean` other than `CommonScaleAudit.lean`; `docs/examples/*.lean` other than the first 200 lines of `OctoberChain.lean`; `evidence/`, `provenance/`, `runs/`.
- Assessment: only §4, §5 (first part), §7.4, §11 and the Appendix entries for `WilsonFamily.denominator/beta/insertion` and `WilsonRegularity.running` were read.

---

## Pointer check (separate agent)

Method: each cited file opened at the cited lines (read-only; `cat -n`, `sed`, `grep`); statuses from `verification/declaration-usage.tsv`, `verification/module-usage.tsv`. Verdicts: CONFIRMED (declaration exists; hypotheses and quantifier order of the paraphrase agree with the Lean text), CORRECTED (exists; paraphrase or pointer amended in place above), NOT FOUND. No item was NOT FOUND.

| # | Digest item | Source opened | Verdict | Correction applied |
|---|---|---|---|---|
| 1 | §0 `Schedule`, `denominator`, `a`, `scale`, `scale_succ`, `side`, `span_side`, `Gentle`, `Calendar.op`, `slopeConstant` | `YM/Lattice/Scale.lean:28-34,39-41,67,99,115,124,129,169`; `YM/RG/History.lean:88`; `YM/Gauge/Colors.lean:184` | CONFIRMED | — |
| 2 | §1, §10(ii) pointer for `Config` | `YM/Wilson/Law.lean:24` | CORRECTED | `Law.lean:23` → `Law.lean:24` (content unchanged; `prior` at l.55 as cited) |
| 3 | §1 `flags`, `Healthy`, `masked`, `UsesFinal`, `increment`, `leftDerivs`, `BudgetPoint`, `dirBound`, `mass`, `Regular`, `supBounds`; `coverNumber`, `Nonwrapping` | `YM/RG/Masks.lean:34,41,70,84,117,120-123,125-136,141,144,154-161,164-166`; `YM/Lattice/Support.lean:43,52,71,80` | CONFIRMED | — |
| 4 | §2 `RegularAddress`, `ForcedAddress`, `eligible`, `SumBudget`, `Activities`, `IsAffineDirection`, `logHessian`, `RegularFamily`, `ForcedFamily`, `Moves`, `EBound`, `KBound`, `Valid`, `admissible`, `gas`, `additive`, `gas_one`; `gasSeries`, `ESeries` | `YM/RG/Activities.lean:30-147`; `YM/RG/ActivityBounds.lean:56,76` | CONFIRMED | — |
| 5 | §2 `Ac.Hit`, `Ac.forest` | `YM/Ac/Tree.lean:12-13,84-91` | CONFIRMED | Conclusion in Lean is `SumBudget (roots X M f a x) (Real.exp γ-1)` (termwise $\ge0$, summable, $\sum\le e^\gamma-1$), for each $x$ |
| 6 | §2 `Bid.quote`, `Payments.Rates`, `Ingredients`, `Digests`, `Buys`, `Ingredients.gates` | `YM/Bid/Kitchen.lean:18`; `YM/Progress/DIRECTED_RECIPE/Tender.lean:32-39`; `…/Batch.lean:32-33,63-68`; `YM/Ovens/Coffee.lean:81-98` | CONFIRMED | — |
| 7 | §3 `Slot`, `Atom`, `budget`, `Invariant`, `Clip`, `PathData`, `metric_zero`, `loop_jets`, `Bounds`, `ell`, `kept`, `clipped`, `baseTerm`, `principal`, `inChannels`, docstring | `YM/RG/PathActions.lean:18-23,38-53,84-108,139-146,150-154,158-185,187-190,210-224,236-242`; `Colors.lean:173` | CONFIRMED | — |
| 8 | §4(a) `Laurent.size`, `strip`, `reward`, `Width`, `Width.estimate`, `Row.strip`, `Bed.covered`, `Towers.Deep`, `Horizon.Suffices` | `YM/Laurent/Eval.lean:34,41-43,48,104,131`; `YM/CellFourier/Circulant.lean:26`; `YM/PREC/Stacks.lean:53-54,111-114,132-139` | CONFIRMED | — |
| 9 | §4(b),(c) `Ambient`, `physical`, `radius`, `atomExt_bound`, `atomExt_series`, `canonical_regular`, `Disc.Tracks`; module counts | `YM/Work/F02/Path.lean:23-26,117,249-251`; `YM/Work/F02.lean:51-53`; `YM/Extra/ITERATION_NO_LOSS/TermNorm.lean:38-39`; `…/Radius.lean:66-69`; `module-usage.tsv` (F02 13/13, F02.Path 58/61, Radius 0/30, ComplexDerivs 0/42) | CONFIRMED | — |
| 10 | §5 `Stage`, `Calendar`, level-$m$ table, `Fits` (all fields), `BlockControl`, `Levels.budget`; `fitsPatch` formula | `YM/RG/History.lean:45-61,64-73,79-86,97-118,120-128,141-156`; `YM/RG/Patch.lean:51` (`radius := (P.J + 3) * P.L.val`) | CONFIRMED | — |
| 11 | §5 `Sheet` → `Rolls` → `Protection` → `Delays` → `Bar` → `Wait` → `Paid` | `YM/Price/Intent.lean:26-35,39-48,50-53,79,88-92,98-99,115-127,134-139,145-162` | CORRECTED | `Large.kick`, `slow`, `fits` and `Protection.small` carry the hypothesis `p.first ≤ j`; `Sheet.has`, `Rolls.grow` added; `Rolls.exists_rolls` requires `G.Simple` |
| 12 | §5 `unforced_threshold`, `late_cubic`, `clock_eqns` | `YM/Extra/ITERATION_NO_LOSS/Margins.lean:81`; `YM/UVNext/COUPLING_RESET/Precision.lean:71`; `YM/Next/SCHEDULE/Calling.lean:21-25`; `…/Dues.lean:52-64` | CONFIRMED | — |
| 13 | §6 `Rep`, `exponent`, `eval`, `Lawful`, `envelope` | `History.lean:165-183,195`; `YM/RG/Bounded.lean:13-15` | CONFIRMED | — |
| 14 | §6 `StepData`, `likelihood`, `noise`, `density`, `push`, `IsKernel` | `YM/RG/Block.lean:22-25,49-51,53,68-72,77-79,158-163` | CONFIRMED | — |
| 15 | §6 `isKernel`, `push_integral` | `Block.lean:203`; `YM/RG/Push.lean:37-39` | CORRECTED | Hypotheses restored: `isKernel` needs `S.patch.Branches S.kernel G`; `push_integral` needs `S.IsKernel β G` and `Integrable F (prior G f)` |
| 16 | §7 `History`, `Conv` (Lean excerpt) | `History.lean:204-206,213-218` | CONFIRMED | — |
| 17 | §7 statement $\mathcal H(N,p,m)$, item 3 | `Activities.lean:70-75` | CORRECTED | Affine log-Hessian vanishes only for labels with `Nonwrapping X_i o_i` |
| 18 | §7 `band`, `Recipe`, `Lives`, `PeriodFuture`, `SurfacePay`, `BatchPay`, `receive`, `flatRate`, `recipe`, `Machine.ready` | `YM/Shoot/Criteria.lean:63,67-71,74-79`; `…/DIRECTED_RECIPE/Recipe.lean:62-69,86-90,103-110,114-126`; `…/VERIFIED_RESET_STEP/Downstream.lean:41-43` | CONFIRMED | `Machine` is a `Prop` structure; `ready` is one of its fields |
| 19 | §7 `Kin`, `Kin.Planned` (`cap`, `peak`, `initial`, `kinetic`, `retains`), `thermal` | `YM/PCalc/Loop.lean:46-49,74-77,93-115` | CONFIRMED | Fields `stage`, `lengths`, `links` (l.94-96) exist besides those listed |
| 20 | §8.1 `Transfer`, `Relays`, `Move`, `Directed.links` | `History.lean:223-227`; `Criteria.lean:88-91`; `YM/PCalc/Band.lean:49-55,57` | CONFIRMED | `links` has hypothesis `m<N` |
| 21 | §8.2 `deviation`, `Curve`, `Issues` (Lean excerpt), `Starter` | `Criteria.lean:35-37,44-49,51-57,93-96,99-106` | CONFIRMED | — |
| 22 | §8.2 quantifier-order paragraph | `Criteria.lean:74-79,102-106`; `History.lean:213-218` | CORRECTED | Input of `advances` is `Lives ∧ band` at level $m+1$ = $\mathcal H(N,p,m+1)$ ∧ `path = R.path N (m+1)` ∧ `R.retain`; "with $\mathcal H$ pointwise" dropped two hypotheses |
| 23 | §8.3 `faces`, `core`, `moves` (Lean excerpt), `predictor`, `forecastE`, `forecastK`, `credit`, `authorized`, `probe`, `Collection.Local`, `preExponent`, `Quotes.early`, `Local.unweighted` | `…/Mallow/Pediment.lean:20-21,33-41,53-54,57-58`; `COUPLING_RESET/Advance.lean:51`; `VERIFIED_RESET_STEP/Opening.lean:67-69`; `…/Tables.lean:19-36,44`; `…/Trays.lean:35-40,71`; `…/Quotes.lean:22-24`; `…/DIRECTED_RECIPE/Economy.lean:45`; `…/Currency.lean:24-31`; TSV: `faces`, `core`, `moves` used | CONFIRMED | — |
| 24 | §8.3 Reading (DERIVED) | same; `…/Roost/Foundry.lean:26-50,57`; `…/Roof/Income.lean:20-29` | CORRECTED | Hypothesis is `Lives` (not $\mathcal H$ alone) at level $m+1$; exponents written $\kappa_{J(m)}$; added: the lemmas are implications from `R : Factor A`, whose field `pledging : Roof.Sheltered …` is a `Prop` |
| 25 | §8.4 `reset` (Lean excerpt, hypotheses in scope) | `VERIFIED_RESET_STEP/Advance.lean:19-23,43,63-70` | CONFIRMED | `include g hm hb hx he`, `include hv hP hc`, `omit hv he in` give exactly `g hm hb hx hc hP`; statement spans l.65-70 |
| 26 | §8.4 `advance`, `Income.pos/surplus/slow`, `funds`, `Usable`, `Supplier.ports`, `program`, `Directed.Program`, `supplies`, `Factor.worksNow` | `COUPLING_RESET/Advance.lean:42,55-58,78-85,175-178`; `COUPLING_RESET/Stability.lean:41-47,51-58,67`; `Band.lean:65-77`; `Foundry.lean:59`; TSV: `supplies` outside | CONFIRMED | `advance` also has `m<N` |
| 27 | §8.4 `PricedReset` | `COUPLING_RESET/Prices.lean:66-69` | CORRECTED | Conjunct `Sensor G (params m).clip (params m).paths (η (J m))` and the quantifier $\forall m$ restored |
| 28 | §8.5 `forcing`, `Prices` (Lean excerpt) | `VERIFIED_RESET_STEP/Payment.lean:20,28-35` | CONFIRMED | — |
| 29 | §8.5 `Time.now`, `closes` argument | `Opening.lean:84-89,109-116` | CORRECTED | Hypothesis `hm : m<N` restored; indices of `P.g`, `credit`, `CubicGate` made explicit |
| 30 | §8.5 `Fees`, `regularNeed`, `Tables.table`, `cash` (quantifier order), `late_force`, `portion`, `Echarge`, `Kcharge`, `switch`, `residual`, `bundle`, `compatible_ingredients`, `respects`, `records` | `Investor.lean:21-27,49-51`; `Tables.lean:50-51`; `Currency.lean:75-84,88,108-110`; `Opening.lean:19-21`; `Recipe.lean:47-58`; `YM/Next/SCHEDULE/Dues.lean:82-94`; `Downstream.lean:23-34`; `Payment.lean:67-69` | CONFIRMED | — |
| 31 | §8.5 `Local.renew` | `Investor.lean:59,63,112-116` | CORRECTED | Hypothesis `g : G.Simple` restored |
| 32 | §8.5 `pay_regular`, `pay_forced` (status outside) | `Margins.lean:21-28,65-67,88-89`; TSV | CONFIRMED | Further hypotheses in Lean: `0<C`, `0≤A`, `0<c` (`pay_regular`); `0<c` (`pay_forced`) |
| 33 | §8.5 "Meaning of no loss" 1–4 (DERIVED), docstring quotations | `History.lean:213-218`; `YM/Push/PRICE_COMPILER/Basic.lean:27,155`; `Downstream.lean:9`; `Payment.lean:25-26`; `Criteria.lean:23-24`; `Quotes.lean:10-11`; `Trays.lean:40`; `Tree.lean:89` | CONFIRMED | TSV: the projection `YM.Input.Directed.Move.forced` has status `outside`; `Move`, `Move.ident`, `Move.step`, `Move.bundle` are `used` |
| 34 | §9.1 `Running`, `Selected`, `partition_eq`, `History.nonnegative` | `History.lean:229-243`; `YM/Vac/Shelter.lean:141` | CONFIRMED | — |
| 35 | §9.2 `races`, `Drifting`, `Drifting.pay`, `Recipe.make`, `Stays`, `Competes`, `gates`, `narrow`, `steps`, `successful`, `trajectory`; TSV status of `races` | `YM/Shoot/Race.lean:19-24,56,61,67-68`; `YM/Shoot/Reach.lean:18-20,57-58,70-73,81-82,95-98,112-116,156-157`; TSV | CONFIRMED | `narrow` has hypothesis $x\le y$; `trajectory` also uses `Schedule.divergent` (`Race.lean:48`) |
| 36 | §9.2 `limits` | `Reach.lean:60-61` | CORRECTED | Hypothesis `G.Simple` restored; first conjunct $\mathrm{floor}_i\le\mathrm{ceil}_i$ added |
| 37 | §9.3 `Nest`, `winnow`, `hops`, `Bolt`, `Accurate`; DERIVED proof outline | `…/Graces/Eagles.lean:19-23,29-50`; `YM/Org/Input.lean:57-62`; `Stability.lean:51-52` | CONFIRMED | The recipe `Y` in `winnow` also strengthens `first` by `HasSlots` (l.36) |
| 38 | §9.4 `bally`: hypotheses and quantifier prefix; l.50; consumer `himalayas` | `YM/MergeProof/North/Bourse.lean:20-22,50`; `…/Bardo.lean:24-25` | CONFIRMED | Elided middle: `X.walls=w ∧ X.exchange=E ∧ (∀ j i,(X.book j i).rate ≤ (Qt j i).rate) ∧ X.menu=Ht ∧ X.auxiliary=J'`, `∃ b : Bandage X Y K'`; "$Z\ge W$", "$W'\ge Z$" are componentwise in `readyHere`, `minLength`, `window`; "$V\ge T0$" is `DelayLe` |
| 39 | §9.4 heading "Unconditional existence" | `Bourse.lean:20-22` | CORRECTED | Statement is conditional on `hK`, `hp`, `he` and universally quantified over `a` with `Paid W' a`, `AsDivisors a.S`; heading and scope line amended |
| 40 | §9.5 `Calibrated`, `Final.calibration`, `Makes.wilson`, `Run`, `Issue.trail`, `continuum`, `fundedRun`, `CommonScaleAudit` | `YM/Spec/Closed.lean:58-65`; `YM/Source/Construction.lean:44-45,54-61,104`; `YM/FullVolume/Cross.lean:30-48`; `YM/Extra/SOURCE_HISTORIES/Issue.lean:102`; `YM/Nonperturbative/Continuum.lean:52-56`; `YM/Independent/ConstructionRun.lean:30`; `checks/CommonScaleAudit.lean:25,40-50,72` | CONFIRMED | — |
| 41 | §10 pointers (i) `bare_pos`, `partition_pos`, `law`, `penaltyWeight`, `penaltyZ_pos`, `IsKernel`, `flatRate`, `Income.pos`, `splits_zero`, `actual_eval`, `FiniteBound.branch`, `LocalRatio`, `Numeric`, `Analytic.param`; (ii) `gasOccurrence`, `Starter.raw`, `matches_raw`; (iii) `B08` docstring; (iv) `hatBeta`, `Transfer`, `kinetic`, `alphaBound`, `floorBeta`, `ceilBeta`, `Large.kick`, `determinant_jet`, `thermal_jet`; (vi) `Regular.symmetry`, `ForcedFamily.sym`, `Fittings.steady`, `Digests.steady`, `Family.invariant` | `Law.lean:58-59,76,82-89`; `Block.lean:53,60,158`; `Recipe.lean:62,88,156`; `COUPLING_RESET/Advance.lean:81,182`; `Payment.lean:87`; `Loop.lean:28-38,64,110`; `Stacks.lean:58-59`; `YM/Analytic/Implicit.lean:11,54-56`; `Activities.lean:78,125`; `Criteria.lean:95`; `YM/Work/B08.lean:5`; `History.lean:79,226`; `Reach.lean:57-58`; `Precision.lean:87`; `Intent.lean:43`; `ITERATION_NO_LOSS/Determinant.lean:27,47`; `Masks.lean:157`; `Tender.lean:57`; `Coffee.lean:85`; `Construction.lean:104` | CONFIRMED | `FiniteBound.branch` is `∀ᶠ x in nhds 0, 0 < det (hessian …)` |

Not checked (pointer check).
- §2 `Work.H01–H03.answer` (only their use in `Batch.lean:66-74`); `Bar.exists_above` (`YM/Price/Length.lean:19`).
- §4(c) `Derivs.ExpPrice`, `slice`, `fee` (`ComplexDerivs.lean`); §4(d) `native_frame_stationary` (`YM/Analytic/Frame.lean:51`).
- §8.3 definitions `Spring.result`, `Return.result`, `Collection.vac`, `atlas`, `licensed`, `Honors` body, `Compared`, `Testing.Ringing`, `Cosmos`, `Sensor`, `Decent`, `Width`.
- §8.5 `Fees.hard` → `softNeed` bound (`Tables.soft_table`), `Deployment.recloses`.
- §9.4 definitions `Chateau`, `Velour`, `Stock.Tabs`, `Bandage`, `WithStage`, `ThroughLaunch.Draft`, `currency`, `DelayLe`; proof of `bally` other than l.50.
- §9.5 proofs of `constructionRun`, `continuum`; `checks/CommonScaleAudit.lean` beyond the lines listed.
- §10 pointers not listed in row 41 (`push_slice`, `push_integrand`, `Envelope.integrable`, `betaF`, `Bar.bill`, `Bar.enters`, `shop` as a slope pointer, `block_beta`, `Levels.hat`, `Template.install/trial`, `yield_shape`, `Makes.priced` beyond its statement, the text-search claim of (iii)).
- All ASSESSMENT items.
