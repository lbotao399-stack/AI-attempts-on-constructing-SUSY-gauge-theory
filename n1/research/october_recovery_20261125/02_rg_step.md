# 02 — Definition of one renormalization-group step (October pure Yang–Mills build)

Source root for Lean pointers: `submissions/openai-20261028/submission/` (paths below are relative to it unless prefixed `checks/`, `docs/`, which are relative to `submissions/openai-20261028/`).
Assessment pointers: `assessment1.txt` (plain-text extraction), cited by section.

Tags: **FORMAL** = transcribed from a Lean statement/definition; **DERIVED** = reading of definitions or proof structure (files named); **ASSESSMENT** = assessment text.

Notation. $G$ = `YM.Gauge` (closed subgroup of $U(D)$, $D$ = `G.repDim`; `YM/Gauge/MatrixGroup.lean:23`). $s(u)=1-\operatorname{Re}\operatorname{tr}u/D$ = `G.price` (`:112`); $\operatorname{ch}(u)=\lVert u-1\rVert_{HS}/\sqrt D$ = `G.chord` (`:115`); $\operatorname{ch}^2=2s$ (`chord_price`, `:117`). $\mathfrak g\cong$ `G.Color` $=\mathbb R^{\dim\mathfrak g}$ (`YM/Gauge/Colors.lean:43`); $\mathcal F(u)=\Pi_{\mathfrak g}\tfrac12(u-u^{-1})$ = `G.curvature` (`:173`). $\Lambda_n=(\mathbb Z/n)^4$ = `Site n`; `Config G n` = maps (positive links of $\Lambda_n$) $\to G$ (`YM/Wilson/Law.lean:24`); $U_p$ = `faceValue` (`YM/Lattice/Faces.lean:47`); $\mu^{\rm Haar}_n$ = `prior G n` = product probability Haar (`YM/Wilson/Law.lean:55`); `bare β U` $=e^{-\beta\sum_p s(U_p)}$ (`:29`, `:58`). $B_4$ = `Signed` = (permutation of axes, sign flips) (`YM/Space/Index.lean:23`); `pull s b U` = pulled-back configuration under $x\mapsto s x+b$ (`YM/Lattice/Path.lean:147`); `gauge t U` $_e=t(x)U_et(x+\hat\mu)^{-1}$ (`:132`).

---

## 1. Scales and block geometry

**1.1 FORMAL** `YM.Schedule` (`YM/Lattice/Scale.lean:28-35`): `block : ℕ → ℕ+` with `block m` odd and $\ge 3$; `period : ℕ → ℕ+` with $4\mid$ `period p`, strictly increasing.
`denominator` $D_0=1$, $D_{k+1}=D_k\cdot{}$`block k` (`:39-41`); `side m p` $=$ `period p`$\cdot D_m$ (`:67`); $a_m=D_m^{-1}$ (`:99`), $a_0=1$ (`:101`); `scale m` $=\log a_m^{-1}$ (`:115`), `scale (m+1) = scale m + log (block m)` (`scale_succ`, `:124`); `oneStep m p : Ratio (side m p) (side (m+1) p)` with `count = block m` (`:78`); `Gentle` $:\ \log(\texttt{block }m)/\texttt{scale }m\to0$ (`:129`).

Level index: $m=0$ coarsest ($a_0=1$), $m=N$ = bare cutoff; one step maps level $m+1$ (fine, $f$) to level $m$ (coarse, $c$), blocking factor $L_m=$ `block m`.

**1.2 FORMAL** `Lattice.Ratio c f` (`YM/Lattice/Subdivision.lean:22-29`): `count`, $f=c\cdot{}$`count`; `embed x = wrap f (count • lift x)` (coarse site $\mapsto$ block centre, centred lift in $(-c/2,c/2]^4$); `parent : Site f → Site c` (`:117`), `residue` (`:85`). Header (`:9-11`): the canonical block uses the centred lift and commutes with reflections for odd ratio.

**1.3 ASSESSMENT** (App. A glossary, entry `YangMills.WilsonFamily.denominator`): $D_N=\prod_{k<N}b_k$, $b_N\ge3$ odd, $b_{N+1}\ge b_N$, $\log b_N/\log D_N\to0$; entry `YangMills.WilsonFamily.period`: $L_p=4(M+p+1)$.

**1.4 FORMAL** `RG.Patch` (`YM/RG/Patch.lean:29-34`): `L : Side`, `J : ℕ`, `4 ≤ J`, `3 ≤ L`, `Odd L`. `radius` $r=(J+3)L$ (`:51`); `sites = box r` $=[-r,r]^4\cap\mathbb Z^4$ (`:53`); `Small = box (L/2)` (`:55`); `Rolls = Fin J → Small` (`:61`);
$$w(x)=\lvert\texttt{Rolls}\rvert^{-1}\,\#\{z\in\texttt{Rolls}:\textstyle\sum_iz_i=x\}\quad(\texttt{weight},\ :87),\qquad\sum_xw(x)=1\ (\texttt{weight\_sum},\ :90).$$

**1.5 FORMAL** `RG.KernelChoices` (`YM/RG/Patch.lean:37-45`): positive reals `penalty` $=\kappa$, `frame_cut`, `predictor_cut`, `axial_factor`.

**1.6 FORMAL** `RG.StepData c f` (`YM/RG/Block.lean:22-25`): `patch`, `kernel`, `sizes : f = c * patch.L`.
`Calendar.op m p : StepData (side m p) (side (m+1) p)` with `kernel := S.kernel`, `patch.J := J (m+1)`, `patch.L` $=$ `block m` (implicit argument fixed by `block_large m`, `block_odd m`; `sizes := (oneStep m p).exact_size`) (`YM/RG/History.lean:88-91`). `Fits.sameFactor m : factor (J (m+1)) = block m`, `monotoneL`, `mono J`, `stepSlow : J (m+1) ≤ J m + 1`, `deep : J → ∞` (`:97-103`).

---

## 2. Gauge fixing inside a patch (frames) and symmetry-breaking tags

All in `YM/RG/Patch.lean`, namespace `YM.RG.Patch`; `CoverConfig G` = link fields on $\mathbb Z^4$; `expandAt b U` = periodic unwrapping of $U$ centred at $b$ (`YM/Lattice/Path.lean:224`). **FORMAL** throughout.

- `Frame G = Points → G.El`; `FrameTag = Points × Order`, `Order = Perm Axis` (`:99-100`, `YM/Lattice/Box.lean:39`).
- `axial U (r,o) x = travel U r (route r x o)` (`:102`): parallel transport from $r$ to $x$ along the coordinate route in axis order $o$ (`route`, `YM/Lattice/Box.lean:44`).
- `via h U x y l = h x * travel U x (route x y l) * (h y)⁻¹` (`:105`).
- Small-field branch `usesMin C U` $:\iff\forall l,k,x,y:\ \operatorname{ch}\big(\texttt{via}(\texttt{axial }U(0,l))\,U\,x\,y\,k\big)<$ `frame_cut` (`:109`).
- `score U h` $=\operatorname{avg}_x\operatorname{avg}_y\operatorname{avg}_l\,s(\texttt{via }h\,U\,x\,y\,l)$ (`:114`).
- `minimizing U h` $:\iff h(0)=1\ \wedge\ \forall h'\,(h'(0)=1\Rightarrow\texttt{score }U\,h\le\texttt{score }U\,h')$ (`:121`); existence `min_exists` (`:124`); `selected U` := a chosen minimiser (`:129`).
- `facesum U` $=\sum$ of $\operatorname{ch}(U_p)$ over plaquettes inside the patch (`:131`); `axialCost U t` $=\sum$ over internal links of $\operatorname{ch}$ of the link in the axial frame $t$ (`:137`); `eligible C U = {t : axialCost U t ≤ axial_factor·(2r+1)·facesum U}` (`:143`).
- Frame and its tag weight (`:148-155`):

```lean
def frameMass (C : KernelChoices) (U : CoverConfig G) (t : P.FrameTag) : ℝ := by
  classical
  exact if P.usesMin C U then (Fintype.card P.FrameTag : ℝ)⁻¹ else
    if t ∈ P.eligible C U then ((P.eligible C U).card : ℝ)⁻¹ else 0
def frame (C : KernelChoices) (U : CoverConfig G) (t : P.FrameTag) : P.Frame G := by
  classical
  exact if P.usesMin C U then P.selected U else fun x => (P.axial U t P.center)⁻¹ * P.axial U t x
```

- `Patch.Branches C G` (`:182-185`): (a) `usesMin C U → ∃! h, minimizing U h`; (b) `usesBest C Y → ∃! u` minimising `bondCost Y`; (c) `(eligible C U).Nonempty`.
- **FORMAL** `Axial.viable` (`YM/Branch/Pick.lean:137`): $\forall G,\ \forall\kappa>0,\ \exists C$ with `C.penalty = κ` and $\forall P$ : `P.Branches C G` (thresholds from `RG.frame_unique`, `RG.predictor_unique`, `YM/Branch/Uniform.lean:18,58`; `axial_factor = 16`).

---

## 3. Block-averaging map and its kernel

All in `YM/RG/Block.lean`, namespace `YM.RG.StepData`, for `S : StepData c f`. **FORMAL**.

- Tags: `SitesChoice = Site c → FrameTag`, `BondChoice = Edge (Site c) → Points`, `Choices = SitesChoice × BondChoice` (`:32-34`).
- `frames U t x = patch.frame kernel (expandAt (embed x) U) (t x)` (`:36`).
- Connector of coarse bond $e=(x,\mu)$ (`:39-42`), for $y\in$ `Points`:
$$Y_e(y)=h_x(y)\cdot\Big[\prod_{j=0}^{L-1}U_{(Lx+y+j\hat\mu,\mu)}\Big]\cdot h_{x+\hat\mu}(y)^{-1},\qquad h_x=\texttt{frames }U\,t\,x .$$
- `bondCost Y u` $=\sum_yw(y)\,s(Y(y)u^{-1})$ (`YM/RG/Patch.lean:159`); `best Y` := a minimiser (`:169`); `usesBest C Y :⟺ bondCost Y (best Y) < predictor_cut` (`:171`); `predict C Y r = if usesBest then best Y else Y r` (`:173`); `predictorMass C Y r = if usesBest then |Points|⁻¹ else w(r)` (`:177`).
- `prediction U t : Config G c`, $e\mapsto$ `predict kernel (connector U t.1 e) (t.2 e)` (`:44`).
- `likelihood U t` $=\prod_x$ `frameMass`$(\ldots)(t_1x)\cdot\prod_e$ `predictorMass`$(Y_e)(t_2e)$ (`:49`); $\ge0$ (`likelihood_pos`, `:114`); $\sum_t$ `likelihood U t` $=1$ under `Branches` (`chosen`, `:123`).
- Penalty (`:53-58`): `penaltyWeight β v` $=e^{-\beta\kappa s(v)}$, `penaltyZ β G` $=\int e^{-\beta\kappa s(v)}dv>0$.
- Noise and kernel density (`:68-72`):

```lean
def noise (β : ℝ) (Q V : Config G c) :=
  ∏ b, (S.penaltyZ β G)⁻¹ * S.penaltyWeight β (V b * (Q b)⁻¹)
def density (β : ℝ) (U : Config G f) (V : Config G c) :=
  ∑ t, S.likelihood U t * S.noise β (S.prediction U t) V
```

$$\texttt{density}_\beta(U,V)=\sum_{t}\ell(U,t)\prod_{b}Z_\beta^{-1}\exp\!\big(-\beta\kappa\,s(V_b\,Q_b(U,t)^{-1})\big).$$
- Step operator (`:77-79`): for $F:\texttt{Config }G\,f\to X$,
$$(\texttt{push}_\beta F)(V)=\int \texttt{density}_\beta(U,V)\,F(U)\,d\mu^{\rm Haar}_f(U)$$
(a density on coarse configurations relative to $\mu^{\rm Haar}_c$).
- `IsKernel β G` (`:158-163`): `density ≥ 0`; jointly measurable; bounded; integrable in $V$; $\int$ `density β U V` $d\mu^{\rm Haar}_c(V)=1$ for every $U$. `isKernel : Branches → IsKernel` (`:203`).
- `push_integral` (`YM/RG/Push.lean:37`): `IsKernel`, $F$ integrable $\Rightarrow\int$`push β F` $d\mu^{\rm Haar}_c=\int F\,d\mu^{\rm Haar}_f$. `push_add`, `push_smul` (`:45,52`).

**DERIVED** (Block.lean, Patch.lean): in the small-field branches the map is $U\mapsto Q(U)$ = weighted Fréchet mean (weights $w$, the $J$-fold convolution of the uniform weight on the centred $L$-block) of $L$-step straight transports between neighbouring patches, read in the minimising patch frames; the coarse link $V$ is drawn from $Z^{-1}e^{-\beta\kappa s(VQ^{-1})}$ around $Q$. Off these branches the tags $(t_1,t_2)$ select an axial frame and a single patch point with the stated probabilities.

---

## 4. Covariance of the kernel under lattice symmetries and gauge transformations

**4.1 FORMAL** `Calendar.BlockControl m p` (`YM/RG/History.lean:120-128`): `branches`; for all $\beta,U,V$, $s\in B_4$, $b\in\Lambda_c$:
`density β (pull s (embed b) U) (pull s b V) = density β U V`; for all site gauge functions $t$ on $\Lambda_f$:
`density β (gauge t U) (gauge (t ∘ embed) V) = density β U V`.

**4.2 FORMAL** `Calendar.blocks_go` (`YM/Branch/Covariant.lean:70-72`): `(∀ P : Patch, P.Branches A.kernel G) → A.BlockControl m p`, via `StepData.channel` (`:50`) and `StepData.covary` (`:56`).

**4.3 DERIVED** (`YM/Branch/Covariant.lean:22-56`): `channel` is proved by reindexing the sum over tags, `Equiv.sum_comp (S.withinChoice s b)`, with `mass_channel` (likelihood of pulled $U$ at tag $t$ = likelihood of $U$ at the transported tag) and `noise_channel`. The frame tag (root point, axis order) and bond tag (patch point) are the symmetry-breaking choices; invariance holds because `density` sums over all of them with symmetric weights.

**4.4 ASSESSMENT** §4.3 and §6.3: gauge fixing invariant under the discrete lattice symmetries, "done by averaging over symmetry breaking choices"; contrasted with axial gauge.

**4.5 FORMAL** Tree-gauge slice inside blocks. `Tree.Forest g` (`YM/Tree/Pines.lean:24-29`): for each fine site a step `up` towards the block root, staying in the block, with decreasing height $\le4L$; exists for odd ratio (`select`, `:33`). `trunks` = tree links (`:77`); `Free` = non-tree links, `Slice G = Free → G.El`, `drape` = (tree links $:=1$, free links := given), `order G` = product Haar on `Slice` (`YM/Tree/Cut.lean:18-19,51,68`).
`Forest.pushing` (`YM/Tree/Cut.lean:114-117`): if `IsKernel`, $F$ `GaugeInvariant` and integrable, and `density` is gauge-covariant as in 4.1, then
$$(\texttt{push}_\beta F)(V)=\int_{\texttt{Slice}}\texttt{density}_\beta(\texttt{drape }x,V)\,F(\texttt{drape }x)\,d(\texttt{order }G)(x).$$

---

## 5. The effective action after $N-m$ steps as a mathematical object

**5.1 FORMAL** `RG.Rep G n` (`YM/RG/History.lean:165-179`): data `path : PathData G`, `clip : Clip`, `activities : Activities G n`, `p : BudgetPoint`, `beta : ℝ`, `v : ℝ`;

```lean
def exponent (U : Config G n) : ℝ :=
  R.v * Fintype.card (Site n) - R.path.inChannels R.clip R.p R.beta U - R.activities.additive R.p U
def eval (U : Config G n) := Real.exp (R.exponent U) * R.activities.gas R.p U
```

$$\rho_R(U)=\exp\!\Big(v\,\lvert\Lambda_n\rvert-\tfrac1{|B_4|}\sum_{s\in B_4}S^{\rm princ}_{\beta}(\texttt{pull }s\,0\,U)-\sum_iE_i^{\rm masked}(U)\Big)\cdot\sum_{b}\prod_{i\in b}K_i(U).$$
Variables: one group element per positive link of $\Lambda_n$; $\rho_R$ is a density w.r.t. $\mu^{\rm Haar}_n$.

**5.2 FORMAL** Leading part, `YM/RG/PathActions.lean`.
- `Slot` = (walk, plaquette type); `Slot.eval U = Ad(travel U 0 walk) 𝓕(U_{p})` $\in\mathfrak g$ (`:38-53`).
- `Atom G k` = $k$ slots + real coefficients; `poly`, `Invariant` (Ad-invariance), `unmasked`, `placed` = masked by healthiness of its footprint (`:84-108`).
- `Clip` = (`direct`, `linear`, `relaxation`) with `linear < direct/16` (`:139-146`).
- `PathData G` (`:150-154`): `row : PlaqAxes → ℕ → ℝ × Slot`, `loop : ℕ → Atom G 2`, `cubic : ℕ → Atom G 3`, `quartic : ℕ → Atom G 4`.
- $\ell(U,p)=\sum_i c_{p,i}\,\texttt{Slot}_{p,i}(U)$ (`ell`, `:190`); `kept c t x U :⟺ ∀p', ch(U_{p'}) ≤ t·exp(sep(x,p')/relaxation)` (`:210`); `clipped c t s = direct·s²/2` if $s\le t$ else `linear·t·s` (`:218`);
`baseTerm c p U f = clipped c t (ch U_f) + [kept] ‖ℓ(U,f)‖²/2`, $t=$ `p.threshold` (`:221`).
- (`:236-242`)

```lean
def principal (c : Clip) (p : BudgetPoint) (β : ℝ) (U : Config G n) : ℝ :=
  β * ((∑ f, R.baseTerm c p U f) + ∑ x : Site n,
      (atomSeries R.cubic p U x + atomSeries R.quartic p U x)) + ∑ x, atomSeries R.loop p U x
def inChannels (c : Clip) (p : BudgetPoint) (β : ℝ) (U : Config G n) :=
  (Fintype.card Signed : ℝ)⁻¹ * ∑ s : Signed, R.principal c p β (pull s 0 U)
```

- Normalisation (`:158-169`): `metric_zero c` $:\ \texttt{direct}\,\delta_{ij}+\sum_k\texttt{symbol0}_{ki}\texttt{symbol0}_{kj}=\delta_{ij}$ on plaquette types; `loop_jets` : zeroth and first lattice moments of the `loop` coefficients vanish. `Bounds c σ C Λ` (`:173-185`): exponentially weighted ($e^{\sigma\cdot\text{length}}$) absolute sums of `row`, `cubic`, `quartic` $\le C$, of `loop` $\le\Lambda$; Ad-invariance of all atoms; `metric`; `loop_normal`.
- **FORMAL** `checks/CommonScaleAudit.lean:40-50`: `normalized_kinetic_metric`, `normalized_loop_jets`, `normalized_regular_remainders` extracted from `C.Makes` for $m\le N$. **ASSESSMENT** §11 item 3: "the quadratic term in the expansion of the effective action is normalized to have identity matrix coefficients".

**5.3 FORMAL** Remainder, `YM/RG/Masks.lean`, `YM/RG/Activities.lean`.
- `flags t U` = sites touching a plaquette with $\operatorname{ch}(U_p)>t$; `Healthy t X U :⟺ X ∩ flags t U = ∅`; `masked t P F` = $F\cdot\mathbf 1_{\rm Healthy}$ (`Masks.lean:34-41,70`).
- `BudgetPoint` = (`power ≥ 2`, `order ≥ 6`, `supportExponent > 0`, `B > 0`, `0 < threshold ≤ 1`) (`Masks.lean:125-136`); `mass P c = exp(supportExponent · coverNumber B P) · c` (`:144`); `Regular P F` : local on $P$, Borel, gauge invariant, $C^{\rm order}$ in left-link increments at healthy $U$ (`:154-161`); `supBounds o P F c` : all left derivatives of order $\le$ `order` in directions with $\lVert A_e\rVert\le t(1+{\rm sep}(e,o))^{\rm power}$ are $\le c$ on healthy $U$ (`:164-166`).
- `Activities G n` (`Activities.lean:62-66`): `reg : ℕ → RegularAddress n` (site, support), `forced : ℕ → ForcedAddress G n` (support, inventory, extraTest), `E K : ℕ → Config G n → ℝ`.
- `RegularFamily` (`:70-75`): each $E_i$ `Regular`; $E_i(1)=0$; for non-wrapping supports, `logHessian (E i) x y = 0` for all affine directions $x,y$ (`IsAffineDirection`: $u_e=a_{\mu}+\sum_\nu(e-o)_\nu d_{\mu\nu}$, `:30`).
- `ForcedFamily` (`:77-84`): $K_i$ gauge invariant, measurable, depends on the support and its flags, nonzero only if `support ∩ flags = inventory` and `extraTest`.
- `additive U` $=\sum_i$ `masked t (supp_i) E_i` (`:131-132`); `gas U` $=\sum_{b\subset\mathbb N\ \rm finite}[\texttt{admissible }U\,b]\prod_{i\in b}K_i(U)$, `admissible` := forced supports pairwise disjoint and $\bigcup_{i\in b}$ inventory$_i$ = `flags t U` (`:114-129`); `gas = 1` if no flags (`gas_one`, `:135`).
- `Valid δ w` (`:106-111`): `RegularFamily`, `ForcedFamily`, `Moves s b` for all $(s,b)$ (the families are permuted by the lattice symmetries, `:87-96`), `EBound δ` : $\sup_x\sum_{i:\,{\rm site}_i=x}$ `mass (supp_i) b_i` $\le\delta$, `KBound w` : $\sup_x\sum_{i:\,x\in{\rm supp}_i}$ `mass (supp_i) ‖K_i‖_∞` $\le w$ (`:98-104`).
- `Rep.Lawful σ C Λ δ w := path.Bounds clip σ C Λ ∧ activities.Valid p δ w` (`History.lean:181-183`); `Rep.envelope` : `Lawful ⇒ eval` measurable and bounded (`:195`).

**5.4 DERIVED** (files of 5.1–5.3): decomposition of the effective action at level $m$ —
marginal/leading: $\beta\cdot[\text{clipped }\tfrac12\lvert\text{plaquette}\rvert^2+\tfrac12\lVert\ell\rVert^2]$ with unit kinetic metric, plus $\beta\cdot$(cubic, quartic curvature atoms), plus $\beta^0\cdot$ `loop` (quadratic atoms with vanishing zeroth and first moments), all averaged over $B_4$; vacuum scalar $v\lvert\Lambda\rvert$; irrelevant small-field remainder $\sum_iE_i$ with $E_i(1)=0$ and vanishing Hessian on affine (constant-curvature) directions; large-field remainder = polymer gas of $K_i$ anchored exactly on the flagged set. The only scalar coordinates of a `Rep` are `beta` and `v`.

---

## 6. Level-dependent classes

**6.1 FORMAL** `Calendar G` (`YM/RG/History.lean:64-86`): `schedule`, `kernel`, `bar > 0`, `stage : ℕ → Stage`, `factor`, `theta`, `J` with `adm m : 4 ≤ J m` (`:73`). With $\sigma_G=$ `G.slopeConstant` $=11\,C_A/(24\pi^2)$ (`YM/Gauge/Colors.lean:180-184`):
$$\hat\beta_m=\texttt{bar}+\sigma_G\,\texttt{scale }m,\quad \hat g_m=\hat\beta_m^{-1/2},\quad \texttt{monitor}_m=e^{(\log\log\hat\beta_m)^2},\quad \texttt{threshold}_m=\hat g_m\,\texttt{monitor}_m,$$
$$\texttt{coverSize}_m=\lceil(\log\hat\beta_m)^2\rceil,\quad \texttt{allowance}_m=\hat g_m^{11/5},\quad \texttt{forcedAllowance}_m=e^{-\texttt{monitor}_m^{1/5}},\quad \texttt{loopCap}_m=2\,\texttt{monitor}_m^{\theta(J_m)}.$$
`Stage` = (`clip`, `order ≥ 6`, `power ≥ 2`, `supportExponent > 0`, `width > 0`, `paths > 0`, `drift ≥ 0`, `columns ≥ 1`, `12 ≤ clip.relaxation·width`) (`:45-61`). `Levels.budget m` = `BudgetPoint` with (`order`,`power`,`supportExponent`) of stage $J_m$, `B = coverSize m`, `threshold = threshold m` (`:141-156`). `Fits` (`:97-118`) includes `delayed : 1 < hatBeta m`, `smallField : threshold m ≤ 1`, `sizeT : 100(coverSize m+1) ≤ side m p`, `fitsPatch : 100(radius+1) ≤ side (m+1) p`, `driftSmall : drift(m+1)/log L_m ≤ J(m+1)⁻²`.

**6.2 FORMAL** `History.Conv N p m` (`:213-218`): `(rep N p m).p = budget m`; `clip = (params m).clip`; `Lawful (width) (paths) (loopCap m) (allowance m) (forcedAllowance m)`; $\beta_{N,p}(m)\in[\hat\beta_m/2,\,2\hat\beta_m]$.

**6.3 FORMAL** `Shoot.Lives R N m p u` (`YM/Shoot/Criteria.lean:74-79`): `u.path = R.path N m`, `u.p = a.budget m`, `u.clip = (a.params m).clip`, `u.Lawful …` (same five constants as 6.2), `R.retain N m p u`. `band a m` $=[\hat\beta_m/2,2\hat\beta_m]$ (`:63`).

---

## 7. Statement of one step and of the induction

**7.1 FORMAL** `History.Transfer N p m` (`YM/RG/History.lean:223-227`):

```lean
def Transfer (N p m : ℕ) :=
  let C := A.levels.clock
  (A.rep N p m).eval = (C.op m p).push (A.β N p (m+1)) (A.rep N p (m+1)).eval ∧
  |A.β N p (m+1) - A.β N p m - G.slopeConstant*Real.log (A.S.block m).val| ≤
    (C.params (m+1)).drift
```

$$\rho_{m}=\texttt{push}^{(m)}_{\beta_{m+1}}\rho_{m+1}\ \text{(pointwise on Config)},\qquad\big|\beta_{m+1}-\beta_m-\sigma_G\log L_m\big|\le\texttt{drift}_{J(m+1)} .$$
The penalty strength of the kernel at the step $m+1\to m$ is $\beta_{m+1}\kappa$ with $\beta_{m+1}$ the scalar of the input `Rep`.

**7.2 FORMAL** `History.Selected` (`:234-240`): `path_shared` ($m\le N$: `path` independent of $p$); `represents` (`Conv N p m` for $m\le N$); `starts` : `(rep N p N).v = 0 ∧ (rep N p N).eval = bare (β N p N)`; `steps` (`Transfer` for $m<N$); `reaches` : $\beta_{N,p}(0)=$ `bar`; `running` : $\forall\varepsilon>0,\ \forall^\infty m,\ \forall N\ge m,\forall p:\ |\beta_{N,p}(m)-\hat\beta_m|\le\varepsilon\,\texttt{scale }m$ (`Running`, `:229`).
`partition_eq` (`:242`): `Selected`, $m\le N$ $\Rightarrow\int\rho_{N,p,m}\,d\mu^{\rm Haar}=$ `partition G (side N p) (β N p N)`.

**7.3 FORMAL** One-step theorem as an interface, `Shoot.Recipe.Issues N p` (`YM/Shoot/Criteria.lean:99-106`), with `Curve P T X` (`:51-57`: on the parameter set $X\subset\mathbb R$, `beta` and `v` continuous, addresses `reg`,`forced` constant, activities continuous in the weighted jet norm `deviation`):

```lean
  advances (m : ℕ) : m < N →
    ∀ l u : ℝ, l ≤ u → ∀ Q, Curve (a.budget (m+1)) Q (Icc l u) →
      (∀ x∈ Icc l u, Lives R N (m+1) p (Q x) ∧ (Q x).beta ∈ band a (m+1)) →
      ∃ T, Curve (a.budget m) T (Icc l u) ∧
        ∀ x∈ Icc l u,Lives R N m p (T x) ∧ R.Relays N m p (T x) (Q x)
```

`Relays N m p u v` (`:88-91`): `u.eval = (op m p).push v.beta v.eval`; $|v.\beta-u.\beta-\sigma_G\log L_m|\le$ `drift(m+1)`; `R.next N m p u v`.
`initial` (`:100-101`): a `Curve` $F$ on `band a N` with `(F β).beta = β`, `Lives R N N p (F β)`, `Starter` (`v = 0`, `eval = bare β`, `R.first`).

Input class $\to$ output class: {continuous one-parameter families of `Rep` at level $m+1$ that are `Lives` with $\beta\in$ `band (m+1)`} $\to$ {continuous families at level $m$ that are `Lives`, linked by `push` and the drift bound}; the output $\beta$ is **not** asserted to lie in `band m`.

**7.4 FORMAL** Induction + shooting. `Recipe.races` (`YM/Shoot/Race.lean:67-68`): `G.Simple`, `∀ N p, R.Issues N p`, `Drifting a` (:= `drift(i+1)/log L_i ≤ σ_G/4`, `YM/Shoot/Reach.lean:70`) $\Rightarrow\exists T$, `R.Stays T ∧ (R.make T).Selected`. Supporting: `steps` (`Reach.lean:112-116`): `R.Issues N p`, `G.Simple`, `Drifting a`, $m\le N$ $\Rightarrow\exists\,l\le u,\ \exists F:\mathbb R\to$ `Trail a p` : $(\forall x\in[l,u]$, `Competes R p N m (F x)`$)$ ∧ `Curve (a.budget m) (fun x => F x m) (Icc l u)` ∧ `(F l m).beta = floorBeta a m` ∧ `(F u m).beta = ceilBeta a m`, where `floorBeta m = bar + (σ_G/2) scale m`, `ceilBeta m = bar + 2σ_G scale m` (`:57-58`) and `Competes R p N m t` (`:95-98`) := $\forall i\in[m,N]$: `Lives R N i p (t i) ∧ (t i).beta ∈ band a i`; `R.Starter N p (t N)`; $\forall i\in[m,N)$: `R.Relays N i p (t i) (t (i+1))`. The statement does not identify the parameter $x$; **DERIVED** (proof `:117-154`): at $m=N$, $x=\beta_N$ through `Issues.initial` (`:119-123`), and each step passes to a subinterval by `narrow` (`:136`). `gates` (`:81-82`): `R.Relays N i p u v`, `G.Simple`, `Drifting a` $\Rightarrow$ (`v.beta = floorBeta a (i+1)` → `u.beta < floorBeta a i`) ∧ (`v.beta = ceilBeta a (i+1)` → `ceilBeta a i < u.beta`). `narrow` (`:18`, intermediate-value selection). `successful` (`:156-157`): `R.Issues N p`, `G.Simple`, `Drifting a` $\Rightarrow\exists T$, `Competes R p N 0 T ∧ (T 0).beta = bar`. `trajectory` (`Race.lean:23-24`): $(\forall N,p:\ \beta_{N,p}(0)=$ `bar`$)$ + (`Transfer N p j` for all $j<N$) $\Rightarrow$ `Running`; the proof uses `Fits.deep` and `Fits.driftSmall` of `H.levels` (`:36,46`).

**7.5 FORMAL** Version retained in the final specification. `Input.Directed.Move N m p u v` (`YM/PCalc/Band.lean:49-55`): `u.eval = (op m p).push v.beta v.eval`; `bake.next N m p u v`; `Lives bake N m p u`; `u.activities.KBound u.p (exp(−g(J(m+1))·monitor(m+1)²))`; $|u.\beta-v.\beta-\alpha(N,m)|\le1$ with `kin.alpha`. `Kin.Planned.kinetic` (`YM/PCalc/Loop.lean:110`): $|\alpha(N,m)+\sigma_G\log L_m|+1\le$ `drift(m+1)`. `Directed.Program` (`Band.lean:65-72`) = 7.3 with `Move` in place of `Relays`. `Spec.Calibrated C` (`YM/Spec/Closed.lean:58-61`): $\exists$ `Directed B`, trails $F$: `B.bake.Stays F ∧ C.path = B.bake.make F ∧ ∀ N m p, m<N → B.Move N m p (F N p m) (F N p (m+1))`; field `calibration` of `Spec.Final` (`:65`). `Family.Makes.wilson : C.path.Selected` (`YM/Source/Construction.lean:45`). Review consumers: `checks/CommonScaleAudit.lean:23-25` (`reference_coupling`), `:67-77` (`calibrated_reset`: `Spec.Final C o S` $\Rightarrow\exists\,\alpha:\mathbb N\to\mathbb N\to\mathbb R,\ \forall N,m,p:\ m<N\Rightarrow|\beta_{N,p}(m)-\beta_{N,p}(m+1)-\alpha(N,m)|\le1$; $\alpha$ is existentially quantified in the review statement, witness `directed.kin.alpha` at `:73`; the relation `Kin.Planned.kinetic` between $\alpha$ and $\sigma_G\log L_m$ is not part of the review statement); `checks/AcceptanceSpec.lean:36,51-59` (field `calibrated_reset`, `:58-59`, same existential form).

**7.6 DERIVED** Where 7.3 is discharged on the used path (from `verification/declaration-usage.tsv` rows `YM.RG.Shoot.Recipe.races` → `YM.PhysicalNext.Repeat.Graces.winnow` [headline witness `YM.Pert.Parity.parityEndpoint`], `YM.UVNext.CouplingReset.program` → `YM.PhysicalNext.Repeat.Roost.Factor.worksNow`, `YM.UVNext.CouplingReset.advance` → `YM.AnalyticBridge.VerifiedReset.Return.reset` [headline witness `YM.SharpGram.habitat`], and the files named; `YM.Input.Directed.holding`, `YM.Extension.UV.all_nearby` have status `outside`): `PhysicalNext.Repeat.Graces.winnow` (`YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Graces/Eagles.lean:33`) calls `Recipe.races` with `Issues` built from `hops` (`:22`, initial) and `Spring.moves` (`…/Mallow/Pediment.lean:58`, advance); `Roost.Factor.worksNow` (`…/Roost/Foundry.lean:59`) $=$ `CouplingReset.program` (`YM/UVNext/COUPLING_RESET/Stability.lean:67`) applied to `VerifiedReset.Use.supplier` (`YM/AnalyticBridge/VERIFIED_RESET_STEP/Downstream.lean:85`); `VerifiedReset.Return.reset` (`…/VERIFIED_RESET_STEP/Advance.lean:65`) calls `CouplingReset.advance` (`YM/UVNext/COUPLING_RESET/Advance.lean:175`).
`winnow` and `worksNow` are statements about an arbitrary `R : Factor A` together with `G.Simple` (section variables `Graces/Eagles.lean:18`, `Roost/Foundry.lean:53,58`): `winnow : ∃ V : Bolt A, Nest R V`, `worksNow : A.B.Program`; `Factor A` (`Roost/Foundry.lean:26-50`) is a structure with proof fields `pledging : Roof.Sheltered …`, `settles`, `inn : WorksIn …`, `floor : AsDivisors A.B.a.S`. Likewise `CouplingReset.program` (`Stability.lean:67`): `PricedReset B.a η q`, `Supplier B η q` $\Rightarrow$ `B.Program`, and `Use.supplier` (`Downstream.lean:85`): `G.Simple`, `Machine …`, `Offering …`, `Origins B` $\Rightarrow$ `Supplier B η q`.
**FORMAL** Unconditional instance on the used path: `PhysicalNext.Repeat.Legato.uv_log` (`YM/SharpGram/Assembly/Flowers.lean:75-76`; TSV: status `used`, headline witness `YM.SharpGram.habitat`, immediate user `YM.SharpGram.coordination`): `G.Simple`, $0<b$ $\Rightarrow$ `∃ C : Family G, C.path.levels.clock.kernel.penalty = b ∧ Spec.Calibrated C ∧ C.Makes ∧ …` (further conjuncts and proof not read; the proof opens with `YM.Axial.viable G b h`, `:77`). Existence of a `Factor`: `Legato.bally` (`YM/MergeProof/North/Bourse.lean:22`; TSV: status `used`, and it is the `immediate_user` entry of `winnow`), under `G.Simple`, `∀ p : Patch, p.Branches K G`, `ThroughLaunch.Draft v`, `Monotone Q`, `∀ i, 1 ≤ Q i`, `∀ i, 100 ≤ v.supportExp i` (statement read only up to the clause `∃ (X : Factor (Alloy.mk …))`).

---

## 8. Anatomy of one step in the proof (what is integrated, background, Gaussian)

**8.1 FORMAL** Exact Gaussian representation of the pushed density. `Next.SectorChange.committed` (`YM/SectorNext/GAUSSIAN_SECTOR_CHANGE/Handoff.lean:132-150`). Hypotheses: `Ringing K g W`, `Cosmos Z K W g a E`, $m<N$, $R$ : `Rep` at level $m+1$, `Lives F.bake N (m+1) p R`, $R.\beta\in$ `band (m+1)`. With $S=$ `op m p`, $x=\hat\beta_m$, `U = ships F N m p`, $j=J(m+1)$, $i=J(m)$, $w=g_{ji}$, $d=a_{ji}\cdot$`threshold (m+1)`, the conclusion contains: $0<w$, $0<d$, $2d<$ `firstRadius G`, $4d<$ `Z.radius`, $R.\beta>0$, $\exists\kappa>0$ such that for every partition of unity `D : Allocation G S x w`, every forest $H$, every cutoff choice $q$, and every $V$:

```lean
S.push R.beta R.eval V = ∑ A : Stores S, sieve U R.beta x V * ∑ k,
  prefactor S G R.beta*Z.scale ^ Fintype.card (Active A x H) * chartCost (v H A k V) (coupling R.beta)*
    ∫ y, (∫ z, dyed U x V k A R (shots S x) H D q Z d (v H A k V) (l H A k V q) y z ∂cloud (v H A k V))
      ∂piHaar G (Frozen A x H)
```

together with positive-definiteness of `fog` and of `Rows.gram` whenever `A.flags = flags (temp x) V`, and integrability (`Licenses`). Restated as `VerifiedReset.Return.earnings` (`YM/AnalyticBridge/VERIFIED_RESET_STEP/Inputs.lean:56-61`) with `gaussian` (`:40-48`).

Ingredients (all **FORMAL** definitions):
- `sieve T β x V` $=\exp\big(-\beta\,\operatorname{avg}_{s\in B_4}\sum_i\texttt{crown}^{\rm down}(\texttt{pull }s\,0\,V)_i\big)$ (`YM/Push/SECTOR_MEASURE/Presented.lean:63`): the clipped quadratic action of the output level evaluated at $V$ (`crown` = `trunk` + `clipped`, `YM/Pressure/Rows.lean:66-68`). `Tube` = (`R : Towers L`, `up`,`high` = path/clip at level $m+1$, `down`,`low` = path/clip at level $m$) (`:94-99`); `Testing.ships` (`YM/Pressure/Seeds.lean:144`).
- `prefactor S G β` $=Z_\beta^{-|\text{bonds of }\Lambda_c|}$ (`YM/Next/FLUCTUATIONS/Sector.lean:71`).
- `Stores S` = (`costs` ⊂ fine plaquettes, `aisles` ⊂ coarse bonds, `flags` ⊂ coarse sites) (`YM/Pressure/Seeds.lean:34-37`); sector `Plot A U k V x w` (`:51-58`): for objects meeting the halo `dome (5·radiusB x)`: fine plaquette $p\in$ `costs` $\Rightarrow\operatorname{ch}(U_p)\ge\tfrac14$`fiery G x L`, $p\notin$ `costs` $\Rightarrow\operatorname{ch}(U_p)\le\tfrac12$`fiery`; coarse bond $b\in$ `aisles` $\Rightarrow\operatorname{ch}(V_bQ_b^{-1})\ge w\,$`fiery`, $b\notin$ `aisles` $\Rightarrow\le2w\,$`fiery`; site $i\in$ `flags` $\iff i\in$ `flags (temp x) V`; `frameMass` of the tag $k_1(i)$ is $>0$; `radiusB x = ⌈(log x)²⌉`, `temp x = x^{-1/2}e^{(\log\log x)^2}` (`:22-25`). `Allocation` = non-negative functions `bill A k U V` with $\sum_A$ `bill` $=1$, supported on `Seeded` (`YM/Push/SECTOR_MEASURE/Profile.lean:30-35`).
- `chill A x F i` : free link $i$ has an endpoint whose parent lies in `A.dome (10·radiusB x)`; `Frozen` / `Active` = chilled / non-chilled free links (`YM/SectorNext/GAUSSIAN_SECTOR_CHANGE/Shell.lean:38-43`). Frozen links are integrated with `piHaar` (product Haar, `…/Haar.lean:53`).
- `coupling β` $=\beta^{-1/2}$ (`…/Change.lean:35`); `chartCost C g` $=(2\pi g^2)^{n/2}\sqrt{\det C}$, $n=|\texttt{Active}|\dim\mathfrak g$ (`…/Counting.lean:103`).
- `cloud C` := `multivariateGaussian 0 C` transported to $\mathbb R^\iota$ (`…/Gaussian.lean:31`); `cloud_cov : C.PosDef → cov(x_i,x_j) = C i j` (`:42`); `cloud_center` (`:51`).
- Integrand `dyed` (`…/Change.lean:63-71`): with $g=\beta^{-1/2}$, $a=m(Y)+g\,z$, fine configuration `U = physical A F V Y (tape a)` (doc comment `:56-62`: regular links are `exp(a) replica`, $Y$ held; definition of `physical` not read): chart cutoffs × `D.bill A k U V` × `S.likelihood U k` × `exposed R (till x) U` × $\exp(-\beta\,\operatorname{avg}$`residual` $+$ `adjustment`$)$; `exposed` = $\rho_R$ with the short-range quadratic `crown` part removed (`expel`, `YM/Push/SECTOR_MEASURE/Presented.lean:40`).
- Change of variables `authorized_change` (`…/Change.lean:137-139`): `Permitted` (`C.PosDef`, $0<\beta$, `Measurable m`, `LocalRatio J`, …), `R.Lawful`, `Teller.Funds` $\Rightarrow$ `Licenses` (`:127-135`), whose field `result` is the single-sector identity $\int_{\texttt{Slice}}(\ldots)\,d(\texttt{order }G)=\texttt{prefactor}\cdot J.\texttt{scale}^{|\texttt{Active}|}\cdot\texttt{chartCost}\cdot\int\!\!\int\texttt{dyed}\,d\,\texttt{cloud}(C)\,d\,\texttt{piHaar}$. `LocalRatio` (`YM/PCalc/Loop.lean:28-38`): density `scale·J` of Haar in the exponential chart on a ball.

**8.2 FORMAL** Covariance and mean of the fluctuation measure.
- `Rows.gram` $=M^{\mathsf T}M$ with `M = move T x V k W A F` (`YM/SectorNext/GAUSSIAN_SECTOR_CHANGE/Remainder.lean:27`; `move` at `…/Affine.lean:208`, a real matrix (slots × colours) × (active links × colours), independent of $Y$).
- `per W A` : column $i$ := column of $(A|_{W_i})^{-1}$ (inverse of the principal submatrix on the window $W_i$), zero outside; `clouded W A = ½(per + perᵀ)` (`…/Windows.lean:67-70`).
- `panels` : windows of links whose parents are within `radiusB x / 20` (`…/Chosen.lean:38-42`).
- `fog A F T x V k = clouded (panels A F) (Rows.gram T x V k (shots S x) A F)` (`…/Chosen.lean:69`); `fog_zero` : entries vanish outside windows (`:85`).
- `meanLog … Y = −(per (panels) (gram))ᵀ *ᵥ blame … Y` (`:72`), `blame = Mᵀ *ᵥ source` (`…/Remainder.lean:31`).
- `opaqueCost` (`…/Chosen.lean:102-110`): $\forall G,P,$ `Teller`, `Branches` $\ \exists v,K,\eta,b,E>0$ (resp. $\ge0$), $\forall^\infty x$, for all steps with `S.patch = P`, $100(1+\texttt{radiusB }x)\le c$, `Funds`, all $A,F,k,V$ with `A.flags = flags (temp x) V`: `gram` has exponentially decaying entries (`Pours`), is `Gapped η` and `PosDef`; `fog − gram⁻¹` has entries bounded by $E\cdot$`rate (−b) (radiusB x/60)`; `fog.PosDef`.

**DERIVED** (files of 8.1–8.2): the fluctuation field is $a=m(Y)+\beta^{-1/2}z$ on active non-tree links in the exponential chart around the background, $z\sim N(0,C)$, $C$ = symmetrised windowed inverse of the Gram matrix of the linearised (action rows ⊕ noise rows) at background $V$, sector $k$, stores $A$; $C$ is finite range by construction and exponentially close to the true inverse.

**8.3 FORMAL** Background and split, nonlinear level (`YM/PCalc/Chart.lean`).
- `replica g V` : fine link $:=1$ if both endpoints have the same parent, else $V_{(\texttt{parent},\mu)}$ (`:35`).
- `AxisChart G B = B.Free → G.Color` (`:56`); `lifting B V a = B.drape (fun i => lieExp (a i) * replica g V i)` (`:60`); `lifted : lifting B V 0 = replica g V` (`:63`).
- `mainTerm p R U` = $\operatorname{avg}_{B_4}$ [unclipped quadratic $+$ cubic $+$ quartic] (`:27`); `noiseTaylor S V U r = κ Σ_e s(V_e · prediction(U,r)_e⁻¹)` (`:78`); `tested B t p R x b = mainTerm p R U + noiseTaylor S V U t` with `V = represent x`, `U = lifting B V b` (`:81-84`).
- `Critical B p R f` (`:88-91`): $f(0)=0$, $f$ analytic at $0$, `tested` analytic at $0$, and for $x$ near $0$ the derivative of $b\mapsto$ `tested B t p R x b` vanishes at $b=f(x)$, for every tag $t$.
- `Guessed B W ρ` (`:97`): $\partial_t\rho(tx)|_0=$ `relative B W x` (linear response = tree-gauge form of $W$ minus `linearCopy`).
- `PriceGap B p R η` (`:100`): $\eta\sum_i\lVert v_i\rVert^2\le D^2_b\,\texttt{tested}(0,0)[v,v]$.
- `ClassicalMatch B p q R T ρ` (`:108`): for $j\le4$ and every tag, the $j$-jets at $0$ of $x\mapsto$ `tested B i p R x (ρ x)` and $x\mapsto$ `mainTerm q T (represent x)` agree.
- `Kin M T` = (`alpha N m : ℝ`, `path N m : PathData G`, `stationary N m p F`) (`YM/PCalc/Loop.lean:74-77`); `Kin.Planned` (`:93-115`): `cap` (`Bounds` at each level), `peak` (4-jet of `mainTerm` at level $N$ = 4-jet of `Wilson.energy`), `initial` (`loop` coefficients at level $N$ are $0$), `gap`, `critical` (`Critical` ∧ `Guessed … (installed ratio A0)`), `classicalPart` (`ClassicalMatch` between levels $m+1$ and $m$), `kinetic` (7.5), `retains` (`:111-115`): for $m<N$ and every forest $F$, `FiniteBound F (path N (m+1)) (path N m) clip_{m+1} clip_m (α N m) O (stationary N m p F) Θ γ Λ` with $\Theta=$ `Q.Γ j`, $\gamma=$ `Q.c j`, $\Lambda=$ `loopCap (m+1)`, $j=J(m+1)$. `FiniteBound F R T p q α A ρ Θ γ Λ` (`:62-71`): for every tag $t$: (`branch`) $\det$ `hessian F t p R x (ρ x)` $>0$ for $x$ near $0$; (`born`) `thermal` $=$ `loop R` $+\tfrac12\log\det$ `hessian` $-\log\prod_i A.J(\rho_i)$ (`:46-49`) is analytic at $0$; (`classicalResult`) `draft α T q` $=\alpha\cdot$ `secondTerm q T` $+$ `loop T` (`:51`) is analytic at $0$; (`wave_price`) for all coarse sites $i,j$ and all $\sigma,\tau:$ `TypeFace 1 → G.ColorIndex → ℂ` with $|\sigma|,|\tau|\le1$ entrywise, with $W=(\texttt{wave }i\,\sigma,\ \texttt{wave }j\,\tau)$, `wave p σ` $=x\mapsto\operatorname{Re}(\texttt{cell }p\,x\cdot\sigma)$ (`:59`; `cell` not read):
$$\big|D^2\texttt{thermal}(0)[W]-D^2\texttt{draft}(0)[W]\big|\le|\Lambda_c|\,\Theta\,\Lambda\,e^{-\gamma\,c},\qquad c=\text{coarse side length }\texttt{c.val}.$$

**8.4 FORMAL** Background and split, linear level.
- `mean S` : coarse 1-forms ← fine 1-forms, $(Qa)(x,\mu)=\sum_yw(y)\int$ of $a$ along the $L$-step straight walk from patch point $y$ of block $x$ (`YM/PREC/FrameResponse.lean:65`); `probe S = mean S + d₀ · fixRoot S` (`:68`).
- `K H = d₁ᵀ H d₁` (`YM/PREC/TreeMatch.lean:68`). `Inputs S W H H'` (`:76-79`): `K H * W = (mean S)ᵀ * K H'` and `mean S * W = 1 − κ⁻¹ • K H'`.
- `extracted S F W = W + d₀ · straighten S F W` (tree-gauge representative, `:26`); `stays` (`:40`).
- `action` (`:93-96`): `Inputs` $\Rightarrow$ with $T=$ `extracted S F W`, $P=1-\texttt{probe }S\cdot T$:
$$T^{\mathsf T}K(H)\,T+\kappa\,P^{\mathsf T}P=K(H').$$
- `Towers L` = (`A0`, `T`, `mf`, `mn`, `o`) (`YM/PREC/Stacks.lean:70-75`); `Towers.Roll` (`:88-96`) includes `mfᵀmf + mnᵀmn + oᵀo = 1` and `orthogonal`; `Horizon.Suffices` (`:132-139`): bounds, `Floor` (metric positivity `Numeric η A` on every torus), `Diagonal`, `Roll` at every step, `top` (`(M.H N N).diagonal.acts n = 1` for every side $n$, `:139`; the field is `Bed.diagonal`, not `Bed.metric`; `Floor.same`, `:66`: `metric.acts n * d 1 n = diagonal.acts n * d 1 n`).
- Exact square completion with defects, `Tube.locates` (`YM/Pressure/Rows.lean:145-147`):
$$\sum\texttt{workF}+\sum\texttt{workI}+\sum\texttt{workC}+\sum\texttt{workN}+\sum\texttt{workL}+\sum\texttt{workD}=\sum_i\texttt{crown}^{\rm up}(U)_i+\sum_b\tfrac\kappa2\operatorname{ch}(V_bQ_b^{-1})^2-\sum_i\texttt{crown}^{\rm down}(V)_i .$$

**8.5 FORMAL** Reassembly into the output `Rep` and reset of $\beta$.
- `earlyValue X R c p v β τ α U = (frozen X R c p v β τ).eval U * exp(−α · receipt R c p U)` (`YM/AnalyticBridge/VERIFIED_RESET_STEP/Evaluation.lean:18-28`); `atlas` : `gaussian = earlyValue …` (`…/Inputs.lean:70-71`).
- `Template` and two-probe equations (`YM/UVNext/COUPLING_RESET/Reset.lean:43-67`): `trial base x d v` = `Rep` with $\beta=$ `base x + d`, scalar $v$; `contrast H V x = log H x 1 − log H x V`; `scalar H x = log(H x 1)/|Λ|`; `residual … x d = (base x + d)·leg V + background V + add V x d − contrast H V x`.
- `CouplingReset.correct` (`YM/UVNext/COUPLING_RESET/Advance.lean:157-162`): `PricedReset`, `Usable` (an all-good probe $V$ with kinetic value $\ge|\Lambda|\eta\,t^2$, `:55-58`), `Income`, `Curve Q`, `Lives` $\Rightarrow\exists d$ continuous with `Curve (budget m) T s` and $(T x).\texttt{eval}\,1=$ `target Q x 1`, $(T x).\texttt{eval}\,V=$ `target Q x V`, where `target Q x = push (Q x).beta (Q x).eval`, `T = install …`, `predictor = (Q x).beta + α(N,m)` (`:47,51`).
- `CouplingReset.advance` (`:175-178`): additionally `Remainder` (`:97-103`) $\Rightarrow\exists d$, `Curve`, `B.Move N m p (T x) (Q x)`, $|d(x)|\le$ `width a m q`.
- `VerifiedReset.Return.reset` (`YM/AnalyticBridge/VERIFIED_RESET_STEP/Advance.lean:65-70`; included section hypotheses `:19-23,43`, with `omit hv he` at `:64`; argument order visible at the call `Use.Machine.run`, `…/Downstream.lean:69`). Hypotheses: `G.Simple`; $m<N$; `Prices B N m p q l H w δ b`; $\forall x\in l$: `Local X (B.a.budget m) (a x) (H x) (w x)`; `Compared X (B.a.budget m) a l`; `PricedReset B.a η q`; `Ringing K f W`; `Cosmos Z K W f r E`; $\forall x\in l$: `atlas B N T d χ r (Q x) X (a x) (τ x)`; `Honors B N m p l H δ b Q`; `Curve (B.a.budget (m+1)) Q l`; $\forall x\in l$: `Lives B.bake N (m+1) p (Q x) ∧ (Q x).beta ∈ band B.a (m+1)`. Conclusion: with `F := result B N Q X a`, `Curve (B.a.budget m) F l`, and for every $x\in l$, with $u=(F x).\beta-(Q x).\beta-\alpha(N,m)$: `licensed B N T d χ r (Q x)`, `B.Move N m p (F x) (Q x)`, $|u|\le$ `width B.a m q`, $t_m^2|u|\le H(x)$, `(F x).v = vac (a x) (τ x)`. File header (`:4`): "Main conditional one-step stability at the supplied physical estimates". On the used path the inputs are supplied at `Use.Machine.run` (`…/Downstream.lean:65-69`): `Prices`, `Honors` from `Machine.passes` (`:54-56`); `atlas` from `Rain.sprint` (`YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Rain/Glazing.lean:85`) through `Spring.spans` (`…/Mallow/Pediment.lean:55`); `Local`, `Compared` from `Spring.core`, `Spring.cmpd` (`Pediment.lean:54,56`); proofs of these suppliers not read.
- `Spring.owns` (`YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Mallow/Pediment.lean:60-61`): output `= finish W c p (shelves …) (branch …) (predictor + Averaging.delta (t.read v)) (vac v τ)` with `finish` (`YM/Progress/DIRECTED_RECIPE/Batch.lean:41`).
- Recipe bookkeeping (`YM/Progress/DIRECTED_RECIPE/Recipe.lean`): `flatRate a m p Q = log(push Q.beta Q.eval 1)/|Λ_m|` (`:62`); `BatchPay.splitting` (`:106-108`): `trunk(…, β = Q.beta + α(N,m) + Δ, v = 0).eval U · exp(Σ logarithm) = push(Q) U / push(Q) 1`; `SurfacePay.matches_raw` (`:88-89`): at level $N$ the representation equals `Wilson.bare β`; `PeriodFuture` (`:114-118`), `recipe` (`:120-126`).

**8.6 DERIVED** (files of 8.1–8.5) Order of operations in one step $m+1\to m$ at fixed coarse $V$: (i) restrict the fine integral to the block tree-gauge slice (4.5); (ii) insert a partition of unity over stores $A$ and sum over tags $k$; (iii) on active links change variables to the exponential chart around the background and to $z$ via $a=m(Y)+\beta^{-1/2}z$, extracting `sieve` (new leading quadratic action at $V$), `prefactor`, Haar-chart and Gaussian normalisations; frozen links stay Haar; (iv) expand/resum the result into a `Rep` with the next level's `path`, coupling `β_in + α(N,m) + δ`, scalar $v$ fixed by the value at $U=1$, $\delta$ fixed by matching at one all-good nonflat probe; (v) $E$, $K$ at the new level satisfy `Valid` with the constants of level $m$.

---

## 9. Dependence on the pure-gauge measure

(i) **Positivity of the Boltzmann weight / probability measure.**
- `bare_pos` (`YM/Wilson/Law.lean:59`), `partition_pos` (`:76`), `law` is a probability measure (`:87-96`).
- Kernel: `likelihood_pos` (`YM/RG/Block.lean:114`), `density_positive` (`:165`), `IsKernel.positive`/`total` (`:159,163`), `push_integral` (`YM/RG/Push.lean:37`), `partition_eq` (`YM/RG/History.lean:242`). The bound `IsKernel.bound` and `push_slice` use $|{\rm density}|={\rm density}$ (`Push.lean:24`).
- Positivity of every effective density: `WardBin.Wheels.gravity : Selected → m ≤ N → 0 < (rep N p m).eval U` (`YM/Next/WARD_BIN/Spin.lean:20`), proved from `bare > 0`, `likelihood ≥ 0`, $\sum$ likelihood $=1$, noise $>0$.
- Logarithms of pushed densities: `flatRate` (`YM/Progress/DIRECTED_RECIPE/Recipe.lean:62`), `actual_eval` needs `0 < push … 1` (`:156-157`); `contrast`, `scalar` (`YM/UVNext/COUPLING_RESET/Reset.lean:50-51`); `Income.pos : 0 < target Q x 1 ∧ 0 < target Q x V` (`…/Advance.lean:81`); `Template.passes` (`Reset.lean:99`).
- $\beta>0$ and $g=\beta^{-1/2}$: `coupling`, `by_coupling` (`YM/SectorNext/GAUSSIAN_SECTOR_CHANGE/Change.lean:35-37`), `Permitted.bpos` (`:98`), `Conv.band` (`YM/RG/History.lean:218`), `Fits.delayed : 1 < hatBeta m` (`:107`).
- Positive-definite fluctuation form: `Permitted.nativePos : C.PosDef` (`Change.lean:97`); `opaqueCost` (`…/Chosen.lean:102-110`: `gram.PosDef`, `Gapped`, `fog.PosDef`); `cloud` is a probability Gaussian (`…/Gaussian.lean:31,39`); `chartCost_pos` (`…/Counting.lean:111`); `PriceGap` (`YM/PCalc/Chart.lean:100`); `Floor.uniform` (`YM/PREC/Stacks.lean:68`).
- Partition of unity: `Allocation.nonneg`, `sums` (`YM/Push/SECTOR_MEASURE/Profile.lean:32-33`).
- Real exponentials throughout: `Rep.eval = exp(exponent)·gas` with real `exponent` (`History.lean:176-179`); $K_i$ real-valued, no sign assumption (`Activities.lean:66`, `KBound` `:102`).

(ii) **Absence of Grassmann variables.**
- All integration variables are link variables: `Config G n = Links (Per n) G.El` (`YM/Wilson/Law.lean:24`); `prior` (`:55`); `push` integrates over `Config G f` only (`YM/RG/Block.lean:77`); `Rep.eval : Config G n → ℝ`; `Activities.E K : ℕ → Config G n → ℝ` (`YM/RG/Activities.lean:65-66`); atoms are polynomials in $\mathfrak g$-valued curvature slots (`YM/RG/PathActions.lean:84-105`).
- **DERIVED** (grep over the 9,457 `.lean` files under `YM/` and the top-level bridges): no occurrence of `Grassmann`, `Berezin`, `Pfaffian`, `Majorana`, `Fermion`, `ExteriorAlgebra`, `CliffordAlgebra`, `Spinor`/`spinor`; the single occurrence of `fermion` is the comment `YM/Maxwell/Wick.lean:10` ("No sign representation from any fermionic grading").
- Fluctuation integral is a real Gaussian probability measure on $\mathbb R^{\texttt{Active}\times\dim\mathfrak g}$ (`…/Gaussian.lean:31`) and Haar on frozen links (`…/Haar.lean:53`).

(iii) **Reflection positivity of a bosonic measure.**
- **DERIVED** (case-insensitive grep for `reflectionpositiv`, `reflection positiv`, `chessboard` in `YM/RG`, `YM/Branch`, `YM/Shoot`, `YM/PCalc`, `YM/PREC`, `YM/Tree`, `YM/Pressure`, `YM/UVNext/COUPLING_RESET`, `YM/SectorNext/GAUSSIAN_SECTOR_CHANGE`, `YM/AnalyticBridge/VERIFIED_RESET_STEP`, `YM/Next/FLUCTUATIONS`, `YM/Progress/DIRECTED_RECIPE`, `YM/Push/SECTOR_MEASURE`, `YM/Wilson`, `YM/Lattice`, `YM/Gauge`): the only hit is the header of `YM/Wilson/Symmetry.lean:10-11` ("A chessboard statement will be separate; symmetry by itself asserts no factorization or positivity"). The definition of the step and the files read for §§7–8 do not invoke reflection positivity.
- Geometric preconditions kept for later reflection arguments: odd block factor (`Schedule.block_odd`, `YM/Lattice/Scale.lean:30`; `Patch.odd_side`, `YM/RG/Patch.lean:34`; header `YM/Lattice/Subdivision.lean:9-11`), $4\mid$ period (`Scale.lean:33`), $B_4$- and translation-covariance of the kernel (4.1) and of the families (`Activities.Moves`, `YM/RG/Activities.lean:87-96`).
- **ASSESSMENT** §5, §6.3: reflection positivity, chessboard estimates and multi-plane reflection arguments are used after the fixed-volume UV limit (infinite volume, Euclidean invariance).

(iv) **The specific coupling slope.**
- `Gauge.slopeConstant = 11·casimir/(24π²)` (`YM/Gauge/Colors.lean:184`); `slopeConstant_pos : G.Simple → 0 < slopeConstant` (`YM/Gauge/Casimir.lean:174`).
- `Calendar.hatBeta` (`YM/RG/History.lean:79`) and all derived thresholds (`:80-86`); `Transfer` drift clause (`:226`); `Relays.drift` (`YM/Shoot/Criteria.lean:90`); `floorBeta`, `ceilBeta`, `Drifting`, `gates` (`YM/Shoot/Reach.lean:57-58,70,81`); `Kin.Planned.kinetic` (`YM/PCalc/Loop.lean:110`); `betaF` (`YM/Pressure/Seeds.lean:23`); `jump`, `margin` (`YM/Extension/UV/Shoot.lean:13-14`); `trajectory` (`YM/Shoot/Race.lean:23`).
- Source of $\alpha(N,m)$: `FiniteBound` with `thermal = loop + ½ log det hessian − log ∏ J` (`YM/PCalc/Loop.lean:46-49,62-71`).
- **ASSESSMENT** Thm 4.1 eq. (7): $\beta_{N,p}/\log a_N^{-1}\to11C_{\mathfrak g}/(24\pi^2)$; §4.3: "agrees with the standard one-loop RG".

(v) **Absence of a relevant parameter (e.g. a mass).**
- Scalar coordinates of a `Rep`: `beta`, `v` only (`YM/RG/History.lean:165-171`); `v` fixed by normalisation at $U=1$ (`scalar_eq`, `YM/UVNext/COUPLING_RESET/Reset.lean:85`; `flatRate`).
- One-parameter shooting in the bare $\beta_N$ only: `Curve` over $X\subset\mathbb R$ (`YM/Shoot/Criteria.lean:51`); `Issues.initial` parametrised by $\beta\in$ `band a N` (`:100-101`); `narrow`, `steps`, `successful` use `intermediate_value_Icc` in one real variable (`YM/Shoot/Reach.lean:18,112,156`; `YM/Extension/UV/Shoot.lean:49`); `Tuning` (`YM/Progress/DIRECTED_RECIPE/Rollout.lean:30-36`).
- One-parameter reset equation: `residual` is a scalar equation in $d$ solved from two probes ($U=1$ and one $V$) (`Reset.lean:64-65`; `correct`, `Advance.lean:157`).
- Normalisation conditions that leave no local term of dimension $<4$ and a single marginal direction: `RegularFamily.at_flat`, `vanish` (`YM/RG/Activities.lean:72-75`), `metric_zero`, `loop_jets` (`YM/RG/PathActions.lean:161-169`); `PathData` contains only quadratic rows and 2-, 3-, 4-slot curvature atoms (`:150-154`).

(vi) **Restriction to gauge-invariant bosonic observables.**
- `Forest.pushing` requires `GaugeInvariant F` (`YM/Tree/Cut.lean:115`); `pack` requires invariance under gauge functions trivial at block roots (`:82`).
- `BlockControl.gauge` (`YM/RG/History.lean:126`); `covary` (`YM/Branch/Covariant.lean:56`).
- `Regular.symmetry : GaugeInvariant F` (`YM/RG/Masks.lean:157`); `ForcedFamily.sym`, `symtest` (`YM/RG/Activities.lean:78-79`); `Atom.Invariant`, `Bounds.invariant` (`YM/RG/PathActions.lean:99,179`); `gauge_flags` (`Masks.lean:43`); `lawful_gi : Lawful → GaugeInvariant R.eval` (`YM/Push/SECTOR_MEASURE/Presented.lean:109`).
- Observables: `Family.invariant : Makes → GaugeInvariant (C.O N p v o)` (`YM/Source/Construction.lean:104`); insertions are complex-valued functions of link variables (`Family.O`, `:42`; `omega`/`moment`, `:40`, `YM/Wilson/Law.lean:99`).
- **ASSESSMENT** §4.1: "gauge-invariant local lattice polynomial $L_v$".

---

## Not read

- Proofs (tactic bodies) of `committed`, `opaqueCost`, `authorized_change` beyond the lines quoted; `Consumer.bought`; definitions of `Cosmos`, `Ringing` internals beyond `YM/Pressure/Seeds.lean:155-163`, `Admitted`, `Authorized`, `Seeded`, `Standing`, `PortionCost`.
- Definitions of `selected`, `fresh`, `bump`, `base`, `input`, `autoShell`, `restrict`, `physical`, `adjustment`, `residual` internals, `reserve`, `doors`, `broad`, `extended`, `shots` body, `Slots`, `Chi` (`YM/SectorNext/GAUSSIAN_SECTOR_CHANGE/{Affine,Held,Broad,Stencils,Remainder}.lean` only partially read).
- `YM/RG08` (857 files), `YM/RG12`, `YM/RG17`, `YM/RG05Readout`, `YM/Primitives`, `YM/Cells`, `YM/Extraction` (seed directories: only directory listings and a few grep hits).
- `YM/AnalyticBridge` other than `VERIFIED_RESET_STEP/{Inputs,Advance,Evaluation}.lean` (read) and headers of the remaining `VERIFIED_RESET_STEP` files; `SELECTED_ORDERED_KERNELS/SectorData.lean` read, rest not.
- `YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP` (398 files): only `Roost/Foundry.lean`, `Graces/Eagles.lean`, `Graces/Momentum.lean`, `Mallow/Pediment.lean:56-63`.
- The cluster/polymer expansion producing `E`, `K` at the new level and their bounds (`Collection`, `Listing`, `Local`, `Honors`, `Prereset`, `Catalog`, `ShapeControl`, `Ingredients.pays`, `Digests`, `Buys`, `Work.H01–H03`); the large-field estimates (`SectorNext/LARGE_FIELD_REMAINDERS`, `Teller.Grants`, `cash`).
- `RG.Supply` (`Sheet`, `Rolls`, `Protection`, `Delays`, `Bar`, `Wait`, `Paid`), `ResetPrices`, `PricedReset`, `MapPrices` usage, `Exchange`, `Postage`: the numerical schedule that chooses `block`, `J`, `stage`, `bar`.
- Construction of `Kin.Planned` and `Horizon.Suffices` (flat kernels `Towers`, `Bed`; `YM/CellFourier`, `YM/Next/STATIONARY`, `YM/Next/FREE_KERNELS`, `YM/Push/FREE_RESOLVENT`, `YM/Push/LOOP_COEFFICIENT`): only the structure statements in `YM/PREC/Stacks.lean`, `YM/PCalc/Loop.lean` were read. The computation identifying $\alpha(N,m)$ with $-\sigma_G\log L_m$ was not read.
- Transport of observables through a step (`Source.TransferData`, `Source.Coefficient`, `SectionData`, `Hol`, `Frames`; `YM/Source/*` other than `Construction.lean`).
- `YM/Branch/{Synchronize,Slide,Transport,Predict,Channel,Center}.lean` proofs (uniqueness of the frame/predictor minimisers); only statements in `Uniform.lean`, `Pick.lean`, `Covariant.lean`.
- `YM/Lattice/{Crossing,Foliation,Faces,Support}.lean` beyond the definitions cited; `YM/Gauge/{Chart,Nearest,Size,Lie,Casimir}.lean` beyond declaration lists.
- Headline theorems (`YM.Nonperturbative.existence`, `continuum`, …) and the path from `Graces.winnow` to them; `verification/module-usage.tsv`; `docs/examples` other than `OctoberChain.lean:1-200`, `LatticeAndScale-20261028.lean`, `README.md`; `checks/` other than `CommonScaleAudit.lean`, `AcceptanceSpec.lean:25-65,165-185`, `AFSourceBridge.lean:1-60`.
- Assessment sections other than §4, §5 (first paragraphs), §6.3, §7.4, §11 (normalisation list), App. A (first entries).

---

## Pointer check (separate agent)

Method: each cited file opened at the cited lines (`cat -n`, `sed -n`, `rg`); statuses from `verification/declaration-usage.tsv`. Verdicts: CONFIRMED / CORRECTED (text above edited in place) / NOT FOUND. Checked 34, confirmed 26, corrected 8, not found 0.

| # | Item | Pointer opened | Verdict |
|---|---|---|---|
| 1 | 1.1 `Schedule`, `denominator`, `side`, `a`, `scale`, `scale_succ`, `oneStep`, `Gentle` | `YM/Lattice/Scale.lean:28-35,39-41,67,78,99,101,115,124,129`; `Side := ℕ+` at `YM/Lattice/Site.lean:17` | CONFIRMED |
| 2 | 1.2 `Ratio`, `embed`, `residue`, `parent` | `YM/Lattice/Subdivision.lean:9-11,22-29,85,117` | CONFIRMED |
| 3 | 1.3 (ASSESSMENT) | `assessment1.txt` App. A, lines 1123-1130 | CORRECTED: $L_p=4(M+p+1)$ is under entry `YangMills.WilsonFamily.period`; the rest is under `…denominator` |
| 4 | 1.4-1.5 `Patch`, `radius`, `Small`, `Rolls`, `weight`, `weight_sum`, `KernelChoices` | `YM/RG/Patch.lean:29-45,51-61,87-94` | CONFIRMED |
| 5 | 1.6 `StepData`, `Calendar.op`, `Fits.sameFactor/monotoneL/mono/stepSlow/deep` | `YM/RG/Block.lean:22-25`; `YM/RG/History.lean:88-91,97-103` | CONFIRMED |
| 6 | §2 `axial`, `via`, `usesMin`, `score`, `minimizing`, `min_exists`, `selected`, `facesum`, `axialCost`, `eligible`, `frameMass`, `frame`, `Branches` | `YM/RG/Patch.lean:99-155,182-185` | CONFIRMED (excerpt identical to source) |
| 7 | §2 `Axial.viable` | `YM/Branch/Pick.lean:137-142`; `YM/Branch/Uniform.lean:18-19,58-59` | CONFIRMED; full name `YM.Axial.viable`; quantifier order $\forall G\,\forall\kappa>0\,\exists C\,\forall P$; TSV `used` |
| 8 | §3 tags, `frames`, `connector`, `prediction`, `likelihood`, `likelihood_pos`, `chosen`, `penaltyWeight`, `penaltyZ`, `noise`, `density`, `push` | `YM/RG/Block.lean:32-79,114,123`; `YM/RG/Patch.lean:159-179`; `travel`, `expandAt` at `YM/Lattice/Path.lean:105,224` | CONFIRMED |
| 9 | §3 `IsKernel`, `isKernel`, `push_integral`, `push_add`, `push_smul` | `YM/RG/Block.lean:158-163,203-208`; `YM/RG/Push.lean:37-55` | CONFIRMED; `bound` is $\exists C\,\forall U,V:$ `density ≤ C`; `push_integral` also assumes `[CompleteSpace X]`; `push_smul` is for `F : Config G f → ℂ` |
| 10 | 4.1 `BlockControl` | `YM/RG/History.lean:120-128` | CONFIRMED |
| 11 | 4.2-4.3 `blocks_go`, `channel`, `covary`, `mass_channel`, `noise_channel` | `YM/Branch/Covariant.lean:13-72` | CONFIRMED (`prediction_channel`, `:13`, is the third ingredient of `channel`) |
| 12 | 4.5 `Forest`, `select`, `trunks`, `Free`, `Slice`, `drape`, `order`, `pack`, `pushing` | `YM/Tree/Pines.lean:24-33,77`; `YM/Tree/Cut.lean:18-19,51,68,81-83,114-117` | CONFIRMED; `pushing` hypothesis `H` is gauge covariance of `density` at the fixed $V$, for all $k$, $U$ |
| 13 | 5.1 `Rep`, `exponent`, `eval` | `YM/RG/History.lean:165-179` | CONFIRMED |
| 14 | 5.2 `Slot`, `Atom`, `Clip`, `PathData`, `ell`, `kept`, `clipped`, `baseTerm`, `principal`, `inChannels`, `metric_zero`, `loop_jets`, `Bounds` | `YM/RG/PathActions.lean:38-53,84-108,139-154,158-190,210-242` | CONFIRMED; `SumBudget f c` := $f\ge0$, summable, $\sum f\le c$ (`YM/RG/Activities.lean:59-60`) |
| 15 | 5.2 `normalized_kinetic_metric`, `normalized_loop_jets`, `normalized_regular_remainders` | `checks/CommonScaleAudit.lean:40-50` | CONFIRMED |
| 16 | 5.3 `flags`, `Healthy`, `masked`, `BudgetPoint`, `mass`, `Regular`, `supBounds`, `Activities`, `RegularFamily`, `ForcedFamily`, `Moves`, `EBound`, `KBound`, `Valid`, `admissible`, `gas`, `additive`, `gas_one`, `Lawful`, `envelope` | `YM/RG/Masks.lean:34-41,70,84-85,125-166`; `YM/RG/Activities.lean:30-135`; `YM/RG/History.lean:181-198`; `Envelope` at `YM/RG/Bounded.lean:13-15` | CONFIRMED |
| 17 | 6.1 `Calendar`, `hatBeta`…`loopCap`, `Stage`, `budget`, `Fits` | `YM/RG/History.lean:45-118,141-156`; `slopeConstant` at `YM/Gauge/Colors.lean:180-184` | CORRECTED (incomplete): added `adm m : 4 ≤ J m` and the `Stage` fields `supportExponent > 0`, `width > 0`, `paths > 0` |
| 18 | 6.2 `Conv`; 6.3 `Lives`, `band` | `YM/RG/History.lean:213-218`; `YM/Shoot/Criteria.lean:63,74-79` | CONFIRMED |
| 19 | 7.1 `Transfer` | `YM/RG/History.lean:223-227` | CONFIRMED (excerpt identical) |
| 20 | 7.2 `Selected`, `Running`, `partition_eq` | `YM/RG/History.lean:229-243` | CONFIRMED; `Running`: $\forall\varepsilon>0\ \forall^\infty m\ \forall N,p:\ m\le N\Rightarrow\ldots$ |
| 21 | 7.3 `Curve`, `Relays`, `Starter`, `Issues` | `YM/Shoot/Criteria.lean:51-57,88-106` | CONFIRMED (excerpt identical); `Issues` is an interface (file header `:4-16`) |
| 22 | 7.4 `races`, `Drifting`, `floorBeta`, `ceilBeta`, `steps`, `gates`, `narrow`, `successful`, `trajectory` | `YM/Shoot/Race.lean:23-24,67-82`; `YM/Shoot/Reach.lean:18-20,57-58,70-71,81-82,95-98,112-116,156-157` | CORRECTED (incomplete): `steps` does not state that the parameter is the bare coupling (that is in the proof); full conclusions of `steps`, `gates`, `successful` and hypotheses of `trajectory` written out |
| 23 | 7.5 `Move`, `kinetic`, `Program`, `Calibrated`, `Final.calibration`, `Makes.wilson` | `YM/PCalc/Band.lean:49-55,65-72`; `YM/PCalc/Loop.lean:110`; `YM/Spec/Closed.lean:58-65`; `YM/Source/Construction.lean:45` | CONFIRMED; `kinetic` carries the hypothesis $m<N$ |
| 24 | 7.5 review consumers `reference_coupling`, `calibrated_reset` | `checks/CommonScaleAudit.lean:23-25,67-79`; `checks/AcceptanceSpec.lean:58-59` | CORRECTED (weaker than paraphrased): `calibrated_reset` asserts $\exists\alpha$ (not a named $\alpha$) with the bound for all $N,m,p$, $m<N$ |
| 25 | 7.6 (DERIVED) `winnow`, `hops`, `Spring.moves`, `worksNow`, `program`, `supplier`, `reset` → `advance` | `…/Graces/Eagles.lean:18-50`; `…/Mallow/Pediment.lean:41-62`; `…/Roost/Foundry.lean:26-59`; `YM/UVNext/COUPLING_RESET/Stability.lean:41-70`; `…/VERIFIED_RESET_STEP/Downstream.lean:41-88`; `…/VERIFIED_RESET_STEP/Advance.lean:74`; TSV rows as quoted | CORRECTED (conditional interface versus proved instance): call chain and TSV statuses confirmed; `winnow`, `worksNow` hold for a given `R : Factor A`; added the unconditional used statement `Legato.uv_log` (`YM/SharpGram/Assembly/Flowers.lean:75-76`) and the `Factor` producer `Legato.bally` (`YM/MergeProof/North/Bourse.lean:22`) |
| 26 | 8.1 `committed`, `earnings`, `gaussian` | `YM/SectorNext/GAUSSIAN_SECTOR_CHANGE/Handoff.lean:119-150`; `…/VERIFIED_RESET_STEP/Inputs.lean:40-61` | CONFIRMED; `F : Directed G I Z K P` is a section variable (`Handoff.lean:119-120`); quantifier order $\exists\kappa>0\ \forall D,H,q$, then the identity for every $V$; further conjuncts not listed in 8.1: $0<E_{ji}$, $\lvert\log Z.J(t)\rvert\le E_{ji}\lVert t\rVert^2$ for $\lVert t\rVert\le4d$, `PortionCost`, `Admitted`, `Authorized` |
| 27 | 8.1 ingredients `sieve`, `crown`, `Tube`, `ships`, `prefactor`, `Stores`, `Plot`, `radiusB`, `temp`, `Allocation`, `chill`, `Frozen`, `Active`, `piHaar`, `coupling`, `chartCost`, `cloud`, `cloud_cov`, `cloud_center`, `dyed`, `expel`, `Permitted`, `Licenses`, `authorized_change`, `LocalRatio` | `YM/Push/SECTOR_MEASURE/Presented.lean:33-64`; `YM/Pressure/Rows.lean:66-68,94-99`; `YM/Pressure/Seeds.lean:22-26,34-37,51-58,144-145`; `YM/Next/FLUCTUATIONS/Sector.lean:71-72`; `YM/Push/SECTOR_MEASURE/Profile.lean:30-36`; `…/Shell.lean:38-43`; `…/Haar.lean:53`; `…/Change.lean:35,63-71,95-103,127-139`; `…/Counting.lean:103-104`; `…/Gaussian.lean:31,42,51`; `YM/PCalc/Loop.lean:28-38` | CONFIRMED; `fiery G x L = temp (x + σ_G log L)` (`Seeds.lean:23,26`); `crown` uses `shorten` (rows with `length·d ≤ R`), `Rows.lean:59-66` |
| 28 | 8.2 `gram`, `move`, `per`, `clouded`, `panels`, `fog`, `fog_zero`, `meanLog`, `blame`, `opaqueCost` | `…/Remainder.lean:27,31`; `…/Affine.lean:208`; `…/Windows.lean:67-70`; `…/Chosen.lean:36-42,69-74,85-86,102-110` | CONFIRMED; in `opaqueCost` the constants are chosen after $(G,P,\texttt{Pt},\texttt{hB})$ and before $x$, $c$, $f$, $S$, $T$, $A$, $F$, $k$, $V$ |
| 29 | 8.3 `replica`, `AxisChart`, `lifting`, `lifted`, `mainTerm`, `noiseTaylor`, `tested`, `Critical`, `Guessed`, `PriceGap`, `ClassicalMatch`, `Kin`, `Kin.Planned` | `YM/PCalc/Chart.lean:27-36,56-63,78-109`; `YM/PCalc/Loop.lean:74-77,93-115` | CONFIRMED |
| 30 | 8.3 `FiniteBound` (`retains`) | `YM/PCalc/Loop.lean:46-51,59-71,111-115` | CORRECTED (incomplete): the second-derivative bound is on pairs of real plane-wave directions with polarisations of modulus $\le1$; the exponent is $-\gamma\cdot$(coarse side length); clauses `branch`, `born`, `classicalResult` added |
| 31 | 8.4 `mean`, `probe`, `K`, `Inputs`, `extracted`, `stays`, `action`, `Towers`, `Roll`, `Suffices`, `locates` | `YM/PREC/FrameResponse.lean:63-68`; `YM/PREC/TreeMatch.lean:21-27,40,68-96`; `YM/PREC/Stacks.lean:58-96,132-139`; `YM/Pressure/Rows.lean:110-147`; `wire` at `YM/Pressure/Cost.lean:187` | CORRECTED (one clause): `Suffices.top` is `(M.H N N).diagonal.acts n = 1`, not a statement on `metric`; all other clauses CONFIRMED |
| 32 | 8.5 `earlyValue`, `atlas`, `Template`, `trial`, `contrast`, `scalar`, `residual`, `Usable`, `Income`, `Remainder`, `correct`, `advance`, `Spring.owns`, `finish`, `flatRate`, `BatchPay.splitting`, `SurfacePay.matches_raw`, `PeriodFuture`, `recipe` | `…/VERIFIED_RESET_STEP/Evaluation.lean:17-29`; `…/Inputs.lean:70-71`; `YM/UVNext/COUPLING_RESET/Reset.lean:43-67,85-105`; `YM/UVNext/COUPLING_RESET/Advance.lean:47-58,78-103,157-178`; `…/Mallow/Pediment.lean:60-62`; `YM/Progress/DIRECTED_RECIPE/Batch.lean:41-42`; `YM/Progress/DIRECTED_RECIPE/Recipe.lean:62-63,86-126,156-158` | CONFIRMED; `advance` carries $m<N$ |
| 33 | 8.5 `VerifiedReset.Return.reset` | `…/VERIFIED_RESET_STEP/Advance.lean:15-23,43,63-75`; `…/Downstream.lean:52-69` | CORRECTED (dropped hypotheses): `G.Simple`, $m<N$, `Prices`, `Local`, `Compared`, `PricedReset`, `Ringing`, `Cosmos` were missing from the hypothesis list |
| 34 | §9 (i) `gravity`; (ii) grep; (iii) `Symmetry.lean` header; (iv) `jump`, `margin`; (vi) `Family.invariant`, `Family.O`, `omega` | `YM/Next/WARD_BIN/Spin.lean:20-40`; `rg -l -i` over `YM/` (9,457 files) and 16 top-level `.lean` files: only `YM/Maxwell/Wick.lean`; `YM/Wilson/Symmetry.lean:10-11`; `YM/Extension/UV/Shoot.lean:13-14`; `YM/Source/Construction.lean:40,42,104` | CONFIRMED |

Not read by the checker: tactic bodies beyond the lines listed; `Rain.sprint`, `Rain.glazing` beyond the statement lines `…/Rain/Glazing.lean:85,97`; `Legato.bally` statement after its `Factor` clause and its proof; `Legato.uv_log` conjuncts after `C.Makes` and its proof; `cell`, `repath`, `integralLink`, `Bed`, `Cross`, `installed`; `Cosmos`, `Prices`, `Honors`, `Local`, `Compared`, `PricedReset`, `Catalog`, `ShapeControl` definitions; digest items 8.6 and the §9 pointers not listed in row 34.
