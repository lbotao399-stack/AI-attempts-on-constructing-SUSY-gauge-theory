# 09 — Stress tensor, translation Ward identity, trace law, non-freeness test

Issue #85 (october-recovery). Source: OpenAI submission of 28 October 2026.

Path conventions. Unprefixed paths are relative to `submissions/openai-20261028/submission/`. Paths beginning `checks/`, `docs/` are relative to `submissions/openai-20261028/`. `A§n` = section n of the review group's assessment (`assessment1.txt`).
Tags: **FORMAL** = transcribed from a Lean statement/definition; **DERIVED** = my reading of definitions or proof bodies (files named); **ASSESSMENT** = from the assessment text.

Standing data (FORMAL, `YM/Spec/Closed.lean:64-73`): `G : Gauge`, `C : Family G`, `f : Extraction.Order`, `S : Table C.book` (the unselected = mixed continuum table), `F : Spec.Final C f S` with fields `calibration : Calibrated C`, `room : Seed C f S`, `sector : Algebra S` (`derivatives : DiffPlan S`, `turns : Rotation S`, `energy : Stress S`, lines 28-31), `α : OS.Selection S`, `phase : Materializes sector α room.kernel.spin`, `B A : Contour S`, `action : Wightman S`, `realization : Relativistic sector α B A action room.kernel.spin`.
Notation used below: $\mathcal F_d$ = `S.Field d` (finite-dimensional complex label quotient of grade $d$), $S^{T}_{v}(x)$ = `S.useAt T x v` for a table `T`, labels $v$, $x\in\mathrm{conf}(n)$ (pairwise distinct points of $\mathbb R^4$); `Axis` $=\{0,1,2,3\}$, time axis `timeAxis = Fin.last 3` (`YM/Space/Index.lean:20`), $e_0$ below = unit vector of `timeAxis`; $\partial_a$ on labels = `P.deriv d a : S.Field d →ₗ[ℂ] S.Field (d+1)` (`YM/Euclid/Differential.lean:20-22`). Phase $i\in X$ = `F.α.space.X`, phase table $S^{(i)}$ = `F.α.ensemble i`, selected phase $\xi_*$ = `F.α.atPoint` (`YM/Phase/Mixture.lean:127-134`).

---

## 1. The stress tensor: space, one-dimensionality, normalization

### 1.1 Definitions (FORMAL)

`YM/Euclid/Stress.lean:57-70`:

```lean
abbrev Stress (S : Table L) := Axis → Axis → S.Field 4
structure Conserved (P : DiffPlan S) (H : S.RealSpin) (J : S.Stress) : Prop where
  symmetric : ∀ a b, J a b = J b a
  real : ∀ a b, S.conj H 4 (J a b) = J a b
  divergence : ∀ b, ∑ a : Axis, P.deriv 4 a (J a b) = 0
def Tensorial (R : S.Rotation) (J : S.Stress) :=
  ∀ K a b, R.act 4 K (J a b) = ∑ i : Axis, ∑ j : Axis,
    (((K.val i a * K.val j b : ℝ) : ℂ)) • J i j
```

`RawTensor H J` (line 68-70): the same transformation law with $K$ restricted to signed coordinate permutations $k$ (`S.mirror H 4 k`).

`YM/Next/UV_STRESS/Tensor.lean` (namespace `YM.Next.UVStress`), for a table $T$ with real structure $H$:

- `expectation T d : T.Field d →ₗ[ℂ] ℂ` (line 22), one-point functional $\langle v\rangle_T$; `centering T p v` $= v-\langle v\rangle_T\,1_p$ (lines 26-29).
- `SymSpace H` $=\{B: B_{ij}=B_{ji},\ \overline{B_{ij}}=B_{ij},\ \texttt{RawTensor}\ H\ B\}$, a real subspace of `T.Stress` (lines 59-60).
- `KernelSpace H` $=\{B\in\texttt{SymSpace}\ H:\ \forall i,j,\ \langle B_{ij}\rangle_T=0\}$ (lines 75-76).
- `Vectors H` $=\{v:\texttt{Axis}\to T.\texttt{Field}\ 5:\ \overline{v_i}=v_i,\ \texttt{mirror}_k v_i=\sum_j k_{ji}v_j\}$ (lines 87-88).
- `currentDiv V H ho : KernelSpace H →ₗ[ℝ] Vectors H`, $B\mapsto\big(i\mapsto\sum_j \partial_j B_{ji}\big)$ (lines 100-101, 117-119).
- `linear_cons` (line 121-122): `currentDiv V H ho v = 0 ↔ Conserved V H v.val`.

For $T=S$ the centering is with respect to the mixed table $S$ (the functional is `frontRead (blank T) 0 d` on $T$ itself; `onepoint`, `YM/Next/UV_STRESS/Limit.lean:82`).

### 1.2 Maxwell case: three candidates, two constraints (FORMAL)

`YM/UVNext/FREE_STRESS_CERTIFICATE/Certificate.lean` (namespace `YM.UVNext.FreeStress`); `F : Frames G`, `H : (freeTable F).RealSpin`, `hG : G.Simple`, `W : DiffPlan (freeTable F)`, `hW : W.Derivatives (freeTable F)`, `ho : W.Orientation H`.

- `mixed_space` (line 57): $(a,b,c)\mapsto a\,\texttt{coilA}+b\,\texttt{coilB}+c\,\texttt{coilC}$ is a bijection $\mathbb R^3\to\texttt{KernelSpace}\ H$ (surjectivity: `exhaust`, `StressSpace.lean:116`).
- `capped_v` (`VRank.lean:104`): $\dim_{\mathbb R}\texttt{Vectors}\ H\le 2$.
- `east_column`, `west_column`, `cross_column` (`Pivots.lean:97,101,105`): with `both` $=(\texttt{switch}\,0\,1,\texttt{switch}\,1\,2)\circ\texttt{currentDiv}$, $\ \texttt{coilA}\mapsto(-256,0)$, $\texttt{coilB}\mapsto(0,-512)$, $\texttt{coilC}\mapsto(128,-128)$.
- `rank_on` (line 44): `Surjective (currentDiv W H ho)`.
- `line_dim` (line 74): `Module.finrank ℝ (LinearMap.ker (currentDiv W H ho)) = 1`.
- Generator (lines 82-86): `generator` $=\texttt{mix}(\tfrac12,-\tfrac14,1)$, `lighting : (generator F H).val = canonicalStress F`,

$$T^{\rm can}_{ab}=\texttt{panel}_{ab}-\tfrac14\delta_{ab}\,\texttt{total},\qquad \texttt{panel}_{ab}=\sum_k\texttt{flat}(a,k,b,k),\quad \texttt{total}=\sum_{b,k}\texttt{flat}(b,k,b,k)$$

(`Rest.lean:12,15`). `flat F a b c e` is the grade-4 label `ff G 4 a b c e = bond (initialPlace a b) (initialPlace c e)` whose value on a jet $A$ is the colour inner product $\langle F_{ab},F_{ce}\rangle$ of curl components (`Couplings.lean:37-39` `eval_tape`, `:92` `ff`; `Cube.lean:60-61`). Hence $T^{\rm can}_{ab}=\sum_k\langle F_{ak},F_{bk}\rangle-\tfrac14\delta_{ab}\sum_{c,k}\langle F_{ck},F_{ck}\rangle$.
- `torch τ := τ • canonicalStress F` (line 111); `certificate` (line 125): if `T.J = torch C.book.grid τ`, $\tau\ne0$, then `FreeDiv T H ho` (surjective, kernel of real dimension one, `T.J` in `KernelSpace`, conserved, nonzero; structure at `YM/Next/UV_STRESS/Dimension.lean:153-158`).

### 1.3 Transfer of the rank to the interacting table (FORMAL)

`YM/Next/UV_STRESS/Dimension.lean:165-168`, `differential_rank`:

```lean
theorem differential_rank (T : Lighthouse C.book) (p : T.W.Orientation a.spin)
    (hf : FreeDiv T a p) (hw : W.Derivatives S) (hh : T.W.Derivatives (Bel C.book))
    (X : Scaling S) (hz : Approaches (path X) (isoPanel X)) (ht : Stable H.spin a.spin W T.W X) :
    Surjective (currentDiv W H.spin ho) ∧
      Module.finrank ℝ (LinearMap.ker (currentDiv W H.spin ho))=1
```

with `H : S.Hierarchy`, `a : (Bel C.book).Hierarchy`, `ho : W.Orientation H.spin`. `Bel L = Spin.comparator L` is the free (Maxwell) comparator table (`YM/Climb/Cells.lean:20`). `Scaling S` (`YM/Climb/Cells.lean:24-31`): linear equivalences $U_k^{(d)}$ (`U k d : Spin.change S d`, used as $(\texttt{Bel}).\texttt{Field}\ d\simeq S.\texttt{Field}\ d$), $\xi_k>0$, $r_k>0$ strictly decreasing, $r_k\to0$.

DERIVED (proof body, lines 169-195): $Z_k=(\texttt{moves})^{-1}\circ(r_k\cdot\texttt{currentDiv}_S)\circ\texttt{centerEquiv}$ converges pointwise to the free $\texttt{currentDiv}$ (`bend_limit`); surjectivity persists for large $k$ (`stays_onto`, line 126); `centerEquiv` (line 77) and `moves` (line 95) give equal dimensions of the two `KernelSpace`s and the two `Vectors`; rank–nullity.

Other instances of the same conclusion (FORMAL statements): `YM.Trace.Over.ranking` and `ChoiceK.rank` (`YM/TraceExtension/Chart/Masts.lean:42,54`, using `free_rank`, `YM/Further/PHYSICAL_PERIOD_LIMIT_F933/FreeRanks.lean:159-160`); `YM.Pert.one_line` (`YM/Pert/Weak.lean:68`).

Statement in standard form (FORMAL + ASSESSMENT A§7.1): the real vector space of $J:\texttt{Axis}^2\to\mathcal F_4$ that are symmetric, fixed by field conjugation, covariant under signed coordinate permutations, centered in $S$, and satisfy $\sum_a\partial_aJ_{ab}=0$ in $\mathcal F_5$, has dimension one.
Lean status of this statement (FORMAL): `differential_rank` gives it for $(S,H,W)$ under `FreeDiv T a p`, `W.Derivatives S`, `T.W.Derivatives (Bel C.book)` and one `X : Scaling S` with `Approaches (path X) (isoPanel X)`, `Stable H.spin a.spin W T.W X`; `ChoiceK.rank` under the hypotheses of `reveals`; `ranking` under an additional surjectivity hypothesis on `Optics ∘ Y'`. On a constructed `Final` it is the field `FirstExtension.ranks` (`YM/Pert/FirstTarget.lean:35-36`) of `YM.Pert.firstTarget` (`:62-64`): for $G$ simple and $b>0$, $\exists C$ … $\forall f\ \exists g,S,\ h:\texttt{Final}\ C\ (f.\texttt{refine}\ g)\ S,\ \exists X:\texttt{Scaling}\ S$ with `Module.finrank ℝ (LinearMap.ker (currentDiv h.sector.derivatives h.room.kernel.spin h.phase.transport.rights)) = 1`. No statement quantified over all `F : Spec.Final` was found (`rg 'finrank ℝ.*currentDiv|currentDiv.*finrank|\(currentDiv [^)]*\)\.ker'` over `YM/`).

### 1.4 Normalization (FORMAL unless marked)

(a) Sign and scaling match with the free tensor. `Scaling.meter` (`YM/Climb/Cells.lean:54-55`): `X.meter B B0` $:\iff\ \forall i,j:\ (U^{(4)}_k)^{-1}\big(\xi_k^{-1}r_k^4\,B_{ij}\big)\to (B_0)_{ij}$.
`produce_current` (`YM/Next/UV_STRESS/Limit.lean:129-133`): under the hypotheses of §1.3, $\exists J\in\texttt{KernelSpace}\ H.\texttt{spin}$, $\exists Y:\texttt{Scaling}\ S$ with $J\neq0$, `currentDiv W H.spin ho J = 0`, `Approaches`, `Stable`, and `Y.meter J.val T.J`. (DERIVED, lines 134-167: $\xi_k=\|r_k^4U_k^{-1}J\|/\|T.J\|$; a subsequential limit on the sphere is $c\,T.J$ with $|c|=1$ by `FreeDiv.one`; $J\to -J$ if $c=-1$.)

(b) Unnormalized Ward charges. `Org.IR S` $=(J,p,Y)$ with `p : ∀ d, Axis → S.Field d →ₗ[ℂ] S.Field (d+1)` (`YM/Org/Input.lean:172-175`); `Climb.Pre H V J p Y` (`YM/Climb/Beams.lean:66-69`): `Conserved V H.spin J`, `RawTensor H.spin J`, `StressLaws S J p Y`, i.e. the shell identity of §2 holds with right-hand side the insertion of $p_d(b)B$.

(c) The constant. `Climb.Crystal H V J p Y c` (`YM/Climb/Beams.lean:83-87`), four fields: `positive : c≠0`; `pre : Shapes H V J p Y` (lines 76-80: `local_ : Pre H V J p Y`, `rights : ColorLaw p V H.spin`, `fills : transverse p`, `orient`); `sizes d : leaves p d = c • leaves V.deriv d`, i.e. $\forall d:\ p_d=c\,\partial$; `ready : commutes V (c⁻¹ • Y) ∧ Collinear V (c⁻¹ • Y)`. Existence of $c$: `pressured` (private, `YM/Bid/Town.lean:49-50`): `V.Inclusions S`, `V.Derivatives S`, `Shapes H.basis.kernel V I.J I.p I.Y`, `Climb.transverse V.deriv`, `A04`, `A05`, `A06` $\Rightarrow\ \exists c\ne0\ \forall d$: `leaves I.p d = c • leaves V.deriv d`; `formed` (`:61-62`) then gives `Crystal`. `A04`, `A05` (`YM/Bid/Angular.lean:43-59`) are `Watches` statements, for `R : MaxwellData C`: $\exists D,N,m\in\mathbb N,\ \rho\ge1$ such that for every `X : Scaling S` and all $d'\ge D$, $n\ge N$, $k\ge m$, $B\ge\rho$ with `Track X V R.T J H.spin R.hT.spin n d' k B` (`YM/Climb/Beams.lean:44-48`: `X.Align V R.T.W … (max d' 4)`, `X.jets n d' k B`, `X.meter J R.T.J`) the following hold. `A04` (any `J`, each grade $d$): $r_k\,U_k^{-1}\partial U_k\to\partial^{\rm free}$ (`ConLap X V.deriv d R.T.W.deriv X.r`; `X.aisle`, `YM/Climb/Tests.lean:44-50`). `A05` (under `Pre H V J p Y`, each grade $d$): $(r_k/\xi_k)\,U_k^{-1}p\,U_k\to\kappa\,\partial^{\rm free}$ and, for each `j : Spin.Ind`, $\xi_k^{-1}\,\texttt{Spin.transport}\ Y\ (U_k^{(d)})\ j\to\kappa\cdot\texttt{Spin.leaf}\ \texttt{R.T.K.lie}\ d\ j$. Here $\kappa$ is the free flux constant, `Lighthouse.Goes.delta : StressLaws (Bel L) T.J (κ • T.W.deriv) (κ • T.K.lie)` (`YM/Climb/Beams.lean:40`). Consequence used in `services` (`YM/Bid/Town.lean:135-139`), for the scaling $Q$ selected there: $c/\xi_k\to\kappa$.

(d) Rescaling and averaging. `normalize_flux` (`YM/Work/A15.lean:22-25`): `Crystal H V J p Y c`, `X.lie = c⁻¹ • Y` $\Rightarrow$ `StressLaws S (c⁻¹ • J) V.deriv X.lie`. `answer : YM.Bid.A15` (`YM/Work/A15.lean:187-192`; statement `YM/Bid/Angular.lean:109-112`): `A10` $\to$ for all `H : S.Hierarchy`, `V : DiffPlan S` with `V.Inclusions S`, `V.Derivatives S`, `V.Orientation H.spin`, all `X : Rotation S` with `X.Laws V H.spin`, `X.Oriented S`, all `J p Y c` with `Crystal H V J p Y c` and `X.lie = c⁻¹ • Y`: $\exists J'$ with `Conserved V H.spin J'`, `Tensorial X J'`, `StressLaws S J' V.deriv X.lie`. DERIVED (proof term, line 190): the witness is $J'=\int_{O(4)}K\cdot(c^{-1}J)\,d\mu_{\rm Haar}(K)$ (`averageStress`, line 86).

(e) Interface on the final object: `Spec.Locals` (`YM/Spec/Closed.lean:41-43`): `conserved : Conserved X.derivatives h X.energy`, `spin : Tensorial X.turns X.energy`, `charges : StressLaws S X.energy X.derivatives.deriv X.turns.lie`.

(f) Absolute normalization against Maxwell.
- `canonical_meter : materialB C none = torch C.book.grid (-1)` (`YM/TraceExtension/Chart/Auth.lean:24`), i.e. `materialB C none` $=-T^{\rm can}$.
- `Litpay` (`Auth.lean:30`), for $G$ simple: $\exists T:\texttt{MaxwellData}\ C$ with `T.T.J = materialB C none`, `T.T.κ = 1`, and `Marvel (Bel C.book) T.hT.spin T.T.J T.T.W`. So in the free theory the tensor $-T^{\rm can}$ satisfies the identity of §2 with coefficient $+1$ (comment `Certificate.lean:81`: "τ=1 choice (flux factor required would be κ=-1)").
- `Scribe.main` (`YM/TraceExtension/Chart/Time.lean:58`), with `Year J k := (J.r k)^4 • transformed (J.U k 4).symm` (`Chart/Stage.lean:55`) and `reCenter` (`Dimension.lean:43-46`):

$$r_k^{4}\,(U^{(4)}_k)^{-1}\big(T_{ab}-\langle T_{ab}\rangle_S\,1\big)\ \longrightarrow\ -T^{\rm can}_{ab}\qquad(k\to\infty).$$

- DERIVED (`year_spec`, `YM/TraceExtension/Chart/North.lean:28-66`): rank one (`ChoiceK.rank`) gives $f_k=v'_kR$ for the conserved sequence $f_k$ of §5.4 and $R$ the recentered `energy`; equality of the rescaled translation fluxes of $f_k$ and of $R$ with the nonzero free flux $y$ (`hU.translation`, `hV.translation`, lines 31-37, 51-56) gives $v'_k\to1$. The translation Ward identity is what fixes the amplitude.

Remaining freedom stated by the reviewers (`docs/examples/TranslationWard-20261028.lean:112-126`; `checks/AcceptanceSpec.lean:19-20`): improvement terms that leave the translation charge unchanged are not excluded by the Ward clause alone; "improvement uniqueness" is not an acceptance clause.

---

## 2. Translation Ward identity

FORMAL definitions, `YM/Euclid/Stress.lean:72-81, 90-97`:

```lean
def Window {n : ℕ} (x : Points (n+1)) (χ : E4 → ℝ) := ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
  χ =ᶠ[𝓝 (x 0)] (fun _ => 1) ∧ ∀ i : Fin n, x i.succ ∉ tsupport χ
def shellGrad (χ : E4 → ℝ) (b : Axis) (x : Points (n+1)) (q : Fin n → S.Tag) (B : S.Field d) :=
  - ∑ a : Axis, ∫ y : E4, ((Analysis.D (basis a) χ y : ℝ) : ℂ) *
    S.useAt T (Points.cons y x) (Fin.cons ⟨4,J a b⟩ (Fin.cons ⟨d,B⟩ q))
```

`StressLaws.translation` (line 92-94): `shellGrad T J χ b x q B = S.useAt T x (Fin.cons ⟨d+1,Y d b B⟩ q)` for all $n$, $x\in\mathrm{conf}(n+1)$, $q$, windows $\chi$, $b$, $d$, $B$. `DiffPlan.Derivatives.kernels` (`YM/Euclid/Differential.lean:61-64`): insertion of $\partial_aB$ at slot 0 equals `Points.gradient 0 a` of the kernel.

**Theorem (FORMAL; `checks/WardFormulationAudit.lean:25-35` `phase_translation_derivative`; clause `TranslationWard.translation`, `checks/AcceptanceSpec.lean:87-95`).** For every `F : Spec.Final C o S`, every phase $i\in X$, all $n,d\in\mathbb N$, $x=(x_0,\dots,x_n)\in\mathrm{conf}(n+1)$, $q:\{1..n\}\to\bigsqcup_e\mathcal F_e$, every $\chi$ with `Window x χ`, every $b$, every $B\in\mathcal F_d$:

$$-\sum_{a=0}^{3}\int_{\mathbb R^4}dy\ (\partial_a\chi)(y)\ S^{(i)}_{T_{ab},B,q}(y,x_0,\dots,x_n)\;=\;\frac{\partial}{\partial x_0^{\,b}}\,S^{(i)}_{B,q}(x_0,\dots,x_n),\qquad T=\texttt{F.sector.energy}.$$

Sign $-$, coefficient $1$, same $T$ for all $i,B,q$. Proof term: `((F.phase.phase.flux i).translation hx q hχ b d B).trans ((F.phase.phase.calculus i).kernels d b B hx q)`; the two fields are `Selection.Certificate.flux i : StressLaws (C.ensemble i) J P.deriv R.lie` and `calculus i : P.Derivatives (C.ensemble i)` (`YM/Phase/Mixture.lean:145-146`).

Companion clauses (FORMAL): existence of windows (`windows_exist`, `WardFormulationAudit.lean:19`); integrability of $y\mapsto(\partial_a\chi)(y)S^{(i)}_{T_{ab},B,q}(y,x)$ (`phase_translation_integrable`, line 39); window independence (`phase_window_independent`, line 53). Mixed table: `Locals.charges` (§1.4(e)). Rotation analogue: `shellSpin`, `StressLaws.rotation` (`Stress.lean:84-86, 95-97`).

ASSESSMENT A§7.1, eq. (13): same identity, $\chi$ real, smooth, compactly supported, $=1$ near $x_0$, supported away from $x_1,\dots,x_n$.

Scope (FORMAL docstrings, `Stress.lean:88-89`; `WardFormulationAudit.lean:4-7`): separated insertions only; no contact term at the $B$ point; no dilation Ward identity; no external Euclidean/Minkowski sign convention fixed.

---

## 3. The centered trace $\Theta$

FORMAL:
- `stressTrace J := ∑ i, J i i`; `euclideanVEV S T v := S.useAt T (0:Points 1) (fun _ => ⟨d,v⟩)`; `centerIn S T v := v - euclideanVEV S T v • S.unit d`; `theta T J := centerIn S T (stressTrace J)` (`YM/TraceExtension/Centered.lean:17,34,63,64`).
- `selected F := F.α.ensemble F.α.atPoint`; `center F := theta (selected F) F.sector.energy`; `opposed r := place 0 (pairH (r/2))`; `euclidean F r := S.useAt (selected F) (opposed r) fun _ => ⟨4,center F⟩` (`YM/TraceExtension/WilsonTrace.lean:47-53`).
- Review-side copy: `Trace.theta Y e = (∑ i, J i i) - e • unit`, `meanExact Y = Re ⟨theta Y 0⟩_{ξ*}`, `traceField Y = theta Y (meanExact Y)` (`YM/Trace/Fields.lean:37-39`, `YM/Trace/Center.lean:42,51`); `same_center : TraceExtension.center F = Trace.traceField F` (`checks/AFSourceBridge.lean:15`).
- Public object: `hierarchy.centeredTrace := TraceExtension.center F`, `selected := F.α.atPoint` (`HierarchyBridge.lean:36,42`); `traceTwo r := correlation (some selected) (fun _ => ⟨4,centeredTrace⟩) (timePair r)`, `timePair r` $=(-\tfrac r2e_0,\ \tfrac r2e_0)$ (`ChallengeSpec.lean:146-149`); `(hierarchy F Q).traceTwo = euclidean F` by `rfl` (`TraceBridge.lean:37`).

$$\Theta=\sum_{\mu}T_{\mu\mu}-\Big\langle\sum_\mu T_{\mu\mu}\Big\rangle_{\xi_*}1\in\mathcal F_4,\qquad E(r):=S^{\xi_*}_{\Theta,\Theta}\big(-\tfrac r2e_0,\tfrac r2e_0\big).$$

Properties (FORMAL): `centered_zero` (`YM/Trace/Center.lean:53`): $S^{\xi_*}_\Theta(x)=0$; `trace_turn` (`Centered.lean:73`): $O(4)$-invariant label; `trace_real` (`:69`); `axis_shape` (`YM/TraceExtension/Verse/Day.lean:18`): for $x\in\mathrm{conf}(2)$, $S^{\xi_*}_{\Theta,\Theta}(x_0,x_1)=E(\|x_0-x_1\|)$; `TraceExclusions.centered`, `.identified` (`YM/Nonperturbative/HeadlineSpec.lean:85-91`): $\langle\Omega,\Phi_\Theta(f)\Omega\rangle=0$ and $\Phi_\Theta(f)=\Phi_{\sum T_{\mu\mu}}(f)-\langle\sum T_{\mu\mu}\rangle_{\xi_*}\!\int f$.

Spectral form (FORMAL, `WilsonTrace.lean:83-99`): `traceSpectrum_exists : ∃! μ, TraceSpectrum F μ`, $\mu$ a (positive) measure on $\mathbb R^4$ with temperate growth, $\mu(\texttt{cone}^c)=0$, Lorentz invariant, and `laplace : euclidean F s = ((transform timeAxis s μ).real univ : ℂ)` for $s>0$; `heat_value` (`YM/TraceExtension/Wick/Refute.lean:58-59`): $E(s)=\int e^{-s\,p_0}\,d\mu(p)$.

ASSESSMENT A§7.2 eqs. (14)-(15): same definition; $\Theta$ centered in the selected component theory $\xi_*$.

---

## 4. Leading law: statements

Constants (FORMAL): `casimir` $C_{\mathfrak g}$ $=-\sum_i\mathrm{tr}(\mathrm{ad}\,b_i\circ\mathrm{ad}\,b_i)/\dim\mathfrak g$ and `slopeConstant := 11 * G.casimir / (24 * Real.pi ^ 2)` (`YM/Gauge/Colors.lean:180-184`); `b0 G := 11*G.casimir/(48*Real.pi^2)`, `beta_eq : G.slopeConstant = 2*b0 G`, `d2 G := forceR G`, `force_b : d2 G = -b0 G/2` (`YM/TraceExtension/Chart/Nectar.lean:60-63`); `forceR G := -G.slopeConstant/4` (`Chart/Laurel.lean:40`); `award G := 12*(d2 G^2/b0 G^2)*G.lieDim/Real.pi^4` (`Verse/Day.lean:41`); `canonical_award` (`checks/AFSourceBridge.lean:40-41`), `award_eq` (`TraceBridge.lean:24-25`): for $G$ simple, $\texttt{award}\ G=3\dim_{\mathbb R}\mathfrak g/\pi^4$.

**Source theorem (FORMAL, `YM/TraceExtension/Verse/Cape.lean:77`):** `outside (h : G.Simple) (H : Gallery C f) : EuclideanAsymptotic F (award G)`, where (`YM/TraceExtension/LogScaling.lean:74-75`)

```lean
def EuclideanAsymptotic (F : Spec.Final C f S) (A : ℝ) : Prop :=
    Tendsto (fun s : ℝ => ((s^8 * (Real.log s⁻¹)^2):ℝ) • euclidean F s) (𝓝[>] 0) (𝓝 (A:ℂ))
```

$$\lim_{r\downarrow0}\ r^{8}\log^{2}(1/r)\ S^{\xi_*}_{\Theta,\Theta}\big(-\tfrac r2e_0,\tfrac r2e_0\big)=\frac{3\dim_{\mathbb R}\mathfrak g}{\pi^{4}}>0 .$$

Carried upward as `TraceExclusions.shortDistance`, `.positive` (`HeadlineSpec.lean:92-95`), `Integration.ManuscriptTraceTests.Tests.shortDistance`, `.positive` (`YM/Integration/ManuscriptTraceTests.lean:62-76`), and the public `Hierarchy.TraceTest.amplitudePositive`, `.shortDistance` (`ChallengeSpec.lean:172-174`) via `publicTrace` (`TraceBridge.lean:35-40`); `Hierarchy.Properties.nonfree : T.TraceTest` (`ChallengeSpec.lean:181`). Limit is a full limit over $\mathcal N_{>}(0)$, selected phase only.

All-directions form (FORMAL, `checks/AcceptanceSpec.lean:131-136`; `K₂`, `K₂_radial`, `checks/AFSourceBridge.lean:26-30`): $K_2(x)=\mathrm{Re}\,S^{\xi_*}_{\Theta,\Theta}(x,0)$, $K_2(x)\|x\|^8\log^2(1/\|x\|)\to3\dim\mathfrak g/\pi^4$ as $x\to0$, $x\ne0$. ASSESSMENT A§7.2 Theorem 7.1, eqs. (16)-(17).

---

## 5. Leading law: proof architecture and origin of the coefficient

Namespaces `YM.Trace.Verse`, `YM.Trace.Over`, `YM.Trace.Slate`, `YM.Trace.Loft` under `YM/TraceExtension/`. Abbreviations: $B_i$ = `BQ Z V i = Z.β (Stern V i)` (`Chart/Dray.lean:42`), $O$ = `OScale C.book = fromPol (Bel) (square4 G)` (`Chart/Stage.lean:50`), `square4 G := (1/4) • ∑ i, ∑ j, pair G i j i j` (`Foundation/Dilate.lean:66`), i.e. $O=\tfrac14\sum_{i,j}\langle F_{ij},F_{ij}\rangle$; `ZoomValue X B v k := (X.U k 4).symm ((B k * X.r k^4) • v)` (`Chart/Nectar.lean:64`); `clue s := s^8*(Real.log s⁻¹)^2` (`Verse/Day.lean:39`).

### 5.1 The hypothesis package (FORMAL, `Chart/Time.lean:52-59`)

`Scribe Q J V Z A' 𝓛 H' H` contains:
- `grows : Tendsto (BQ Z V) atTop atTop`;
- `clock : Tendsto (fun i => LogZoom J i / BQ Z V i) atTop (𝓝 G.slopeConstant⁻¹)`, `LogZoom J i = log (J.r i)⁻¹` (`Chart/Orr.lean:40`);
- `meters : ∃ Y, Gondola Q H J 𝓛 V Y`; `monorail : StarPath Q H J H' 𝓛`;
- `gallery` (line 57): for every `T : Table C.book` with `T.Hierarchy` and `T.respects S`, $\exists d,e:\mathbb N\to\mathbb R$ with eventually $(U^{(4)}_i)^{-1}\big(r_i^4\,\Theta_T\big)=e_i\,1+4d_i\,O$ (`ScalarP C ![e i, d i]`, `Chart/Scalar.lean:41`), $B_id_i\to d_2$, $B_ie_i\to0$;
- `main : Year J k (reCenter S A'.energy) → materialB C none` (§1.4(f));
- `goal (T : Table C.book) : Tendsto (ZoomValue J (BQ Z V) (TraceExtension.theta T A'.energy)) atTop (𝓝 ((4*d2 G) • OScale C.book))`.

$$B_i\,r_i^{4}\,U_i^{-1}\Theta\ \longrightarrow\ 4d_2\,O=-\tfrac{\rm slope}{4}\sum_{i,j}\langle F_{ij},F_{ij}\rangle ,\qquad \frac{\log(1/r_i)}{B_i}\longrightarrow\frac1{\rm slope},\quad {\rm slope}=\frac{11C_{\mathfrak g}}{24\pi^2}=2b_0 .$$

Producer: `Store_l` (`Chart/Time.lean:63`). `Gallery C F` (`Chart/Line.lean:41-44`), single field `lead`: for all `S : Table C.book`, `X : Seed C F S`, `T : Spec.Algebra S` with `Locals T X.kernel.spin` there exist an ultrafilter $\mathcal L\le$ `F.fuse`, `Z : Arch C` with `steep 𝓛 Z`, `a : (Bel C.book).Hierarchy`, and `PostT C.path.levels`, such that (i) every `J : Scaling S` with `StarPath F a J X.kernel 𝓛` and `Gondola F a J 𝓛 w Y` carries `Scribe F J w Z T 𝓛 X.kernel a`; (ii) for every $s:\mathbb N\to\mathbb R$ with $s_i\to0$, $s_i>0$ (no monotonicity assumed) there are a strictly increasing $f$, a `Scaling` $J$ with `J.r = s ∘ f`, and $V$ with `Scribe F J V Z T 𝓛 X.kernel a`. $(\mathcal L,Z,a)$ are chosen before $s$; the `Scribe` is obtained only along the subsequence $s\circ f$.
`gang : Gallery C F` (`Chart/Line.lean:49`) is a lemma under the included hypotheses (lines 12-29, 46-48) `P : C.Makes`, `h : G.Simple`, `θ : PostT C.path.levels`, `K : Stock.Tabs C.path.levels`, `ht : Scrim C W u ψ φ δ (fly C.path.levels) r D`, `hM : Sceptre C W`, `hT : supportQ C.path.levels`, `hb : 𝓛 ≤ F.fuse`, `hu : Grant C 𝓛 t`, `Hδ : Moonlit …`, `hr : ∀ᶠ i, 2 ≤ r i`, `hA : auraQ C.path.levels TileNo`, `hZ`, `hs : ∀ d, FiresSky B P O Z' d (z d)`. Call site discharging them for the constructed family: `plentifulWithPrediction` (`YM/Integration/RG05Preconstruction/Bardo.lean:26, 81`; only the call line read). `Verse.outside` is used in `crest_ready (F) (h : G.Simple) (hx : Gallery C p) : Crest F h` (`YM/TraceExtension/Belfry.lean:31-32`).

### 5.2 From the field limit to the two-point limit (FORMAL statement, DERIVED chain; `Verse/Day.lean:50-69`)

`tagline`: for $G$ simple, `hb : 𝓛 ≤ f.fuse`, `Scribe f J V Z F.sector 𝓛 F.room.kernel H`, $x\in\texttt{generic}\ 2$ with `Scaling.window 100 2 ∈ 𝓝 x`: $\ \texttt{clue}(r_i)\,E\big(r_i\,w_i(x)\big)\to\texttt{award}\,G/\|x_0-x_1\|^{8}$, where $w_i(x)=$ `width (fad (V i) x)`. Not part of `tagline`: $w_i(x)\to\|x_0-x_1\|$ follows from `rounds` (`Verse/Round.lean:16`: `fad (W i) x → x`), used at `Verse/Cape.lean:64`.
Chain inside the proof:
1. `rainbow` (`Verse/Round.lean:51`): if $t_i\to z$ in $(\texttt{Bel}).\texttt{Field}\ d^{\,2}$ then $S^{\xi_*}_{U_it_i^0,U_it_i^1}(r_i\,\cdot)\to S^{\rm free}_{z^0,z^1}(x)$ (selected phase on the left; comparator `Cells.standard C` on the right).
2. `wick_norm` (`Foundation/Constant.lean:38-39`): for $x_0\ne x_1$, $\ \langle O(x_0)O(x_1)\rangle_{\rm free}=\dfrac{3\dim\mathfrak g}{\pi^4\|x_0-x_1\|^{8}}$; from `curl_squares` (line 25): $\sum_{a,b,i,j}\texttt{bareCurl}_{abij}(x)^2=24\,\texttt{scaleP}(x)^2$, `scaleP x = 4*normal*(‖x‖²)⁻¹^2`, `normal = (4π²)⁻¹` (`YM/Maxwell/PotentialKernel.lean:18`), and $\langle Z_{ij}Z_{ab}\rangle=\dim\mathfrak g\cdot2\,\texttt{bareCurl}^2$ (line 46).
3. $(B_ir_i^4)^2\,E(r_iw_i)\to(4d_2)^2\cdot3\dim\mathfrak g/(\pi^4\|x\|^8)$ (`Scribe.goal` + 1 + 2, `priced`, line 45).
4. Multiply by $(\log(1/r_i)/B_i)^2\to{\rm slope}^{-2}$ (`Scribe.clock`), `beta_eq`:

$$r_i^{8}\log^2(1/r_i)\,E(r_iw_i)\ \to\ \frac{(4d_2)^2}{(2b_0)^2}\cdot\frac{3\dim\mathfrak g}{\pi^4\|x\|^{8}}=\frac{12\,d_2^2}{b_0^2}\cdot\frac{\dim\mathfrak g}{\pi^4\|x\|^{8}}=\frac{3\dim\mathfrak g}{\pi^4\|x\|^8}\quad(d_2=-b_0/2).$$

### 5.3 From perturbed separations to a full limit (FORMAL statements, DERIVED chain; `Verse/Cape.lean`)

- `monotone_axis` (line 13): $0<s\le r\Rightarrow\mathrm{Re}\,E(r)\le\mathrm{Re}\,E(s)$; proof from `TraceSpectrum.laplace`, `localcone` and monotonicity of $\int e^{-s p_0}d\mu$ for the positive measure $\mu$.
- `border` (line 53): $\texttt{clue}(r_i)\,E(r_i)\to\texttt{award}\ G$ along any `Scribe` scaling; squeeze between `tagline` at widths $s<1<s'$ using `monotone_axis` and continuity of $s\mapsto\texttt{award}/s^8$ at $1$.
- `outside` (line 77): contradiction argument with `Gallery.lead` (every sequence $s_i\downarrow 0$ has a subsequence carrying a `Scribe`) $\Rightarrow$ `EuclideanAsymptotic F (award G)`.
- `award_pos` (line 23).

### 5.4 Origin of `Scribe.goal`: a conserved lattice pencil (FORMAL statements)

`ChoiceK H' S₁ ho' J V Z` (`Chart/Masts.lean:53-55`):
- `rank : Module.finrank ℝ (currentDiv S₁ H'.spin ho').ker = 1`;
- `intent`: $\exists f_k\in\texttt{KernelSpace}\ H'.\texttt{spin}$, eventually `Conserved S₁ H'.spin (f k).val`, with $\ \texttt{Year}_k(f_k)\to\texttt{materialB}\ C\ \texttt{none}$ and $\ B_k\sum_j\texttt{Year}_k(f_k)_{jj}\to(4\,\texttt{forceR}\ G)\,O$.

`reveals : ChoiceK …` (`Masts.lean:58-65`) with $f_k=$ `Cloak H' V L Δ Ω c Z k := BQ Z V k • tub H' V L k + pollen H' V Δ Ω k (c k)` (`Chart/Stage.lean:61`), i.e.

$$f_k=B_k\,L_k+c^0_k\,\Omega_k+c^1_k\,\Delta_k ,$$

where `tub H' V X k = PillA H' X (Stern V k) = ⟨baron S X k, _⟩`, `baron S X k a b = centering S 4 (S.project 4 (press X k a b))` (`Chart/Token.lean:59`, `Shelves/Lore.lean:56`, `Shelves/Tonic.lean:56`): centered classes in $\mathcal F_4$ of lattice-origin grade-4 tensor insertions at RG level `Stern V k`, for three `PaceBook`s $L,\Delta,\Omega$ attached (`Rod t i 𝓛 ·`, `Slate/Pave.lean:32`) to `Bend` $=$ `none`, `some true`, `some false` with bare coordinate vectors `BornZ none = -tribe = -(1,-1/4,1)`, `BornZ (some true) = (0,1/4,0)`, `BornZ (some false) = (0,0,1)` (`Slate/April.lean:26-27`, `Margin/Mallet.lean:14`).

Tree-level algebra of the three-parameter family `stress G (Fin.cons 0 w)`, $w\in\mathbb R^3$ (`Foundation/Dilate.lean`): `mechanical_trace` (line 67): $\sum_a\texttt{stress}_{aa}=4(w_0+4w_1)\,\texttt{square4}$; `conformal` (line 71): `raw G = stress G weyl`, $w=(1,-\tfrac14,1)$, is traceless; `eom_vector_raw` (line 73): its divergence vector is `eom G`; `rho` (line 78), `rho_vector` (line 81): $\rho(\texttt{bareVector}\ w)=-4(w_0+4w_1)$; `rho_eom` (line 85): $\rho$ vanishes on divergence vectors in the equation ideal.

`formulate` (`Chart/Laurel.lean:53`): $\exists c_i\in\mathbb R^2$, $C\ge0$ such that eventually $\|c_i\|\le C\cdot\texttt{RQ}_i$, $K_i\circ s_i$ bijective, and

$$B_i\,K_i(L_i)+K_i\big(c_i^0\Omega_i+c_i^1\Delta_i\big)=0,\qquad c^1_i\longrightarrow\texttt{forceR}\ G=-\frac{\rm slope}{4},$$

with $K_i$ = `Optics H' H S₁ ho' J V Z i : KernelSpace H'.spin →ₗ[ℝ] TableOne H.spin` (`Shelves/Lore.lean:40`; rescaled divergence read in the free grade-5 vector space; `ker K_i = ker currentDiv`, `Masts.lean:45`). DERIVED from lines 64-78: for the functionals $\mu_i$ of `PaymentR` (`Chart/Token.lean:70`),

$$\mu_i\big(B_iK_iL_i\big)\to-{\rm slope}\ (\texttt{transferX},\ \texttt{Chart/Dray.lean:63}),\quad t_i\,\mu_i(K_i\Omega_i)\to0,\quad t_i\big(\mu_i(K_i\Delta_i)+4\big)\to0\ (\texttt{mere},\ \texttt{Chart/Token.lean:76}),$$

the values $0$ and $-4$ being $\rho(\texttt{bareVector}(\texttt{BornZ}\cdot))$; with $|c_i^j|\le C't_i$: $0=\mu_i(B_iK_iL_i)+c^0_i\mu_i(K_i\Omega_i)+c^1_i\mu_i(K_i\Delta_i)\Rightarrow-{\rm slope}-4c^1_i\to0$.

Then `serene`, `yields`, `blossoms` (`Chart/Stage.lean:64,69,82`) give the three clauses of `intent` for $f_k$; `year_spec` (§1.4(f)) transfers them to the Ward-normalized tensor; `july` (`Chart/Nectar.lean:79`): `ZoomValue J (BQ Z V) (theta T X'.energy) → (4*d2 G) • OScale`, using `center_plus` (line 56: $\mathrm{tr}(\texttt{reCenter}\,T)=\Theta_T+c\,1$) and `shift_unit` (line 69: $B_kr_k^4\,U_k^{-1}(c\,1)\to0$).

### 5.5 Origin of the number $-{\rm slope}$ in `transferX` (FORMAL statements, DERIVED chain)

1. `pairingD` (`Chart/Dray.lean:46`): $B_iK_i(L_i)-s_i\big(\texttt{Shine5}\ Z\ X\ (\texttt{Stern}\,V\,i)\big)\to0$; `Shine5 Z t k := OrbitR (level 5) (fun a => hence Z (t a) k)` (`Slate/Spite.lean:49`): limit along $\mathcal L$ of grade-5 coefficient vectors read from the Wilson RG step data at level $k$ (`Tickets`, `exhibit`, `Readout`; `Margin/Stand.lean:15`, `Slate/Cost.lean:39-40`).
2. `penumbra` (`Slate/Pony.lean:30`): $\exists c\ge0$: eventually $\|\texttt{Shine5}\ Z\ X\ k\|\le c\cdot\texttt{Pig}_k$ and `Lease (level 5) h (Shine5 Z X k) → -G.slopeConstant`, `Lease = rho ∘ plate` (`Terrace/Lease.lean:22`). Inside (lines 56-58): $|\texttt{MintR}(\cdot)-\texttt{midPay}\ a\ Q.J/12|\le\ldots$ (`Margin/Beans.lean:19`) and `WorthB.accurate (a) : |Loft.midPay a Q.J - Loft.landPay G| ≤ shock x` (`Margin/Ansel.lean:34`), `landPay G := -12 * G.slopeConstant` (`Loft/Awake.lean:9`).
3. `midAwake` (`Loft/Leaf.lean:40`): `midPay q (B w) → landPay G` along the period filter; `midPay q A := (Holt q (fun b => lush (A.Y b 0) ∘ input G f)).re` (line 38); `awake` (`Loft/Awake.lean:32`), `coastMark` (line 13). Link from `midAwake` to the hypothesis field `WorthB.accurate` of item 2 (FORMAL statements; chain from `verification/declaration-usage.tsv`): `wire_mid` (`Loft/Prise.lean:13`: at fixed RG level $k$, $\forall\delta>0\ \exists x>0,T$ such that for $N>k$, period index $p\ge T$ and every admissible `Q : Dart G f`, $|\texttt{midPay}\ q\ Q-\texttt{landPay}\ G|\le\delta$), `dewWt` (`Loft/Prise.lean:31`), `Margin.agenda : ∃ X : Tickets C, Grant C 𝓛 X` (`Margin/Stand.lean:23-24`), `Grant` (`Margin/Stand.lean:16`: eventually in $k$, eventually along $\mathcal L$, `WorthB … (C.path.rep p.1 p.2 k) (t k p.1 p.2)`).
4. `slopeL` (`Loft/Samen.lean:23-24`): for $G$ simple $\exists C'\ge0$, $\forall\mu\in(0,1]$, eventually in $w$:

$$\big|\mathrm{Re}\ \texttt{ridge}_q(p,R_w,\mu,g_w)+12\,{\rm slope}\,\log\mu^{-1}\big|\le C',$$

`ridge q p M μ f := suite fun d i => yard d i q (marke p M μ ∘ input G f)` (`Loft/Fluent.lean:9`), `jury`: $=12\cdot\texttt{yard}\ 0\ 1\ q$ (`Loft/Gondola.lean:31`), `yard d i q F = |Site f|⁻¹ * Lamp.cob d i q F` (`Loft/Tips.lean:12`), and (`Det/Port.lean:61-62`)

```lean
def stock (p:Clip)(R:PathData G)(μ:ℝ)(U:Config G f):=flare p R U+mail U*(mail U)ᵀ+μ^2 • (1:Funds _)
def marke (p:Clip)(R:PathData G)(μ:ℝ)(U:Config G f):= Real.log (stock p R μ U).det/2 - Real.log (ammo μ U).det
```

DERIVED: `marke` $=\tfrac12\log\det(\text{fluctuation form}+\text{gauge-fixing square}+\mu^2)-\log\det(\texttt{ammo}\ \mu)$ as a function of a background configuration $U$; `yard d i q` is a per-site second variation in the background ($d,i$ plane, colour $q$); the coefficient of $\log\mu^{-1}$ is $-{\rm slope}=-11C_{\mathfrak g}/(24\pi^2)$ (`effect`, `Loft/Skis.lean:12`, and `absoluteGeode`, location not determined; both invoked at `Samen.lean:25,38`).

---

## 6. Where the one-loop running enters

1. Clock (FORMAL, `Chart/Orr.lean:42`): `zoom_BQ : Tendsto (fun i => LogZoom J i / BQ Z V i) atTop (𝓝 G.slopeConstant⁻¹)`. DERIVED from the proof: `clock.hatBeta k = clock.bar + slopeConstant * S.scale k` (`Orr.lean:53`, by `rfl`), $r_i=a_{k_i}\cdot f_i$ with $\log f_i/\hat\beta\to0$; `gamut` (`Terrace/Dusk.lean:89`): $Z.\beta_i/\hat\beta_i\to1$, from `Merr` (line 85): $|Z.\beta_i-\hat\beta_i|\le\varepsilon\cdot\texttt{scale}_i$ eventually (uses `H.wilson.running`); `steep.mintS` (line 69): $Z.\beta_i=\lim_{\mathcal L}\texttt{C.path.β}\ N\ p\ i$ (effective coupling at RG level $i$ of the cutoff-$N$, period-$p$ trajectory).
2. Field coefficient (FORMAL): `forceR G = -G.slopeConstant/4` enters `formulate` through `transferX → -slopeConstant` (§5.4-5.5); the limit value is produced by `slopeL` (the $\log\mu^{-1}$ coefficient of the regulated one-loop determinant) through `midAwake`, `WorthB.accurate`, `penumbra`.
3. Public running clause (FORMAL, `ChallengeSpec.lean:13-14`, `HierarchyBridge.lean:18`): `WilsonRegularity.running` with slope `2*Pert.Asymptotics.b0 g.core`, `b0 G := 11*G.casimir/(48*Real.pi^2)` (`YM/Pert/Asymptotics/RawAxis.lean:13`): $\exists\,{\rm slope}>0\ \forall\varepsilon>0\ \forall^{\infty}N\ \forall p:\ |\beta_{N,p}/\log(\text{mesh}_N^{-1})-{\rm slope}|<\varepsilon$ (uniform in the volume index $p$); `regular` (`HierarchyBridge.lean:16-23`; hypotheses `g.IsSimple`, `C.Makes`) supplies ${\rm slope}=2b_0$ from `zeroUp_bound` (`RawAxis.lean:15-16`).
4. Cancellation: 1 contributes ${\rm slope}^{-2}$, 2 contributes $(4d_2)^2={\rm slope}^2$; `award` is independent of $b_0$ (`canonical_award`). ASSESSMENT A§7.2: "The numerical one-loop beta-function coefficient cancels from this leading trace amplitude". Literature comparison ($T^\mu{}_\mu=\beta(g)[Q]/(2g)$, $\langle QQ\rangle_{\rm free}=48\dim\mathfrak g/(\pi^4|x|^8)$): `docs/examples/LeadingTrace-20261028.lean` §5 (informal comment block).

---

## 7. Non-freeness: the excluded class

### 7.1 Public statement (FORMAL, `ChallengeSpec.lean:151-166, 175`)

```lean
structure Mode where
  mass : ℝ≥0
  spatialOrder : ℕ
  timeOrder : ℕ
  numerator : Space → ℝ
  continuous : Continuous numerator
  homogeneous (p : Space) (r : ℝ) : 0 < r → numerator (r • p) = r^spatialOrder * numerator p
def Mode.kernel (m : Mode) (r : ℝ) (p : Space) : ℝ :=
  let E := Real.sqrt ((m.mass:ℝ)^2 + ‖p‖^2)
  1 / (2*E) * E^m.timeOrder * m.numerator p * Real.exp (-r*E)
```

`Track` $=(n,\ \texttt{modes}:\texttt{Fin}\ n\to\texttt{Mode})$; `wickProfile terms r` $=\sum_{(c,t)\in\texttt{terms}}c\prod_{i<t.n}\int_{\mathbb R^3}\texttt{kernel}(t.\texttt{modes}\ i)(r,p)\,dp$; clause

`excludes (terms : List (ℂ × Track)) : ¬ T.traceTwo =ᶠ[𝓝[>] 0] wickProfile terms`.

$$\forall\ \text{finite }\{(c_\alpha,(m_{\alpha i},j_{\alpha i},k_{\alpha i},h_{\alpha i})_{i<n_\alpha})\}:\quad\neg\ \exists\delta>0\ \forall r\in(0,\delta):\ E(r)=\sum_\alpha c_\alpha\prod_{i<n_\alpha}\int_{\mathbb R^3}\frac{E_{m}(p)^{k}\,h(p)}{2E_{m}(p)}e^{-rE_{m}(p)}dp ,$$

$c_\alpha\in\mathbb C$, $m\ge0$, $k\in\mathbb N$, $h$ real continuous positively homogeneous of degree $j\in\mathbb N$, $E_m(p)=\sqrt{m^2+|p|^2}$. Proof: `publicTrace` (`TraceBridge.lean:41-44`) from `Wick.euclidean_excludes`.

ASSESSMENT A§7.3 eq. (18) writes the kernel with one exponent $q$ and $h$ "homogeneous with nonnegative integer degree"; the Lean class has independent `timeOrder` and `spatialOrder` and does not require $h$ polynomial.

### 7.2 Mechanism (FORMAL statements; `YM/TraceExtension/Wick/`)

- `board := span_ℝ {joint a k}`, `joint a k (s) = s^a (log s)^k` for $s>0$, $a\in\mathbb Z$, $k\in\mathbb N$ (`Expansion.lean:21-23`); `AtOrder f k := ∃ g ∈ board, (f-g) =O[𝓝[>]0] s^k` (line 46); `Expands f := ∀ i : ℤ, AtOrder f i` (line 47).
- `Mode.field_value` (`PolynomialField.lean`): $\int\texttt{kernel}=\texttt{angular}\cdot\tfrac12\cdot\texttt{moment}(m,j,k,s)$, `moment m j k s = ∫_{t>0} t^{j+2}/E·E^k e^{-sE} dt` (`Massive.lean:20-21`); `moment_expands` (`Massive.lean:122`); `Track.moments_expand`; `real_profile` (`Refute.lean:18`): `Expands (fun p => (atPoint x p).re)`.
- `no_powerlog` (`Log.lean:96`): `AtOrder f 0`, $s^8\log^2(s^{-1})f(s)\to A$ on $\mathcal N_>(0)$ $\Rightarrow A=0$.
- `euclidean_excludes (ht : EuclideanAsymptotic F A) (hA : 0<A) (t : Collection) : ¬ euclidean F =ᶠ[past] atPoint t` (`Refute.lean:75-76`).

DERIVED: every member of the class has a two-sided expansion in integer powers of $r$ with nonnegative integer powers of $\log r$ to every order; $r^{-8}\log^{-2}(1/r)$ is not of that form.

### 7.3 Stronger source clauses (FORMAL, `HeadlineSpec.lean:96-126`; `ManuscriptTraceTests.lean:62-76`)

- `wick`: for every type `Color`, `palette : Wick.Palette Color`, `left right : Wick.PolyField Color`, $\exists x,y$ test functions with `HasCompactSupport (waveTest (productTest x y))` and $W_2(\Theta,\Theta)(x\otimes y)\ne\texttt{palette.wicks left right}(\ldots)$; from `polynomial_excludes` (`Refute.lean:86`), `wick_excludes` (`Palette.lean:130`): the tempered Wightman two-point function of $\Theta$ is not a finite polynomial-field Wick two-point function on mass shells (`Hue`, `Numer`, `MonomField`, `PolyField`, `Palette.lean:34-123`).
- `maxwell`, `invariant`: countertests against isometric embeddings `U : H →ₗᵢ Ambient n` with translation covariance (statements transcribed in `HeadlineSpec.lean:101-126`; objects `Ambient`, `PhysicalWave`, `signal`, `coherent` not read).
- `Tests.spectrum : ∃! μ, Trace.Target.HighEnergy F hG μ` (`ManuscriptTraceTests.lean:72`; not read).

Not excluded (FORMAL docstring `Refute.lean:4-8`: "No claim against a continuous-mass generalized free field"; ASSESSMENT A§7.3: "does not rule out every description in terms of composites of Gaussian fields").

---

## 8. Cross-reference to the assessment

| Assessment | Lean |
|---|---|
| A§7.1 one-dimensional space | `KernelSpace`, `currentDiv` (`UV_STRESS/Tensor.lean`), `differential_rank` (`UV_STRESS/Dimension.lean:165`), `line_dim` (`FREE_STRESS_CERTIFICATE/Certificate.lean:74`), `ChoiceK.rank` (`Chart/Masts.lean:54`) |
| A§7.1 eq. (13) | `phase_translation_derivative` (`checks/WardFormulationAudit.lean:25`), `StressLaws.translation` (`YM/Euclid/Stress.lean:92`) |
| A§7.2 eqs. (14)-(15) | `TraceExtension.center`, `theta`, `centerIn` (`Centered.lean`, `WilsonTrace.lean`) |
| A§7.2 Thm 7.1 eq. (16) | `Hierarchy.TraceTest.shortDistance` (`ChallengeSpec.lean:173`), `Trace.Verse.outside` (`Verse/Cape.lean:77`) |
| A§7.2 eq. (17) | `Acceptance.LeadingTrace.leading` (`checks/AcceptanceSpec.lean:133`) |
| A§7.3 eq. (18) | `Hierarchy.Mode`, `wickProfile`, `TraceTest.excludes` (`ChallengeSpec.lean:152-175`), `Wick.euclidean_excludes` (`Wick/Refute.lean:75`) |
| A§6.3 (stress tensor, flux falloff, RP in several planes) | not traced here |

---

## 9. Not read

- Top-level wiring from `Commission.picks` (`YM/Org/Twist.lean:45`) / `A15` to the field `F.sector.energy` of the constructed `Final` (`YM/Independent/ConstructionRun`, `R2IGoals.fromFunded`, `YM/MergeProof/*`); only the interfaces `Spec.Locals`, `Org.UV`, `Bid.Commission`, `Bid.station` were read.
- Proofs of `A01`-`A14`, `A16`, `A17` (`YM/Work/A*.lean`); only statements in `YM/Bid/Angular.lean`.
- `shells_operate` and the shell estimates (`YM/Next/UV_STRESS/Shell.lean`, `Annulus.lean` beyond lines 40-75, `Value`, `Plateau`, `Tiles`, `Grill`, `Station`, `Gate`, `Granular`, `Fringe`, `Atom`, `Stack`, `Bonds`, …): only module docstrings.
- Seed directories `YM/Next/WARD_BIN` (43 modules), `YM/Next/MAXWELL` (70; only `Lit.lean:45` statement), `YM/Next/FREE_KERNELS` (52), `YM/Extra/FREE_DETECTOR_ALGEBRA` (50): a few module docstrings only.
- Transfer of `StressLaws` and `Derivatives` from the mixed table to each phase (`Selection.Certificate.flux/calculus`; `YM/Org/Phase.lean` beyond `Loom.cleanse` head, `YM/Next/PHASE`, `YM/EveryPhase/*`, `YM/Work/B*.lean`).
- `Table`, `Register`, `Hierarchy`, `RealSpin`, `conf`, `Points` definitions (`YM/Euclid/Words.lean`, `Union.lean`, earlier files): used through their appearance in the statements above.
- `bend_limit`, `Approaches`, `Stable`, `Stations`, `comparison_jets` (`UV_STRESS/Rates`, `Invert`, `Focus`, `Station`): statements not transcribed.
- Bodies of `serene`, `yields`, `blossoms` (`Chart/Stage.lean`), `pairingD` inputs `gapC`, `legacy`, `mere`, `beater`, `sizeQ'`, `PaymentR`, `Prosper`; `Optics` definition body; `press`, `PaceBook`, `Rod`, `Tickets`, `Quilt`, `WorthB` beyond the fields cited; `rainbow` body and `Gondola`/`StarPath`/`Vane` internals; `pays_sky`.
- One-loop determinant chain below `slopeL`: `effect`, `absoluteGeode`, `quick`, `alp`, `cinder`, `payday`, `leapsL`, `flare`, `mail`, `ammo`, `Lamp/*`, `Det/*`, `Fock/*`, `Zn/*` and the remaining ~650 modules of `YM/TraceExtension`.
- `TraceSpectrum` construction (`Next.BOUNDARY.both`, `YM/TraceExtension/Momentum.lean`, `LaplaceDensity`, `LaplaceLimit`, `ConeLaplace`), `Trace.Target.Result/main`, `HighEnergy`, `MaxwellCountertests`, `InvariantCountertests`, `Photons.smell`.
- `Wick/Gain.lean`, `Wick/Log.lean` proofs; `Wick/Palette.lean` structures beyond signatures.
- `YM/Trace/Estate.lean`, `Measuring.lean`, `Revel.lean`, `Ordered.lean`, `Diagonal.lean`, `Schwartz.lean`; `YM/Pert/Weak.lean` beyond line 68; `YM/Push/STRESS_FLUX`, `YM/Extra/WEAK_SCALING_ACTLAW`, `YM/UVNext/COMMON_GRADE_ASSEMBLY`, `YM/Further/PHYSICAL_PERIOD_LIMIT_F933` beyond the two grep hits.
- `checks/CombinedAcceptance.lean`, `checks/CompleteOS.lean`, `checks/CommonScaleAudit.lean`, `docs/examples/OctoberChain.lean`, `docs/checks.md` beyond lines 15, 17; assessment outside §6.3, §7.1-7.4.
- No Lean file was compiled or executed; `declaration-usage.tsv` was used only to confirm "used" status and one headline witness for the declarations named in §§1, 5, 7 (`YM.SharpGram.habitat` for the `UV_STRESS`/`FREE_STRESS_CERTIFICATE`/`A15` chain, `YM.Nonperturbative.continuum_with_position_tests` for the `YM.Trace.*` and `Wick` chain).

---

## 10. Dependence on the pure-gauge measure

Locations only.

**(i) Positivity of the Wilson Boltzmann weight / lattice law a probability measure**
- `checks/AcceptanceSpec.lean:38-42` (`finite_law`): finite lattice law identified with `wilsonLaw g (C.side N p) (C.beta N p) g.core.probHaar`.
- `YM/Next/UV_STRESS/Annulus.lean:40-54` (`NodeBound`, `ShellBound`, `Probed`): shell inputs of the raw Ward charges are bounds `T.rootTest (C.beta N p) B ≤ ε + η` on finite Wilson laws; docstrings `UV_STRESS/Bonds.lean` ("True expectation for the bounded measurable functions"), `Product.lean` ("Use as *expectations* only when also proving integrability and positivity/normalization"), `Stack.lean`, `Grill.lean` ("Conditional expectations *in the actual history*").
- `YM/TraceExtension/Margin/Stand.lean:16` (`Grant`), `Margin/Ansel.lean:34` (`WorthB.accurate`), `Slate/Pony.lean:44-58`: RG step data `C.path.rep N p k` of the Wilson trajectory at each level feed `penumbra`.
- `YM/TraceExtension/Loft/Awake.lean:21`, `Loft/Samen.lean:30` (`hull_m … det_pos`), `Loft/Leaf.lean` (`ammo_safe … det_pos`): strict positivity of $\det(\texttt{stock})$ and $\det(\texttt{ammo})$ is used to form the real logarithms in `marke`.
- `YM/Phase/Mixture.lean:78-86, 113` (`Out.normalized : IsProbabilityMeasure R.μ`, `ground`, `barycenter`): phase decomposition as a probability measure on characters; `Hierarchy.Reconstructed.normalized`, `.mixture` (`ChallengeSpec.lean:124, 133-134`).
- `YM/TraceExtension/WilsonTrace.lean:83-94`, `Verse/Cape.lean:13-21`: the spectral object is a (positive) `Measure E4`; `monotone_axis` uses `lintegral_mono_ae`.

**(ii) Absence of Grassmann variables**
- `YM/TraceExtension/Det/Port.lean:61-62`: `marke = log det(stock)/2 − log det(ammo)`; the only determinants in the one-loop slope computation (`Loft/Fluent.lean:9`, `Loft/Samen.lean:23`).
- `ChallengeSpec.lean:15-22` (`WilsonRegularity.continuous/invariant/localSupport`): insertions are continuous functions of the link configuration only; `Config G f` is the sole integration variable in `Det/Port.lean:61-69`, `Loft/*`.
- Label algebra: `YM/UVNext/FREE_STRESS_CERTIFICATE/Couplings.lean:14-64` (`mono`, `tape`, `bond`: polynomials in jets of the gauge field, adjoint-invariant); `checks/AcceptanceSpec.lean:113-123` (`raw_exhaustive` over `Labels.invariantSpace g.core`; `local_content`, `phase_content : Field d ≃ Maxwell.shellSector g.core d`).
- Free comparator: `YM/Climb/Cells.lean:20` (`Bel L := Spin.comparator L`), `YM/Euclid/Comparator.lean:23-24` (`freeTable`: Wick moments of curl observables); `YM/Maxwell/PotentialKernel.lean:18` (`normal`).
- Dimension counts: `StressSpace.lean:116` (`exhaust`: free `KernelSpace` $=$ span of three bilinear curl tensors), `VRank.lean:104` (`capped_v`), `Certificate.lean:57,74`; `Chart/Scalar.lean:41-42,73` (`ScalarP`, `Scalar_inj`, `payload`: the rescaled trace lies in $\mathrm{span}\{1_4,\,O\}$); `Foundation/Dilate.lean:31-33` (`bareVector` on $\mathbb R^3$), `Chart/Laurel.lean:48` (`pollen` on $\mathbb R^2$).
- Free two-point coefficient: `Foundation/Constant.lean:25,38` (`curl_squares`, `wick_norm`), factor `G.lieDim` only.
- Permutation symmetry of kernels: `ChallengeSpec.lean:126-128` (`Reconstructed.permutation`), `YM/Euclid/Differential.lean:108-140` (`inclusion_slot`, `derivative_slot` via `Table.class_perm`); spacelike commutativity `HeadlineSpec.lean:63-65` (`localFields`).

**(iii) Reflection positivity of a bosonic measure**
- `YM/Org/Phase.lean` (`Loom.cleanse`: `OS.realization s.kernel timeAxis`), `YM/Phase/Mixture.lean:23-57` (`Chamber`, GNS space, `omega`, compressed-operator algebra), `:127-148` (`Selection`, `Certificate`).
- `YM/TraceExtension/WilsonTrace.lean:99-119` (`traceSpectrum_exists`), `HeadlineSpec.lean:62` (`positive : W.wordsPositive A.J`).
- `YM/TraceExtension/Verse/Cape.lean:13` (`monotone_axis`) $\to$ `border` (line 53): the passage from perturbed to exact separations in the leading law.
- `YM/TraceExtension/Wick/Refute.lean:58-73, 86-105` (`heat_value`, `identifies_euclid`, `polynomial_excludes` use `TraceSpectrum`).
- Docstrings `UV_STRESS/Influence.lean` ("centered reflection cubes"), `Cover.lean` ("Reflection diffs of products"), `Oblique.lean` ("Test RP or other expectations only against integrable products"), `Atom.lean`.
- ASSESSMENT A§6.3: non-breaking of Euclidean invariance "by an intricate argument using reflection positivity in multiple orthogonal planes".

**(iv) The specific coupling slope**
- `YM/Gauge/Colors.lean:184` (`slopeConstant := 11 * G.casimir / (24 * Real.pi ^ 2)`); `YM/Pert/Asymptotics/RawAxis.lean:13`; `Chart/Nectar.lean:60-63`; `Chart/Laurel.lean:40` (`forceR`).
- `Loft/Awake.lean:9` (`landPay`), `Loft/Samen.lean:23-24` (`slopeL`), `Loft/Leaf.lean:40` (`midAwake`), `Margin/Ansel.lean:34`, `Slate/Pony.lean:30` (`penumbra`), `Chart/Dray.lean:63` (`transferX`), `Chart/Laurel.lean:53` (`formulate`).
- `Chart/Orr.lean:42,53` (`zoom_BQ`; `hatBeta = bar + slopeConstant * scale`), `Terrace/Dusk.lean:79-89` (`holds`, `Merr`, `gamut`), `Terrace/Lyre.lean:8` (`hrate`), `Chart/Time.lean:54` (`Scribe.clock`).
- `Verse/Day.lean:41,60-61` (`award`; `beta_eq` in `tagline`), `Verse/Cape.lean:23` (`award_pos` uses `b0 > 0`), `TraceBridge.lean:24-33`, `checks/AFSourceBridge.lean:40`.
- `HierarchyBridge.lean:18` (`regular`: slope `2*Pert.Asymptotics.b0 g.core`), `ChallengeSpec.lean:13-14`.

**(v) Absence of a relevant parameter**
- `Terrace/Dusk.lean:65-70` (`Arch` has the single sequence `β`; `steep.mintS` reads only `C.path.β`); `Chart/Orr.lean:53` (one-parameter affine clock).
- `ChallengeSpec.lean:13-14` (only `C.beta N p`); `checks/AcceptanceSpec.lean:51-59` (`common_coupling`, `calibrated_reset`).
- `Chart/Scalar.lean:41` and `Chart/Nectar.lean:56,69` (`center_plus`, `shift_unit`): the only lower-grade admixture to the trace that is handled is $c\cdot1$, removed by $B_kr_k^4\to0$ (`band_cost`).
- `Foundation/Dilate.lean:67-85` (`mechanical_trace`, `conformal`, `rho_vector`, `rho_eom`): trace and divergence algebra on the three-parameter grade-4 family with the Maxwell equation ideal only; `Chart/Laurel.lean:53` (two counterterm directions $\Omega,\Delta$).
- `Certificate.lean:74` and `Dimension.lean:165`: one-dimensionality of the conserved line is derived for the grade-4 Maxwell sector.

**(vi) Restriction to gauge-invariant bosonic observables**
- `ChallengeSpec.lean:16-18` (`WilsonRegularity.invariant`), `:19-22` (`localSupport`); `HierarchyBridge.lean:17,33` (`C.invariant`, `project := S.classTokens`).
- `Couplings.lean:53-64` (`bond`: adjoint invariance in the label definition); `checks/AcceptanceSpec.lean:113-114`.
- `YM/Euclid/Stress.lean:57` (`Stress S := Axis → Axis → S.Field 4`), `UV_STRESS/Tensor.lean:59-88`: the tensor spaces are built on the invariant label quotients $\mathcal F_4,\mathcal F_5$ with their conjugation and signed-permutation actions.
- `YM/Euclid/Stress.lean:79-81, 90-97`, `checks/WardFormulationAudit.lean:25-35`: the Ward identity is stated for central fields $B\in\mathcal F_d$ and spectators in $\bigsqcup_e\mathcal F_e$ only.
- `ChallengeSpec.lean:48,149,168-175`: `centeredTrace : Field 4`; the non-freeness test is on the two-point function of this single scalar label.

---

## Pointer check (separate agent)

Method: each cited file opened at the cited lines with `sed`/`rg`; statements compared with the paraphrase (hypotheses, quantifier order, conditional vs. proved). No Lean file compiled or executed. Verdicts: CONFIRMED / CORRECTED (text above edited in place) / NOT FOUND. 42 items checked: 33 CONFIRMED, 9 CORRECTED, 0 NOT FOUND.

| # | Item (section; declarations; location) | Verdict | Correction / remark |
|---|---|---|---|
| 1 | Standing data: `Spec.Final`, `Algebra` (`YM/Spec/Closed.lean:28-31, 64-73`) | CORRECTED | Field list was incomplete: `Final` also has `calibration : Calibrated C`, `B A : Contour S`; `realization : Relativistic sector α B A action room.kernel.spin`. |
| 2 | §1.1 `Stress`, `Conserved`, `Tensorial`, `RawTensor` (`YM/Euclid/Stress.lean:57-70`) | CONFIRMED | Verbatim. |
| 3 | §1.1 `expectation`, `centering`, `SymSpace`, `KernelSpace`, `Vectors`, `rayDiv`/`currentDiv`, `linear_cons` (`YM/Next/UV_STRESS/Tensor.lean:22-122`); `onepoint` (`Limit.lean:82`) | CONFIRMED | |
| 4 | §1.2 `mixed_space` (`Certificate.lean:57`), `exhaust` (`StressSpace.lean:116`), `capped_v` (`VRank.lean:104`), `east/west/cross_column` (`Pivots.lean:97,101,105`), `rank_on` (`:44`), `line_dim` (`:74`) | CONFIRMED | All under `hG : G.Simple`, `hW`, `ho`, as stated in the section header. |
| 5 | §1.2 `generator`, `lighting`, `canonicalStress` (`Certificate.lean:82-86`), `panel`, `total` (`Rest.lean:12,15`), `flat`/`ff`/`eval_tape` (`Cube.lean:60-61`, `Couplings.lean:37-39,92`), `torch` (`:111`), `certificate` (`:125-132`), `FreeDiv` (`Dimension.lean:153-158`) | CONFIRMED | |
| 6 | §1.3 `differential_rank` (`Dimension.lean:165-168`), `Bel` (`Cells.lean:20`; `Spin.comparator L = freeTable L.grid`, `YM/Spin/Sheets.lean:38`), `Scaling` (`Cells.lean:24-31`), proof outline (`:169-195`) | CONFIRMED | Conditional theorem, as transcribed. |
| 7 | §1.3 "Statement in standard form … has dimension one" | CORRECTED | As written it read as unconditional for $S$. Lean: conditional lemmas (`differential_rank`, `ChoiceK.rank` via `reveals`, `ranking`, `Pert.one_line`); proved instance on a constructed `Final` is `FirstExtension.ranks` in `YM.Pert.firstTarget` (`YM/Pert/FirstTarget.lean:35-36, 62-64`), existential in $(C,g,S,h,X)$. No statement over all `F : Spec.Final` found. |
| 8 | §1.4(a) `Scaling.meter` (`Cells.lean:54-55`), `produce_current` (`Limit.lean:129-133`), derived outline (`:134-167`, `strength` `:35`, `subsector` `:53`) | CONFIRMED | $Y$ = `narrow X s ξ'` (subsequence of $X$ with $\xi$ replaced by `strength`). |
| 9 | §1.4(b) `Org.IR` (`YM/Org/Input.lean:172-175`), `Climb.Pre` (`Beams.lean:66-69`) | CONFIRMED | |
| 10 | §1.4(c) `Crystal` (`Beams.lean:83-87`), `pressured` (`Town.lean:49-59`), `A04`, `A05` (`Angular.lean:43-59`), `Goes.delta` (`Beams.lean:40`), `services` (`Town.lean:135-139`) | CORRECTED | (i) `Crystal` has four fields; `pre : Shapes …` and `ready` were omitted (`pre.local_.raw` is what `normalize_flux` uses). (ii) `pressured` uses `A04`, `A05` and `A06`, plus `Inclusions`, `Derivatives`, `Shapes`, `transverse V.deriv`. (iii) "along a scaling $X$" dropped the `Watches` quantifiers: thresholds $\exists D,N,m,\rho$, then all `X` satisfying `Track` (alignment, jets, `X.meter J R.T.J`); `A05` additionally assumes `Pre H V J p Y` and contains a rotation-generator limit. |
| 11 | §1.4(d) `normalize_flux` (`YM/Work/A15.lean:22-25`) | CONFIRMED | |
| 12 | §1.4(d) `answer : YM.Bid.A15` (`A15.lean:187-192`; `Angular.lean:109-112`) | CORRECTED | Statement is existential ($\exists J'$) under `A10`, `Inclusions`, `Derivatives`, `Orientation`, `X.Laws`, `X.Oriented`, `Crystal`, `X.lie = c⁻¹ • Y`; the Haar-average formula is the witness in the proof term (DERIVED), not part of the statement. |
| 13 | §1.4(e) `Spec.Locals.conserved/spin/charges` (`Closed.lean:41-43`) | CONFIRMED | |
| 14 | §1.4(f) `canonical_meter` (`Auth.lean:24`), `Scribe.main` (`Time.lean:58`), `Year` (`Stage.lean:55`), `reCenter` (`Dimension.lean:43-46`), `year_spec` (`North.lean:28-66`) | CONFIRMED | The displayed limit is along the scaling of a `Scribe`. Consistent second route (FORMAL statements): `kappa_eq (hG : G.Simple) : M.T.W = Free.scheme C.labels → M.T.J = torch C.book.grid 1 → M.T.κ = -1` and `common_stress : torch F 1 = Free.original F` (`YM/Pert/Lifted.lean:66, 38`); `freeStress v := - Free.original v` (`YM/Pert/FirstTarget.lean:16`). |
| 15 | §1.4(f) `Litpay` (`Auth.lean:30`) | CORRECTED | Hypothesis `h : G.Simple` was dropped. |
| 16 | §2 `Window`, `shellGrad`, `StressLaws.translation` (`Stress.lean:72-81, 90-94`), `Derivatives.kernels` (`Differential.lean:61-64`), `Points.gradient` (`:31`) | CONFIRMED | Verbatim. |
| 17 | §2 Theorem `phase_translation_derivative` (`checks/WardFormulationAudit.lean:25-35`), `TranslationWard.translation` (`checks/AcceptanceSpec.lean:87-95`), `Certificate.flux/calculus` (`Mixture.lean:145-146`) | CONFIRMED | Quantifiers as paraphrased: every `F`, every phase `i`, all $n,d$, $x\in\mathrm{conf}(n+1)$, $q$, every window, $b$, $B$; separated insertions only. |
| 18 | §2 `windows_exist` (`:19`), `phase_translation_integrable` (`:39`), `phase_window_independent` (`:53`); scope docstrings (`Stress.lean:88-89`, `WardFormulationAudit.lean:4-7`); `docs/examples/TranslationWard-20261028.lean:110-123`; `checks/AcceptanceSpec.lean:19-20` | CONFIRMED | |
| 19 | §3 `stressTrace`, `euclideanVEV`, `centerIn`, `theta` (`Centered.lean:17,34,63,64`); `selected`, `center`, `opposed`, `euclidean` (`WilsonTrace.lean:47-53`); `withoutMean`/`theta`, `meanExact`, `traceField` (`YM/Trace/Fields.lean:37-39`, `Center.lean:42,51`); `same_center` (`checks/AFSourceBridge.lean:15`); `hierarchy` (`HierarchyBridge.lean:36,42`); `timePair`, `traceTwo` (`ChallengeSpec.lean:146-149`); `rfl` (`TraceBridge.lean:37`) | CONFIRMED | Notation remark added to the header: $e_0$ is the unit vector of `timeAxis = Fin.last 3` (`pairH s = (-s, s)`, `YM/TraceExtension/Damping.lean:23`), not `basis 0`. |
| 20 | §3 `centered_zero` (`YM/Trace/Center.lean:53`), `trace_turn`, `trace_real` (`Centered.lean:73,69`), `axis_shape` (`Verse/Day.lean:18`), `TraceExclusions.centered/identified` (`HeadlineSpec.lean:85-91`) | CONFIRMED | |
| 21 | §3 `TraceSpectrum`, `traceSpectrum_exists` (`WilsonTrace.lean:83-99`), `heat_value` (`Wick/Refute.lean:58-59`) | CONFIRMED | `TraceSpectrum` also has fields `slab`, `damped_mass`, `core`, `norm`, `absolute`. |
| 22 | §4 `casimir`, `slopeConstant` (`Colors.lean:180-184`), `b0`, `beta_eq`, `d2`, `force_b` (`Nectar.lean:60-63`), `forceR` (`Laurel.lean:40`), `award` (`Day.lean:41`), `canonical_award` (`AFSourceBridge.lean:40-41`), `award_eq` (`TraceBridge.lean:24-25`) | CONFIRMED | |
| 23 | §4 `outside` (`Verse/Cape.lean:77`), `EuclideanAsymptotic` (`LogScaling.lean:74-75`) | CONFIRMED | Conditional on `Gallery C f` and `G.Simple`, as transcribed; full limit over $\mathcal N_>(0)$; selected phase. |
| 24 | §4 `TraceExclusions.shortDistance/positive` (`HeadlineSpec.lean:92-95`), `Tests.shortDistance` (`ManuscriptTraceTests.lean:62-76`), `TraceTest` (`ChallengeSpec.lean:168-175`), `publicTrace` (`TraceBridge.lean:35-44`), `nonfree` (`:181`); `LeadingTrace.leading` (`AcceptanceSpec.lean:131-136`), `K₂`, `K₂_radial` (`AFSourceBridge.lean:26-30`) | CONFIRMED | `publicTrace` takes `H : Headline.TraceExclusions F` as hypothesis; `leading_all_directions` (`AFSourceBridge.lean:48`) takes `Trace.Target.Result F hG`. `uvLog 1 x = log (1/(1*‖x‖))` (`checks/ImportedAFSpecification.lean:10-11`). |
| 25 | §5.1 `Scribe` (`Chart/Time.lean:52-59`) | CORRECTED | Field list was incomplete: `meters`, `monorail`, `gallery` added (`meters` is consumed by `tagline`, `border`). |
| 26 | §5.1 `Store_l` (`Time.lean:63`), `Gallery.lead` (`Chart/Line.lean:41-44`), `gang` (`:49`) | CORRECTED | (i) `gang` is conditional on 14 included RG-side hypotheses (listed above), discharged at `YM/Integration/RG05Preconstruction/Bardo.lean:81`. (ii) `lead` quantifier order restored: $\forall S,X,T\ \exists(\mathcal L,Z,a)\ \forall s\ \exists f,J,V$; `Scribe` only along the subsequence $s\circ f$; $s$ need not be monotone. |
| 27 | §5.2 `tagline` (`Verse/Day.lean:50`) | CORRECTED | $w_i(x)\to\|x_0-x_1\|$ is not in the statement of `tagline`; it is `rounds` (`Verse/Round.lean:16`). Hypotheses `hb`, `Scaling.window 100 2 ∈ 𝓝 x` made explicit. |
| 28 | §5.2 chain: `rainbow` (`Round.lean:51`), `wick_norm`, `curl_squares` (`Foundation/Constant.lean:38-39, 25`; `scaleP` `:11`), `normal` (`PotentialKernel.lean:18`), `priced` (`Day.lean:45`), steps 3-4 (`Day.lean:56-61`) | CONFIRMED | Arithmetic $\tfrac1{16}\cdot 2\cdot24\cdot(4\,\texttt{normal})^2=3/\pi^4$ consistent. |
| 29 | §5.3 `monotone_axis` (`Cape.lean:13`), `award_pos` (`:23`), `border` (`:53`), `outside` (`:77-88`) | CONFIRMED | |
| 30 | §5.4 `ChoiceK` (`Masts.lean:53-55`), `reveals` (`:58-65`), `Cloak` (`Stage.lean:61`), `pollen` (`Laurel.lean:48`), `tub`, `PillA`, `baron` (`Token.lean:59`, `Lore.lean:56`, `Tonic.lean:56`), `Rod` (`Pave.lean:32`), `tribe`, `BornZ`, `azure` (`April.lean:26-27`, `Mallet.lean:14`) | CONFIRMED | |
| 31 | §5.4 `square4`, `mechanical_trace`, `conformal`, `eom_vector_raw`, `rho`, `rho_vector`, `rho_eom` (`Foundation/Dilate.lean:66-85`) | CONFIRMED | `rho`, `rho_vector`, `rho_eom` require `G.Simple`. |
| 32 | §5.4 `formulate` (`Laurel.lean:53`), `Optics` (`Lore.lean:40`), `transferX` (`Dray.lean:63`), `PaymentR`, `mere` (`Token.lean:70, 76`), derived step (`Laurel.lean:64-78`) | CONFIRMED | |
| 33 | §5.4 `serene`, `yields`, `blossoms` (`Stage.lean:64,69,82`), `sum_delta` (`:51`), `july`, `center_plus`, `shift_unit` (`Nectar.lean:79,56,69`), `band_cost` (`Orr.lean:73`) | CONFIRMED | |
| 34 | §5.5 items 1-3: `pairingD` (`Dray.lean:46`), `Shine5` (`Spite.lean:49`), `penumbra` (`Pony.lean:30`), `Lease` (`Terrace/Lease.lean:22`), `WorthB.accurate` (`Ansel.lean:34`), `landPay`, `coastMark`, `awake` (`Awake.lean:9,13,32`), `midPay`, `midAwake` (`Leaf.lean:38,40`) | CONFIRMED | Missing link supplied in the text: `midAwake` $\to$ `wire_mid`, `dewWt` (`Loft/Prise.lean:13,31`) $\to$ `Margin.agenda` (`Margin/Stand.lean:23`) $\to$ `Grant` (`:16`) $\to$ `penumbra`. |
| 35 | §5.5 item 4: `slopeL` (`Samen.lean:23-24`), `ridge` (`Fluent.lean:9`), `jury` (`Gondola.lean:31`), `yard` (`Tips.lean:12`), `stock`, `marke` (`Det/Port.lean:61-62`) | CONFIRMED | Quantifier order $\exists C'\ \forall\mu\in(0,1]\ \forall^\infty w$ as paraphrased; further hypotheses `Cred`, `Flare`, side $\to\infty$. |
| 36 | §6 item 1: `zoom_BQ` (`Orr.lean:42`), `hatBeta` by `rfl` (`:53`), `holds`, `Merr`, `gamut` (`Dusk.lean:79,85,89`), `steep.mintS` (`:69`), `hrate` (`Lyre.lean:8`) | CONFIRMED | |
| 37 | §6 item 3: `WilsonRegularity.running` (`ChallengeSpec.lean:13-14`), `regular` (`HierarchyBridge.lean:16-23`), `b0` (`RawAxis.lean:13`) | CORRECTED | Paraphrase "$\beta_{N,p}/\log(\mathrm{mesh}_N^{-1})\to2b_0$" dropped the quantifier structure: $\exists$ slope $>0$, $\forall\varepsilon$, eventually in $N$, for all $p$ (uniform in the volume index); slope $=2b_0$ is the witness in `regular` (hypotheses `g.IsSimple`, `C.Makes`). |
| 38 | §7.1 `Mode`, `Mode.kernel`, `Track`, `wickProfile`, `TraceTest.excludes` (`ChallengeSpec.lean:151-166, 175`), `publicTrace` (`TraceBridge.lean:41-44`), `profile_eq` (`:19`) | CONFIRMED | |
| 39 | §7.2 `past`, `joint`, `board`, `AtOrder`, `Expands` (`Wick/Expansion.lean:12, 21-23, 46-47`), `stream`, `moment`, `moment_expands` (`Massive.lean:20-21, 122`), `field_value`, `moments_expand` (`PolynomialField.lean:75, 116`), `real_profile` (`Refute.lean:18`), `no_powerlog` (`Log.lean:96`), `euclidean_excludes` (`Refute.lean:75-76`) | CONFIRMED | `AtOrder f k` has $k\in\mathbb Z$ and remainder $O(\texttt{tile}\ k)$. |
| 40 | §7.3 `TraceExclusions.wick/maxwell/invariant` (`HeadlineSpec.lean:96-120`), `polynomial_excludes` (`Refute.lean:86`), `wick_excludes` (`Palette.lean:130`), `Numer`, `Hue`, `MonomField`, `Palette`, `PolyField` (`Palette.lean:34-123`), `Tests.spectrum` (`ManuscriptTraceTests.lean:72`), docstring (`Refute.lean:4-8`) | CONFIRMED | |
| 41 | ASSESSMENT quotations A§6.3, A§7.1 eq. (13), A§7.2 eqs. (14)-(17), A§7.3 eq. (18) (`assessment1.txt:445-563`) | CONFIRMED | |
| 42 | §10 sample: `finite_law`, `common_coupling`, `calibrated_reset`, `raw_exhaustive` (`AcceptanceSpec.lean:38-42, 51-59, 113-123`); `NodeBound`, `ShellBound`, `Probed` (`Annulus.lean:38-54`); `Out.normalized`, `ground`, `barycenter` (`Mixture.lean:81, 86, 113`); `det_pos` (`Awake.lean:21`, `Samen.lean:30`, `Leaf.lean:19`); `Arch`, `steep` (`Dusk.lean:65-70`); `Reconstructed.permutation/normalized/mixture` (`ChallengeSpec.lean:124-134`); `WightmanAxioms.positive/localFields` (`HeadlineSpec.lean:62-65`); `freeTable` (`Comparator.lean:23-24`); `inclusion_slot`, `derivative_slot` (`Differential.lean:108, 118`); module docstrings `UV_STRESS/{Bonds,Product,Stack,Grill,Influence,Cover,Oblique}.lean` | CONFIRMED | `NodeBound` starts at line 38. `UV_STRESS/Atom.lean` docstring mentions signs and mirrors of copies, not reflection positivity. |

Not read by the checker: bodies of `gang`'s call site beyond `Bardo.lean:81`; `Trace.Target.Result`; `CombinedAcceptance.lean`; proofs of `A04`-`A06`; `Photons.*`; `effect`, `absoluteGeode`; everything in the digest's own "Not read" list.
