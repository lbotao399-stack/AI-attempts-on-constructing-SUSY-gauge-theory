# 10. Operator product expansion and contact extensions (October submission, recovery digest)

Issue #85. Read-only recovery. Paths are relative to `submissions/openai-20261028/submission/` unless prefixed `pkg/` (= `submissions/openai-20261028/`). `Ln` = line `n`. Tags: **[F]** FORMAL (transcribed Lean statement), **[D]** DERIVED (reading of definitions / proof terms in the files named), **[A]** ASSESSMENT (section given).

Revision 2026-11-25: each `file Ln` below was reopened in the source tree (own second pass, not the separate pointer-check stage). Usage statuses (§2.6) are rows of `verification/declaration-usage.tsv`. Module counts from `verification/module-usage.tsv`: `YM/OPE` 211 modules (4410 declarations, 2216 used), `YM/Contacts` 75 modules (2748 declarations, 1560 used, 1 headline), `YM/MultipleContact` 150 modules (3300 declarations, 131 used; used modules: `Detector`, `Fields`, `Multi.Script`, `Panel.{Blade,Order,Slot}`, `Taylor`, `Tests`).

Notation. $E_4=\mathbb R^4$ (`E4`). `Points n` $=(E_4)^n$. $\mathrm{conf}_n=\{x:\ x_i\neq x_j\ (i\ne j)\}$ (`conf n`; public name `WilsonFamily.separated n`). $S$ = the unselected continuum table (`S : Table C.book`), $F$ = `Spec.Final C p S`, $Q$ = `OPE.Orbits.Reader`, $M$ = `Contacts.Devices`. $\mathcal F_d$ = `S.Field d`. For a finite index type $I$ and labels $a_i\in\mathcal F_{d_i}$: $w(a)=\sum_{i\in I}d_i$ (`weight`). $\forall^{\mathrm{ev}}r\to0^+$ := `∀ᶠ r in 𝓝[>] 0`; $\forall^{\mathrm{ev}}_i$ := `∀ᶠ i in φ`.

---

## 1. Public statement of the separated OPE

### 1.1 Data of a hierarchy **[F]** `ChallengeSpec.lean` L24–48 (`YangMills.Hierarchy`)

- `Field : ℕ → Type`, each $\mathcal F_d$ a finite-dimensional normed $\mathbb C$-space (L28–31).
- `Character` compact metric space, `phaseMeasure`, `selected` (L34–40).
- `correlation {n} : Option Character → (Fin n → Σ d, Field d) → Points n → ℂ` (L41). Write $S^{s}_{v}(x)$, $s\in\{\mathrm{none}\}\cup\{\mathrm{some}\ \xi\}$.
- `Channel : ℕ → Type` with `Fintype (Channel d)`; `actor d : Channel d → Field d` (L43–45).
- `coefficient {I} [Fintype I] (a : I → Σ d, Field d) (j : ℕ) : Channel j → (I → Spacetime) → Spacetime → ℂ` (L46–47). Write $c_{j,i}(a;x,o)$. Its type has no argument for spectators, phase $s$, or truncation degree.

### 1.2 Auxiliary definitions **[F]** `ChallengeSpec.lean`

- `grouped s a x b y` (L58–61): $S^{s}$ evaluated on the concatenated word $(a,b)$ at $(x,y)$, slots enumerated by `Fintype.equivFin (I ⊕ J)`.
- `weight a` $=\sum_i (a_i).1$ (L63).
- `Within r M η x o` (L65–66): $\forall i,\ \lVert x_i-o\rVert\le Mr$ and $\forall i\ne j,\ \eta r\le\lVert x_i-x_j\rVert$.
- `Clear o y c` (L67–68): $\forall i,\ c\le\lVert o-y_i\rVert$ and $\forall i\ne j,\ c\le\lVert y_i-y_j\rVert$.

### 1.3 `Hierarchy.OperatorProductExpansion` **[F]** `ChallengeSpec.lean` L70–80

```lean
structure OperatorProductExpansion : Prop where
  coefficients {I : Type} [Fintype I] (a : I → T.Tag) (M η ε : ℝ) :
    0 ≤ M → 0 < η → 0 < ε → ∀ j (i : T.Channel j), ∀ᶠ r : ℝ in 𝓝[>] 0,
    ∀ x o, Within r M η x o → ‖T.coefficient a j i x o‖ ≤ r ^ ((j:ℝ) - T.weight a - ε)
  remainder {I J : Type} [Fintype I] [Fintype J] (a : I → T.Tag) (b : J → T.Tag)
      (M η c ε : ℝ) : 0 ≤ M → 0 < η → 0 < c → 0 < ε → ∀ D : ℕ,
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x o y, Within r M η x o → Clear o y c → ∀ s,
      ‖T.grouped s a x b y -
        ∑ j : Fin (D+1), ∑ i : T.Channel j.val, T.coefficient a j.val i x o *
          T.grouped s (fun _ : Unit => ⟨j.val,T.actor j.val i⟩) (fun _ => o) b y‖
        ≤ r ^ ((D:ℝ) + 1 - T.weight a - ε)
```

(C) $\forall I,a,\ \forall M\ge0,\eta>0,\varepsilon>0,\ \forall j,\ \forall i\in\mathrm{Channel}_j,\ \exists\rho>0,\ \forall r\in(0,\rho),\ \forall x,o$ with `Within r M η x o`:
$$|c_{j,i}(a;x,o)|\le r^{\,j-w(a)-\varepsilon}.$$

(R) $\forall I,J,a,b,\ \forall M\ge0,\eta>0,c>0,\varepsilon>0,\ \forall D\in\mathbb N,\ \exists\rho>0,\ \forall r\in(0,\rho),\ \forall x,o,y$ with `Within r M η x o`, `Clear o y c`, $\forall s$:
$$\Bigl|S^{s}_{a,b}(x,y)-\sum_{j=0}^{D}\sum_{i\in\mathrm{Channel}_j}c_{j,i}(a;x,o)\,S^{s}_{(j,\mathrm{actor}_j i),b}(o,y)\Bigr|\le r^{\,D+1-w(a)-\varepsilon}.$$

Quantifier order: in (C) $\rho$ depends on $(I,a,M,\eta,\varepsilon,j,i)$; in (R) $\rho$ depends on $(I,J,a,b,M,\eta,c,\varepsilon,D)$ and is fixed before $x,o,y$ and before $s$. Prefactor $1$. Truncation index $D$ = filtration degree of the output channel.

### 1.4 Equivalent/derived public forms

- **[F]** `verification/CompactCheck.lean` L64–68 `compactCoefficient`: for compact $K\subset$`Points n` with every $x\in K$ injective, $\varepsilon>0$: $\exists B\ge0,\ \forall^{\mathrm{ev}} r\to0^+,\ \forall x\in K$: $\bigl\lVert\sum_{i}c_{j,i}(a;rx,0)\,\mathrm{actor}_j i\bigr\rVert\le B\,r^{\,j-w(a)-\varepsilon}$, $B=\sum_i\lVert\mathrm{actor}_j i\rVert$ (L70).
- **[F]** `verification/CompactCheck.lean` L80–88 `compactRemainder`: for compact $K$ (injective points) and compact $Y$ with $(0,y)$ injective for all $y\in Y$: $\forall^{\mathrm{ev}} r\to0^+,\ \forall s,\ \forall x\in K,\ \forall y\in Y$ the bound (R) holds with $x\mapsto rx$, $o=0$.
- **[F]** `pkg/checks/OPESpec.lean` L31–43 `YMReview.OPE.CommonOPE`: (C),(R) with explicit radius $\exists\rho>0,\forall r,\ 0<r<\rho$; `pkg/checks/OPECheck.lean` L17 `from_source : T.OperatorProductExpansion → CommonOPE T`.
- **[F]** `pkg/checks/OPECheck.lean` L28–38 `phase_difference`: for all $s,t$, same $\rho$: $\bigl|(S^s-S^t)_{a,b}(x,y)-\sum_{j\le D}\sum_i c_{j,i}(a;x,o)\,(S^s-S^t)_{(j,\mathrm{actor}),b}(o,y)\bigr|\le 2r^{D+1-w(a)-\varepsilon}$.
- **[A]** Section 7.5, Eq. (20): $S^{s}_{v,u}(rx,y)=\sum_{d_\alpha\le D}c_\alpha(v;rx)S^{s}_{o_\alpha,u}(0,y)+R^s_D$, $|R^s_D|\le r^{D+1-w-\varepsilon}$; coefficients independent of $u_j,y_j,s,D$; independence of the subsequential infinite-volume limit not proved; $D$ counts label degrees, not loop orders. Section 11: `CommonOPE` also requires $|c_\alpha|\le r^{d_\alpha-w-\varepsilon}$; coefficient values not compared with perturbation theory.

---

## 2. Reduction of the public statement to the source statement

### 2.1 Instantiation **[F]** `HierarchyBridge.lean` L27–42 (`YangMills.hierarchy F Q`)

```lean
  Field := S.Field
  correlation s v x := S.useAt (spectator F s) x v
  Channel := Q.channels
  actor := Q.actor
  coefficient a j i x := Q.coef j i x (fun k => (a k).2)
```
`Character := F.α.space.X`, `selected := F.α.atPoint`, `phaseMeasure := F.α.space.μ` (L34–36).

### 2.2 Chain of implications (each arrow is one proof term)

| target | source | pointer |
|---|---|---|
| `(hierarchy F Q).OperatorProductExpansion` | `Headline.SeparatedOPE F Q` | **[F]** `HierarchyBridge.lean` L68–77 `publicOPE` (uses `grouped_eq` L58–66) |
| `Headline.SeparatedOPE F Q` | `Independent.Core hG F L Q` | **[D]** `YM/Nonperturbative/Headlines.lean` L29–31: fields `core.ope.coefficients`, `core.point`, `core.joint` |
| `Core.point` | `Core.ope : Foundation F Q` | **[F]** `YM/Independent/Core.lean` L49–63 (takes `.2.2.2` of `H.ope.discrepancy`) |
| `Foundation U R` | `Services C F S` | **[F]** `YM/OPE/Orbits/Kernel.lean` L67–68 `produce` |
| `Foundation F r`, `Services` on the delivered witness | `R.extractible17 …`, `OPE.Orbits.produce F r hS` | **[D]** `YM/R2I/Campaign/Accepted.lean` L150–167 `fromFunded`; consumed in `YM/Nonperturbative/Continuum.lean` L43–47 |

### 2.3 Source statement **[F]** `YM/Nonperturbative/HeadlineSpec.lean` L24–38 (`Headline.SeparatedOPE`), `YM/OPE/Orbits/Kernel.lean` L62–64 (`Foundation`)

`Foundation.discrepancy` (L64): $\forall I,J,d,e,v,w,\ M\ge0,\eta>0,c>0,\varepsilon>0,\ \forall D,\ \forall^{\mathrm{ev}}r\to0^+,\ \forall x,o,y$: `WithinRoom r M η x o` $\wedge$ `ClearOf o y c` $\Rightarrow$

1. `Injective (beside x y)` and `Injective (beside (sole o) y)`;
2. $\lVert\texttt{algebraError U R x o v y w D}\rVert\le r^{D+1-w(d)-\varepsilon}$ (norm in `U.α.unselected.algebra`);
3. $\forall i\in$`Viewers U`: $|\texttt{formula U R x o v y w D i}|\le r^{D+1-w(d)-\varepsilon}$.

`Foundation.coefficients` (L63): $|Q.\mathrm{coef}\ j\ i\ x\ v\ o|\le r^{j-w(d)-\varepsilon}$ under `WithinRoom r M η x o`.

`WithinRoom`, `ClearOf`: **[F]** `YM/OPE/Exchange/Regime.lean` L24–30 (same inequalities as `Within`, `Clear`).

### 2.4 Integrated form **[F]** `YM/Nonperturbative/HeadlineSpec.lean` L40–48 (`SeparatedOPE.profiles`); `YM/OPE/Orbits/Profile.lean` L53–57 (`JointEstimate`), L98–109 (`estimates_weighted`)

$\forall I,J,a,b,M,\eta,c,\varepsilon,D$, measurable space $K$, $B\in\mathbb R$: $\forall^{\mathrm{ev}}r\to0^+$, $\forall$ measure $\mu$ on $K$, $w:K\to\mathbb C$ integrable with $\int\lVert w\rVert\,d\mu\le B$, a.e.-measurable $z:K\to$`Loc I J` $=(I\to E_4)\times E_4\times(J\to E_4)$ with $w\ne0\Rightarrow z\in$`FitsOn I J M η c r` a.e.: for every a.e.-measurable $\chi:K\to$Character, and for $s\equiv\mathrm{none}$:
$$\Bigl|\int w\,\bigl(S^{s(\alpha)}_{a,b}-\mathrm{trunc}_D\bigr)(z(\alpha))\,d\mu(\alpha)\Bigr|\le B\,r^{D+1-w(d)-\varepsilon},$$
with integrability of the raw, truncated and difference integrands (`JointEstimate`, 5 conjuncts). `FitsOn` = $\{z:$ `WithinRoom` $\wedge$ `ClearOf`$\}$ (`Profile.lean` L17). Threshold in $r$ precedes $\mu,w,z,\chi$.

### 2.5 Nested form **[F]** `YM/OPE/Nesting/Endpoint.lean` L17–27 (`Nesting.Uniform`), L31–36 (`uniform`, from `Services C F S`); headline copy `Headline.NestedOPE`, `YM/Nonperturbative/HeadlineSpec.lean` L128–138

Objects:
- `Tree` (`YM/OPE/Nesting/Grove.lean` L18–20): `bud | fork (n) (branch : Fin n → Tree)`. `Leaf`, `Inner`, `Positions` (L24–34): leaves; inner nodes (`Unit ⊕ Σ i, (f i).Inner`); all nodes. `Plot t := t.Positions → E4`, `anchor z := z t.topSeat`, `profile z := z ∘ t.leafSeat` (`YM/OPE/Nesting/Kernels.lean` L20–22).
- `Tapered t h β s` (`YM/OPE/Nesting/Geometry.lean` L21–23): at each fork $0<s_{v}\le h$, and the children are tapered with $h\mapsto s_v\beta$. `Relative M η t s z` (`Grove.lean` L99–103): at each fork $v$, every position of the subtree is within $M s_v$ of $z_v$, positions in distinct child subtrees are $\ge\eta s_v$ apart; recursively. `current (fork n f) s = s_{\rm root}` (`Geometry.lean` L31).
- `Accept r M η s z` (`YM/OPE/Nesting/Quantified.lean` L15–18): `Tapered t r 1 s` $\wedge$ `Relative M η s z` $\wedge$ `current s = r`. `Buffer z y e` (L14): $\forall i,j:\ e\le\lVert z_i-y_j\rVert$; $\forall i\ne j:\ e\le\lVert y_i-y_j\rVert$.
- `ratios` (`YM/OPE/Nesting/Weights.lean` L28–31): $\rho_{\rm root}=s_{\rm root}/p$, $\rho_v=s_v/s_{\mathrm{parent}(v)}$. `headSum w v` (L23–26) $=\sum$ of $w$ over the leaves below $v$. `wages v i := degrees v i` (`YM/OPE/Nesting/Parcels.lean` L17).
- `toll w ε m s` $=s_{\rm root}^{\,m-\sum_i w_i-\varepsilon}\prod_{v\ne{\rm root}}\rho_v^{-\mathrm{headSum}_v(w)-\varepsilon}$, product over non-root inner nodes, $\rho$ computed with $p=1$ (`YM/OPE/Nesting/Actual.lean` L18–19). `nestPrice s D` $=\sum_{v\ne{\rm root}}\rho_v^{D_v+1}$ (`Weights.lean` L102–103). `bothToll w ε m D s := toll w ε m s * nestPrice s D` (`Actual.lean` L21).
- `Kernel.output z v c := R.coef m c (profile z) (voices v) (anchor z)`; `Kernel.chord z v c D := Composite.stacked U R m c (still z) v D ()`; `Kernel.normData`, `Kernel.pipe` := `algebraError`, `formula` at `(profile z, anchor z)`; `Kernel.aperture` := `orbitMargin` at every fork (`Kernels.lean` L35–43). `Composite.stacked` (`YM/OPE/Nesting/Composite.lean` L115) not expanded.

Statements (`YM/OPE/Nesting/Endpoint.lean`):
- `direct` (L18–19): $\forall n,f,v,m,\ c\in$`R.channels m`, $D$, $M\ge0,\eta>0,\varepsilon>0$: $\forall^{\mathrm{ev}}r\to0^+$, $\forall s,z$: `Accept r M η s z` $\Rightarrow$ `orbitMargin R.port m (profile z) (anchor z)` $\wedge$ $z\in$`Kernel.aperture U R (fork n f) m D` $\wedge$ $|\texttt{output}|\le\texttt{toll}(\texttt{wages }v,\varepsilon,m,s)$ $\wedge$ $|\texttt{output}-\texttt{chord}_D|\le\texttt{bothToll}(\texttt{wages }v,\varepsilon,m,D,s)$.
- `tested` (L20–22): for $\delta>0$ and spectators $y$ with `Buffer z y δ`: `cardPanel z y ∈ guardZone U R m`, $\lVert\texttt{normData}\rVert\le\texttt{toll}(\texttt{wages }v,\varepsilon,m+1,s)$, and $\forall q\in$`Viewers U`: $|\texttt{pipe}_q|\le\texttt{toll}(\texttt{wages }v,\varepsilon,m+1,s)$.
- `joint` (L23–24), `jointLaw` (L25–27): integrated forms (`CoefIntegral`; `JointEstimate` with bound $B\cdot\texttt{toll}(\cdot,\varepsilon,m+1,s)$) for complex weights of $L^1$ mass $\le B$, for every measurable character field and for `none`.

### 2.6 Usage status **[F]** `verification/declaration-usage.tsv`

| declaration | status | headline witness | immediate user | line |
|---|---|---|---|---|
| `YM.Independent.Core.point` | headline | itself | | 49 |
| `YM.OPE.Orbits.coefficient_separated` | used | `YM.Nonperturbative.continuum_with_position_tests` | `YM.OPE.Orbits.produce` | 64 |
| `YM.OPE.Orbits.quantitative_separated` | used | same | `YM.OPE.Orbits.produce` | 71 |
| `YM.OPE.Orbits.produce` | used | same | `YM.R2IGoals.fromFunded` | 67 |
| `YM.OPE.Orbits.estimates_weighted` | used | same | `YM.Independent.Core.of_receipts` | 98 |
| `YM.OPE.Nesting.uniform` | used | same | `YM.R2IGoals.fromFunded` | 31 |
| `YM.OPE.Orbits.foundation`, `probability_mixtures`, `Reader.packet_single` | outside | | | 73, 52, 34 |
| `YangMills.publicOPE` | used | `YangMills.su2Theory` | `YangMills.constructed` | 68 |
| `YangMills.contactDistribution` | used | `YangMills.su2Theory` | `YangMills.constructed` | 14 |
| `YM.Nonperturbative.contacts_on` | used | `continuum_with_position_tests` | same | 14 |
| `YM.Contacts.Solstice.celestial` | headline | itself | | 78 |
| `YM.Contacts.Solstice.provided`, `global_charge`, `glues_total` | used | `celestial` | `celestial`, `provided`, `global_charge` | 65, 62, 59 |
| `YM.Contacts.Harvest.Route.achieved`, `any_power` | used | `celestial` | `any_power`, `Solstice.costs_at` | 45, 43 |
| `YM.Contacts.Solstice.Backdrop.hierarchy_cost` | used | `celestial` | `Solstice.full_power` | 119 |
| `YM.Contacts.Layers.Fine.tests`, `Funds.outputs`, `Funds.drop`, `Matchable.from_word` | used | `celestial` | `Funds.tests`, `Route.spent`, `Route.spent`, `Matchable.input` | 77, 47, 61, 106 |
| `YM.Contacts.Transport.harmonic` | used | `YangMills.su2Theory` | `YangMills.contactDistribution` | 70 |
| `YM.OPE.viewer_cost`, `available_cost`, `arrangement_cost` | used | `YM.SharpGram.habitat` | `Arboreal.feel_zero`, `Arboreal.fit_coeff`, `small_horizon_aux` | 55, 65, 68 |
| `YM.OPE.common_rate`, `early_rate`, `grid_remainder`, `for_plot`, `see_cost`, `funding` | used | `YM.SharpGram.habitat` | `group_coeff`, `group_remainder`, `commonT`, `grid_coeff`, `det_cost`, `for_plot` | 37, 68, 53, 25, 64, 64 |
| `YM.MergeProof.Ribbons.ManyCopies.joins` | used | `YM.SharpGram.habitat` | `YM.OPE.funding` | 54 |
| `YM.OPE.Cards.carrying`, `Cards.mixed`, `TileDoc.global`, `civic`, `admitted` | used | `YM.SharpGram.habitat` | `TileDoc.global`, `TileDoc.global`, `admiring`, `slack`, `slack` | 98, 57, 74, 33, 22 |
| `YM.Cells.laws`, `YM.Cells.seamless` | used | `YM.SharpGram.habitat` | `Vintage.YM.Cells.seamless`, `YM.Extraction.Around.swept` | 21, 81 |

---

## 3. Field spaces and the field basis (`Prescription`)

### 3.1 Table and quotient fields **[F]**

- `Table L` (`YM/Euclid/Table.lean` L55–56): `value {n} (d : Caps n) (x : Points n) : Moment L n d`, multilinear in labels `L.Ref (d i)`; `read x v` (L63). `L.Ref d := (L.coord d).Coeff` (`YM/Euclid/Register.lean` L25–26), `L.Token = Σ d, L.Ref d`.
- `Exterior L` (`YM/Euclid/Null.lean` L22–26): $n$, a point of $\mathrm{conf}_{n+1}$, letters `Fin n → L.Token`.
- `S.null d := ker (S.replies d)`, `replies d v e = S.injectFront e.letter e.point d v` (L31–34); `criterion` (L36–37): $v\in$`null d` $\iff\forall n,B,\ \forall x\in\mathrm{conf}_{n+1}$: `S.read x (Fin.cons ⟨d,v⟩ B) = 0`.
- $\mathcal F_d$ = `S.Field d := L.Ref d ⧸ S.null d` (L74); `project` (L75); `representative` (L87); `spectra d : S.Field d →ₗ (Exterior L → ℂ)` (L93), `faithfully : Injective (S.spectra d)` (L97); `unit d` (L100).
- `S.useAt T x v` (`YM/Euclid/Lift.lean` L69): evaluate table `T` on representatives of quotient tags of `S`.
- `Table.Hierarchy` (`YM/Euclid/Words.lean` L141–148): `laws : Basic`, `spin : RealSpin`, `translations : Homogeneous`, `positive : RP`, `onTests : RPSmear`, `smooth`, `order : Capped`.

### 3.2 Filtration maps **[F]** `YM/Euclid/Differential.lean`

- `DiffPlan S` (L20–22): `rise (h : d ≤ e) : S.Field d →ₗ S.Field e`, `deriv d a : S.Field d →ₗ S.Field (d+1)`.
- `Inclusions T` (L58–60): `S.useAt T x (Fin.cons ⟨e,P.rise h B⟩ w) = S.useAt T x (Fin.cons ⟨d,B⟩ w)` on $\mathrm{conf}_{n+1}$.
- Consequences (L78–92): `through_limit` (`spectra e (rise v) = spectra d v`), `inject`, `transit`, `arrival`.
- `Orientation` (L66–71), `Table.Rotation`, `Rotation.Laws` (`YM/Euclid/Stress.lean` L22–41): action `act d : Ortho → (S.Field d ≃ₗ S.Field d)` commuting with `rise` (`filtered`) and `conj` (`real`).

### 3.3 `Prescription` **[F]** `YM/OPE/Splitting/Basis.lean`

- `old P n` $=\mathrm{range}(\mathrm{rise}_{n-1\to n})$ ($\bot$ for $n=0$) (L24–26); `addition P n` $=\dim_{\mathbb C}\mathcal F_n/\texttt{old}$ (L27); `Mode P := (n : ℕ) × Fin (addition P n)` (L28); `bands P n` $=\{x:\ x.1\le n\}$ (L29–30).
- ```lean
  structure Prescription (P: DiffPlan S) where
      needle (i : Mode P): S.Field i.1
      sheet (i : Mode P): Exterior L →₀ ℂ
  ```
  (L44–46).
- `loaded U x d` $=\mathrm{rise}(U.\mathrm{needle}\ x)$ if $x.1\le d$, else $0$ (L49); `test U x d := helpers (U.sheet x) d` with `helpers p d v` $=\sum_{e\in\mathrm{supp}\,p}p(e)\,\texttt{spectra}_d(v)(e)$ (L34–36, L51).
- `SignedOff n U` (L59–61): $\forall i,j\in$`bands n`: `test i n (loaded j n)` $=\delta_{ij}$; $\forall x\in\mathcal F_n$: $\sum_{i\in\texttt{bands }n}$ `test i n x • loaded i n` $=x$.
- `Coherent U := ∀ n, SignedOff n U` (L63).
- `affinity` (L52–53): `test i n (rise x) = test i m x`; `load_next` (L54–55).
- Existence: **[F]** `YM/OPE/Splitting/Legacy.lean` L20 `chosen : ∃ V : Prescription P, Coherent V` (hypotheses `S.Symmetric`, `P.Inclusions S`); `highVan` L32 ($n<x.1\Rightarrow$ `test x n a = 0`); `asBasis` L38 ($\mathcal F_n\simeq\mathbb C^{\texttt{bands }n}$). Construction grade by grade: `YM/OPE/Splitting/Needle.lean` L44 `startRows`, L57 `nextRows`.

### 3.4 Coefficient functionals of a prescription **[F]** `YM/OPE/Splitting/Detector.lean`, `YM/OPE/Exchange/Coherence.lean`

- `bearing p i := p.point i.succ − p.point 0` (`Detector.lean` L64–65).
- `reading S x v o p` (L76–78) $=$ `observe S (beside (x−o) (bearing p)) (beside v p.letter)` if that configuration is injective, else $0$.
- `Prescription.ope U a x v o` (L80) $=\sum_{e\in\mathrm{supp}(U.\mathrm{sheet}\ a)}(U.\mathrm{sheet}\ a)(e)\cdot\texttt{reading}\ S\ x\ v\ o\ e$.
- `letter a` (L82), `termRead`, `truncated T k x v o y w` $=\sum_{a\in\texttt{bands }k}$ `ope a x v o` $\cdot$ `observe T (beside (sole o) y) (beside (sole (letter a)) w)` (L84–85).
- `shadow P d x p o` $=\sum_{i\in\texttt{bands }d}$ `P.ope i x p o • P.loaded i d` $\in\mathcal F_d$ (`Coherence.lean` L25); `shadow_projection` L27; `compatible_shadows` L30: `observeOne A T o y w d (shadow P d x v o) = P.truncated T d x v o y w`.
- `insertOne` (`Detector.lean` L92): `U.ope i (sole 0) (sole ⟨d,x⟩) 0 = U.test i d (S.project d x)`.

**[D]** (`Detector.lean` L76–80, `Basis.lean` L44–46): every `ope` value is a finite linear combination of correlations of the table $S$ on which the `DiffPlan` lives (the unselected table), with the input word translated by $-o$ and finitely many fixed probe insertions at the positions `bearing e`.

---

## 4. The reader

### 4.1 Structure **[F]** `YM/OPE/Orbits/Cuts.lean` L17–23

```lean
structure Reader (Q:DiffPlan S) (X:Rotation S) (ρ:S.RealSpin) where
    port : Prescription Q
    spans : port.Coherent
    continuum : S.Hierarchy
    lifts : Q.Inclusions S
    stands : Q.Orientation ρ
    law : X.Laws Q ρ
```
Delivered instance **[D]** `YM/R2I/Campaign/Accepted.lean` L160–161: `p` from `Prescription.chosen`, `r := ⟨p,hp,F.room.kernel,t.injection,t.rights,t.spots⟩`, `t := F.phase.transport`. Same construction in `YM/OPE/Orbits/Kernel.lean` L75–76.

### 4.2 Rotation average and real part **[F]**

- `Ortho` = subtype of `Matrix.unitaryGroup Axis ℝ`, `haar` = normalized Haar probability measure (`YM/OPE/Orbits/Spin.lean` L19–26).
- `spinning P X n x o k w := X.act n k (shadow P n (k⁻¹∘x) (names (roll X k⁻¹ w)) (k⁻¹ o))` (`Spin.lean` L34).
- `Dock P i x o` (`YM/OPE/Orbits/Port.lean` L73–74): $\forall k\in$`Ortho`, $\forall e\in\mathrm{supp}(P.\mathrm{sheet}\ i)$: `beside (k∘x − k o) (bearing e)` injective. `orbitMargin P n x o := ∀ i ∈ bands Q n, Dock P i x o` (`Spin.lean` L36).
- `averageV P X n x o w` $=\int_{\texttt{Ortho}}$ `spinning P X n x o k w` $d\,\mathrm{haar}(k)$ if `orbitMargin P n x o`, else $0$ (`YM/OPE/Orbits/Average.lean` L22); `readMap` (multilinear in $w$) L41.
- `checkReal P hX hS m x o` $=\tfrac12\bigl($`readMap` $+$ `barRow`$\bigr)$ (`YM/OPE/Orbits/Real.lean` L37–39); `checkValue` L43: $=\tfrac12\bigl(\texttt{averageV}(v)+\mathrm{conj}\,\texttt{averageV}(\bar v)\bigr)$.
- Identities (`Real.lean`): `checkReal_perm` L68, `checkReal_transfer` L77 (translation), `checkReal_real` L79, `checkReal_rotate` L85, `smoothReal` L89 ($C^\infty$ at points with `orbitMargin`), `checkReal_fixed` L81–82: for $j\le m$, `checkReal … m (sole 0) 0 (sole u) = Q.rise he u`.

### 4.3 Removal of lower strata **[F]** `YM/OPE/Orbits/Cuts.lean`

- `liftOne m q v = checkReal … m (sole 0) 0 (sole v)` (L27–30).
- `knife m := id − Σ_{i<m} rise_{i→m} ∘ knife_i ∘ liftOne i m` (strong recursion, L49).
- `cutTest m q := knife m ∘ liftOne m q` (L51).
- `test_formula` (L61–62): for $q\le m$: `cutTest m q z = rise z − Σ_{i<m} rise (cutTest i q z)`.
- `reconstruct` (L66): $\sum_{i\le m}\mathrm{rise}_{i\to m}(\texttt{cutTest}\ i\ q\ z)=\mathrm{rise}_{q\to m}z$.
- `kills_lower` (L70): $q<m\Rightarrow$ `cutTest m q z = 0`. `cut_rise` (L80).
- `stratum m := ⨅ i : Fin m, ker (cutTest i m)` $\subset\mathcal F_m$ (L83); `knife_mem` (L86): `knife m x ∈ stratum m`.

### 4.4 Coefficient field, channels, coefficients **[F]**

- `fresh m x o := (knife m) ∘ checkReal port law continuum m x o` (multilinear `Labels S d → S.Field m`) (`YM/OPE/Orbits/Fresh.lean` L15–16); `fresh_mem` L18 (`∈ stratum m`); `test_fixes` L19, `test_orthogonal` L22; `single` L26.
- `channels m := Fin (findBasis m).choose`; `basis m : Module.Basis (channels m) ℂ (stratum m)` with `S.conj ρ m (basis m j) = basis m j` (`YM/OPE/Orbits/Stars.lean` L77–82, `needle_real`).
- `actor m i := basis m i` (`YM/OPE/Orbits/System.lean` L16).
- `coef m i x v o := (basis m).repr ⟨fresh m x o v, _⟩ i` (`System.lean` L18–19).
- `assemble` (L20): $\sum_{i\in\texttt{channels }m}$ `coef m i x v o • actor m i = fresh m x o v`.
- `packet m x v o := Σ_{j≤m} rise_{j→m} (fresh j x o v)` (L23–24); `filtered_packet` L25; `packet_single` (L34): `packet m (sole 0) (sole v) 0 = rise h v` for $j\le m$.
- `trunc T U R m x o v y w` $=\sum_{j\le m}\sum_{i\in\texttt{channels }j}$ `coef j i x v o` $\cdot$ `whole T (sole o) (sole (actor j i)) y w` (L52–54); `packet_read` L57.
- Symmetries: `rotate_fresh` (`Fresh.lean` L47), `real_fresh` L48, `fresh_transport` L56, `fresh_perm` L57; `coef_smooth` (`System.lean` L39): `coef` is $C^\infty$ in $(x,o)$ at points with `orbitMargin R.port m x o`.
- Review dictionary **[F]** `pkg/checks/OPECheck.lean` L72–81 (`channel_assembly`, `single_field`).

**[A]** Appendix A (`YangMills.Hierarchy.Channel`, `actor`, `coefficient`): $\mathcal F_d=\mathcal F_{d-1}\oplus E_d$, channels index a conjugation-invariant basis of $E_d$; the coefficient is formed from finitely many correlations with additional test insertions, averaged over $O(4)$, symmetrized under conjugation, lower-degree components removed, coordinates taken in the basis.

---

## 5. Phases and the uniform error

**[F]** `YM/OPE/Eye/Views.lean`, `YM/OPE/Orbits/System.lean`, `YM/Phase/Mixture.lean`

- `OS.Selection S` (`Mixture.lean` L127–134): `room : Chamber B timeAxis`, `unselected : Spread room`, `space : unselected.Resolution`, `ensemble : space.X → Table L`, `atPoint`.
- `Viewers U := Option U.α.space.X` (`Views.lean` L25); `spectator U v := v.elim S U.α.ensemble` (L26); `spectate` (L30): `(spectator U v).Hierarchy`; `spectate_respects` L31; `spectate_ready` L35.
- `viewing U x v : U.α.unselected.algebra` (L44): `M U.α.unselected (worded x v) _` if `x` is injective, else `0`; `glance U v : algebra →ₗ ℂ` (L48–51): vacuum expectation for `none`, character $i$ for `some i`.
- `glance_sees` (L53): `glance U i (viewing U x v) = observe (spectator U i) x v` for injective $x$.
- `glance_bound` (L59): $|\texttt{glance}\ U\ v\ f|\le\lVert f\rVert$. `glance_contract` (L67): for $c\ge0$, $\lVert f\rVert\le c\iff\forall i,\ |\texttt{glance}\ U\ i\ f|\le c$ (via `Cards.pressure`, `YM/OPE/Cards/Pressure.lean` L89–92: `hi.abelian`, Gelfand transform, `hi.onto`).
- `algebraError U R x o v y w m` (`System.lean` L61–63) $=$ `viewing U (beside x y) (…)` $-\sum_{j\le m}$ `viewing U (beside (sole o) y) (names (fresh j x o v), names w)`.
- `formula U R x o v y w m r := whole (spectator U r) x v y w − trunc (spectator U r) U R m x o v y w` (L73); `formula_seen` (L74): `glance U r (algebraError …) = formula …` when `beside x y`, `beside (sole o) y` injective.

**[D]** (`YM/OPE/Orbits/Separated.lean` L27–35, L46–49, L71–85; `YM/OPE/Orbits/Gain.lean` L57; `YM/OPE/Exchange/Arrangement.lean` L45) [corrected by pointer check]: (a) `balance_rate` (`Gain.lean` L57) holds for every viewer path $z:L\to$`Viewers U`; (b) `algebra_rate` (`Separated.lean` L30–35) turns (a) into a norm rate for `algebraError` by `universalize` (`Arrangement.lean` L45: $\forall f:K\to V,\ \forall^{\mathrm{ev}}_i\,p_i(f_i)\Rightarrow\forall^{\mathrm{ev}}_i\forall v,\ p_i(v)$), `see_algebra` (`System.lean` L65–66) and `glance_contract` (direction $\Leftarrow$); (c) `quantitative_separated` (`Separated.lean` L85) passes from the norm bound to every viewer $s$ by `glance_contract` (direction $\Rightarrow$) and `formula_seen`. The norm bound on `algebraError` is thus not obtained independently of the viewers; it is the supremum over all viewers of the scalar bounds (a).

---

## 6. Estimates behind (C), (R)

### 6.1 Rate calculus **[F]** `YM/OPE/Rate.lean` L23–24, `YM/OPE/Shape.lean` L18–21, `YM/OPE/Schemes/Travel.lean` L15

- `RateLE l T f a` $:\iff\forall r>a,\ \forall^{\mathrm{ev}}_{i\in l}\ \lVert f_i\rVert\le e^{rT_i}$.
- `Kept φ T a x` $:\iff\forall b>a,\ \forall^{\mathrm{ev}}_i$ `Apart (exp(−b T i)) (x i)`; `Intervals φ T a x y` likewise for cross distances; `enveloped φ T a X o := RateLE φ T (X − o) (−a)`.
- `Height S l T m c` (`YM/OPE/Height.lean` L18–20): $m_i\to\infty$ and `S.scale (m i) / T i → c`, `S.scale m = log (S.a m)⁻¹` (`YM/Lattice/Scale.lean` L115).

### 6.2 From rooms to rates and back **[F]** `YM/OPE/Exchange/Regime.lean`

- `room_regime` (L38): $r_i\to0^+$, `WithinRoom (r i) M η (X i) (O i)` eventually, $T=-\log r$ $\Rightarrow$ `enveloped φ T 1 X O ∧ Kept φ T 1 X`.
- `free_clear` (L44): `ClearOf (O i) (Y i) c` eventually, $c>0$ $\Rightarrow$ `Kept φ T 0 Y ∧ Intervals φ T 0 (sole∘O) Y`.
- `refine_geometry` (L17–22): $\forall^{\mathrm{ev}}_i\forall x\,(P_i x\to Q_i x)$ follows if for every selection $f$ and every sub-filter $\psi$ on which $P_i(f_i)$ holds there is a further sub-filter with $Q_i(f_i)$. Used in `coefficient_separated`, `quantitative_separated` (`YM/OPE/Orbits/Separated.lean` L64–85).

### 6.3 Reader-level rates **[F]** (hypotheses: `Services C F S`, $A_i\to\infty$, `enveloped φ A a x o`, `Kept φ A a x`, $0<a$; for remainders also `Intervals φ A b (sole∘o) y`, `Kept φ A c y`, $0\le b\le c$, $b<a$)

| statement | rate | pointer |
|---|---|---|
| `coefficient_rate`: `R.coef m j (x i) v (o i)` | $(w(d)-m)\,a$ | `YM/OPE/Orbits/Separated.lean` L17 |
| `fresh_price`: `R.fresh m (x i) (o i) v` | $(w(d)-m)\,a$ | `YM/OPE/Orbits/Gain.lean` L21 |
| `fresh_bridge`: `R.fresh n … − R.cutTest n H (shadowOld R.port H …)` | $(w(d)-H-1)\,a$ | `YM/OPE/Orbits/Fee.lean` L45 |
| `balance_rate`: `balance U (spectator U (z i)) R m …` | $w(d)a-(m+1)(a-b)+w(e)c$ | `YM/OPE/Orbits/Gain.lean` L57 |
| `all_rate`: `formula … D (t i)` | $w(d)a-(D+1)(a-b)+w(e)c$ | `Separated.lean` L27 |
| `algebra_rate`: `algebraError … m` | $w(d)a-(m+1)(a-b)+w(e)c$ | `Separated.lean` L30 |

Specialization $a=1,b=c=0$, $T=-\log r$ gives (C),(R): `channel_prelim` L43, `exterior_prelim` L46, `coefficient_separated` L64, `quantitative_separated` L71.

**[D]** proof structure (`YM/OPE/Orbits/Gain.lean` L21–30, L36–41, L53, L57–72; `YM/OPE/Orbits/Fee.lean` L30–52; `YM/OPE/Orbits/Rent.lean` L33–39; `YM/OPE/Orbits/Receipts.lean` L62, L66):
- `fresh_price`: $\texttt{fresh}_m=\bigl(\texttt{fresh}_m-\texttt{cutTest}_{m,m}(\texttt{shadowOld}_m)\bigr)+\sum_{j\in\texttt{bands }m}\texttt{ope}_j\cdot\texttt{cutTest}_{m,m}(\texttt{loaded}_{j,m})$; first term by `fresh_bridge` (at $H=m$); terms with $j.1<m$ vanish (`cut_rise`, `kills_lower`); terms with $j.1=m$ by `available_cost`.
- `fresh_bridge` (`Fee.lean` L45) ← `bridge_averaged` (L38) ← `bridge_abstract` (L30; rate under the Haar integral via `price_integral`) applied to `fit_old`, `fit_tint` (`Receipts.lean` L62, L66: rate $(w(d)-m-1)a$ for `spinning … v − spinning … (sole (shadowOld …))`, for every path $k:L\to$`Ortho`).
- `balance U T R m x o v y w := whole T x v y w − Σ_{j≤m} upon T j o y w (R.fresh j x o v)` (`Gain.lean` L53). `balance_rate`: `balance` $=$ `discrepancy(shadowOld_m)` $+\sum_{j\le m}$ `upon_j (cutTest j m (shadowOld_m) − fresh_j)` (uses `Reader.reconstruct`, `DiffPlan.arrival`); first term by `discrepancy_rate_old` (`Rent.lean` L33–39) $=$ `arrangement_cost` $+$ `glance_bound` $+$ `glance_terms`; second by `fresh_bridge` and `upon_field_cost` (L41; from `upon_cost` L36 ← `viewer_cost`).

### 6.4 Prescription-level rates **[F]** `YM/OPE/Exchange/Arrangement.lean`, `YM/OPE/Schemes/Travel.lean`, `YM/OPE/Schemes/Corridor.lean`

- `available_cost` (`Arrangement.lean` L65) = `group_coeff` (`Travel.lean` L24) = `common_rate` (`Corridor.lean` L37) after translation: `RateLE φ T (P.ope i (X i') p (O i'))` $\bigl((\sigma(p)-i.1)\,s\bigr)$, $\sigma(p)=\sum$ degrees (`YM/OPE/Eye/Fast.lean` L20). Hypotheses [added by pointer check, `Arrangement.lean` L62–64]: $T\to\infty$ along $\varphi$, `φ.NeBot`, `Services C F S`, `P.Coherent` ($P$ any prescription on `U.sector.derivatives`), `enveloped φ T s X O`, `Kept φ T s X`, $0<s$; the same hypotheses are in force for `arrangement_cost`.
- `groundError U P n x p o y q` (`Arrangement.lean` L26–27) $=$ `viewing U (beside x y) (beside p q)` $-\sum_{i\in\texttt{bands }n}$ `P.ope i x p o • viewing U (beside (sole o) y) (beside (sole (P.letter i)) q)`.
- `arrangement_cost` (L68): `RateLE φ T (groundError U P n (X i) p (O i) (Y i) q)` $\bigl(\sigma(p)s-(n+1)(s-u)+\sigma(q)v\bigr)$ under `Kept φ T v Y`, `Intervals φ T u (sole∘O) Y`, $0\le u\le v$, $u<s$; from `group_remainder` (`Travel.lean` L31) = `early_rate` (`Corridor.lean` L68) for each viewer, lifted by `ground_cost` (`Arrangement.lean` L49–52).
- `Tested` (L35–37), `SingleSubpower` (`YM/OPE/Single.lean` L40–51), `small_coeff`, `small_horizon` (`YM/OPE/Exchange/Small.lean` L38, L41): room form for any coherent `P`.
- Passage to arbitrary positions. `Corridor φ T a x` := `Kept φ T a x` $\wedge$ `extentWithin φ T x a` (`YM/OPE/Interpolate/Corridor.lean` L23–25). `interpolated` (same file L34–47), for $h:L\to(I\to$`R.Token`$)\to(I\to E_4)\to\mathbb C$, `Height S φ T r b`, $a<b$: hypotheses `rough` (rate $a\,\sigma(p)+c$ on every corridor, L30), `grid` (rate $b\,\sigma(p)+d$ on `Screen`ed grid points of level `r i` in a corridor, L31), `history` (on corridors `h i p` is differentiable at `y i` and `fderiv ℝ (h i p) (y i) (kindle j c) = h i (touched p j c P) (y i)`, L32; `sigma (touched p i a P) = sigma p + 1`, `YM/OPE/Interpolate/Chart.lean` L17) $\Rightarrow$ rate $b\,\sigma(p)+d$ on every corridor. Proof (`YM/OPE/Interpolate/Corridor.lean` L35–47): choose $n$ with $c-d\le(b-a)n$; induction on $k$ over the claim for all $f$ with $n\le\sigma(f)+k$; step via `cloud_jump`, `leap_cost`.
- Instances in `YM/OPE/Schemes/Corridor.lean`: `commonC` (L28–33) with `coefficient_rough` (L22–25, from `viewer_alt`), `grid_coeff`, `cadence_coeff`; `commonT` (L55–64) with `raw` (L49–52, from `viewer_alt`/`viewer_cost`), `grid_remainder`, `cadence_total`; `common_rate` (L37–41) and `early_rate` (L68–74) follow by choosing heights with `found hT C.path.levels.fits.mesh` (L41, L74). The derivative inputs `cadence_coeff`, `cadence_total` are in `YM/OPE/Interpolate/Education.lean` L42, L50.

### 6.5 Grid-level decomposition **[F]/[D]** `YM/OPE/Schemes/Ladder.lean`

Scales: `Height k b`, `Height m a`, `Height j d`, $0<b<a<x<d$; cluster $w'_i=$ `C.S.gridPoint (j i) ∘ X i` with `extentWithin … x`, `Kept … x`, `Screen` (coordinatewise distinct, `YM/OPE/Eye/Fleeting.lean` L17). `tax g a d := σ(g) d + 4|I|(d−a)` (L27).

- `grid_coeff` (L34): `RateLE (R.ope w (w' i) g 0)` $(\texttt{tax}\ g\ a\ d-w.1\,a)$.
- `grid_remainder` (L53): with spectators `Intervals φ T c (centerless) Y`, `Kept φ T u Y`, $0\le c\le u$, $c<b$: `RateLE (observe … − R.truncated (spectator U (s i)) N (w' i) g 0 (Y i) r)` $(\texttt{tax}\ g\ a\ d-(N+1)(a-c)+\sigma(r)u)$.

**[D]** proof structure of `grid_remainder` (L53–73): choose $q$ with $(N+1)a\le(q+\tfrac1{16})(a-b)$, $q\ge N$ (`far` L24); obtain a merged label $Q_i\in$`C.label q` from `for_plot`; split
$$\text{raw}-\text{trunc}_N=\underbrace{\bigl(\text{raw}-\langle Q_i(0)\cdots\rangle\bigr)}_{(\mathrm{i})}+\underbrace{\sum_{N<w.1\le q}\mathrm{test}_w(Q_i)\,\langle\mathrm{letter}_w\cdots\rangle}_{(\mathrm{ii})}+\underbrace{\sum_{w.1\le N}\bigl(\mathrm{test}_w(Q_i)-\mathrm{ope}_w\bigr)\,\langle\mathrm{letter}_w\cdots\rangle}_{(\mathrm{iii})},$$
(i) by `see_cost` (L59); (ii) by `at_grade` and `cloudRead` (L60, L65–68); (iii) by `det_cost` and `cloudRead` (L61–64); the identity using `Prescription.sumAll` (L71).

### 6.6 Merge certificate **[F]** `YM/OPE/Eye/Remit.lean`, `YM/OPE/Eye/Extract.lean`, `YM/OPE/Prices/Circuit.lean`, `YM/OPE/Sweep/Camp.lean`

- `PriceAt C g o n d s J m j` (`Circuit.lean` L52–59) [quantifiers completed by pointer check: field `quote (N p : ℕ) (hn : j<N) (hm : J ≤ N)` is for all $N$ and all $p$; further fields `live : J ≤ m`, `step : C.ref n ≤ m`, `goes : m+1 ≤ j`]: for all $N,p$ with $N>j$, $N\ge J$, sites `r : I → Site (C.side j p)` with `∀ i, loops C j p (r i) (m+1) = 0` and `Edition.Spaced (C.path.levels.budget j).B r`, and `Interior` hypotheses on the factors: $\exists z\in$`C.label n` with `quota C n m N p z ≤ g`, `Interior` in the centered chamber of the level-$J$ tiling, and
  `(center …).rootTest (C.beta N p) ((∏ i, C.O N p (s i) (embed (r i))) − C.O N p z 0) ≤ o`.
- `funding` (L64–66) [hypotheses added by pointer check: `i₀ : I`, `G.Simple`, `L : Package C W r D` (L16, L39), `C.Makes` (L51, L63), `Height C.S l T k b`, `Height C.S l T m a`, `Height C.S l T j c`, $T\to\infty$ along $l$, $b<a$, $a<c$, $\forall^{\mathrm{ev}}_i$ `Push.GridApprox.room C.path.levels (k i) (m i) (lensScope C t)`; additional conclusion $\forall^{\mathrm{ev}}_i\ 0<o_i$]: $\exists g,o$ with `RateIs g` $(Z'-t\,a)$, `RateLE o` $-\bigl((t+\tfrac1{16})(a-b)-Z'\bigr)$, $Z'=(\sum d)\,c+4|I|(c-a)$, eventually `PriceAt C (g i) (o i) t d s (k i) (m i) (j i)`. Proof term ends in `joins C N (m i) p t (k i) …` (L86).
- `MergeProof.Ribbons.ManyCopies.joins` (`Camp.lean` L54–62): hypotheses `C.Makes`, `Scrim C W u ψ φ δ ζ r D`, `Created C`, `SwornClusterCuts …`, `Stock.Tabs`, numerical inequalities; conclusion $\exists z$: `quota … z ≤ 2e ∧ Interior … ∧ rootTest (C.beta N p) (∏ f − C.O N p z 0) ≤ 2·(stakes C J k / b)`.
- `Plot C k m k' x` (`Remit.lean` L27–31), `Survival F k m k' A c v x d q` (L42–44): a sub-filter $u\le$`F.fuse`, labels $f\to q$, `Remains` (cutoff `PaidAt` of product minus $C.O(f)$ with price $A$) and `quota ≤ c` eventually. `price_plot` (L47): `PriceAt` $\wedge$ `Plot` $\Rightarrow\exists q$, `Survival`.
- `for_plot` (`Extract.lean` L25–27): $\exists A,p,Q$: `RateIs p` $(Z'-t\,c)$, `RateLE A` $(Z'-(t+\tfrac1{16})(c-b))$, eventually `Survival`.

**[D]** (module docstrings; paraphrase): the lattice-level inputs of `joins` are n-ary versions of the pair-merge argument of `YM/MergeProof`. `YM/OPE/Replicas/Aeolus.lean` L5–8, `Thunder.lean` L5–8: ports of `YM/MergeProof/North/{Aeolus,Thunder}.lean` to many slots per cell, proofs stated to be shared with the pair case. `YM/OPE/Replicas/ManyBudgets.lean` L5–8: strengthening of `YM/MergeProof/North/Siroco.lean` keeping the induction facts for n-ary use. `YM/OPE/Grouping/Billow.lean` L6–9, `Birth.lean` L7–12: generalizations of `YM/MergeProof/North/Billow.lean` and of `grafted` (`North/Anise`) to simultaneous grouping. `YM/OPE/Columns/Accounts.lean` L5–8: strengthening of `YM/MergeProof/Largo.lean`. `YM/OPE/Sweep/Induct.lean` L4–10: the product discrepancy is priced with one subpower penalty for any fixed arity, with no dependence on the number of tiling cells. `YM/OPE/Rough/Supply.lean` L7–10: adapted from `YM/MergeProof/Noel.lean`, same RG construction, adds `RoughFactory` and the many-arity port.

### 6.7 Transfer of cutoff prices to the continuum algebra norm **[F]**

- `Cards.PaidAt S N p k β A F` (`YM/OPE/Cards/Literal.lean` L28–31): $k\le N$, `Interior ((center S p live 0).chamber 0) F`, `(center S p live 0).rootTest β F ≤ A`.
- `Tiling.rootTest β F := ‖moment β (∏_{i∈Cell} T.copy i F)‖^{1/|Cell|}` (`YM/Cells/Tiling.lean` L226–227); `copy v F U` = `F (pull (T.omega v) (T.translateBy v) U)`, conjugated by `star` if `T.hand v` (L220–225).
- `Cells.Seam G n β` (`YM/Cells/Certificate.lean` L14–19):
  ```lean
  structure Seam : Prop where
    positive : ∀ C : Cut n, Positive G β C
    inequality (T : Tiling n) (F : T.Cell → Config G n → ℂ) (h : ∀ i, Interior (T.chamber 0) (F i)) :
      ‖moment β (fun x => ∏ i, T.copy i (F i) x)‖ ≤ ∏ i, T.rootTest β (F i)
    semi (T : Tiling n) (F F' : Config G n → ℂ) (H : Interior (T.chamber 0) F) (h : Interior (T.chamber 0) F') :
      T.rootTest β (F+F') ≤ T.rootTest β F + T.rootTest β F'
  ```
  `laws (h : 0 ≤ β) : Seam G n β` (L21–24) from `Slice.reflected_positive`; `seamless` (`YM/Cells/Packing.lean` L81–84).
- `Cards.deck C e m t Z N p` (`YM/OPE/Cards/Mix.lean` L55): `moment (C.beta N p)` of $2m$ translated copies of $Z$, alternately conjugated. `Cards.mixed` (L57–60) [corrected by pointer check; full hypothesis list]: `C.Makes`; $\mathcal F\le$`φ.fuse`; `Gap C.S k x (2*C.S.a b)`, `Gap C.S k y (2*C.S.a l)`, `GapTo C.S k x y (2*C.S.a b)` (`Mix.lean` L18–19: strict lower bounds on distances of the grid points `S.gridPoint k (x i)`); `Hall C.S b l Q f n |ι| |κ|` (L45–51); $\forall j,\ \forall^{\mathrm{ev}}_{i\in\mathcal F}$ `PaidAt C.S i.1 i.2 Q (C.beta i.1 i.2) (B j) (g j i.1 i.2)`; $\forall j,\ \forall^{\mathrm{ev}}_{i\in\mathcal F}$ `PaidAt C.S i.1 i.2 n (C.beta i.1 i.2) (D j) (u j i.1 i.2)`; $\forall^{\mathrm{ev}}_{i\in\mathcal F}$ `Z i.1 i.2 = register C k x g i.1 i.2 * register C k y u i.1 i.2`. Conclusion: $\forall^{\mathrm{ev}}t\to\infty\ (t\in\mathbb N),\ \forall^{\mathrm{ev}}_{i\in\mathcal F}$: $|\texttt{deck}\ C\ e\ m\ t\ Z\ i.1\ i.2|\le\bigl(\prod B\prod D\bigr)^{2m}$ ($m$ arbitrary, fixed before $t$).
- `Cards.carrying` (`YM/OPE/Cards/Pressure.lean` L98–104) [corrected by pointer check; hypotheses `hr`, `[𝓕.NeBot]`, `hY` and the order of the two eventualities restored]: `Y' : Seed C φ S`, `Theme V A`, `Steady V`, `Org.Phase.reflects V A` (L94), $\mathcal F\le$`φ.fuse` (L58, included L95), `[𝓕.NeBot]`, `R.Out`, $c\ge0$, `travel E Y 𝓕` (L57: $\forall i,j$, `Y i j` $\to$ `E.point i j` along $\mathcal F$), and $\forall m\in\mathbb N,\ \forall^{\mathrm{ev}}t\to\infty,\ \forall^{\mathrm{ev}}_{i\in\mathcal F}$: $|\texttt{deck}\ C\ e\ m\ t\ (\texttt{editorial}\ E\ Y)\ i.1\ i.2|\le c^{2m}$ $\Rightarrow\lVert E.\mathrm{cluster}\ A\rVert\le c$. Uses `B17` (`YM/Bid/Fetch.lean` L66–68): $\lim_t E.\mathrm{wanted}\ p\ t\ n\ S=\langle\Omega,((a^*a)^n)\Omega\rangle$, $a=E.\mathrm{cluster}\ A$. Proof (`YM/OPE/Cards/Pressure.lean` L101–104): `pressure` (L89–92) reduces the norm to characters; `Extraction.Retain.bit` (`YM/Phase/Detect.lean` L21–23: `R.Out`, $t\ge0$, `Tall P x t` $:=\forall n,\ \mathrm{Re}\langle\Omega,(x^*x)^n\Omega\rangle\le t^{2n}$ $\Rightarrow$ $|\texttt{character}_i(x)|\le t$ for all $i$) reduces to vacuum moments; `B17.answer` and `deck_limit` (L75–78), applied with `Y'.cutoff`, `Y'.generic` (L103), reduce to the cutoff `deck` bounds.
- `TileDoc.global` (`YM/OPE/Eye/Fleeting.lean` L74–83): $\lVert g\rVert\le\prod B\prod D$ from `carrying` + `mixed`, with `reflective U hG` (`Views.lean` L23), `U.phase.phase.decomposition`, `U.phase.phase.still`.
- `civic` (`YM/OPE/Eye/Civic.lean` L33–34): `Prepared v F q B`, `Prepared w F n D`, `Hall`, `Apart` conditions $\Rightarrow\lVert$`viewing U (beside X Z) (beside v w)`$\rVert\le\prod B\prod D$.
- `viewing_admits` (L64–67): `Remains v 𝓕 k q t x P A`, `P → a`, `Prepared w F n D` $\Rightarrow\lVert$`viewing U (beside (T'∘x) Z) (beside v w) − viewing U (beside 0 Z) (beside ⟨t,a⟩ w)`$\rVert\le A\prod D$.
- `see_cost` (`YM/OPE/Eye/Extract.lean` L64): `RateLE (observe (spectator U (v i)) (cluster, Y) − observe (spectator U (v i)) (merged label at 0, Y))` $(\delta+\sigma(y)e)$ for all viewers.

### 6.8 Raw power bound and graded bounds **[F]**

- `CellHyp.centered` (`YM/Cells/Packing.lean` L75–79): $\forall d,\varepsilon>0,R>0$ $\exists m_0\ge$`C.ref d`, $A\ge0$, $\forall m\ge m_0,\forall\eta>0$, late in the extraction: $\forall\lVert v\rVert\le R,\forall x$: `Interior` and `rootTest (C.beta N p) (C.O N p v x) ≤ A·(C.S.a m)^{−d−ε} + η`.
- `admitted` (`YM/OPE/Eye/Fast.lean` L22): from `U.room.copies.centered`, prices $\mu$ with `RateIs (∏ μ)` $((\sigma(x)+\delta|I|)a)$ and `Prepared x F (k i) (μ i)` eventually.
- `viewer_cost` (L55): `Kept φ T a X`, `Kept φ T b Y`, `Intervals φ T a X Y`, $0\le a\le b$ $\Rightarrow$ `RateLE (observe (spectator U (s i)) (beside (X i) (Y i)) (beside x y))` $(\sigma(x)a+\sigma(y)b)$; `viewer_alt` L58; room form `raw_price` (`YM/OPE/Orbits/Profile.lean` L21): $|S^s|\le r^{-w(d)-\varepsilon}$.
- `whole_grade` (`YM/OPE/Schemes/Read.lean` L29): `RateLE P (b + q·x)` for the merged label, via `Columns.whole_origin Base'` (`YM/OPE/Columns/SectorCost.lean` L67–68: $\lVert x\rVert\le$ `juice` $\cdot(a_{\mathrm{ref}\,d}/a_k)^d\cdot$ `quota`).
- `at_grade` (`Read.lean` L37): for $u.1\le q$: `RateLE (R.test u q (S.project q (P i)))` $(b+(q-u.1)\,x)$, via `Columns.limit_cap` (`SectorCost.lean` L46–49: $\exists y$ with `S.project d y ∈ range (X.rise _)`, $\lVert x-y\rVert\le$ `fare C k d e` $\cdot z$; `fare` L26–27 $\propto(a_{\mathrm{ref}\,d}/a_k)^{d-(e+1)}$) and `Prescription.highVan`.
- `det_cost` (`Read.lean` L68–70): `RateLE (R.ope u (w' i) g 0 − R.test u q (S.project q (P i))) c` from `see_cost` on each probe of `R.sheet u`.

### 6.9 Interface hypotheses used **[F]**

- `Services C F S` (`YM/OPE/Exchange/Arrangement.lean` L56–60): `schedule : Org.Grill C F`; `simpleGate : G.Simple`; `purchase : ∃ W r D, Package C W r D`; `along : ∃ M V E H, Base C F M V E S H`.
- `Org.Grill` (`YM/Org/Input.lean` L121–123): for all $d,m$ $\exists k\ge m$ with grid coverings `Grid.Covering.Works`.
- `Package` (`YM/OPE/Replicas/Budget.lean` L13–16) extends `TableTickets` (`YM/OPE/Rough/Factory.lean` L18–27: `system : Scrim …`, `accounting : Velour …`, `columns : FramedColumns`, `reissue : Fridge`, `halos : HaloGate`, `path : Mix.paidL`, `literal : Ribbons.Created`, `tabs : Stock.Tabs`) with `productCuts : VelourArity` (`YM/OPE/Replicas/Pass.lean` L35–37: `mother : ∃ χ, ∀ d, SwornClusterCuts …`; `costs i : (supportExponent+1/2)·peepers c i ≤ √(hatBeta (i+1))`).
- `Next.Extract.Base` (`YM/Next/EXTRACTION/Base.lean` L42–51): `family : C.Makes`, `center`, `carries`, `arrives`, `pinned`, `clean`, `cap : Bid.OneCap T`, `kernel : T.Hierarchy`.
- From `Spec.Final` (`YM/Spec/Closed.lean` L20–26, L64–73): `room : Seed` (`cutoff : C.Makes`, `ordered`, `generic : PointLimits`, `kernel : S.Hierarchy`, `copies : CellHyp C f`, `corrected`), `phase.transport : Locals`, `phase.phase : Selection.Certificate` (`Mixture.lean` L136–141: `still`, `decomposition : Out`, `chosen`, `states`).

### 6.10 Content of the interface structures **[F]** (statement level)

- `Family G` (`YM/Source/Construction.lean` L24–30): `path : History G`, `params : Hol G`, `labels : Frames G`, `localSection d : SectionData (labels.level d)`, `ref : ℕ → ℕ`, `factory d N p : TransferData (labels.level d) path N p`. `C.beta N p := C.path.β N p N` (L38); `C.omega N p F := moment (C.beta N p) F` (L40); `C.O N p v := (C.factory d N p).cylinder (C.localSection d) v` (L42).
- `Family.Makes` (L44–62): `wilson : C.path.Selected`; `sections d : (C.localSection d).Sound C.params`; `stages d`: $d+3\le J(\mathrm{ref}\,d)$ and $\forall m\ge\mathrm{ref}\,d$: $d+1\le$ `(params m).order`, $d\le$ `(params m).power`; `places`: for $\mathrm{ref}\,d\le N$ and stencil points $x$: $20(|x_i|+1)\le$ `(C.side N p).val`; `priced`: `Regular` and `supBounds` of the section footprint with bound `columns · threshold^(grade)`; `calibrated`: for $\mathrm{ref}\,d\le N$, `(C.factory d N p).Based C.params (C.localSection d) (C.ref d)`.
- `Interior K F` (`YM/Cells/Cut.lean` L109–113): `gauge : GaugeInvariant F`, `borel : Measurable F`, `localSites : LocalOn K F`, `cost : ∃ c, ∀ U, ‖F U‖ ≤ c`. `Positive G β C` (L116–117): $\forall F$, `Interior C.sector F` $\Rightarrow0\le$ `moment β (fun U => F U * star (F (C.pullC G U)))`.
- `Scrim C W u ψ φ δ ζ r D` (`YM/MergeProof/Biscuit.lean` L29–34): `costs : Geyser C W u ψ φ δ ζ r D`; `back i : 1 ≤ r i`; `grows d i : C.ref d ≤ i → 0 < ζ d i`; `jump d i : C.ref d ≤ i → φ i * (block i)^(d+1) * ζ d i ≤ ζ d (i+1)`; `listens d N p i : C.ref d ≤ i → ∀ hm : i < N, ∃ η, Tones (C.localSection d) C.path N p C.params (ψ i) i η (D N p i hm)`. In `TableTickets.system` the arguments are `(far Q) (waybill Q) (near Q) (renal Q) (fly Q)`, `Q = C.path.levels` (`YM/OPE/Rough/Factory.lean` L20).
- `SwornClusterCuts C i₀ D χ η X` (`YM/OPE/Replicas/ManyBudgets.lean` L42–48), all clauses for $i\ge i_0$: `city : ∃ σ, ManyCopies.Thor C.path δ r μ σ χ i₀`; `crisp : χ j ≤ 1`; `funs : 0 < η i ∧ η i ≤ 1`; `bars`: $(2B_i+1)^4\cdot\texttt{scurry}_i\le\tfrac12$ and $e^{\texttt{scurry}_i}-1\le1$ ($B_i$ = `(budget i).B`); `dollars : 1 ≤ X i`; `brings`: $\forall N,p$, $i<N$: `MergeProof.Float.Runs (μ N p i _) (clock.op i p) (6 * block i)` $\wedge$ `Throws C.path N p i (μ N p i _) (hol G) (localSection G D) (X i)`.
- `Created C` (`YM/MergeProof/North/Cabana.lean` L39–40): $\exists H,t,S$: `C = Family.mk H (hol G) (Labels.frames G) (localSection G) t S`.
- `Velour S δ r D` (`YM/MergeProof/North/Bonus.lean` L34–36): `mother : ∃ χ, ∀ d, Wares S (S.ref d) d χ δ (bling S.path.levels)`; `costs i : (supportExponent_i + 1/2) * peepers c i ≤ √(hatBeta (i+1))`. `bling T m := exp (√(T.clock.hatBeta (m+1)))` (L33).
- `Fridge C u ζ` (`YM/MergeProof/Portions.lean` L16–21): `full`, `candle : 0 < u i`, `path`, `smoke`, `shifts`. `Mix.paidL C` := $\forall i$: `(order_i)! ≤ columns_i` (`YM/Bid/Fuels.lean` L94). `Stock.Tabs a` (`YM/Overlay/Prior.lean` L15–18): `grows : coverSize(i+1)² ≤ 2·coverSize(i)²`; `cheap : ∀ ε > 0, ∀ᶠ i, (block_i · coverSize_i²)^4 · Vac.fiat G (params (i+1)) (hatBeta (i+1)) ≤ ε · scale (i+1)`.
- `Org.Grill C F` (`YM/Org/Input.lean` L121–123): $\forall d,m\ \exists k\ge m$: for every word $v$ with degrees $\le d$ and `Grid.plain v`, and every $x$ with `Order.grid C k x ∈ generic n`: $\exists P$ : `Grid.Covering k v x`, `Grid.Covering.Works k v x P F`.
- `PointLimits` (`YM/Extraction/Limits.lean` L57–68): $\exists P:\mathbb N\to$`Table C.book` with `Meshes` (L57–62: continuity of `(P p).read · v` on `Cyclic C.S p n`; on compacts of grid points $\lVert$`C.numeric (f.mesh i) p v` $-$ `(P p).read`$\rVert<\varepsilon$ eventually) and `VolumePoints` (L64–66: on compacts $K\subset$`generic n`: $\lVert$`(P (f.per i)).read x v − S.read x v`$\rVert<\varepsilon$ eventually, uniformly on $K$).
- `Services` is obtained on the delivered witness from `R.extractible17 h he.toPackage (f.refine g)` with `he := H.logPackage W h` (`YM/R2I/Campaign/Accepted.lean` L152, L157); `OPE.Facilities` extends `Services` (`YM/OPE/ElementaryLog.lean` L12).

---

## 7. Contact extension

### 7.1 Public statement **[F]** `ContactSpec.lean` L12–14, `ContactBridge.lean` L14–17

```lean
def Contacts : Prop := ∀ (s : Option T.Character) (n : ℕ) (v : Fin n → T.Tag),
  ∃ D : _root_.TestFunction (⊤ : Opens (Points n)) ℂ ⊤ →L[ℂ] ℂ, ∀ f : _root_.TestFunction (⊤ : Opens (Points n)) ℂ ⊤,
    tsupport f ⊆ WilsonFamily.separated n → D f = ∫ x, f x * T.correlation s v x
```
$\forall s,n,v\ \exists D\in\mathcal D'((E_4)^n)$ (continuous on $C_c^\infty$), $\forall f$ with $\mathrm{supp} f\subset\mathrm{conf}_n$: $D(f)=\int f(x)\,S^s_v(x)\,dx$.

`contactDistribution F M (hM : MultipleLight F M) s k v` proves this for `S.useAt (spectator F s)`; `Construction.lean` L22, L38: `(hierarchy F Q).Contacts` in `YangMills.constructed`. Not part of `JointExistence` (`ChallengeSpec.lean` L186–188; `Solution.lean` L4–10).

### 7.2 Devices and field basis identity **[F]**

- `Contacts.Devices P` (`YM/Contacts/Tomography.lean` L17–26): `basis : OPE.Prescription P`, `coherent`, `rotation`, `hierarchy : S.Hierarchy`, `incl`, `orientation`, `laws`, `turns : rotation.Oriented S`, `tests d : Detector S d`.
- `Detector S h` (`YM/MultipleContact/Detector.lean` L23–26): finite `probes ⊂ Exterior L`, `decode`, `fixes x : decode (response on probes of x) = x`; `detector_exists` L28; `detector_clearance` L64; `aperture d` (`Tomography.lean` L93), `clearance d = min_{n≤d} aperture n` (`YM/Contacts/Coherent.lean` L137–145).
- `contacts_on` (`YM/Nonperturbative/Continuum.lean` L14–24): `M := ⟨Q.port,Q.spans,F.sector.turns,F.room.kernel,t.injection,t.rights,t.spots,t.motion, fun d => Classical.choice (detector_exists d S)⟩`; conclusions `M.basis = Q.port ∧ MultipleLight F M ∧ Nonempty (SystemBasis M) ∧ Nonempty (Thresholds M)`. Clause `M.basis = Q.port` in `Construction.lean` L29.

### 7.3 Expression algebra **[F]** `YM/Contacts/Expressions.lean`, `YM/MultipleContact/Multi/Script.lean`

- `Grammar A := AddMonoidAlgebra ℂ (Multiset A)` (`Script.lean` L12); `Expression P := Grammar (E4 × OPE.Mode P)` (`Expressions.lean` L95).
- `insertField D x d v := Σ_{i∈bands P d} D.test i d v • unitLetter x i` (L112–115); `fieldWord D x v := ∏ i, insertField D (x i) (v i).1 (v i).2` (L140).
- `readExpr D T : Expression P →ₗ ℂ` (L159): replace each letter $(x,i)$ by $(x,D.\mathrm{letter}\ i)$ and evaluate `totalObserve T` (L63: `observe` if positions injective, else $0$) on each monomial.
- `read_fields` (L187–188): `readExpr D T (fieldWord D x.ofLp p) = if x ∈ conf n then S.useAt T x p else 0` (hypotheses `D.Coherent`, `T.Symmetric`, `T.respects S`, `P.Inclusions T`).

### 7.4 Grade projections at a center **[F]** `YM/Contacts/Coherent.lean`

- Detector projection **[F]** `YM/Contacts/Tomography.lean`: `probeWord e b := tokenWord D (bearing e) (if b then L.conjugate ∘ e.letter else e.letter)` (L72); `aperture d` (L93), `aperture_clears` (L98–100): $2\,\texttt{aperture}_d\le\lVert k\cdot\texttt{bearing}\ e\ i\rVert$ for every probe $e$ of `M.tests d`, $k\in$`Ortho`. With $O_d=\bar B(0,\texttt{aperture}_d)$ (L97):
  - `direct d e := (M.tests d).decode (fun i => readExpr D S (keep (O d) e * M.probeWord i false))` (L110–113); `directs` (L115): `direct d (insertField D 0 d v) = v`.
  - `plain s d := (R.act d s) ∘ (direct d) ∘ (turnExpr D R s⁻¹)` (L119–120); `complexMean d e := ∫ s, M.plain s d e ∂averageO` (L169–172), `averageO` = normalized Haar measure on `Ortho` (L47–50); `plain_integrable` L163.
  - `base d e := (1/2) • (complexMean d e + S.conj ρ d (complexMean d (realExpr D ρ e)))` (L188–191); `base_id` (L194): `base d (insertField D 0 d v) = v`; `base_real` L196; `base_spin` L198; `base_survey` (L201–203): for $e$ supported in $O_d$, `base d e` $=\tfrac12\bigl(\int R.\mathrm{act}_s\,\mathrm{decode}(\texttt{survey}\ s\ i\ \mathrm{false}\ e)\,ds+\overline{\int R.\mathrm{act}_s\,\mathrm{decode}(\overline{\texttt{survey}\ s\ i\ \mathrm{true}\ e})\,ds}\bigr)$, `survey s i b e := readExpr D S (e * turnExpr D R s (M.probeWord i b))` (L124); `base_continuous` L206–207.
  - All readings in `base` are `readExpr D S` with $S$ the table on which `Devices` lives (docstrings `Tomography.lean` L5, L16; `Coherent.lean` L9–10: the unselected hierarchy is used, and no statement is made about detectors computed separately in a selected phase).

- In `YM/Contacts/Coherent.lean`: `originProjection d : Expression P →ₗ S.Field d` (L28–31), recursion `origin_rule` L32–34 from `M.base` (`Tomography.lean` L188); `origin_id` L35.
- `row x w := (splitting.top w) ∘ (base w) ∘ shiftExpr (−x)` (L84–85); `project x d` (L82); `insertRow x w := insertField D x w ∘ row x w` (L117); `replaceAt x d := insertField D x d ∘ project x d` (L118); `residue x d := id − replaceAt x d` (L119).
- `replace_sum` (L124): $\sum_{w\le d}$ `insertRow x w e = replaceAt x d e`; `residue_low` (L122); `row_diagonal`, `row_other` (L129–134); covariance `row_spin`, `row_real`, `row_moves` (L105–116); continuity on apertures `row_continuous` (L163).

### 7.5 Recursive subtraction **[F]** `YM/Contacts/Normal/*.lean`, `YM/Contacts/Score/*.lean`, `YM/Contacts/Harvest/Yield.lean`

- `SmoothTests E` (`Normal/Subtractions.lean` L19), `Optical E := SmoothTests E →ₗ SmoothTests E` (L27), `Score E A := (E → A) ⊗_ℂ Optical E` (`Score/Tape.lean` L23, `[CommRing A]`), `action x p (f ⊗ s) = (s p)(x) • f x` (L34, L41), `under x f : SmoothTests E →ₗ A` (L52).
- `Group k := Finset (Fin k)`, `centroid g`, `Collapsed g x`, `plane g`, `normalOn P g` (`Normal/Stage.lean` L23–62); `Pieces g := Finpartition g` (`Normal/Pieces.lean` L13).
- Taylor operators in the normal variable $K$ = `normalOn P g`: `piece K i` (order-$i$ Taylor term, L55–61), `window K s` (cutoff `χ(‖·‖²/s²)` of the normal projection, L65; `cutoff` `YM/MultipleContact/Taylor.lean` L18), `jet K m = Σ_{i≤m} piece K i` (L66), `taylor K s m = mask (window K s) ∘ jet K m` (L68), `deviation K s m = id − taylor K s m` (L69).
- `System E A k` (`Score/Formula.lean` L31–34): `deg`, `reader g w : E → A →ₗ A`, `field i : E → A`. `relative g = 4(|g|−1)`, `depth g = degree g + 1 − relative g` (natural-number subtraction) (L39–41).
  ```lean
  def subtractAt (g : Group k) (F : Score E A) := - ∑ w:Fin (S.depth g), reshape (S.reader g w) F * instructionScore E A (taylor (normalOn P g) s ((S.depth g) - 1-w.val))
  def elementary := (g.prod S.field) ⊗ₜ[ℂ] (1:Optical E)
  def cumulant (g : Group k) : Score E A := if g.card < 2 then elementary S g else
      S.subtractAt P s g (receding (replacing g fun f _=> cumulant f) g)
  def punctured (g : Group k) := receding (S.cumulant P s) g
  def full := totalForm (S.cumulant P s) g
  ```
  (L43–53); `parcel p Q = ∏_{part∈Q} p(part)`, `totalForm p g = Σ_{Q : Pieces g} parcel p Q`, `receding` = same sum over $Q\ne\top$ (`Score/Subdivide.lean` L22–33).
- `full_formula` (`Formula.lean` L60): for `g.Nonempty` [hypothesis restored by pointer check], `full g = punctured g + cumulant g`. `full_split` (`Score/InPatch.lean` L45–46), with `treatment`, `maskAt`, `needle` (L20–28): for $|g|>1$, $L=$ `depth g`,
$$\texttt{full}(g)=\bigl(\mathrm{id}-\textstyle\sum_{w<L}\texttt{reader}_{g,w}\bigr)\texttt{punctured}(g)\otimes 1+\sum_{w<L}\texttt{reader}_{g,w}\,\texttt{punctured}(g)\cdot\bigl(1-\chi_s\,T^{(L-1-w)}_{K}\bigr).$$
- `waySystem P M o d c` (`Harvest/Yield.lean` L39–40): `deg := d`, `reader i w x := M.insertRow (centroid i (P x + o)) w`, `field i x := insertField M.basis ((P x + o) i) (d i) (c i)`; `levels d i = Σ_{j∈i} d j + 1 − 4(|i|−1)` (L27).

**[D]** (`Formula.lean` L39–53, `InPatch.lean` L20–46, `Yield.lean` L27–40): at a group $g$ of $|g|$ points with total degree $\Sigma_g$, the degree-$w$ projected component of the punctured product at the centroid is paired with the test function minus its windowed Taylor polynomial of order $\Sigma_g-4(|g|-1)-w$ in the $4(|g|-1)$ normal variables, for $w<L_g:=\Sigma_g+1-4(|g|-1)$; the remainder $(\mathrm{id}-\sum_{w<L_g}\texttt{insertRow}_w)$ of the punctured product (`wind … none`, equal to `M.residue x (L_g−1)` by `turned`, `Yield.lean` L33–34) is paired with the unmodified test. Recursion over sub-partitions by cardinality (`termination_by g.card`, `Formula.lean` L50).

### 7.6 The distribution **[F]** `YM/Contacts/Solstice/*.lean`

- `localImage M P Q o t T p x := action x p (parcel ((waySystem P M o d T).full P t) Q)` (`Suture.lean` L70); `kernel`, `majorKernel P g M t α o s x := (readExpr M.basis (spectator Z α)) ∘ under x (parcel (… .full P s) (root g))` (`Skies.lean` L27, `Venue.lean` L59).
- `Jet n U f r` (`Normal/TestRates.lean` L18–20): $r\ge0$, $\lVert D^if(x)\rVert\le r$ for $i\le n$, $x\in U$. `Dust f c` (`Harvest/Absolute.lean` L20–22): $f$ integrable, $\int\lVert f\rVert\le c$.
- `Charge P U n` (`Venue.lean` L30–31): $\forall$ compact $K\subset U$ $\exists C>0$, $\forall p$ with $\mathrm{supp}\,p\subset K$ and `Jet n univ p m`: `Dust (x ↦ P x p) (C·m)`.
- `Charge.record : 𝓓(U,ℂ) →L[ℂ] X` (L47–48), `recorded` (L50): `R.record p = ∫ x, P x (unpack U p)`; continuity by `MultipleContact.cont_mk` (`YM/MultipleContact/Tests.lean` L24).
- `totalTestOrder d g := (2 + Σ_j d j)·|g|` (`Skies.lean` L48).
- `MultipleLight.distribution` (`Result.lean` L61–63):
  ```lean
  ∀ … {k:ℕ}(P:E→ₗᵢ[ℝ] Points k) g o, plane g ≤ LinearMap.range P.toLinearMap → Collapsed g o →
    ∀ (d:Fin k→ℕ)(t:Cells S d) (α : Viewers Z) (B s:ℝ), B∈ Ioc 0 1 → B ≤ M.clearance (∑ i,d i+0) →
    0<s ∧2*s≤B → Charge (majorKernel P g M t α o s) ⊤ (totalTestOrder d g)
  ```
  proved by `global_charge` (`Venue.lean` L62–63) ← `glues_total` (`Skies.lean` L59; smooth partition of unity over patches `Lights`) ← `clear_integral` (L55) ← `any_power` (`Harvest/Formula.lean` L43) with `Backdrop.hierarchy_cost` (`Solstice/Strict.lean` L119) and `Services`.
- Patches **[F]** `YM/Contacts/Solstice/Lanterns.lean`: `Lights P g o s B` (L27–33): `region : Set E`, `groups : Pieces g`, `clear : EmptyBank P groups s o region B`, `gap`, `positive : 0 < gap`, `lit : Sober clear.route gap`. `illuminate` (L54–63): for $B\in(0,1]$, $0<s$, $2s\le B$ and every $x\in E$ there is a `Lights` with $x\in$ `interior region`, where `groups` := `Finpartition.ofSetSetoid (Setoid.ker (fun i => P x i)) g` (L55; the partition of $g$ by coincidence of the points of $Px$) and `region` a closed ball about $x$. `patch_need` (L65): a compact $U$ is covered by the interiors of finitely many such regions. `Sober r γ` (`YM/Contacts/Solstice/Strict.lean` L25): for distinct parts $i\ne j$ of $Q$, all $w$, $x\in$`r.stage w`: palettes (sub-centroids) of $i$ and $j$ are $\ge\gamma$ apart.
- Bound on one patch **[F]**:
  - `Loan Z M r B D` (`YM/Contacts/Harvest/ReadingToll.lean` L37–40), extends `Lit r D`: `currency : Bill r.diameter univ B`; `path`: for $\varphi$ a filter on $\mathbb N$, `Ride r.diameter φ T w`, `RateIs φ T (B ∘ w) b`, $x_t\in$`r.stage (w t)`, and expressions $e_i$ with `r.booked Z M (c i) φ T w x i (e i)` for every part $i\in Q$: `RateLE φ T (fun t => D (w t) (x t) (∏ j ∈ Q.parts, tag j (e j t))) (b + Q.parts.sum c)`. `Ride R φ T f` (`YM/Contacts/Layers/Uniform.lean` L21–23): $T\to\infty$ and each `R i ∘ f` has an exact rate $-s$, $s\in[0,1]$.
  - `Backdrop S r d` (`Solstice/Strict.lean` L36–43): exterior positions `values`, labels `labels`, constant along the normal directions of every part, bounded and continuous on stages; `Eligible θ δ` (L48–52): $\delta>0$, `Sober r δ`, exterior points $\ge\delta$ apart and $\ge\delta$ from every palette. `finalReading` (L58): `readExpr M.basis (spectator Z (α w))` after right multiplication by `haloWord` $=\prod_j$`insertField M.basis (values j) (d j) (labels j)` (L55).
  - `Backdrop.hierarchy_cost` (L119–120): `θ.Eligible δ`, `Services C F S` $\Rightarrow$ `Loan Z M r 1 (θ.polls M α)`; via `final_counts` (L105–108: `Funds.product`, `Funds.tests`) and `layer_coarsen` (L114–115: `Funds.coarsen`).
  - `windings M D T f w p x := D w x (action x p ((r.components M T w).election P (r.length w) f Q))` (`YM/Contacts/Harvest/Absolute.lean` L72–73). `Achieves Z M r T B D γ c` (L76–78): for every menu $f$, $w$, and test $p$ with $\mathrm{supp}\,p\subset$`r.stage w` and `Jet (stairs d Q) univ (composed (r.frame w) p) m`: `Dust (r.windings M D T f w p) (c * m * r.bag d B w (generosity Q γ) * shadow Q f γ)`. `stairs d Q := (2 + Σ_i d i) * (g.card − Q.parts.card)` (`YM/Contacts/Harvest/Aperture.lean` L25); `sufficient_total : stairs d Q ≤ totalTestOrder d g` (`Skies.lean` L49).
  - `achieved` (`YM/Contacts/Harvest/Achieved.lean` L45–57): `Services C F S`, `Loan Z M r B D`, `r.Authority M d` (:= `r.ceiling ≤ M.clearance (Σ_i d i + 0)`, `YM/Contacts/Harvest/Reader.lean` L57), `Given T` (labels bounded, `YM/Contacts/Harvest/Lined.lean` L38), `Economy Q γ` $\Rightarrow\exists C>0$, `Achieves Z M r T B D γ C`. Proof: strong induction on $|g|-|Q.\mathrm{parts}|$ (L47–49); base `achieved_alone` (all parts of cardinality $\le1$); step on a part $j$ with $|j|>1$: `all_armed` (L36–40), `cost_one`, `pass`, with the induction hypothesis on the refined partitions `replace j v` and `loan_listens`.
  - `any_power` (`YM/Contacts/Harvest/Formula.lean` L43–46): $\forall\varepsilon>0\ \exists C>0$: `Dust (r.windings M D T f w p) (C * c * r.bag d B w ε)` for tests as above and menus with `(f i).slice = none` on all parts. `emphatic` (L56–63), `ownformula` (L65–70): for a part of cardinality $>1$, $\int$`windings` $=\sum_{v\in\texttt{Way}}\sum_n\int$`beckon … n` with absolutely summable dyadic shells (`prices` L48–49, bound $\propto(\texttt{dyad }n)^\gamma$).
  - `clear_integral` (`Skies.lean` L55–58): on the region of a `Lights`, `any_power` with `D` := polls of `Backdrop.vacuum` (L29–36), $B=1$, $\varepsilon=1$; `local_image_eq` (L39), `in_range` (L43), `under_root` (L42) identify `kernel P g M T α o s f x` with the reading of the partition of the patch. `glues_total` (L59–79): smooth partition of unity subordinate to the patch interiors (`SmoothPartitionOfUnity.exists_isSubordinate`, L61), `f = Σ_i ψ_i f`, constant $\max(1,\sum_iC_i2^qA_i)$, $q=$ `totalTestOrder d g`.
- `contactDistribution` **[D]** (`ContactBridge.lean` L18–49): $P=\mathrm{id}$ on `Points k`, $g=$ `univ`, $o=0$, $B=\min(1,M.\mathrm{clearance}(\sum d_i))$, $s=B/4$; $D:=$ `R.record`; order of $D$ on each compact $\le(2+\sum_j d_j)\,k$ in the sense of `Charge`.

### 7.7 Agreement with separated correlations **[F]**

- `GroupsTest P Q o U` (`Suture.lean` L29–32); `coincides` / `overlap_action` (L43–51): if `GroupsTest` holds for $Q$ and $R$ on $\mathrm{supp}\,p$ then `action x p (parcel (Y.full P s) Q) = action x p (parcel (Y.full P s) R)`; `top_groups` (L54); `at_singles` (L79): all parts singletons $\Rightarrow$ `parcel (T.full P t) Q = (∏_{j∈g} T.field j) ⊗ 1`.
- `Transport.harmonic` (`YM/Contacts/Transport/Blend.lean` L70): if `GroupsTest P Q o (tsupport p.val)` [hypothesis `hQ` restored by pointer check; supplied in `contactDistribution` L38 by `top_groups P _ hp hc`] and $P x+o\in\mathrm{conf}_k$ on $\mathrm{supp}\,p$: `localImage M P Q o s T p x = p x • ∏ i, insertField M.basis ((P x+o) i) (d i) (T i)`.
- `expected` (L78): `readExpr M.basis (spectator Z θ) (action x p (blend …)) = p x * S.useAt (spectator Z θ) (P x+o) (…)`.
- In `contactDistribution` (L38–49): `harmonic` + `read_fields` give the integrand $f(x)\cdot S^s_v(x)$ pointwise.

### 7.8 Further retained clauses **[F]** `YM/Contacts/Solstice/Result.lean`

- `MultipleLight` (L52–63): `services`, `sameRotation : M.rotation = Z.sector.turns`, `slope` (→ `Sunshine`), `moment` (→ `Resolution`), `distribution`. `provided` (L65–69): from `M.rotation = Z.sector.turns` and `Services`.
- `Sunshine` (L33–40): scaling claims `Claim r M T D ε u` (`Solstice/Scaling.lean` L61: `Dust (windings … (normal_test r w p)) (C·m·scale^{u − arityRate q g − ε})` for tests with `Jet (stairs q (root g))`): `raw_power` ($u=0$), `output` ($u=n$ for `rootCoeff r M n`), `remainder` ($u=n+1$), and annulus versions `punct` (`Annulus`, `Solstice/Puncture.lean` L53).
- `Resolution` (L23–31): `estimates`, `root_formula`, `interior_calls` (summability over dyadic shells), `places`.
- `Thresholds M` (`Solstice/Gates.lean` L23–28): `time n > 0`, `4·time (n+1) < time n`, `time → 0`, `2(n+1)·time n ≤ M.clearance n`; `installs` L30.
- `SystemBasis M` (`Transport/Register.lean` L47–51): bases of `M.splitting.stratum n`, fixed by `S.conj`, containing `S.unit 0`; `real_basis` L52.
- `celestial` (`YM/Contacts/Solstice/Result.lean` L78–79): headline existence of `(C,F,S,Z,M)` with `MultipleLight Z M ∧ Nonempty (SystemBasis M) ∧ Nonempty (Thresholds M)`, from `Layers.signed_placements` (`YM/Contacts/Layers/Conclusion.lean` L20–27).

### 7.9 OPE-layer estimates consumed by the contact construction **[F]** `YM/Contacts/Layers/*.lean`

Definitions ($\varphi$ a filter on $W$, $T:W\to\mathbb R$, $A$ a set of position paths $W\to E_4$, $s$ a layer exponent, $c$ a rate):
- `Fine M φ T A s c` (`Layers/Strict.lean` L67–71, inductive): generated by `atom`: $t\mapsto f_t\cdot$`tokenWord M.basis (X t) p` with `Kept φ T s X`, `carries A X`, `RateLE φ T f (c − σ(p)·s)`; closed under `plus`, `germ`; contains `zero`.
- `View Z M φ T c e` (`Layers/Ahead.lean` L27–28): for every viewer path $\sigma:W\to$`Viewers Z`: `RateLE φ T (fun i => readExpr M.basis (spectator Z (σ i)) (e i)) c`.
- `Against Z M φ T A s v c e` (L50–51): $\forall A'$ with `Cross φ T s A A'`, $\forall q,f$ with `Fine M φ T A' v q f`: `View Z M φ T (c+q) (e*f)`. `Precision Z M φ T A s c := Against Z M φ T A s 1 c` (L52).
- `Funds Z M φ T A s c e` (L92–94): `loose : ∃ d, Fine M φ T A 1 d e`; `enter : ∀ q, ∃ E, Fine M φ T A s c E ∧ Precision Z M φ T A s q (e − E)`.
- `Override Z M φ T x s c` (`Layers/Overrides.lean` L26–32, inductive): generated by $t\mapsto$`insertField M.basis (x t) d (f t)` with `RateLE φ T f (c − d·s)`. `Habitat φ T s x A` (L90): $\forall y\in A$, `RateLE φ T (y − x) (−s)`. `Matchable Z M φ T A x s u c e` (L94–95): $\forall q\ \exists z$: `Override Z M φ T x s c z` $\wedge$ `Precision Z M φ T A u q (e − z)`.

Statements:
- `Fine.tests` (`Ahead.lean` L77–90): `Services C F S`, `Fine M φ T A s c e`, $0\le s\le v$ $\Rightarrow$ `Against Z M φ T A s v c e`. Atom case: `viewer_cost Z H.schedule p q hT r hx hh hxy hs hv` (L84) and `read_word`.
- `Matchable.from_word` (`Overrides.lean` L106–124): `Services C F S`, `Habitat φ T s x A`, $0\le u<s\le1$, $x\in A$, `Kept φ T s X`, `carries A X` $\Rightarrow$ `Matchable Z M φ T A x s u (σ(p)·s) (fun t => tokenWord M.basis (X t) p)`. Witness: `internal (X t) p (x t) M n` $=\sum_{i\in\texttt{bands }n}$ `M.basis.ope i (X t) p (x t) • insertToken M.basis (x t) (M.basis.letter i)` (L103), $n>(\sigma(p)s-q)/(s-u)$. The `Override` clause is `available_cost` (L112); the `Precision` clause is `arrangement_cost` (L116) with `glance_terms`, `glance_bound` (L119–120).
- `Funds.times` (`Ahead.lean` L107–112), `Funds.product` (L114–121): with `Cross φ T s` between the position sets and $s\le1$: rates add under products. `Funds.tests` (L123–128) [corrected by pointer check]: $T\to\infty$, `φ.NeBot`, `Services C F S`, `Funds Z M φ T A s c e`, $0\le s\le v\le1$ $\Rightarrow$ `Against Z M φ T A s v c e`. `Funds.receipt` (L129–131): $T\to\infty$, `φ.NeBot`, `Services C F S`, `Funds Z M φ T A s c e`, $0\le s\le1$ $\Rightarrow$ `View Z M φ T c e` (obtained from `Funds.tests` with $v=s$, $A'=\emptyset$ and `Fine.unitOne`).
- `Against.row`, `survey_rate` (`Layers/Readout.lean` L106–126): rate of `M.row (x i) w (e i)` from `Against`, using the probes of `M.tests w` at rotated positions (`placements`, L79; `probeFee`, L104) and `Fits M φ d x A` (L30: every path of $A$ eventually within `M.clearance d` of $x$).
- `Funds.outputs` (`Layers/Signed.lean` L47–54): `Services`, `Habitat φ T s x A`, $x\in A$, `Funds Z M φ T A s c e`, $0\le s\le1$, `Fits M φ w x A` $\Rightarrow$ `RateLE φ T (fun i => M.row (x i) w (e i)) (c − w·s)`.
- `Funds.drop` (L61–72): additionally $0\le u\le s$ $\Rightarrow$ `Funds Z M φ T A u (c − (w+1)(s−u)) (e − statedProject M w x e)`, `statedProject M w x e i := M.replaceAt (x i) w (e i)` (L30). `Funds.coarsen` (L73–74): `Funds … A u c e` for $0\le u\le s$.
- Packaged: `Ticket.price`, `Ticket.output_price` (`Layers/Trees.lean` L101, L109): $|\texttt{readExpr}(e_t)|\le c\,p_t\cdot$`surcharges R t ε` for all viewers; $\lVert$`M.row (x t) w (e t)`$\rVert\le c\,p_t\,R_i(t)^w\cdot$`surcharges R t ε`; `surcharges R w ε := ∏_i (R i w)^(−ε)` (`Layers/Uniform.lean` L24). `Layers.Assures` (`Layers/Conclusion.lean` L13–15), `signed_placements` (L20–27).

**[D]** (`Overrides.lean` L103–124, `Signed.lean` L47–72, `YM/Contacts/Coherent.lean` L84–85, L117–119, `Harvest/Yield.lean` L29–34): `Funds.outputs` is the contact-side form of (C) (the degree-$w$ row at centre $x$ gains $w\,s$); `Funds.drop` is the contact-side form of (R) (removing the rows of degree $\le w$ at centre $x$ gains $(w+1)(s-u)$ against exteriors at layer $u$). Both are derived from `available_cost`, `arrangement_cost` and `viewer_cost` for the prescription `M.basis` (`= Q.port`, §7.2) together with the detector rows `M.row`; the rows are not the reader coefficients `R.coef` (see Not read).

### 7.10 Scope **[F]** docstring `YM/Contacts/Solstice/Result.lean` L6; `README.md` (contact bullet); **[A]** Sections 7.5, 10

Not established: reflection positivity on overlapping supports, contact Ward identities for arbitrary subtractions, real-time time-ordered products (docstring); uniqueness over other contact prescriptions, raw cutoff convergence on collision diagonals (README); uniqueness, full OS axioms, lattice convergence for the extensions (**[A]** 7.5); the diagonal-flat OS comparison cannot detect contact terms (**[A]** 10).

---

## 8. Estimates of the ultraviolet construction on which the area rests (summary of pointers)

| UV-side statement | where consumed |
|---|---|
| `C.Makes` (`Seed.cutoff`, `Base.family`) | `price_plot` `YM/OPE/Eye/Remit.lean` L49; `funding` `Prices/Circuit.lean` L51, L86; `mixed` `Cards/Mix.lean` L57, L84 (`seamless h N p`); `carrying` `Cards/Pressure.lean` L103 (`Y'.cutoff`) |
| `CellHyp.all`, `CellHyp.centered` (`YM/Cells/Packing.lean` L68–79) | `admitted` `YM/OPE/Eye/Fast.lean` L24 |
| `ManyCopies.joins` (`YM/OPE/Sweep/Camp.lean` L54) with `Scrim`, `Created`, `SwornClusterCuts`, `Stock.Tabs` | `funding` `Prices/Circuit.lean` L86 |
| `TableTickets` (passed whole to `Columns.fare_rate`, `Columns.limit_cap`; fields `accounting`, `halos`, `tabs`, `system`, `literal` named explicitly) | `Schemes/Read.lean` L44, L48; `terrain` `Eye/Extract.lean` L18 (`L'.accounting`); `funding` `Prices/Circuit.lean` L67 (`L.tabs`), L70 (`L.halos`), L71 (`L.productCuts.mother`), L86 (`L.system`, `L.literal`) |
| `Base` (`Columns.whole_origin`, `limit_lower`) | `whole_grade`, `at_grade` `Schemes/Read.lean` L29–52 |
| `Seed.generic : PointLimits` | `variation`, `replicaTerm`, `deck_limit` `Cards/Pressure.lean` L25–78; `carrying` L103 |
| `Org.Grill`, `B03`–`B05`, `B17` | `theme`, `reflective` `Eye/Views.lean` L21–23; `carrying` `Cards/Pressure.lean` L98 |
| `Selection.Certificate.decomposition`, `still`, `chosen`, `states` | `glance_bound`, `glance_contract` `Eye/Views.lean` L59–68; `TileDoc.global` `Eye/Fleeting.lean` L81; `spectate` `Views.lean` L30 |
| `Table.Hierarchy` of $S$ and of each `ensemble i` (`laws`, `translations`, `smooth`, `order`) | `one_test`, `head_observe` `Splitting/Detector.lean`; `smooth_observe` `Eye/Word.lean` L72; `civic`, `viewing_admits` `Eye/Civic.lean` L42, L77 |
| `Schedule.Gentle` (`C.path.levels.fits.mesh`), `hatBeta` growth (`whence`, `mintN`, `banket`, `YM/MergeProof/North/Wicker.lean` L34–57) | `found` `Schemes/Corridor.lean` L40–41, L73–74; `funding` `Prices/Circuit.lean` L26–37, L78 |

---

## 9. Dependence on the pure-gauge measure

**(i) Positivity of the Wilson Boltzmann weight / probability law.**
- `bare β U = exp(−β·energy U)`, `bare_pos`, `partition_pos`, `law G n β := (prior G n).withDensity (weight β)`, `IsProbabilityMeasure (law G n β)`, `moment β F := ∫ F ∂(law G n β)`: `YM/Wilson/Law.lean` L58–59, L74–99.
- `Tiling.rootTest β F` defined as a real power of $\lVert$`moment β`$(\cdots)\rVert$: `YM/Cells/Tiling.lean` L226–227; `PaidAt.cost : 0 ≤ A`: `YM/OPE/Cards/Literal.lean` L35.
- `Seam.inequality`, `Seam.semi`: `YM/Cells/Certificate.lean` L16–19; used in `Cards.mixed` (`YM/OPE/Cards/Mix.lean` L83–94 via `plant`, `seamless`) and in `PriceAt`/`joins` (`rootTest (C.beta N p)`), `YM/OPE/Prices/Circuit.lean` L56, `YM/OPE/Sweep/Camp.lean` L62.
- `edition_bill`: `continuous_integrable (C.beta N p)`, `YM/OPE/Cards/Pressure.lean` L60–68.
- `carrying`: vacuum moments $\langle\Omega,(a^*a)^n\Omega\rangle$ as limits of cutoff moments `deck` (expectations in `law G n β`), `Complex.re_le_norm`, `YM/OPE/Cards/Pressure.lean` L98–104; `B17` `YM/Bid/Fetch.lean` L66–68; `Extraction.Retain.bit` (`YM/Phase/Detect.lean` L21–23; docstring L19–20: "against probability measure with actual full support"), with `Resolution.Out.normalized : IsProbabilityMeasure R.μ`, `support : R.μ.IsOpenPosMeasure` (`YM/Phase/Mixture.lean` L78–82).
- `Positive G β C` (`YM/Cells/Cut.lean` L116–117) is the statement $0\le$ `moment β (F · star (F ∘ pullC))`, an expectation in the probability law; `Slice.reflected_positive (hβ : 0 ≤ β)` (`YM/Slice/Reflection.lean` L98).
- `glance_bound` (case `none`): $\lVert\omega\rVert=1$ from `nil_norm U.α.room.GNS U.room.kernel.laws`, `YM/OPE/Eye/Views.lean` L63–66.
- Phase measure: `IsProbabilityMeasure` (`decomposition.normalized`, `HierarchyBridge.lean` L82); `probability_mixtures` `YM/OPE/Orbits/Kernel.lean` L52; `same_in_mixture` L41.
- `haar` on `Ortho` is a probability measure: `YM/OPE/Orbits/Spin.lean` L24–26 (independent of the lattice law).

**(ii) Absence of Grassmann variables.**
- All cutoff observables are functions `Config G (C.side N p) → ℂ`: `Cards.Cylinder` `YM/OPE/Cards/Mix.lean` L37; `register` is a pointwise product L39–40; conjugation `star (F u)` `Cards/Literal.lean` L38; `Tiling.copy` `YM/Cells/Tiling.lean` L222–225.
- Permutation symmetry without sign: `Table.Symmetric.same` `YM/Euclid/Table.lean` L71–73; used in `perm_observe` `YM/OPE/Eye/Word.lean` L39, `observe_join` L71, `whole_perm`/`whole_flip` `YM/OPE/Orbits/Quotes.lean` L18–26, `Reader.fresh_perm` `Orbits/Fresh.lean` L57, `total_perm`/`rawSee` `YM/Contacts/Expressions.lean` L64–90; public `Reconstructed.permutation` `ChallengeSpec.lean` L126–128.
- Commutative formal algebra: `Grammar A := AddMonoidAlgebra ℂ (Multiset A)` `YM/MultipleContact/Multi/Script.lean` L12; `Score E A` with `[CommRing A]` `YM/Contacts/Score/Tape.lean` L21–23, `Score/Formula.lean` L28; `fieldWord` as a commutative product `Contacts/Expressions.lean` L140.
- Commutative C*-algebra of the unselected chamber: `abelian` `YM/Phase/Mixture.lean` L79; `pressure` `YM/OPE/Cards/Pressure.lean` L89–92.
- `grep -rliE "grassmann|fermion|pfaffian|majorana" YM/OPE YM/Contacts YM/MultipleContact`: no match. Same pattern over `YM`, the top-level `*.lean` and `verification/`: only `YM/Maxwell/Wick.lean` L10 (docstring: "No sign representation from any fermionic grading").

**(iii) Reflection positivity of a bosonic measure.**
- Lattice: `Seam.positive : ∀ C : Cut n, Positive G β C`; `laws (h : 0 ≤ β)` from `Slice.reflected_positive`: `YM/Cells/Certificate.lean` L14–24; `seamless` requires $0\le$ `C.beta N p` (`H.wilson.represents … .band.1`): `YM/Cells/Packing.lean` L81–84; `CellHyp.all` L69.
- Reflected copies in prices: `PaidAt.act`, `PaidAt.stars`, `PaidAt.at_cell`, `exterior` `YM/OPE/Cards/Literal.lean` L36–75; `deck` with alternating `star` `Cards/Mix.lean` L55.
- Continuum: `Table.Hierarchy.positive : S.RP`, `onTests : S.RPSmear` `YM/Euclid/Words.lean` L123, L136–138, L141–148; `Selection.room : Chamber B timeAxis` `YM/Phase/Mixture.lean` L128; `Org.Phase.reflects` `YM/Org/Phase.lean` L19–20; `reflective` `YM/OPE/Eye/Views.lean` L23; hypotheses `Theme`, `Steady`, `reflects` of `carrying` `YM/OPE/Cards/Pressure.lean` L94–98; every phase table is a `Hierarchy` (`states`, `Mixture.lean` L141; `spectate` `Views.lean` L30).
- Contact extension itself: reflection positivity on overlapping supports not asserted (`YM/Contacts/Solstice/Result.lean` L6).

**(iv) The specific coupling slope.**
- `G.slopeConstant := 11·casimir/(24π²)` `YM/Gauge/Colors.lean` L184; `slopeConstant_pos` `YM/Gauge/Casimir.lean` L174.
- `whence` (`YM/MergeProof/North/Wicker.lean` L49–56) **[D]**: proof rewrites `hatBeta i` as `clock.bar + G.slopeConstant * Q i` (L53) and uses `Gauge.slopeConstant_pos hG` (L50) to get $\sqrt{\texttt{hatBeta}_i}/\texttt{scale}_i\to0$; consumed by `banket` (L57), `bought` (`YM/OPE/Prices/Hall.lean` L20–24), hence `key_cost`, `terminalAfford`, `funding` (`YM/OPE/Prices/Circuit.lean` L35–49, L64–86).
- `hut : Note C.S hatBeta 0` from `Work.I04.hat_receipt` (`Wicker.lean` L33); `mintN`, `plumN` (L34–47) derive `Note` statements for `renal`, `near`, `plumR` from it.
- `halo_feasible` (`YM/OPE/Rough/Gate.lean` L27–29): `c := G.slopeConstant * Real.log L.val`; `HaloGate` (L23–25): `(supportExponent+1)·haloUnits ≤ √(hatBeta m)`; `TableTickets.halos` `YM/OPE/Rough/Factory.lean` L24.
- `VelourArity.costs` (`YM/OPE/Replicas/Pass.lean` L37): bound by `√(hatBeta (i+1))`; `exodusN` L40–42 uses `x (i+1) = Pressure.betaF G (x i) (P.L (J (i+1)))`.
- Other occurrences of `slopeConstant` in the three directories (grep): `YM/OPE/Levy/Invoice.lean` L40, `YM/OPE/Log/Pricing.lean` L63, `YM/OPE/Therm/Request.lean` L51, `YM/MultipleContact/Matching/Spacing.lean` L57 (`radii`, status outside: `hatBeta m ≤ hatBeta (m+1)` from `betaF` and `slopeConstant_pos`); surrounding proofs not read.
- Public slope statement `WilsonRegularity.running` (`ChallengeSpec.lean` L13–14), proved with `2*Pert.Asymptotics.b0` (`HierarchyBridge.lean` L18): `grep -rnE "Asymptotics\.b0|Pert\.Asymptotics"` in `YM/OPE`, `YM/Contacts`, `YM/MultipleContact`: no match (the only `Pert.` reference there is `YM/OPE/Measuring/Joined.lean` L2, L9, `Pert.FirstTarget`/`Pert.FirstExtension`).

**(v) Absence of a relevant parameter.**
- The cutoff law depends on one real parameter: `law G n β`, `YM/Wilson/Law.lean` L87; all prices are stated at `C.beta N p`: `PaidAt … (C.beta i.1 i.2)` `YM/OPE/Eye/Civic.lean` L29, L62; `deck`/`moment (C.beta N p)` `YM/OPE/Cards/Mix.lean` L55; `Seam G (C.side N p) (C.beta N p)` `YM/Cells/Packing.lean` L81.
- Exponents are integer filtration degrees with no parameter-dependent shift: $j-w(a)-\varepsilon$, $D+1-w(a)-\varepsilon$ (`ChallengeSpec.lean` L73, L80); `CellHyp.centered` power $-d-\varepsilon$ (`YM/Cells/Packing.lean` L79); `fare` exponent $d-(e+1)$, `whole_origin` exponent $d$ (`YM/OPE/Columns/SectorCost.lean` L26–27, L67–68).
- Subtraction degree fixed by `depth g = degree g + 1 − 4(|g|−1)` (`YM/Contacts/Score/Formula.lean` L39–41) and `levels` (`YM/Contacts/Harvest/Yield.lean` L27).
- Channels of degree $0$: `S.unit 0`, `SystemBasis.unit_row` (`YM/Contacts/Transport/Register.lean` L50); `empty_coeff`, `empty_test` (`YM/OPE/Schemes/Rearrange.lean` L33–40); `highVan` (`YM/OPE/Splitting/Legacy.lean` L32).
- No hypothesis involving a second bare coupling or a tuned mass was found in the files read.

**(vi) Restriction to gauge-invariant bosonic observables.**
- Public: `WilsonRegularity.invariant` (`ChallengeSpec.lean` L16–18), `localSupport` (L19–22); `regular` (`HierarchyBridge.lean` L16–25) with `C.invariant h N p v.1 v.2 x`, `C.localO`.
- OPE inputs are labels `C.book.Token`/`S.Tag` and lattice representatives `C.O N p v x` only: `germ` `YM/OPE/Eye/Fleeting.lean` L31; `Cards.register` `Cards/Mix.lean` L39; `PriceAt` `Prices/Circuit.lean` L54–55. `Hierarchy.Reconstructed.represents : Surjective T.project`, `covers` (`ChallengeSpec.lean` L122–123).
- Field spaces are quotients of the registered label spaces by the null space of all separated correlations: `S.Field d`, `criterion` `YM/Euclid/Null.lean` L36–37, L74; faithfulness of `spectra` L97 is used in `reachReads` (`YM/OPE/Splitting/Basis.lean` L37–42), `DiffPlan.inject`/`transit`/`arrival` (`YM/Euclid/Differential.lean` L82–92), `detector_exists` (`YM/MultipleContact/Detector.lean` L28–35).
- Complex-valued commuting observables with conjugation `L.conjugate`, `S.conj` (`Table.RealSpin.real` `YM/Euclid/Table.lean` L80–84; `checkReal` `YM/OPE/Orbits/Real.lean` L37; `probeWord` `YM/Contacts/Tomography.lean` L72).
- `Interior K F` has the field `gauge : GaugeInvariant F` (`YM/Cells/Cut.lean` L109–113; `GaugeInvariant f := ∀ t U, f (gauge t U) = f U`, `YM/Lattice/Path.lean` L135). `Interior` is a hypothesis or a conclusion of: `Positive` (`Cut.lean` L116–117), `Seam.inequality`, `Seam.semi` (`YM/Cells/Certificate.lean` L16–19), `PaidAt.ticket` (`YM/OPE/Cards/Literal.lean` L30), `PriceAt.quote` (`YM/OPE/Prices/Circuit.lean` L54–56), `joins` (`YM/OPE/Sweep/Camp.lean` L57, L62), `CellHyp.centered` (`YM/Cells/Packing.lean` L78). `invariantMargins` (`YM/OPE/Cards/Scale.lean` L29–30) is used in `Cards.mixed` (`YM/OPE/Cards/Mix.lean` L81, L84) [corrected by pointer check: its statement is `Inside W K (location C.S k N p x) → Inside W K (location C.S k N p (x+Episode.step C e t j))` under `k ≤ N`, `W.kind = .link`, `W.side.val ∣ Cells.span …`; it concerns tiling margins under the translations `Episode.step` and contains no `GaugeInvariant` clause; it is not an instance of item (vi)].
- `grep -rn GaugeInvariant` in the three directories: `YM/OPE/Grouping/Stained.lean` L24 (`rot i : GaugeInvariant (D.toll i)`), L34; `YM/OPE/Grouping/Stator.lean` L63, L67; `YM/MultipleContact/Bunch/Stator.lean` L61, L65; `YM/MultipleContact/Bunch/Stained.lean` L23, L33 [last three line references added by pointer check] (directory status: outside). `grep -rnE "C\.invariant|gauge t"` there: no match. `Family.invariant` enters the public statement through `regular` (`HierarchyBridge.lean` L17).
- **[A]** Section 2 item 2 (local operators = gauge-invariant polynomials in $F$ and covariant derivatives); Section 8 item 4 (Wilson loop observables not constructed).

---

## 10. Not read

- Directories with no file opened beyond module docstrings or single grep lines: `YM/OPE/{Log, Levy, Loom, Therm, Measuring, Grouping, Trees}`; `YM/MultipleContact/{Bunch, Center, Matching, Pair, Panel}`, `YM/MultipleContact/Multi` except `Script.lean` L12–49; `YM/Contacts/Motions.lean`, `YM/Contacts/Variation.lean`.
- `YM/OPE/Nesting`: read only `Endpoint.lean`; `Grove.lean` L16–50, L99–103; `Quantified.lean` L12–30; `Geometry.lean` L16–31; `Actual.lean` L12–24; `Weights.lean` L23–31, L75–76, L102–103; `Kernels.lean` L18–48; `Composite.lean` L91–95, L115 (statement lines). `Composite.stacked`, `nShot`, `factor`, `CoefIntegral`, `TestedProfile`, `guardZone` and the proofs `Limits.coe_power`, `tested_power`, `coefficient_joint`, `all_weighted` not read.
- Proof bodies not read (statements only): `YM/OPE/Sweep/*` (`Camp.lean` read to L70); `YM/OPE/Columns/*` (`SectorCost.lean` L14–75 only); `YM/OPE/Prices/Hall.lean` L26–end, `Prices/Stock.lean`, `Prices/Space.lean`; `YM/OPE/Replicas/*` (`Budget.lean`, `ManyBudgets.lean` L1–50, `Pass.lean` L20–45 only); `YM/OPE/Rough/Supply.lean`; `YM/OPE/Interpolate/{Leap, Chart (L14–17 only), Education (L42, L50 only)}`; `YM/OPE/Eye/{Admire, Cloud, Word (L39, L71–72 only), Remit (L27–49 only), Extract (L18–27, L64 only), Fleeting (L17–34, L74–83 only)}`; `YM/OPE/Cards/{Scale, Literal L41–end, Mix L63–end}`; `YM/OPE/Orbits/{Port, Continuity, Receipts (L62, L66 only), Payroll, Parameter, Clearance, Inclusions, Quotes (L18–26, L45–47 only), Words, Spin L37–end, Stars L1–76, Rent L1–27}`; `YM/OPE/Exchange/{Coherence (L25–30 only), Small (L38, L41 only)}`; `YM/OPE/Schemes/{Read (L29–70 statement lines), Travel (L15–31 statement lines), Rearrange (L33–40)}`; `YM/OPE/Splitting/{Needle, Legacy}` proofs.
- `YM/Contacts`: not read `Harvest/{Aperture (L25 only), Estimate, Gather, Lined (L38 only), Outer, Reader (L28, L57 only), Route, Totals (L31–34, L54 only), ReadingToll L61–end}`; `Layers/{Readout, Trees, Uniform}` beyond the cited statement lines; `Normal/*` except `Subtractions.lean` L1–80, `Stage.lean` L18–70, `Pieces.lean` L13, `TestRates.lean` L14–30; `Score/*` except `Formula.lean` L1–70, `InPatch.lean` L1–50, `Tape.lean` L14–62, `Subdivide.lean` L22–33; `Solstice/{Deliver, Indemnity, JetLocal, Ledger, Legal, Projection, Solo, Windows}`, `Solstice/{Gates (L15–60 only), Scaling (L20–62 only), Puncture (L40–58 only), Strict L61–99}`; `Transport/*` except `Blend.lean` and `Register.lean` L30–62. The objects `Route` (fields), `EmptyBank`, `Lit`, `Bill`, `Economy`, `Menu`, `Ballot`, `election`, `beckon`, `select`, `net`, `Backdrop.polls`, `Funds`-level `booked`/`Funds` use in `Route.spent`, `Claim`/`Annulus` bodies, `Thresholds` use are known only through the cited lines.
- No statement relating `Devices.row`/`Devices.splitting` to `Reader.coef`/`Reader.stratum` was searched for beyond `M.basis = Q.port` (`Construction.lean` L29).
- Inner predicates of §6.10 not opened: `Geyser`, `Tones`, `ManyCopies.Thor`, `Throws`, `MergeProof.Float.Runs`, `Wares`, `GaugeDoor`, `TransferData`, `History`, `History.Selected`, `SectionData.Sound`, `TransferData.Based`, `Keeper`, `Slow`, `shiftCosts`, `scurry`, `peepers`, `Vac.fiat`, `Next.UVStress.quota` (head line `YM/Next/UV_STRESS/Least.lean` L20 only), `Grid.Covering.Works`, `Bid.OneCap`, `Org.Arrives`, `Org.Cleaner`, `CenterPort`, `RelayBin`, `Spans`, `RankWidths`, `Spread`, `Chamber`, `Resolution.Out`, `Theme`, `Steady`, `Episode`, `Work.B03`–`B05`, `B15`, `B16` statements beyond `YM/Bid/Fetch.lean` L60–68, proofs of `Slice.reflected_positive`, `Tiling.tiles`, `Tiling.adds`.
- `pkg/evidence/`, `pkg/verification/*.json`, `pkg/runs/`, `pkg/provenance/`, `pkg/scripts/` not read. `pkg/docs/checks.md`: only lines matched by grep for OPE/contact (L5–45). `pkg/docs/examples` other than `CommonOPE-20261028.lean` not read. `submission/README.md`: only L9–26, L46 (grep).
- `Pert.FirstExtension`, `Pert.Position.FourMeters` (retained in `YangMills.constructed`) not read.
- No Lean code was built or executed; all statements are from source text.

---

## Pointer check (separate agent)

Method: each cited file was reopened in `submissions/openai-20261028/submission/` (or `pkg/`) at the cited lines with `sed -n`/`grep -n`; statements were compared clause by clause with the paraphrase (hypotheses, quantifier order, conclusion). Usage rows were re-read from `verification/declaration-usage.tsv`; module totals recomputed from `verification/module-usage.tsv` (`YM.OPE.*` 211 / 4410 / 2216; `YM.Contacts.*` 75 / 2748 / 1561 = 1560 used + 1 headline; `YM.MultipleContact.*` 150 / 3300 / 131). No Lean was run. Verdicts: C = CONFIRMED, X = CORRECTED (edited in place above, marked "pointer check"), NF = NOT FOUND. Items checked: 48; C 37; X 11; NF 0.

| # | item (section, tag) | cited place reopened | verdict | correction / remark |
|---|---|---|---|---|
| 1 | §1.1–1.3 [F] `Hierarchy`, `grouped`, `weight`, `Within`, `Clear`, `OperatorProductExpansion`, (C), (R), quantifier order | `ChallengeSpec.lean` L24–48, L58–68, L70–80 | C | $\forall^{\mathrm{ev}}r$ precedes $x,o$ in (C) and $x,o,y,s$ in (R); prefactor 1. |
| 2 | §1.4 [F] `compactCoefficient`, `compactRemainder`, `CommonOPE`, `from_source`, `phase_difference` | `verification/CompactCheck.lean` L64–68, L80–88; `pkg/checks/OPESpec.lean` L31–43; `pkg/checks/OPECheck.lean` L17, L28–38 | C | All four are implications from the hypothesis `T.OperatorProductExpansion` (resp. `CommonOPE T`). |
| 3 | §2.1 [F] `hierarchy F Q` | `HierarchyBridge.lean` L27–42 | C | |
| 4 | §2.2 [F]/[D] chain `publicOPE` ← `SeparatedOPE` ← `Core` ← `Foundation` ← `Services` ← `fromFunded` | `HierarchyBridge.lean` L68–77; `YM/Nonperturbative/Headlines.lean` L29–31; `YM/Independent/Core.lean` L49–63; `YM/OPE/Orbits/Kernel.lean` L67–68; `YM/R2I/Campaign/Accepted.lean` L150–167; `YM/Nonperturbative/Continuum.lean` L43–47 | C | Scope of the outer quantifier, **[F]** `Construction.lean` L15–31, `ChallengeSpec.lean` L186–188, `Solution.lean` L4–10: $\exists C$ (one family), $\forall p$ (extraction order / strictly monotone volume sequence), $\exists q$ (refinement), $\exists S,F,L,Q,M,X$: the statements of §§1–7 hold for the table $S$ of that refinement. `Services` is an instance obtained in `fromFunded` (L157), not an open hypothesis of the headline theorems. |
| 5 | §2.3 [F] `SeparatedOPE.coefficient/remainder`, `Foundation`, `WithinRoom`, `ClearOf` | `YM/Nonperturbative/HeadlineSpec.lean` L24–38; `Kernel.lean` L62–64; `YM/OPE/Exchange/Regime.lean` L24–30 | C | |
| 6 | §2.4 [F] `profiles`, `JointEstimate`, `FitsOn`, `estimates_weighted` | `HeadlineSpec.lean` L40–48; `YM/OPE/Orbits/Profile.lean` L17, L53–57, L98–109 | C | Threshold in $r$ precedes $\mu,w,z,\chi$; $B$ is fixed before $r$. |
| 7 | §2.5 [F] `Nesting.Uniform` (`direct`, `tested`, `joint`, `jointLaw`), `uniform`, `toll`, `bothToll`, `nestPrice`, `ratios`, `headSum`, `Accept`, `Buffer`, `Tapered`, `Relative`, `Kernel.*` | `YM/OPE/Nesting/Endpoint.lean` L17–36; `Actual.lean` L18–21; `Weights.lean` L23–31, L102–103; `Quantified.lean` L14–18; `Geometry.lean` L21–23, L31; `Grove.lean` L99–103; `Kernels.lean` L20–22, L35–43; `HeadlineSpec.lean` L128–138 | C | |
| 8 | §2.6 [F] usage table (27 declarations re-read) | `verification/declaration-usage.tsv` | C | |
| 9 | §3.3 [F] `old`, `addition`, `Mode`, `bands`, `Prescription`, `loaded`, `test`, `SignedOff`, `Coherent`, `affinity`, `chosen`, `highVan`, `asBasis` | `YM/OPE/Splitting/Basis.lean` L24–63; `Legacy.lean` L20, L32, L38 | C | |
| 10 | §3.4 [F]+[D] `bearing`, `reading`, `ope`, `letter`, `truncated`, `shadow`, `shadow_projection`, `compatible_shadows`, `insertOne`; `ope` is a finite combination of correlations of the table carrying the `DiffPlan` | `YM/OPE/Splitting/Detector.lean` L64–65, L76–85, L92; `YM/OPE/Exchange/Coherence.lean` L25–30 | C | `compatible_shadows` has hypotheses `T.Hierarchy`, `T.respects A`, `P0.Inclusions T`, `Injective (beside (sole o) y)` (not listed in §3.4). |
| 11 | §4.1, §4.3, §4.4 [F]/[D] `Reader`, delivered instance, `liftOne`, `knife`, `cutTest`, `test_formula`, `reconstruct`, `kills_lower`, `cut_rise`, `stratum`, `knife_mem`, `fresh`, `channels`, `basis`, `needle_real`, `actor`, `coef`, `assemble`, `packet`, `packet_single`, `trunc`, `coef_smooth` | `YM/OPE/Orbits/Cuts.lean` L17–23, L27–30, L49–86; `Fresh.lean` L15–26; `Stars.lean` L77–82; `System.lean` L16–57; `Accepted.lean` L160–161; `Kernel.lean` L75–76 | C | |
| 12 | §4.2 [F] `haar`, `spinning`, `orbitMargin`, `Dock`, `averageV`, `checkReal`, `checkValue`, `checkReal_transfer/real/fixed/rotate`, `smoothReal` | `YM/OPE/Orbits/Spin.lean` L24–36; `Port.lean` L73–74; `Average.lean` L22; `Real.lean` L37–43, L77–90 | C | |
| 13 | §5 [F] `Viewers`, `spectator`, `spectate*`, `viewing`, `glance`, `glance_sees`, `glance_bound`, `glance_contract`, `pressure`, `algebraError`, `formula`, `formula_seen`, `Selection` | `YM/OPE/Eye/Views.lean` L25–68; `YM/OPE/Cards/Pressure.lean` L83–93; `System.lean` L61–75; `YM/Phase/Mixture.lean` L127–134 | C | |
| 14 | §5 [D] origin of the bound uniform in $s$ | `YM/OPE/Orbits/Separated.lean` L30–35, L85; `Gain.lean` L57; `Arrangement.lean` L45 | X | Incomplete: the norm bound on `algebraError` (`algebra_rate`) is itself derived from the scalar bounds `balance_rate` along every viewer path by `universalize` and `glance_contract` ($\Leftarrow$); `glance_contract` ($\Rightarrow$) is then used in `quantitative_separated`. Rewritten in §5. |
| 15 | §6.1–6.2 [F] `RateLE`, `RateIs`, `Kept`, `Intervals`, `enveloped`, `Height`, `room_regime`, `free_clear`, `refine_geometry` | `YM/OPE/Rate.lean` L23–29; `Shape.lean` L18–21; `Schemes/Travel.lean` L15; `Height.lean` L18–20; `Exchange/Regime.lean` L17–22, L38, L44 | C | In `refine_geometry` both sub-filters are required to be `NeBot` (L18). |
| 16 | §6.3 [F] table `coefficient_rate`, `fresh_price`, `fresh_bridge`, `balance_rate`, `all_rate`, `algebra_rate`; specializations `channel_prelim`, `exterior_prelim`, `coefficient_separated`, `quantitative_separated` | `Separated.lean` L17, L27, L30, L43, L46, L64, L71; `Gain.lean` L21, L57; `Fee.lean` L45 | C | Instance argument `[φ.NeBot]` is also assumed (L14). |
| 17 | §6.3 [D] proof structure of `fresh_price`, `fresh_bridge`, `balance_rate`, `discrepancy_rate_old`, `upon_cost`, `upon_field_cost` | `Gain.lean` L21–30, L36–46, L53, L57–72; `Fee.lean` L30–50; `Rent.lean` L33–43 | C | |
| 18 | §6.4 [F] `available_cost`, `arrangement_cost` | `YM/OPE/Exchange/Arrangement.lean` L62–71 | X | Hypotheses were not stated: $T\to\infty$, `φ.NeBot`, `Services C F S`, `P.Coherent`, `enveloped φ T s X O`, `Kept φ T s X`, $0<s$. Added in §6.4. |
| 19 | §6.4 [F] `groundError`, `glance_terms`, `ground_cost`, `Corridor`, `interpolated` (`rough`, `grid`, `history`), `coefficient_rough`, `commonC`, `common_rate`, `raw`, `commonT`, `early_rate`, `group_coeff`, `group_remainder` | `Arrangement.lean` L26–30, L49–52; `YM/OPE/Interpolate/Corridor.lean` L23–47; `YM/OPE/Schemes/Corridor.lean` L22–74; `Schemes/Travel.lean` L24, L31 | C | `coefficient_rough` evaluates the unselected viewer (`fun _ => none`, L23). |
| 20 | §6.5 [F]/[D] `tax`, `far`, `grid_coeff`, `cloudRead`, `grid_remainder` and its three-term split | `YM/OPE/Schemes/Ladder.lean` L24–73 | C | |
| 21 | §6.6 [F] `PriceAt` | `YM/OPE/Prices/Circuit.lean` L52–59 | X | `quote` is quantified over all $N$ **and all $p$** ($j<N$, $J\le N$); fields `live : J ≤ m`, `step : C.ref n ≤ m`, `goes : m+1 ≤ j` were omitted. Edited in §6.6. |
| 22 | §6.6 [F] `funding` | `Circuit.lean` L14–16, L39, L51, L63–66 | X | Hypotheses were omitted (three `Height`s at $b<a<c$, $T\to\infty$, `GridApprox.room` eventually, `G.Simple`, `Package`, `C.Makes`, `i₀ : I`); conclusion also contains $\forall^{\mathrm{ev}}_i\,0<o_i$. Edited in §6.6. |
| 23 | §6.6 [F] `joins`, `for_plot`, `terrain` | `YM/OPE/Sweep/Camp.lean` L21–41, L54–62; `YM/OPE/Eye/Extract.lean` L16–28 | C | |
| 24 | §6.7 [F] `PaidAt`, `PaidAt.cost/stars`, `Tiling.copy`, `Tiling.rootTest`, `Seam`, `laws`, `seamless`, `deck`, `Hall` | `YM/OPE/Cards/Literal.lean` L28–40; `YM/Cells/Tiling.lean` L220–227; `YM/Cells/Certificate.lean` L14–24; `YM/Cells/Packing.lean` L81–84; `YM/OPE/Cards/Mix.lean` L45–55 | C | |
| 25 | §6.7 [F] `Cards.mixed` | `Mix.lean` L57–60 | X | Dropped hypotheses `C.Makes`, $\mathcal F\le$`φ.fuse`, `Gap`, `Gap`, `GapTo`, and the factorization `Z = register x g * register y u` (eventually); conclusion is $\forall^{\mathrm{ev}}t,\ \forall^{\mathrm{ev}}_{i\in\mathcal F}$. Edited in §6.7. |
| 26 | §6.7 [F] `Cards.carrying` | `YM/OPE/Cards/Pressure.lean` L57–58, L94–104 | X | Dropped hypotheses `travel E Y 𝓕`, $\mathcal F\le$`φ.fuse`, `[𝓕.NeBot]`; the deck hypothesis is $\forall m,\forall^{\mathrm{ev}}t,\forall^{\mathrm{ev}}_{i\in\mathcal F}$ for `editorial E Y`. Edited in §6.7. |
| 27 | §6.7 [F] `B17`, `Tall`, `Retain.bit`, `Resolution.Out`, `TileDoc.global`, `Prepared`, `civic`, `Remains`, `viewing_admits`, `see_cost` | `YM/Bid/Fetch.lean` L66–68; `YM/Phase/Detect.lean` L21–23; `YM/Phase/Mixture.lean` L78–84; `YM/OPE/Eye/Fleeting.lean` L74–83; `YM/OPE/Eye/Civic.lean` L28–34, L61–67; `Extract.lean` L64 | C | `TileDoc.global`, `civic`, `viewing_admits` carry further `Gap`/`Apart`/`Hall`/`Screen` hypotheses that §6.7 summarizes as "conditions". |
| 28 | §6.8 [F] `CellHyp.centered`, `admitted`, `viewer_cost`, `viewer_alt`, `raw_price`, `whole_grade`, `at_grade`, `det_cost`, `fare`, `limit_cap`, `whole_origin` | `Packing.lean` L68–79; `YM/OPE/Eye/Fast.lean` L20–22, L55–58; `Profile.lean` L21; `YM/OPE/Schemes/Read.lean` L29, L37, L68–70; `YM/OPE/Columns/SectorCost.lean` L26–27, L46–49, L67–68 | C | |
| 29 | §6.9–6.10 [F] `Services`, `Org.Grill`, `Package`, `TableTickets`, `VelourArity`, `Seed`, `Final`, `Selection.Certificate`, `Family`, `Family.Makes`, `Interior`, `Positive`, `Scrim`, `SwornClusterCuts`, `Created`, `Velour`, `bling`, `Mix.paidL`, `Stock.Tabs`, `Meshes`, `VolumePoints`, `PointLimits` | `Arrangement.lean` L56–60; `YM/Org/Input.lean` L121–123; `YM/OPE/Replicas/Budget.lean` L13–16; `YM/OPE/Rough/Factory.lean` L18–27; `Replicas/Pass.lean` L35–37; `YM/Spec/Closed.lean` L20–26, L64–73; `Mixture.lean` L136–143; `YM/Source/Construction.lean` L24–62; `YM/Cells/Cut.lean` L109–117; `YM/MergeProof/Biscuit.lean` L29–34; `Replicas/ManyBudgets.lean` L42–48; `YM/MergeProof/North/Cabana.lean` L39–40; `North/Bonus.lean` L33–36; `YM/Bid/Fuels.lean` L94; `YM/Overlay/Prior.lean` L15–18; `YM/Extraction/Limits.lean` L57–68 | C | |
| 30 | §7.1 [F] `Hierarchy.Contacts`, `contactDistribution`, `constructed`, `JointExistence` | `ContactSpec.lean` L12–14; `ContactBridge.lean` L14–17; `Construction.lean` L22, L38; `ChallengeSpec.lean` L178–188; `Solution.lean` L4–10 | C | Identity $D(f)=\int f\,S^s_v$ only for `tsupport f ⊆ separated n`; existence of $D$ only. |
| 31 | §7.2 [F] `Devices`, `Detector`, `detector_exists`, `contacts_on` | `YM/Contacts/Tomography.lean` L17–26; `YM/MultipleContact/Detector.lean` L23–28; `Continuum.lean` L14–24; `Construction.lean` L29 | C | |
| 32 | §7.3–7.4 [F] `read_fields`, `project`, `row`, `insertRow`, `replaceAt`, `residue`, `residue_low`, `replace_sum` | `YM/Contacts/Expressions.lean` L187–188; `YM/Contacts/Coherent.lean` L82–85, L117–124 | C | |
| 33 | §7.5 [F] `System`, `relative`, `depth`, `subtractAt`, `elementary`, `cumulant`, `punctured`, `full`, `treatment`, `maskAt`, `full_split`, `levels`, `wind`, `turned`, `waySystem` | `YM/Contacts/Score/Formula.lean` L31–53; `Score/InPatch.lean` L20–46; `YM/Contacts/Harvest/Yield.lean` L27–40 | C | |
| 34 | §7.5 [F] `full_formula` | `Formula.lean` L60 | X | Hypothesis `g.Nonempty` restored. |
| 35 | §7.6 [F]/[D] `Jet`, `Dust`, `Charge`, `record`, `recorded`, `totalTestOrder`, `sufficient_total`, `MultipleLight.distribution`, `global_charge`, `clear_integral`, `glues_total`, `Lights`, `illuminate`, `patch_need`, `Sober`, `Loan`, `Backdrop.hierarchy_cost`, `windings`, `Achieves`, `achieved`, `any_power`, parameters of `contactDistribution` | `YM/Contacts/Normal/TestRates.lean` L18–20; `Harvest/Absolute.lean` L20–22, L72–78; `Solstice/Venue.lean` L30–31, L47–50, L59–63; `Solstice/Skies.lean` L27, L48–62; `Solstice/Result.lean` L61–63; `Solstice/Lanterns.lean` L27–33, L54–65; `Solstice/Strict.lean` L25, L119–120; `Harvest/ReadingToll.lean` L37–40; `Harvest/Achieved.lean` L45–57; `Harvest/Formula.lean` L43–46; `ContactBridge.lean` L18–28 | C | |
| 36 | §7.7 [F] `Transport.harmonic` | `YM/Contacts/Transport/Blend.lean` L70 | X | Hypothesis `GroupsTest P Q o (tsupport p.val)` restored. |
| 37 | §7.7–7.8 [F] `expected`, `MultipleLight`, `provided`, `Sunshine`, `Resolution`, `Thresholds`, `SystemBasis`, `celestial` | `Blend.lean` L78; `Result.lean` L23–40, L52–69, L78–79; `Solstice/Gates.lean` L23–30; `Transport/Register.lean` L47–52 | C | |
| 38 | §7.9 [F] `Fine`, `View`, `Against`, `Precision`, `Funds`, `Override`, `Habitat`, `Matchable`, `internal`, `Fine.tests`, `Matchable.from_word`, `Funds.times`, `Funds.product`, `Funds.outputs`, `Funds.drop`, `Funds.coarsen`, `statedProject` | `YM/Contacts/Layers/Strict.lean` L67–71; `Layers/Ahead.lean` L27–28, L50–52, L77–94, L107–121; `Layers/Overrides.lean` L26–32, L90, L94–95, L103–124; `Layers/Signed.lean` L30, L47–54, L61–74 | C | `Fine` is at `Strict.lean` L67–71 (digest: L66–70). All statements also assume $T\to\infty$ along $\varphi$. |
| 39 | §7.9 [F] `Funds.tests`, `Funds.receipt` | `Ahead.lean` L123–131 | X | `Funds.tests` concludes `Against Z M φ T A s v c e` for $0\le s\le v\le1$ (with `Services`), not `View`; `View Z M φ T c e` is the conclusion of `Funds.receipt` only. Edited in §7.9. |
| 40 | §7.9 [D] `Funds.outputs`/`Funds.drop` as contact-side forms of (C)/(R); rows are not `R.coef` | `Signed.lean` L47–72; `Overrides.lean` L103–124, L135, L139; `Coherent.lean` L84–85 | C | |
| 41 | §9 (i) [F] `bare`, `bare_pos`, `partition_pos`, `law`, `IsProbabilityMeasure (law G n β)`, `moment`; `rootTest`; `edition_bill`; `carrying`/`B17`/`bit`; `Out.normalized/support`; `Positive`; `glance_bound` (`none`); `haar` | `YM/Wilson/Law.lean` L58–59, L74–99; `Tiling.lean` L226–227; `Pressure.lean` L60–67, L98–104; `Detect.lean` L19–23; `Mixture.lean` L78–82; `Cut.lean` L116–117; `Views.lean` L63–66; `Spin.lean` L24–26; `HierarchyBridge.lean` L82 | C | |
| 42 | §9 (ii) [F] `Cylinder`, `register`, `Symmetric.same`, `Grammar`, `Score` with `[CommRing A]`, `Out.abelian`, grep for fermionic terms | `Mix.lean` L37–40; `YM/Euclid/Table.lean` L71–73; `YM/MultipleContact/Multi/Script.lean` L12; `YM/Contacts/Score/Tape.lean` L21–23; `Mixture.lean` L79; grep repeated (only `YM/Maxwell/Wick.lean` L10) | C | |
| 43 | §9 (iii) [F] `Seam.positive`, `laws (h : 0 ≤ β)`, `seamless`, `CellHyp.all`, `RP`, `RPSmear`, `Table.Hierarchy`, `Org.Phase.reflects`, `reflective`, docstring on contact extension | `Certificate.lean` L14–24; `Packing.lean` L69, L81–84; `YM/Euclid/Words.lean` L123–124, L136–148; `YM/Org/Phase.lean` L19–20; `Views.lean` L23; `Result.lean` L6 | C | `Org.Phase.reflects` is the identity `M A w h = M A (Grid.anti w) (Grid.apart h)`; it is a reflection covariance, not a positivity statement. |
| 44 | §9 (iv) [F]/[D] `slopeConstant`, `slopeConstant_pos`, `whence`, `hut`, `mintN`, `plumN`, `banket`, `HaloGate`, `halo_feasible`, `VelourArity.costs`, `exodusN`, grep list, `regular` with `2*Pert.Asymptotics.b0` | `YM/Gauge/Colors.lean` L184; `YM/Gauge/Casimir.lean` L174; `YM/MergeProof/North/Wicker.lean` L33–58; `YM/OPE/Rough/Gate.lean` L23–29; `Pass.lean` L37, L40–42; grep repeated; `HierarchyBridge.lean` L16–23 | C | In `whence` the constant enters through `slopeConstant_pos` ($\texttt{hatBeta}\to\infty$) and the finiteness of $\lim\texttt{hatBeta}_i/\texttt{scale}_i$ (L50–53). |
| 45 | §9 (v) [F] one-parameter law, prices at `C.beta N p`, exponents, `depth`, `levels` | `Law.lean` L87; `Civic.lean` L29, L62; `Mix.lean` L55; `Packing.lean` L79, L81; `SectorCost.lean` L26–27, L67–68; `Formula.lean` L39–41; `Yield.lean` L27 | C | `empty_coeff`, `empty_test` (`Schemes/Rearrange.lean`) and `SystemBasis.unit_row` use not reopened beyond `Register.lean` L50. |
| 46 | §9 (vi) [F] `WilsonRegularity.invariant/localSupport`, `regular`, `germ`, `Reconstructed.represents/covers`, `Interior.gauge`, `GaugeInvariant`, uses of `Interior` | `ChallengeSpec.lean` L16–22, L122–123; `HierarchyBridge.lean` L16–25; `Fleeting.lean` L31; `Cut.lean` L109–113; `YM/Lattice/Path.lean` L135; `Certificate.lean` L16–19; `Literal.lean` L30; `Circuit.lean` L54–56; `Camp.lean` L57, L62; `Packing.lean` L78 | C | |
| 47 | §9 (vi) [F] `invariantMargins` | `YM/OPE/Cards/Scale.lean` L29–30 | X | The declaration exists and is used in `Cards.mixed`, but its statement concerns `Inside W K (location …)` under the shifts `Episode.step`; it has no gauge-invariance content. Annotated in §9 (vi). |
| 48 | §9 (vi) [F] grep `GaugeInvariant` in the three directories | grep repeated | X | Omitted hits `YM/MultipleContact/Bunch/Stator.lean` L65, `YM/MultipleContact/Bunch/Stained.lean` L23, L33. Added. |

Not checked by this pass (left as written): §3.1–3.2 beyond `Null.lean` L22–37, L74–100, `Differential.lean` L20–22, L58–60, `Words.lean` L141–148; §4.2 `readMap`, `checkReal_perm`; §4.4 `rotate_fresh`, `real_fresh`, `fresh_transport`, `fresh_perm`; `pkg/checks/OPECheck.lean` beyond L17–38, L72–81; §6.4 `Tested`, `SingleSubpower`, `small_coeff`, `small_horizon`, `cadence_coeff`, `cadence_total`, `Chart.lean`; §6.6 `Plot`, `Survival`, `price_plot` and the module-docstring paragraph; §7.4 `probeWord`, `aperture`, `direct`, `plain`, `complexMean`, `base*`, `originProjection`, covariance lemmas; §7.5 `Normal/*` Taylor operators, `Score/Tape.lean` L34–52, `Score/Subdivide.lean`; §7.6 `Backdrop`, `Eligible`, `finalReading`, `final_counts`, `layer_coarsen`, `emphatic`, `ownformula`, `prices`, `Ride`, `stairs`; §7.7 `GroupsTest`, `coincides`, `at_singles`; §7.8 `Claim`, `Annulus`; §7.9 `Against.row`, `survey_rate`, `Fits`, `Ticket.*`, `Layers.Assures`, `signed_placements`; §8 table; §9 items `bought`, `key_cost`, `terminalAfford`, `Levy/Invoice`, `Log/Pricing`, `Therm/Request` contexts, `PaidAt.act/at_cell/exterior`, `perm_observe`, `observe_join`, `whole_perm`, `total_perm`, `reachReads`; all **[A]** items (only located by grep in the assessment text: lines 601–619 for Section 7.5 and Eq. (20), lines 913–923 for `CommonOPE`, lines 1362–1384 for the channel description; the section labels 10, 11, Appendix A and the content were not compared).
