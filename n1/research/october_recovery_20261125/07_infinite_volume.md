# 07 — Uniform-in-volume bounds and the subsequential infinite-volume limit

Issue #85 (october-recovery). Source: `submissions/openai-20261028`. Paths without prefix are relative to `submission/`; `checks/…`, `docs/…` are relative to the review package root; "A §n" is the assessment text `assessment1.txt`.
Tags: **FORMAL** = transcribed from a Lean statement; **DERIVED** = reading of definitions/proofs in the files named; **ASSESSMENT** = assessment text.
`used`/`outside` = column `status` of `verification/declaration-usage.tsv`.

---

## 0. Notation (all FORMAL, definitions)

| object | Lean | pointer |
|---|---|---|
| block sizes $b_m$ odd, $\ge 3$; periods $L_p\in 4\mathbb N$, strictly increasing | `Schedule` | `YM/Lattice/Scale.lean:28-34` |
| $a_N=\big(\prod_{k<N} b_k\big)^{-1}$ | `Schedule.denominator`, `Schedule.a` | `Scale.lean:39,99` |
| side $\ell_{N,p}=L_p/a_N$, $\Lambda_{N,p}=(\mathbb Z/\ell_{N,p})^4$ | `Schedule.side`, `Site` | `Scale.lean:67` |
| $\rho_p=L_p/2$ | `Schedule.radius` | `Scale.lean:69` |
| $E(U)=\sum_{\square}\big(1-\mathrm{Re}\,\mathrm{tr}\,U_\square/\dim\big)$ | `Wilson.energy`, `wilsonEnergy` | `YM/Wilson/Law.lean:29`, `PublicWilson.lean:25` |
| $d\mu_{n,\beta}=Z^{-1}e^{-\beta E}\prod d\mathrm{Haar}$ | `prior`, `bare`, `partition`, `law` | `Law.lean:55,58,74,87` |
| $\langle F\rangle_{\beta}=\int F\,d\mu_{n,\beta}$ | `moment` | `Law.lean:99` |
| $\beta_{N,p}$ | `Family.beta N p := C.path.β N p N` | `YM/Source/Construction.lean:38` |
| insertion $O_{N,p}(v;x):\mathrm{Config}\to\mathbb C$, $v$ a token (degree $d$, coefficient vector) | `Family.O`, `Family.seen` | `Construction.lean:42`, `YM/Extraction/LatticeFamily.lean:26` |
| $G_{N,p}(v;r)=\big\langle\prod_{i=1}^n O_{N,p}(v_i;r_i)\big\rangle_{\beta_{N,p}}$, $r\in\Lambda_{N,p}^n$ | `Family.numeric`, `Family.num` | `LatticeFamily.lean:68,71` |
| $\tilde G_{N,p}(v;b)=G_{N,p}(v;b \bmod \ell_{N,p})$, $b\in(\mathbb Z^4)^n$ | `lifted` | `YM/Extraction/Integrate.lean:20` |
| $\tau_a(b)=(a\,b_i)_i\in(\mathbb R^4)^n$; $\mathrm{addr}_a(x)=\lceil x/a\rceil$ | `tag`, `address` | `YM/Extraction/Round.lean:57,18` |
| $\mathrm{conf}_n=\{x: x_i\ne x_j\ (i\ne j)\}$ | `conf` | `YM/Space/Configurations.lean:63` |
| $\mathrm{gen}_n=\{x:\forall \mu,\ x_i^\mu\ne x_j^\mu\ (i\ne j)\}\subset\mathrm{conf}_n$ | `generic`, `generic_conf` | `Configurations.lean:66,72` |
| $\mathrm{In}_{p}=\{x: \lvert x_i^\mu\rvert<\rho_p\}$ | `Inside` | `YM/Extraction/Patch.lean:19` |
| $\mathrm{NoHit}_p=\{x:\forall i\ne j\ \exists\mu,\ x_i^\mu-x_j^\mu\notin L_p\mathbb Z\}$ | `NoHit` | `Patch.lean:25` |
| $\mathrm{Cyc}_p=\{x:\forall i\ne j\ \forall\mu,\ x_i^\mu-x_j^\mu\notin L_p\mathbb Z\}$ | `Cyclic` | `Patch.lean:28` |
| test $t\in C_c^\infty(\mathrm{conf}_n;\mathbb C)$; suitable at $p$: $\mathrm{supp}\,t\subset \mathrm{In}_p$ | `Test`, `suitable` | `YM/Euclid/Test.lean:18`, `Patch.lean:31` |
| $C_{N,p}(v;t)=a_N^{4n}\sum_{r\in\Lambda_{N,p}^n}t(\text{place } r)\,G_{N,p}(v;r)$ | `Order.smears`, `WilsonFamily.smear` | `YM/Extraction/Limits.lean:26`, `PublicWilson.lean:79` |
| order $f=(\text{mesh},\text{per})$, two strictly increasing $\mathbb N\to\mathbb N$; $f\circ g$ componentwise | `Sequence`, `Order`, `Order.refine` | `YM/Extraction/Orders.lean:20,34,40` |
| "late": $\forall^\infty k\ \forall^\infty j:\ A(\text{mesh}_j,\text{per}_k)$ | `Order.late` | `Orders.lean:47` |
| table $S$: $S(v;x)$ multilinear in the coefficients of $v$ | `Table`, `Table.read` | `YM/Euclid/Table.lean:55,63` |

On $\mathrm{In}_p$: $\mathrm{NoHit}_p=\mathrm{conf}_n$, $\mathrm{Cyc}_p=\mathrm{gen}_n$ (`no_wrap_hit`, `no_wrap_tie`, `Patch.lean:47,59`). For compact $K$: $\forall^\infty p,\ K\subset \mathrm{In}_p$ (`room`, `Patch.lean:67`).

---

## 1. Statement of the infinite-volume limit (assessment Theorem 5.1)

**1.1 ASSESSMENT (A §5, Thm 5.1, eq. (10)).** For every strictly increasing $p:\mathbb N\to\mathbb N$ there is a strictly increasing $q$ and kernels $S^{\rm mix}(v;x)$, smooth on $\mathrm{conf}_n$, with $\lim_k S_{p(q(k))}(v;f)=\int f\,S^{\rm mix}(v;\cdot)$ for all finite label lists $v$ and $f\in C_c^\infty(\mathrm{conf}_n)$. Lean names cited there: `YangMills.Hierarchy.Properties.wilson`, `YangMills.Hierarchy.correlation`, `YangMills.Hierarchy.Reconstructed.smooth`.

**1.2 FORMAL (`Order.limits`, `Orders.lean:61`; `Order.Ordered`, `Limits.lean:32`; `WilsonFamily.Converges`, `PublicWilson.lean:85`).** $f.\mathrm{Ordered}\ C\ S$ :⇔ for all $n$, $v$, $t$:
1. $\forall^\infty k$: $t$ suitable at $\text{per}_k$;
2. $\exists\,\mathrm{row}:\mathbb N\to\mathbb C$ such that for every $p$ with $t$ suitable at $p$: $\lim_{j\to\infty}C_{\text{mesh}_j,p}(v;t)=\mathrm{row}(p)$, and
3. $\lim_{k\to\infty}\mathrm{row}(\text{per}_k)=\int t(x)\,S(v;x)\,dx$.

```lean
def Converges (volumeOrder : ℕ → ℕ)
    (unselected : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) : Prop :=
  ∀ n (v : Fin n → C.Token) (t : SeparatedTest n),
    (∀ᶠ k : ℕ in atTop, C.suitable (volumeOrder k) t) ∧ ∃ row : ℕ → ℂ,
    (∀ p, C.suitable p t → Tendsto (fun N => C.smear N p v t) atTop (𝓝 (row p))) ∧
    Tendsto (fun k => row (volumeOrder k)) atTop (𝓝 (∫ x, t x * unselected v x))
```

**1.3 FORMAL (`YM.Nonperturbative.Headline.WilsonExistence`, `YM/Nonperturbative/HeadlineSpec.lean:143-155`; proved by `YM.Nonperturbative.existence`, `Headlines.lean:19`; public form `YangMills.constructed`, `Construction.lean:15-31`).** For every gauge datum $G$ with simple Lie algebra and every $b>0$:
$$\exists C\ (\text{family, chosen first}):\ C.\texttt{path.levels.clock.kernel.penalty}=b\ \wedge\ C.\mathrm{Makes}\ \wedge\ \forall p:\mathrm{Order}\ \exists q:\mathrm{Order}\ \exists S\ \exists F:\mathrm{Final}\,C\,(p\circ q)\,S\ \dots:\ (\mathrm{full},(p\circ q).\mathrm{per}).\mathrm{Ordered}\ C\ S\ \wedge\ \mathrm{PositionsUV}\ C\ \mathrm{full}\ \wedge\dots$$
Quantifier order: $C$ before $p$; $q,S$ after $p$; one $S$ for all $n,v,t$. Mesh sequence in the conclusion is the identity (`Sequence.full`, `Orders.lean:27`). The Prop `WilsonExistence G hG b` takes `hG : G.Simple` and `b : ℝ` (`HeadlineSpec.lean:143`); $b>0$ is the hypothesis `hb` of `existence` (`Headlines.lean:19`); the first conjunct `penalty = b` is at `HeadlineSpec.lean:144`.

**1.4 FORMAL (`Hierarchy.Properties.wilson`, `ChallengeSpec.lean:177-178`; `YangMills.wilsonLimit`, `HierarchyBridge.lean:44`; `YangMills.fromWilson`, `WilsonBridge.lean:62`).** `(wilsonFamily C).Converges ((p∘q).per) (fun v => correlation none (project ∘ v))`, with `wilsonLaw = YM.Wilson.law` (`law_eq`, `WilsonBridge.lean:43`) and `finiteMoment = numeric` (`moment_eq`, `WilsonBridge.lean:49`).

**1.5 FORMAL (`Hierarchy.Reconstructed.smooth`, `ChallengeSpec.lean:129-130`).** For $s\in\{\text{none}\}\cup\text{Character}$ and every tag list $a$: $x\mapsto \mathrm{correlation}\ s\ a\ x$ is $C^\infty$ on `WilsonFamily.separated n` $=\mathrm{conf}_n$ (`PublicWilson.lean:59`). Internal form: `Table.Smooth` (`YM/Euclid/Table.lean:88`), field of `Table.Hierarchy` (`YM/Euclid/Words.lean:141-148`), field `Seed.kernel` (`YM/Spec/Closed.lean:24`).

**1.6 FORMAL (review side: `LatticeAndScale`, `checks/AcceptanceSpec.lean:34-59`).** Fields `ordered` (:46) $=$ (full, $o$.per).Ordered $C$ $S$; `public_limit` (:47); `positions_uv` (:48); `common_coupling` (:51) $\exists\beta_{\rm ref}>0\ \forall N,p:\ \beta_{N,p}(0)=\beta_{\rm ref}$; `shared_kinetic_paths` (:53).

**1.7 DERIVED (`docs/examples/OctoberChain.lean:154-167`).** No interchange of limits, no rate, no uniqueness across volume subsequences is asserted.

---

## 2. The bounds (11): formal content

**2.1 ASSESSMENT (A §5, eq. (11)).** For fixed labels and compact $K\subset\mathrm{conf}_n$ there is $p_0(K)$ with
$\sup_{p\ge p_0(K)}\sup_{x\in K}|S_p(v;x)|\le M_K$, $|S_p(v;x)-S_p(v;y)|\le\omega_K(|x-y|)$ ($p\ge p_0(K)$, $x,y\in K$), $\omega_K(r)\to0$. Mechanisms named: reflection positivity, chessboard estimates, transfer-operator representation, Cauchy estimates; input: control of the renormalized lattice observables uniformly in the spacing.

**2.2 FORMAL (`Bound`, `YM/Extraction/Integrate.lean:25-30`).** `Bound C g` :⇔
- (`cyclic`) $\forall n,v,p,\ \forall K$ compact $\subset\mathrm{NoHit}_p$: $\exists D\ge0\ \forall^\infty j\ \forall b\in(\mathbb Z^4)^n$: $\tau_{a_{N}}(b)\in K\Rightarrow|\tilde G_{N,p}(v;b)|\le D$, $N=\text{mesh}_j$;
- (`volume`) $\forall n,v,\ \forall K$ compact $\subset\mathrm{conf}_n$: $\exists D\ge0$: $\forall^\infty k\ \forall^\infty j$: $\forall b$: $\tau_{a_N}(b)\in K\Rightarrow|\tilde G_{N,p}(v;b)|\le D$, $N=\text{mesh}_j$, $p=\text{per}_k$.

```lean
structure Bound (C : Family G) (g : Order) : Prop where
  cyclic (n : ℕ) (v : Fin n → C.book.Token) (p : ℕ) (K : Set (Points n)) (hK : IsCompact K) (hv : K ⊆ NoHit C.S p n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ j : ℕ in atTop, ∀ b, tag (C.S.a (g.mesh j)) b ∈ K →
      ‖lifted C (g.mesh j) p v b‖ ≤ D
  volume (n : ℕ) (v : Fin n → C.book.Token) (K : Set (Points n)) (hp : IsCompact K) (hx : K ⊆ conf n) :
    ∃ D : ℝ, 0 ≤ D ∧ g.late (fun N p => ∀ b, tag (C.S.a N) b ∈ K → ‖lifted C N p v b‖ ≤ D)
```

**2.3 FORMAL (`LocalLattice`, `TransferLip`, `YM/Extraction/Lipschitz.lean:22-30`).** $\mathrm{LL}(K,v,\varepsilon,\delta,N,p)$ :⇔ $\forall b,u$: $\tau_{a_N}b,\tau_{a_N}u\in K$, $|\tau_{a_N}b-\tau_{a_N}u|<\delta\Rightarrow|\tilde G_{N,p}(v;b)-\tilde G_{N,p}(v;u)|<\varepsilon$. `TransferLip C f` :⇔
- (`grid`) $\forall p,n,\ K$ compact $\subset\mathrm{Cyc}_p$, $v$, $\varepsilon>0$: $\exists\delta>0\ \forall^\infty i$: $\mathrm{LL}(K,v,\varepsilon,\delta,\text{mesh}_i,p)$;
- (`expanding`) $\forall n,\ K$ compact $\subset\mathrm{gen}_n$, $v$, $\varepsilon>0$: $\exists\delta>0$: $f$.late $\mathrm{LL}(K,v,\varepsilon,\delta,\cdot,\cdot)$.

```lean
structure TransferLip : Prop where
  grid (p n : ℕ) (K : Set (Points n)) (h : IsCompact K) (hu : K ⊆ Cyclic C.S p n) (v : Fin n → C.book.Token)
      (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i : ℕ in atTop, LocalLattice C K v ε δ (f.mesh i) p
  expanding (n) (K : Set (Points n)) (h : IsCompact K) (hu : K ⊆ generic n) (v : Fin n → C.book.Token)
      (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ f.late (LocalLattice C K v ε δ)
```

**2.4 FORMAL.** `Around.size_done` (`YM/Extraction/Held.lean:120`, used): $C.\mathrm{Makes}\to\mathrm{CenteredBook}\ C\ f\to\mathrm{Bound}\ C\ f$. `Difference.completed` (`YM/Extraction/Equicontinuity.lean:181`, used): $C.\mathrm{Makes}\to\mathrm{CenteredBook}\ C\ f\to\mathrm{TransferLip}\ C\ f$.

**2.5 DERIVED (domain mismatch with A (11); files `Integrate.lean`, `Lipschitz.lean`, `Equicontinuity.lean`, `Gaps.lean`).** The sup bound is formal on compact $K\subset\mathrm{conf}_n$; the modulus is formal only on compact $K\subset\mathrm{gen}_n$ (no coordinate ties), and both are stated for the lattice functions $\tilde G_{N,p}$ in the order "$p$ large, then $N\ge N(p)$" (`late`). $p_0(K)$: `room` (`Patch.lean:67`), `Gaps.someGrows` / `Gaps.allGrows` (`YM/Extraction/Gaps.lean:129,119`): $\exists r>0\ \forall^\infty p\ \forall x\in K\ \forall i\ne j$: $\exists\mu$ (resp. $\forall\mu$) $\mathrm{dist}(x_j^\mu-x_i^\mu,L_p\mathbb Z)\ge r$. Transfer to the fixed-volume kernels $S_p$ is by pointwise mesh limits `Order.evaluated` (`Limits.lean:75`) and `le_of_tendsto` in `ring_bound` (`Integrate.lean:98`), `extendsBound` (`Lipschitz.lean:140`), `volume_oscillates` (`Lipschitz.lean:116`).

**2.6 DERIVED (constants; `Held.lean:74-132`, `Equicontinuity.lean:66-214`).**
- $M_K=A^n$: choose $r$ from `someGrows`, $m$ with $a_m<r$, $k\ge m$ with $6n\,a_k<a_m$ (`room_scale`, `Held.lean:116`), $A\ge0$ with $f$.late `imageBudget v A k` (`Held.lean:54,57`); then `fits_budget` (`Held.lean:74`): $|\tilde G_{N,p}(v;u)|\le A^n$.
- $\omega_K(s)=4n\cdot\dfrac{A^{n}}{R/4}\cdot s$ for $s\le\min(R/4,T)$: $T$ with $\overline{B}_T(K)\subset\mathrm{gen}_n$, $R$ from `allGrows` on $\overline B_T(K)$, $D$ with $a_D<R/4$, $A$ with $f$.late `Permit v A D` (`Equicontinuity.lean:48,51`); `comparable` (`Equicontinuity.lean:115`): for arity $n+1$, $|\tilde G(x)-\tilde G(y)|\le 4(n+1)\frac{A^{n+1}}{r}\,|\tau x-\tau y|$ when $|\tau x-\tau y|\le\min(r,t)$, obtained by $4(n+1)$ single-coordinate moves `stepTotal` (`Equicontinuity.lean:66`).

---

## 3. Input from the ultraviolet construction

**3.1 FORMAL (centered tiling; `Cells.center`, `YM/Cells/Packing.lean:34`; `Tiling`, `chamber`, `copy`, `rootTest`, `YM/Cells/Tiling.lean:19,36,222,226`).** For $m\le N$, $o\in\Lambda_{N,p}$: $T=\mathrm{center}(p,m\le N,o)$ tiles $\Lambda_{N,p}$ by cubes of side $a_m/a_N$ (fine sites), cells indexed by $\Lambda_{m,p}$, link-type seams, $o$ at the centre of cell $0$. For $F:\mathrm{Config}\to\mathbb C$ and a cell $c$, $\mathrm{copy}_c F=F\circ\mathrm{pull}(\omega_c,\tau_c)$, complex-conjugated iff an odd number of axes is reflected. 
$$\mathrm{rootTest}_{T,\beta}(F)=\Big|\Big\langle\prod_{c\in\Lambda_{m,p}}\mathrm{copy}_cF\Big\rangle_\beta\Big|^{1/|\Lambda_{m,p}|},\qquad |\Lambda_{m,p}|^{-1}=(a_m/L_p)^4\ \ (\texttt{root\_fraction},\ \texttt{Packing.lean:45}).$$

**3.2 FORMAL (`Interior`, `YM/Cells/Cut.lean:109-113`).** `Interior K F` :⇔ $F$ gauge invariant ∧ Borel ∧ depends only on links with both ends in $K$ ∧ $\sup_U|F(U)|<\infty$.

**3.3 FORMAL (`centeredBudget`, `Wcmain`, `YM/Extraction/Center.lean:21,38`).** $\mathrm{cB}(v,A,m,N,p)$ :⇔ $m\le N$ ∧ $\mathrm{ref}(\deg v)\le N$ ∧ $\forall o\in\Lambda_{N,p}$: `Interior` $(T_o.\mathrm{chamber}\ 0)\ (O_{N,p}(v;o))$ ∧ $\mathrm{rootTest}_{T_o,\beta_{N,p}}(O_{N,p}(v;o))\le A$, $T_o=\mathrm{center}(p,m\le N,o)$.
$$\texttt{Wcmain}\ C:\quad \forall d\ \forall R>0\ \forall\varepsilon>0\ \exists A\ge0\ \forall m\ge\mathrm{ref}(d)\ \forall^\infty N\ \forall p\ \forall v\in\mathrm{label}_d,\ \|v\|\le R:\ \ \mathrm{cB}\big(\langle d,v\rangle,\ A\,a_m^{-d-\varepsilon},\ m,N,p\big).$$

```lean
def Wcmain (C : Family G) := ∀ d (R ε : ℝ), 0 < R → 0 < ε → ∃ A : ℝ, 0 ≤ A ∧ ∀ m,
    C.ref d ≤ m → ∀ᶠ N in atTop, ∀ p, ∀ v : C.book.Ref d, ‖v‖ ≤ R →
    centeredBudget C ⟨d,v⟩ (A*C.S.a m^(-(d:ℝ)-ε)) m N p
```

**3.4 FORMAL (weaker forms consumed downstream).** `CenteredBook C f` (`Center.lean:25`): (`each`) $\forall v,p\ \forall^\infty m\ \exists A\ge0\ \forall^\infty j$: $\mathrm{cB}(v,A,m,\text{mesh}_j,p)$; (`expanding`) $\forall v\ \forall^\infty m\ \exists A\ge0$: $f$.late $\mathrm{cB}(v,A,m,\cdot,\cdot)$. `CellHyp C f` (`Packing.lean:68-79`): `all` $\forall N,p$: `Seam` $G\ \ell_{N,p}\ \beta_{N,p}$; `centered` $\forall d,\ \forall\varepsilon>0,\ \forall R>0\ \exists m_0\ge\mathrm{ref}\,d\ \exists A\ge 0\ \forall m\ge m_0\ \forall\eta>0$: $f$.late [$(N,p)\mapsto\ m\le N\ \wedge\ \forall v\in\mathrm{label}_d,\ \|v\|\le R\ \forall x\in\Lambda_{N,p}$: Interior$(\mathrm{center}(p,m\le N,x).\mathrm{chamber}\,0)(O_{N,p}(v;x))$ ∧ rootTest $\le A a_m^{-d-\varepsilon}+\eta$] (`hε : 0 < ε`, `hr : 0 < R`, `∃ h : m ≤ N`, `Packing.lean:75-79`). `CenterPort C f` (`Center.lean:30`) $=$ (`per` $=$ `CenteredBook.each`) ∧ `CellHyp`. Implications: `Wcmain.projects` (`Center.lean:42`, used): $C.\mathrm{Makes}\to\mathrm{Wcmain}\ C\to\forall f,\ \mathrm{CenterPort}\ C\ f$; `CenterPort.book` (`Center.lean:58`, used).

**3.5 FORMAL (producer of `Wcmain` on the `used` path: `MergeProof.Accent.gardena`, `YM/MergeProof/Gardens.lean:19`; `tent`, `YM/MergeProof/Balloon.lean:22`; `expense`, `Balloon.lean:20`; `coastwise`, `YM/MergeProof/Baskets.lean:36`; `occurs`, `YM/MergeProof/Glacier.lean:32`).** Context hypotheses, per lemma (Lean `include` lines): `tent` (`Balloon.lean:21`, `include B h H hx ha`): `B : Stock.Tabs C.path.levels`, `H : C.Makes`, `h : Geyser C W u ψ φ δ (fly C.path.levels) r D`, `hx : ∀ i, 1 ≤ r i`, `ha : 0 < a`. `gardena` (`Gardens.lean:18`, `include B h H hx`): the same without `0 < a`. `coastwise` (`Baskets.lean:19,35`, `include ha`, `include B`): only `0 < a` and `B : Stock.Tabs C.path.levels` (no `C.Makes`, no `Geyser`, no `hx`). `occurs` (`Glacier.lean:31`, `include h H`): only `H : C.Makes` and `h : Geyser …`; in `Glacier.lean` the letter `B` is a `Census V` (`Glacier.lean:11,32`), instantiated in `tent` by `Stock.census (Site (C.side m p))` (`Balloon.lean:26,38`). 
- `tent`: if `Stock.Tabs.opens levels 1 m k` ($m\le k$ and a cover-size inequality, `YM/Overlay/Prior.lean:23`), $\mathrm{ref}\,d\le m$, $k<N$, $\mathrm{coeffSize}(v)\le a$, then for every $p$
$$\mathrm{rootTest}_{\mathrm{center}(p,m\le N,0),\beta_{N,p}}\big(O_{N,p}(v;0)\big)\le\exp\Big((a_m/a_k)^4\,\mathrm{treasury}(k)+6-\log\mathrm{plumR}(d,a,k)\Big).$$
- `coastwise`: $G$ simple, `Mix.paidL C`, $u>0$ ⟹ $\forall^\infty m$: $\mathrm{expense}(a,m,k(m),d)\le(d+u)\log a_m^{-1}$, $k(m)$ = `Stock.Tabs.chosen`.
- `gardena`: $G$ simple, `Mix.paidL C` ⟹ `Wcmain C`; other sites $o$ via `Stock.translate_s` (`YM/Overlay/Terminal.lean:117`), interiority via `Stock.clear_interior` (`YM/Overlay/Supplier.lean:66`).
- `occurs`: under `hQ : k<N`, `hK : C.ref d ≤ k`, `hw : ∀ i, 0 < w i`, `hr : ∀ i, w i * moneys C d k N p (s i) ≤ fly C.path.levels d k`, `hp : Migrating C.path k p N o`, `hv : Occupancy (o k) (r k)`, `hx : Drake B (C.path.levels.budget k).B (o k)`, for every mode $i$: $\big|\big\langle\prod_{j\in i}U_j\big\rangle_{N,p}\big|\cdot\mathrm{toll}_w(i)\le\exp\big(|\Lambda_{k,p}|\,\mathrm{treasury}(k)+|V|\cdot6\big)$.

**3.6 DERIVED (`Balloon.lean:22-47`, `Terminal.lean:30-41`, `YM/Vac/Treasury.lean:29-59`).** The right side of `tent` contains no $N$ and no $p$. Mechanism: `occurs` gives an exponent proportional to $|\Lambda_{k,p}|$; `Stock.tallies` (`Terminal.lean:30`): $|\Lambda_{k,p}|=|\Lambda_{m,p}|(a_m/a_k)^4$; `Stock.spacer` (`Terminal.lean:37`) takes the $|\Lambda_{m,p}|$-th root. `Vac.treasury` (`Treasury.lean:29`) is a per-site number depending on the level only. The alternative route `Stock.Stops.centering` (`Supplier.lean:85`), `Stock.est` (`Terminal.lean:51`), `Overlay.Lane.pays` (`YM/Overlay/Engine.lean:87`), `Input.Metered.rootwise`, `Input.bank` (`YM/Overlay/Assembly.lean:24,33`) has the same shape and is marked `outside`.

**3.7 FORMAL (other inputs, all $\forall N,p$).** `Family.continuousO` (`Construction.lean:114`), `localO` (:109, footprint from the $N,p$-independent stencil of `localSection d`), `translation` (:71): no hypothesis. `invariant` (:104): hypothesis `C.Makes` only. `rotated` (:88, signed permutations), `reality` (:74), `constant` (:100, unit label ↦ 1): hypotheses `C.Makes` and $\mathrm{ref}(d)\le N$. `History.Conv.band` (`YM/RG/History.lean:213,218`; `Selected.represents`, :236, for $m\le N$): $\beta_{N,p}(m)\in[\hat\beta_m/2,2\hat\beta_m]$; `History.Running` (:229): $\forall\varepsilon\ \forall^\infty m\ \forall N,p,\ m\le N$: $|\beta_{N,p}(m)-\hat\beta_m|\le\varepsilon\log a_m^{-1}$; `Selected.reaches` (:239): $\beta_{N,p}(0)=\mathrm{bar}$; `Selected.path_shared` (:235).

**3.8 DERIVED (uniformity in the volume; files of 3.3–3.7, `YM/FullVolume/Profiles.lean`, `YM/FullVolume/Finale/Program.lean:22-43`).**
- Used uniformly in $p$: `Wcmain` ($\forall^\infty N\ \forall p$, constant $A$ independent of $m,N,p$); $\beta_{N,p}\ge0$; the structural properties 3.7.
- Not uniform in $p$ and not required to be: fixed-volume ultraviolet convergence `PositionsUV` (§7); its thresholds in $N$ may depend on $p$ (module docstring `Program.lean:26-31`).
- The compactness step consumes only the `late` forms 3.4.

---

## 4. Mechanisms

### 4.1 Reflection positivity

**FORMAL (`Cut`, `Cut.sector`, `Cut.reflect`, `Cut.pullC`, `Positive`, `YM/Cells/Cut.lean:40-72,116`).** A cut $C$ of $\Lambda_n$ ($n=2h$): axis `pos`, `baseLine`, kind ∈ {site, link}; sector = open half-torus; `pullC` = induced reflection on configurations.
$$\texttt{Positive}\ G\ \beta\ C:\quad\forall F,\ \mathrm{Interior}(C.\mathrm{sector})(F)\ \Rightarrow\ 0\le\big\langle F\cdot\overline{F\circ\mathrm{pullC}}\big\rangle_\beta .$$

**FORMAL (`Slice.reflected_positive`, `YM/Slice/Reflection.lean:98`, used).** $\forall n,G,C,\ \forall\beta\ge0$: `Positive G β C`.

**FORMAL (ingredients).** `Slice.positive_weight` (`YM/Slice/Positive.lean:28`): $\beta\ge0\Rightarrow$ $(X,Y)\mapsto w_\beta(X,Y,1)$ is a positive-definite kernel on leaf configurations; `Slice.step_positive` (`Positive.lean:81`): $\beta\ge0\Rightarrow$ `NNKernel (heat a β)`, $\mathrm{heat}_\beta(X,Y)=\int w_\beta(X,Y,u)\,du$ over the crossing links (`Positive.lean:54`); `Slice.portPos` (`YM/Slice/Gate.lean:94`): site cut ↦ kernel $\equiv1$ (`wall`, :75), link cut ↦ product of two heat kernels (`links`, :79).

**DERIVED (`Positive.lean:19-51`, `Reflection.lean:38-114`).** $w_\beta=e^{-\beta|\mathrm{Tile}|}\,e(X)e(Y)\exp\big(\tfrac{\beta}{\dim}\sum_{t}\mathrm{Re}\,\mathrm{tr}(X_tY_t^*)\big)$; positivity from the Gram form of $\mathrm{Re}\,\mathrm{tr}(XY^*)$ (`overlap`, :19) and `NNKernel.exp` (`YM/Analysis/Nonnegative.lean:90`). Proof of `reflected_positive`: rewrite $\langle\cdot\rangle_\beta=Z^{-1}\int e^{-\beta E}(\cdot)\,d\mathrm{prior}$ (`moment_formula`), disintegrate over seam data (`board`, `dwellM`), apply `NNKernel.integrated` (`link_positive`, :58); uses `H.localSites`, `H.borel`, `H.cost`, `partition_pos`; the field `H.gauge` is not used.

### 4.2 Chessboard estimate

**FORMAL (`Tiling.fold_both`, `YM/Cells/Polar.lean:94`; `cauchy`, :70; `schwarz`, :14).** If `Positive G β (T.bandCut p a)` and all $f_i,g_i$ are `Interior (T.chamber 0)`: $\ \mathrm{rootPower}(\mathrm{assign}_{p,a}(f,g))^2\le\mathrm{rootPower}(\mathrm{assign}_{p,a}(f,f))\cdot\mathrm{rootPower}(\mathrm{assign}_{p,a}(g,g))$, $\mathrm{rootPower}(F)=|\langle\prod_c\mathrm{copy}_cF_c\rangle_\beta|$.

**FORMAL (`Tiling.existence`, `YM/Cells/Flood.lean:110`).** If a predicate $Q$ on assignments $\mathrm{Cell}\to\alpha$ is preserved by all folds $F\mapsto\mathrm{assign}_{p,a}(F,F)$ and holds for some $f$, it holds for a constant assignment.

**FORMAL (`Tiling.tiles`, `YM/Cells/Chess.lean:80`; `Tiling.adds`, :108; `Seam`, `laws`, `YM/Cells/Certificate.lean:14,21`).**
```lean
theorem tiles (h : ∀ p a, Positive G β (T.bandCut p a)) (F : T.Cell → Config G n → ℂ) (H : ∀ p, Interior (T.chamber 0) (F p)) :
    T.rootPower β F ≤ ∏ i : T.Cell, T.rootTest β (F i)
```
`adds`: $\mathrm{rootTest}(F+P)\le\mathrm{rootTest}(F)+\mathrm{rootTest}(P)$. `Seam G n β` = (all cuts positive) ∧ (`tiles` for every tiling) ∧ (`adds`). `laws`: $0\le\beta\Rightarrow$ `Seam G n β`.

**FORMAL (`Cells.seamless`, `Packing.lean:81`).** $C.\mathrm{Makes}\Rightarrow\forall N,p$: `Seam G (C.side N p) (C.beta N p)`; proof: $0\le\hat\beta_N/2\le\beta_{N,p}$ from `band.1` and `fits.delayed`.

**FORMAL (`Tiling.planted`, `YM/Cells/Embedded.lean:25`).** `Seam`, $c:\iota\hookrightarrow\mathrm{Cell}$ injective, $v_i$ `Interior (T.chamber 0)`: $|\langle\prod_{i\in\iota}\mathrm{copy}_{c(i)}v_i\rangle_\beta|\le\prod_i\mathrm{rootTest}_\beta(v_i)$. Proof pads empty cells with $1$, `root_one` (:17).

**FORMAL (`Tiling.pathway`, `YM/Cells/Slide.lean:89`).** `Seam`; $F_{u+1}=F_u\circ\mathrm{translate}(e_b)$, all $F_u$ ($u\le s$) interior; $\mathrm{rootTest}(F_0),\mathrm{rootTest}(F_s)\le A$ ⟹ $\mathrm{rootTest}(F_u)\le A$ for $u\le s$.

**FORMAL (uncentred points: `Around.fits_budget`, `Held.lean:74`; `Around.interior_from`, `swept`, `YM/Extraction/Around.lean:95,57`).** `fits_budget`: $C.\mathrm{Makes}$; $W$ with $\forall x\in W$: `someFine p r x`; $a_m<r$; $m\le k$; $6n\,a_k<a_m$; `imageBudget v A k N p`; $\tau_{a_N}u\in W$ ⟹ $|\tilde G_{N,p}(v;u)|\le A^n$.

**DERIVED (`Held.lean:74-114`, `YM/Cells/Proximity.lean:53`).** A common translate of the level-$m$ tiling puts every $x_i$ at margin $\ge3a_k/a_N$ inside its cell (`fits_together`); separation $r>a_m$ forces distinct cells; each insertion is rewritten as a copy of a transformed token placed in cell $0$ (`Spin.uses`, `Around.lean:42`); `planted` bounds the product; `interior_from`+`pathway`+`swept` bound each rootTest at a non-central site by the centred budgets at level $k$ of the transformed tokens `Spin.token (v i) (s,c)`, $s$ a signed permutation, $c$ a conjugation flag (`Spin.token`, `Around.lean:24`; `imageBudget`, `Held.lean:54`).

### 4.3 Transfer-operator representation

**FORMAL (`Brick`, `Brick.value`, `Brick.pulse`, `Time.word`, `Time.cores`, `YM/Slice/Sequence.lean:16-55`; `TimeKernel.cycle`, `closed`, `YM/TimeKernel/Trace.lean:25,76`).** A brick $B$ in direction $a$ of width $w$ is a continuous function of the field in a slab of $w$ time-steps; $B.\mathrm{value}(t)$ places it at time $t$; `word` = product of consecutive bricks; $\mathrm{closed}_\mu(k_1,\dots,k_M)=\int\prod_i k_i(x_i,x_{i+1})\prod d\mu(x_i)$ (cyclic).

**FORMAL (`Time.closed_eval`, `Sequence.lean:155`, used; `Time.partition_seen`, `YM/Slice/Calendar.lean:34`).** If $\mathrm{duration}(B)=n$ (torus length in direction $a$): $\ Z_{n,\beta}\cdot\langle\mathrm{word}\ B\ b\rangle_\beta=\mathrm{closed}_{\mathrm{trans}}(\mathrm{cores}\ B\ \beta)$; $\ \mathrm{closed}(\mathrm{heat}_\beta^{\ \times n})=Z_{n,\beta}$.

**FORMAL (`Time.selects`, `YM/Slice/Resident.lean:74`).** $k$ continuous, local on $\{x:(x^a-b)\bmod n<m+1\}$, $m+1<n$ ⟹ $\exists B$, width $m+1$, $k=B.\mathrm{value}(b)$.

**FORMAL (`Tiling.enough`, `YM/Cells/Present.lean:76`, used).** `Seam G n β`; axis $a$; $t\in\mathbb Z/n$, $o\in\Lambda_n$ with $t+T.\mathrm{side}=o^a$ (`hq`); brick $B$ in direction $a$ of width $2\cdot T.\mathrm{side}$; $(p+p)\cdot B.\mathrm{width}=n$, $p>0$; $F=B.\mathrm{value}(t)$, $J=\overline{F\circ\mathrm{pullC}}$ for the cut `T.locus a o` (`Present.lean:48`: `T.bandCut 0 a` with `baseLine := o a`, `kind := .site`, i.e. the site reflection $x^a\mapsto 2o^a-x^a$), both `Interior (T.chamber 0)`, $\mathrm{rootTest}_\beta F\le A$, $\mathrm{rootTest}_\beta J\le A$ ⟹
$$\big|\big\langle\mathrm{word}\,(\mathrm{column}\ B\ p)\ t\big\rangle_\beta\big|^{1/(2p)}\le A,\qquad \mathrm{column}\ B\ p=(\theta B,B)^{\times p}\ \ (\texttt{Calendar.lean:61}).$$

### 4.4 Trace Hölder inequality and Cauchy estimate

**FORMAL (`Holder.convexStrip`, `YM/Complex/Holder.lean:130`; `holder_core`, :73).** For `Flex` families $V_i$ (entire, $\|V_i(z)\|_{op}\le1$ on $0\le\mathrm{Re}\,z\le1$, $|\mathrm{Tr}(V_i(z)C)|\le1$ for $\mathrm{Re}\,z=1$, $\|C\|\le 1$) and $h_i$ with $\mathrm{Re}\,h_i\in[0,1]$, $\sum\mathrm{Re}\,h_i=1$: $|\mathrm{Tr}\prod_iV_i(h_i)|\le1$. Proof by `norm_le_interp_of_mem_verticalClosedStrip₀₁'` (Hadamard three lines).

**FORMAL (`Holder.estimation`, `YM/Complex/Gaps.lean:124`; `rate`, `paysNorm`, `Q`, `cost`, :105-112, :37).** $X\succeq0$, $p,N>0$, $\mathrm{Re}\,v_i\ge0$, $\frac{n}{2p}+\frac1N\sum\mathrm{Re}\,v_i=1$, $\mathrm{Tr}X^N>0$; complex powers $X^{v}$ := `Holder.leap` (:22, spectral calculus):
$$\Big|\mathrm{Tr}\prod_{i=1}^n b_iX^{v_i}\Big|\le\prod_i\big|\mathrm{Tr}(b_i^*b_i)^p\big|^{1/(2p)}\cdot(\mathrm{Tr}X^N)^{1-n/(2p)}=:\mathrm{cost}(X,b,p,N).$$

**FORMAL (`Holder.finite_lip`, `Gaps.lean:170`, used).**
```lean
theorem finite_lip {X : M ι} (h : X.PosSemidef) (b : Fin n → M ι) {N width p m : ℕ}
    (he : N=(p+p)*width) (hp : 0 < p) (hw : 0 < width) (hz : 0 < Q X N)
    {Y Z : Fin n → ℕ} (hY : n*width+∑ i, Y i=N)
    (i j : Fin n) (hij : i≠j) (hu : Y i+m=Z i) (hv : Z j+m=Y j)
    (hm : ∀ a : Fin n, a≠i → a≠j → Y a=Z a)
    (r : ℝ) (hr : 0<r) (hO : ∀ i : Fin n, 2*r < Y i) (hs : (m:ℝ) ≤ r) :
    ‖(combine (fun i => b i*X^Z i)).trace-(combine (fun i => b i*X^Y i)).trace‖ ≤ cost X b p N / r * m
```
**DERIVED (`Gaps.lean:176-229`).** $F(z)=\mathrm{Tr}\prod_i b_iX^{Y_i+z(\delta_{i}-\delta_{j})}$ is entire (`leap_smooth`), $|F|\le\mathrm{cost}$ on $|z|\le2r$ (`estimation`), $|F'|\le\mathrm{cost}/r$ on $|z|\le r$ by `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, then the mean-value inequality on $[0,m]$.

**FORMAL (`TimeKernel.passage`, `YM/TimeKernel/Unit.lean:76`, used).** $T$ positive-definite continuous kernel on a compact second-countable metric space with a finite Borel measure $\mu$, $B_i$ continuous kernels, $N=2p\cdot w$, $\mathrm{closed}(T^{\times N})=R>0$, gap lists $Y,Z$ as in `finite_lip`, $\|\mathrm{closed}((B_i^*,B_i)^{\times p})\|^{1/(2p)}\le K_iR^{1/(2p)}$ ⟹ $|\mathrm{closed}(\mathrm{along}\ T\ B\ Z)-\mathrm{closed}(\mathrm{along}\ T\ B\ Y)|\le R\,(\prod K_i)\,m/r$. Proof: quadrature matrices `sample` (`Trace.lean:81`), positive semidefinite by `safe` (:90), convergence `learns` (:109).

**FORMAL (`Time.powering`, `Calendar.lean:72`; `Time.organized`, `YM/Slice/Ordered.lean:68`, used).** $\beta\ge0$; bricks $B_0,\dots,B_m$ of common width $w$, $n=2pw$, $p>0$, $m>0$; times $x_i$ cyclically ordered with $w+2r<(x_j-x_i)\bmod n$ for $i\ne j$, $r>0$; $\ell\le r$; $|\langle\mathrm{word}(\mathrm{column}\ B_i\ p)\,x_i\rangle_\beta|^{1/(2p)}\le K_i$ ⟹
$$\Big|\Big\langle\prod_iB_i.\mathrm{value}(x_i+\ell\,\delta_{i0})\Big\rangle_\beta-\Big\langle\prod_iB_i.\mathrm{value}(x_i)\Big\rangle_\beta\Big|\le\frac{\prod_iK_i}{r}\,\ell .$$

**FORMAL (`Difference.primitive`, `YM/Extraction/Difference.lean:90`, used).** $C.\mathrm{Makes}$; axis $a$; $v:\mathrm{Fin}(m+1)\to$ tokens, $m>0$, $\mathrm{ref}\le N$; $D\le N$, $d=a_D/a_N$; $x\in\Lambda_{N,p}^{m+1}$ with $2d+2r<(x_j^a-x_i^a)\bmod\ell_{N,p}$ for $i\ne j$, $r>0$; for each $i$ and $w\in\{v_i,\theta_av_i\}$: `Interior` at the level-$D$ centred cell of $x_i$ and rootTest $\le c_i$; $\ell\le r$ ⟹
$$\big|G_{N,p}(v;x+\ell e_a\delta_{\cdot u})-G_{N,p}(v;x)\big|\le\frac{\prod_ic_i}{r}\,\ell .$$
**DERIVED (`Difference.lean:37-145`).** `reading` (:51) turns each insertion into a brick of width $2d$ (`selects`) and bounds its column norm by `enough` with the reflected token $\theta_av$ = `reflectedToken` (`YM/Euclid/Register.lean:93`, identity `stars`, :37); `chrono` (:24) sorts the points cyclically with the moving one first; `organized` concludes. The hypothesis is a separation in the moved direction $a$ for all pairs, hence $\mathrm{gen}_n$ (via `allFine`, `gridAxis`, `Gaps.lean:25,160`) in 2.3.

---

## 5. Arzelà–Ascoli extraction

**FORMAL (`simultaneous`, `collect`, `YM/Extraction/Simultaneous.lean:21,37`).** $\iota$ countable, $X_i$ first countable, $K_i\subset X_i$ compact, $T_i:\mathbb N\to X_i$ with $\forall^\infty j\ T_i(j)\in K_i$ ⟹ $\exists$ one strictly increasing $t$ and $y_i\in K_i$: $\forall i$, $T_i(t_j)\to y_i$ (Tychonoff: `isCompact_pi_infinite`).

**FORMAL (`oscillation`, `Meets`, `growFrom`, `localAscoli`, `YM/Extraction/Tame.lean:20,28,35,100`).** `oscillation U S` :⇔ $\forall K\subset U$ compact $\forall\varepsilon>0\ \exists\delta>0\ \forall^\infty i\ \forall x,y\in K$: $|x-y|<\delta\Rightarrow|S_i(x)-S_i(y)|<\varepsilon$. `Meets U T S` :⇔ $S$ continuous on $U$ ∧ $T_i\to S$ uniformly on compact subsets of $U$.
```lean
lemma localAscoli {ι : Type*} [Countable ι] (Y : ι → Type*) [∀ i, MetricSpace (Y i)] [∀ i, LocallyCompactSpace (Y i)]
    [∀ i, SecondCountableTopology (Y i)] (U : (i : ι) → Set (Y i)) (hU : ∀ i, IsOpen (U i))
    (T : ∀ i, ℕ → Y i → ℂ) (h : ∀ i, oscillation (U i) (T i))
    (H : ∀ i x, x ∈ U i → ∃ D : ℝ, ∀ᶠ j : ℕ in atTop, ‖T i j x‖ ≤ D) :
    ∃ t : Sequence, ∃ g : ∀ i, (Y i) → ℂ, ∀ i, Meets (U i) (fun j => T i (t j)) (g i)
```
No continuity of the $T_i(j,\cdot)$ is assumed (step functions allowed).

**FORMAL (`extendCut`, `each_oscillates`, `setMeshes`, `Lipschitz.lean:41,51,78`).** $E_{N,p}(v;x)=G_{N,p}(v;\mathrm{addr}_{a_N}(x)\bmod\ell_{N,p})$. `setMeshes`: `TransferLip C f` ∧ `Bound C f` ⟹ $\exists t,\ \exists P:\mathbb N\to\mathrm{Table}$: $(f\circ(t,\mathrm{id})).\mathrm{Meshes}\ C\ P$. Index set $\mathbb N\times\mathrm{Indices}$ (all $p$, all arities, degrees and basis labels; `Indices`, `YM/Extraction/Stencil.lean:48`); domains $\mathrm{Cyc}_p$.

**FORMAL (`Meshes`, `VolumePoints`, `PointLimits`, `Limits.lean:57,64,68`).** `Meshes`: $P_p(v;\cdot)$ continuous on $\mathrm{Cyc}_p$, and $\forall K\subset\mathrm{Cyc}_p$ compact, $\varepsilon>0$: $\forall^\infty i$, for all lattice points of level $\text{mesh}_i$ in $K$: $|G_{\text{mesh}_i,p}-P_p|<\varepsilon$. `VolumePoints`: $\forall K\subset\mathrm{gen}_n$ compact, $v$, $\varepsilon$: $\forall^\infty i\ \forall x\in K$: $|P_{\text{per}_i}(v;x)-S(v;x)|<\varepsilon$.

**FORMAL (`RawLimits`, `first_surface`, `Lipschitz.lean:156,166`; `crops`, `Held.lean:136`, used).** `RawLimits C f S P` = (`regular`: $S(v;\cdot)$ continuous on $\mathrm{gen}_n$) ∧ `Meshes` ∧ `VolumePoints` ∧ `Ordered`.
$$\texttt{first\_surface}:\ \mathrm{TransferLip}\ C\ f\to\mathrm{Bound}\ C\ f\to\exists g\ \exists S\ \exists P:\ \mathrm{RawLimits}\ C\ (f\circ g)\ S\ P .$$
$$\texttt{crops}:\ C.\mathrm{Makes}\to\mathrm{CenterPort}\ C\ f\to\exists g\ \exists S\ \exists P:\ \mathrm{RawLimits}\ C\ (f\circ g)\ S\ P .$$
**DERIVED (`Lipschitz.lean:166-184`).** Two applications of `localAscoli`: first in the mesh index for all $(p,\text{index})$ on $\mathrm{Cyc}_p$ (subsequence $t$), then in the period index for all indices on $\mathrm{gen}_n$ (subsequence $u$; hypotheses `volume_oscillates`, :116, and `extendsBound`, :140); $g=(t,u)$. One subsequence for all correlation functions: countability of `Indices` plus multilinear reconstruction `components`, `fitted`, `knobs` (`Stencil.lean:55,69,72`).

**FORMAL (integrated form: `Order.intraperiod`, `ordinary`, `poses`, `Integrate.lean:66,115,155`).** `Bound C f` ∧ `Meshes` ∧ $t$ suitable at $p$ ⟹ $t\,P_p(v;\cdot)\in L^1$ and $C_{\text{mesh}_j,p}(v;t)\to\int tP_p(v;\cdot)$. `Bound` ∧ `Meshes` ∧ `VolumePoints` ⟹ $t\,S(v;\cdot)\in L^1$ and $\int tP_{\text{per}_i}(v;\cdot)\to\int tS(v;\cdot)$. `poses`: `Bound C f` ∧ `PointLimits C S` ⟹ `Ordered C S`.
**DERIVED (`Integrate.lean:66-153`, `YM/Extraction/StepSum.lean:63-89`, `YM/Extraction/Ties.lean:34,44`).** $C_{N,p}(v;t)$ is exactly the integral of a step function (`exactSmear`, `stair_integral`); dominated convergence with majorant $\sup|t|\cdot D\cdot1_{\mathrm{Fund}_p}$ in `intraperiod` (`Integrate.lean:72`, $D$ from `Bound.cyclic` on $\mathrm{supp}\,t$, `Fund` = right-closed fundamental cell, `Round.lean:55`) and $\sup|t|\cdot D\cdot1_{\mathrm{supp}\,t}$ in `ordinary` (`Integrate.lean:125`, $D$ from `ring_bound`, i.e. `Bound.volume`); pointwise convergence off the null sets $\mathrm{Cyc}_p^c$, $\mathrm{gen}_n^c$ (`almostCyclic`, `almostGeneric`).

**FORMAL (stability under refinement).** `Order.retained` (`Orders.lean:66`), `Order.upon` (`Limits.lean:39`), `Bound.further` (`Integrate.lean:32`), `further` (`Lipschitz.lean:32`), `copy_down` (`Lipschitz.lean:162`), `Cells.recur` (`Packing.lean:86`), `Final.onward` (`Spec/Closed.lean:80`). Uniqueness of an ordered limit along a fixed order: `Order.unique` (`Orders.lean:70`), `Order.determined` (`Limits.lean:47`).

---

## 6. From $\mathrm{gen}_n$ to $\mathrm{conf}_n$; properties of the limit

**FORMAL (`Dash.Loc`, `currents`, `Hidden`, `YM/Dash/Twist.lean:56,58,94`; `aggregate`, `YM/Dash/Regular.lean:91`; `awake`, `YM/Dash/Slew.lean:26`).** `Loc K`: $fK\in L^1$ for all tests $f$. `currents K H i a`: $\int fH=-\int(\partial_{i,a}f)K$ for all tests. `aggregate`: `Loc K`, $\forall k,p,a$ `Hidden p a k K` (Fourier-decay of order $k$ of $fK$ in each coordinate), $K$ continuous on $\mathrm{gen}_n$ ⟹ $\exists g\in C^\infty(\mathrm{conf}_n)$, $g=K$ on $\mathrm{gen}_n$. `awake`: `Live S` (:13), `old S` (:15, continuity on $\mathrm{gen}_n$), `closeBy S` (:17: $\forall v,i,a\ \exists w$: `currents (S(v;·)) (S(w;·)) i a`) ⟹ $\exists T$: $T=S$ on $\mathrm{gen}_n$ (`matchReg`, :20) ∧ `T.Smooth`.

**FORMAL (`RawLimits.ready`, `Lipschitz.lean:194`).** `Bound C f`, `RawLimits C f S P`, `T.Smooth`, $S=T$ on $\mathrm{gen}_n$ ⟹ `RawLimits C f T P`.

**DERIVED (`YM/Dash/Inert.lean:55-96`, `YM/Org/Input.lean:83-114`, `YM/Bid/Drops.lean:54-97`, `YM/Next/RANK/Beam.lean:153-185`, `YM/MergeProof/Powder.lean:48-71`).** Smoothness across coordinate ties is not produced by the compactness step. Chain on the `used` path: `Accent.rated` (`Powder.lean:48`) calls `crops`, then `Beam.arriving_seed` → `Bid.arriving` (`Live S` from `Order.ordinary`) → `Spans` (`Inert.lean:55`: rank/shortage and test-plan data for a `Bin S`) → `lifts_model` (:71) → `MonitorOps.Wakes.through_ties` (:89) gives `closeBy S` with $w=$ a degree-$(d+1)$ label → `Arrives.serves` (`Input.lean:101`) applies `awake` and `RawLimits.ready` → `Bid.healthy` (`Drops.lean:91`) → `Cleaner.stay` (`Input.lean:113`) = `Order.assembles` → `Seed` (`Spec/Closed.lean:20`).

**FORMAL (`Order.limits_basic`, `spin`, `homogeneous`, `YM/Extraction/Inherited.lean:151,124,83`; `realPositive`, `assembles`, `YM/Extraction/Harvest.lean:46,62`).** Hypotheses $C.\mathrm{Makes}$, `S.Smooth`, `f.PointLimits C S`: $S$ is permutation symmetric, normalized, unital (`Table.Basic`, `Table.lean:75`); invariant under signed permutations with label action and under conjugation (`RealSpin`, :80); translation invariant (`Homogeneous`, :86). `realPositive`: `f.Ordered C S`, $C.\mathrm{Makes}$, symmetric, smooth ⟹ `S.RPSmear` (`Words.lean:136`): for every axis $a$, positive-time tests $w_i$ (`PastTest`, :127) and $c\in\mathbb C^m$: $0\le\sum_{i,j}\bar c_ic_j\int\overline{w_i}\otimes w_j\cdot S(\theta_a\cdot,\cdot)$. `assembles`: + `S.Capped` ⟹ `S.Hierarchy`.
**DERIVED (`Harvest.lean:46-60`, `YM/Extraction/Pairs.lean:104`, `YM/Extraction/Banks.lean:19-102`, `Inherited.lean:39-193`).** Symmetries: equality on the dense lattice points of $\mathrm{gen}_n$ by uniqueness of the double limit (`inPatch`, :39) and the exact lattice identities `Family.oriented`, `anchored`, `real_eval` (`LatticeFamily.lean:74,87,93`), then continuity (`equal`, `denseGrid`). Positivity: `at_cut` identifies $C_{N,p}(\theta v\,v';\bar w\otimes w')$ with the lattice form at the site cut through $0$ (`Banks.plane`), `Banks.kept` gives interiority eventually along $f$, `seamless … .positive` gives nonnegativity, `ge_of_tendsto`.

**FORMAL (`Table.Capped`, `Table.lean:97`; `Bid.D05`, `Drops.lean:70`; `Bid.B10`, `YM/Bid/Phase.lean:101`).** `Capped`: $\forall n,d,v,j\ \exists A\in\mathbb N,C\ge0\ \forall r\in(0,1]\ \forall x$ `spaced r x`: $\|D^jS(v;\cdot)(x)\|\le Cr^{-A}$. `D05`, `B10` are `def … : Prop` (named statements, not theorems). `D05` := $\forall G,C,S,F$: $C.\mathrm{Makes}\to\mathrm{CenterPort}\ C\ F\to S.\mathrm{Smooth}\to F.\mathrm{PointLimits}\ C\ S\to\mathrm{OneCap}\ S$; `OneCap S` (`Phase.lean:97`) is `Capped` with $j=0$. `B10` := $\forall S,T,W$: `T.respects S → T.Smooth → T.Basic → W.Inclusions T → W.Derivatives T → OneCap T → T.Capped`. Proved instances: `Work.D05.answer : YM.Bid.D05` (`YM/Work/D05.lean:160`, used), `Work.B10.answer : YM.Bid.B10` (`YM/Work/B10.lean:95`, used). `Bid.healthy` (`Drops.lean:91`) takes `(B : D05) (D : B10) (R : D06)` as hypotheses and `Bid.arriving` (`Drops.lean:85`) takes `D01`–`D04`; both sets are discharged by the `Work.*.answer` theorems in `Beam.arriving_seed` (`YM/Next/RANK/Beam.lean:174,178`).
**DERIVED (`YM/Work/D05.lean:1-60`).** `OneCap` uses the power form $A\,a_k^{-D}$ of the centred budget (`centered_power`, :26, from `CellHyp.centered`) in `fits_budget`.

---

## 7. Full mesh sequence

**FORMAL (`FullVolume.PositionsUV`, `YM/FullVolume/Profiles.lean:25-36`).** `PositionsUV C e` :⇔ $\forall p,n,v\ \exists f_{p}:(\mathbb R^4)^n\to\mathbb C$, $C^\infty$ on $\mathrm{NoHit}_p$, with $\forall t$ suitable at $p$: $C_{e_j,p}(v;t)\to\int tf_p$, and for every finite list $l$ of difference directions: difference quotients of $\tilde G_{e_j,p}$ converge locally uniformly on $\mathrm{NoHit}_p$ to the corresponding derivative of $f_p$ (`Cluster`, `Meets`), with integrated convergence.

**FORMAL (`FullVolume.Final.from_spec`, `YM/FullVolume/Finale/Program.lean:117`, used).** `Nonempty (Spec.Final R.family f S)` ∧ `PositionsUV R.family Sequence.full` ⟹ `(Order.mk Sequence.full f.per).Ordered R.family S`. Proof: `tendsto_nhds_unique` between the full-sequence row limit and the subsequential one.

**FORMAL (`FullVolume.printed`, `Profiles.lean:52`; `positioned`, :42).** `printed`: $G$ simple, `R : Run G`, `Nonempty (Spec.Final R.family f S)` ⟹ `PositionsUV R.family f.mesh` (pointwise Cauchy input from `Seed.generic` via `Order.evaluated`). `positioned`: `FixedBounds C` ∧ `Purchased C e` ⟹ `PositionsUV C e`. Status in `verification/declaration-usage.tsv`: `printed` is `outside`; `positioned` is `used` (immediate user `YM.PhysicalNext.Repeat.Legato.Campaign.realUV`, `YM/FullVolume/Fields/Filled.lean:45`, which applies it with $e=$ `Sequence.full`).

**DERIVED (`Program.lean:128-164`, `YM/Nonperturbative/Continuum.lean:28-48`).** The headline order is assembled as: `crops` (subsequence in mesh and period) → `Seed`/`Final` on $f\circ g$ → `PositionsUV … full` (`realUV`, `YM/FullVolume/Fields/Filled.lean:45`) → `from_spec`. $S_p$ of A (8)–(9) is $f_p$ here. For $t$ suitable at $p$, $\int tP_p=\int tf_p$ (both are limits of $C_{N,p}(v;t)$: `intraperiod` along $f$.mesh, `PositionsUV` along the full sequence); no Lean lemma equating $P_p$ and $f_p$ pointwise was located.

---

## 8. Review-side checks named in the seeds

**FORMAL (`checks/ReflectionPositivity.lean:17,37,48`).** `compact_reflection_positive`, `reflection_positive_family`, `E2_reflection_positive`: positivity of the OS form of the selected phase's centred stress-trace Schwinger functions, from `(F.phase.phase.states F.α.atPoint).onTests.2` (the `RPSmear` field of the selected state's hierarchy) and compact cut-off approximation. `checks/ReflectionTransport.lean:117` `compact_reflection_entry`: entrywise identification with `Table.smeared`. `checks/ImportedReflectionApproximation.lean:12,39,140,175`: support-preserving compact cut-offs of Schwartz functions and continuity of the reflected tensor product.
**DERIVED.** These concern the selected phase after the phase decomposition, not the volume limit; their only link to this area is `RPSmear` (§6).

---

## 9. `YM/Further/PHYSICAL_PERIOD_LIMIT_F933` (seed)

**FORMAL (`Loom.statement`, `Loom.spinning`, `YM/Further/PHYSICAL_PERIOD_LIMIT_F933/Loom.lean:22,65-74`, used).** For matrix families $F$ (indices $\beta$, large torus), $G$ (indices $\alpha$, small torus) related by an $M$-fold covering $\pi:\beta\to\alpha$ (`Fold π M`; `Every π (F x) (G x)` for $x$ near $0$), site map $l:\beta\to\Lambda_s$ with `Multiplicity l K` and `Reserved l π N`, `Faces F 0`, `Faces G 0`, $\det F(0)\ne0$, $\det G(0)\ne0$, scalars $y,z$ analytic at $0$ with $y=Mz$ near $0$, $d>0$, $T,Q,B\ge0$, sealed bounds `Sealed l d (F 0)⁻¹ B`, `Sealed l d (delta u F 0) T`, `Sealed l d (delta v F 0) T`, `Sealed l d (delta u (delta v F) 0) Q`; with `statement F a x := (1/2) log det F(x) − a(x)` (`Loom.lean:22`):
$$\Big|M\,\partial_u\partial_v\big(\tfrac12\log\det G-z\big)(0)-\partial_u\partial_v\big(\tfrac12\log\det F-y\big)(0)\Big|\le|\beta|\cdot\mathrm{spending}(K,T,Q,B,d)\cdot e^{-(d/8)N}.$$
**DERIVED (module docstrings of the 51 files; `verification/module-usage.tsv`).** The directory compares one-loop (log-determinant) data of the renormalization step between tori of different period ("exponential period error", `Shingle.lean`, `Loom.lean`). 19 of 51 modules have `used` declarations (`Loom` 8/8, `Jacobi` 28/38, `Macrame` 41/57, `Tracery` 40/57, `FreeRanks` 27/29, `Shingle` 21/28, `RoofTile` 22/36, …); consumers are in `YM.PhysicalNext.Repeat.*` and `YM.Trace.*`. It belongs to the ultraviolet step (period-independence of the coupling flow, cf. `History.Running` $\forall N,p$), not to the compactness argument of §§2–5.

---

## 10. Dependence on the pure-gauge measure

**(i) Positivity of the Boltzmann weight / probability measure.**
- `bare_pos` (`YM/Wilson/Law.lean:59`), `partition_pos` (:76), `IsProbabilityMeasure (law G n β)` (:89), `moment_formula` (:110).
- `Slice.reflected_positive` (`YM/Slice/Reflection.lean:105-114`): rewriting through `moment_formula`, `partition_pos`, final `mul_nonneg`.
- `Slice.positive_weight` (`YM/Slice/Positive.lean:28-51`): the slab weight is a real exponential, positive-definite kernel for $\beta\ge0$.
- `Time.powering` (`YM/Slice/Calendar.lean:84-100`): $R=Z>0$ and division by $R$; `Time.partition_seen` (:34-38) uses `probReal_univ`.
- `TimeKernel.passage` (`YM/TimeKernel/Unit.lean:77`): hypothesis $\mathrm{closed}(T^{\times N})=R>0$; `Holder.finite_lip` (`YM/Complex/Gaps.lean:171`): $0<\mathrm{Tr}X^N$.
- `Tiling.root_one` (`YM/Cells/Embedded.lean:17`): $\langle1\rangle=1$; used in `planted` (:25-38).
- `Interior.integrable` (`YM/Cells/Interior.lean:17`): bounded ⟹ integrable.
- Dominated convergence with moment bounds: `Order.intraperiod`, `Order.ordinary` (`YM/Extraction/Integrate.lean:66,115`).
- Ultraviolet input: `Overlay.beta_positive` in `occurs` (`YM/MergeProof/Glacier.lean:34`); `Lane.from_` (`YM/Overlay/Engine.lean:67`, `outside`).

**(ii) Absence of Grassmann variables.**
- Configuration space and observables: `Config G n := Links (Per n) G.El` (`Law.lean:24`); `moment β F = ∫ F dlaw` for $F:\mathrm{Config}\to\mathbb C$ (:99); `Family.O`, `Family.seen` (`Construction.lean:42`, `LatticeFamily.lean:26`).
- Sup-norm and measurability in the observable class: `Interior.cost`, `Interior.borel` (`YM/Cells/Cut.lean:111,113`); compactness of the configuration space: `HasCompactSupport.of_compactSpace` in `continuous_integrable` (`Law.lean:101`), `Around.figure` (`Held.lean:25`), `Banks.hair` (`Banks.lean:59`).
- Reflection as pointwise complex conjugation: `Tiling.copy` (`YM/Cells/Tiling.lean:222-224`), `Positive` (`Cut.lean:116`), `Brick.reflect` (`YM/Slice/Sequence.lean:37`).
- Commuting products without signs: `Tiling.rootTest` (`Tiling.lean:226`), `Time.word` (`Sequence.lean:53`), reordering by `Equiv.prod_comp` in `Difference.primitive` (`Difference.lean:125-126,144`) and `Order.limits_basic` (`Inherited.lean:163`); `Table.Symmetric` (`Table.lean:71`).
- Scalar kernels on leaf configurations and quadrature matrices: `TimeKernel.K` (`YM/TimeKernel/Trace.lean:21`), `sample` (:81), `Quad.shrink` in `learns` (:109).
- Multilinearity in labels with commuting factors: `Family.ensemble` (`LatticeFamily.lean:32-66`).

**(iii) Reflection positivity of a bosonic measure.**
- Statement and proof: `Positive` (`Cut.lean:116`), `reflected_positive` (`Reflection.lean:98`), `portPos` (`YM/Slice/Gate.lean:94`), `step_positive` (`Positive.lean:81`); site and link cuts on every axis and base line (`Seam.positive`, `Certificate.lean:15`).
- Chessboard: `cauchy`, `fold_both` (`YM/Cells/Polar.lean:70,94`), `maximize`, `tiles`, `adds` (`YM/Cells/Chess.lean:32,80,108`), `planted` (`Embedded.lean:25`), `pathway`, `trip` (`YM/Cells/Slide.lean:89,60`), `enough` (`YM/Cells/Present.lean:76`).
- Positive transfer kernel: `TimeKernel.safe` (`Trace.lean:90`), `Holder.leap`, `flexPower` (`Complex/Gaps.lean:22,39`: spectral powers of a positive semidefinite matrix), `estimation` (:124).
- Positivity of the limit: `Order.realPositive` (`Harvest.lean:46-60`), `posVectors` (:20), `Banks.at_cut` (`Pairs.lean:104`).
- Reflected insertion as another insertion: `Banks.reflectedK` (`Pairs.lean:17`), `Difference.stars` (`Difference.lean:37`) via `Family.rotated`, `Family.reality` (`Construction.lean:88,74`).

**(iv) The specific coupling slope.**
- In §§2, 4, 5 only $\beta_{N,p}\ge0$: `Cells.laws (h : 0 ≤ β)` (`Certificate.lean:21`), `seamless` (`Packing.lean:81-84`) from `History.Conv.band` (`YM/RG/History.lean:218`) and `fits.delayed`; `Time.organized (hβ : 0 ≤ β)` (`Ordered.lean:72`); `Difference.primitive` (`Difference.lean:119`).
- In the ultraviolet input: $\hat\beta_m=\mathrm{bar}+\mathrm{slopeConstant}\cdot\log a_m^{-1}$ (`History.lean:79`), $\mathrm{slopeConstant}=11C_g/(24\pi^2)$ (`YM/Gauge/Colors.lean:184`), `slopeConstant_pos` (`YM/Gauge/Casimir.lean:174`); `Vac.treasury_stage` (`YM/Vac/Treasury.lean:115-118`); `coastwise` (`Baskets.lean:42`); `Stock.afford`, `Stock.Priced`, `Stock.consumes` (`YM/Overlay/Schedule.lean:46,90,111`).
- Public statement uniform in $p$: `WilsonRegularity.running` (`ChallengeSpec.lean:13-14`), `YangMills.regular` (`HierarchyBridge.lean:16-23`), `zeroUp_bound` (`YM/Pert/Asymptotics/RawAxis.lean:15`), `History.Running` (`History.lean:229`).

**(v) Absence of a relevant parameter.**
- One real parameter in the lattice law: `law G n β` (`Law.lean:87`), `Family.beta` (`Construction.lean:38`), `Family.omega` (:40).
- Single renormalization condition, the same for all $N,p$: `Selected.reaches` (`History.lean:239`); review form `LatticeAndScale.common_coupling` (`checks/AcceptanceSpec.lean:51-52`).
- `Wcmain` is quantified `∀ᶠ N, ∀ p` over that one-parameter family (`Center.lean:38-40`); `tent` (`Balloon.lean:22-23`).
- Unique bare coupling per target: `Jewel.unique`, `Jewel.tuning` (`YM/FullVolume/Finale/Program.lean:142-144`), `wins` (:60).

**(vi) Restriction to gauge-invariant bosonic observables.**
- `Interior.gauge : GaugeInvariant F` (`Cut.lean:110`) is a field of the class on which `Positive`, `Seam`, `rootTest` bounds and `centeredBudget` are stated.
- Supplied by `Family.invariant` (`Construction.lean:104`) in `Around.figure` (`Held.lean:25`), `Banks.hair` (`Banks.lean:59`), `Stock.clear_interior` (`Supplier.lean:74`); preserved by `Interior.real/times/plus/enlarges/unchanged/combines` (`YM/Cells/Interior.lean:24-83`).
- DERIVED (grep of `.gauge` over `YM/Cells`, `YM/Slice`, `YM/TimeKernel`, `YM/Extraction`, `YM/Wilson`): no proof in these directories consumes the field outside `Interior.lean`.
- Locality and continuity actually consumed: `Interior.localSites` (`Reflection.lean:56`, `Difference.lean:82`), `Family.localO` (`Held.lean:26`, `Banks.lean:60`), `Family.continuousO` (`Difference.lean:81`), `Time.selects` (`Resident.lean:74`).
- Label set: tokens $\langle d,v\rangle$ of `Family.label d` (`Construction.lean:36`); public `WilsonRegularity.invariant`, `localSupport` (`ChallengeSpec.lean:16-22`).

---

## Not read

- Assessment: only lines 230–460 (§4.2–§6.3) of `assessment1.txt`.
- `YM/Slice/{Tour,Segment,Strips,Levels,Independent,Hamilton,Mirror,Copies}.lean` (definitions of `Leaf`, `Thread`, `trans`, `testB`, `Tour.calculated`, `board`, `follow`, `chain`, `weight`); `YM/Slice/Resident.lean:1-39`.
- `YM/Cells/{Copies,Margins,OnGrid,Corrected}.lean`; `YM/Cells/Slide.lean` proofs; `YM/Cells/Transforms.lean:41-94`.
- `YM/Analysis/{Quadrature,Nonnegative,Projected,MomentPD,Multilinear}.lean` (only declaration lines); `YM/Complex/Columns.lean` (`specPow`, `even_cost`, `weighted`).
- `YM/Extraction/Round.lean:76-133`; `YM/Euclid/{Pairing,RPPeak,Register,Test,Lift,Differential,OtherPlanes}.lean`; `YM/Euclid/Words.lean:1-99`.
- Ultraviolet producers: `YM/MergeProof/{Glacier (except :32-44),Badlands (except :42-67),Coast,Traps,Almandine,Thrush,SteamW}.lean`; `Work.I03`, `Work.I04`; definition and proof of `Mix.paidL`, `Geyser`, `Stock.Tabs` (`YM/Overlay/Prior.lean` except :15,23,61-62); `YM/Overlay/{Bill,Table}.lean`; `YM/Vac/{Caps,Shelter}.lean`; `YM/RG/History.lean` except :67,79,218,229-248.
- `YM/Dash/{Scope,Limits,Quot}.lean`; proofs in `YM/Dash/{Regular,Twist}.lean`.
- `YM/Next/EXTRACTION/*`; `YM/Next/RANK/Beam.lean` except :140-185; `YM/Bid/*` except `Drops.lean:54-98`, `Phase.lean:101-102`; `YM/Work/D01–D06` except `D05.lean:1-60`.
- `YM/FullVolume/*` except `Profiles.lean` and `Finale/Program.lean:1-165` (`reachable`, `genuine`, `Purchased`, `FixedBounds`, `Cluster`, `pudding`, `held`, `realUV` not read); `YM/Independent/*`, `YM/R2I/*`.
- `YM/Further/PHYSICAL_PERIOD_LIMIT_F933`: module docstrings of all files and `Loom.lean:1-80` only.
- `YM/EveryPhase` (file list only); `YM/Phase`, `YM/OS`, `YM/Hilbert`, `YM/Pressure` (module docstrings only).
- `PublicView.lean`, `PublicTheory.lean`, `TraceBridge.lean`, `ContactBridge.lean`, `ChallengeSpec.lean` except :12-28,117-178.
- Review package: `checks/` other than `ReflectionPositivity.lean`, `ReflectionTransport.lean`, `ImportedReflectionApproximation.lean:1-60`, `AcceptanceSpec.lean:34-74`; `docs/examples` other than `OctoberChain.lean`; `docs/rerun.md`; `evidence/`, `verification/`, `provenance/`, `scripts/`.
- Project main checkout (`lattice-susy-4d`): not opened.
- `verification/declaration-usage.tsv`: only the rows of the declarations cited above.

---

## Pointer check (separate agent)

Method: each cited file opened at the cited lines (`cat -n | sed -n`), statement compared with the paraphrase; `used`/`outside` read from `verification/declaration-usage.tsv`. Verdicts: CONFIRMED / CORRECTED (digest text above edited in place) / NOT FOUND. 40 items checked: 32 CONFIRMED, 8 CORRECTED, 0 NOT FOUND.

| # | item | pointers opened | verdict | correction |
|---|---|---|---|---|
| 1 | §0 notation table | `YM/Lattice/Scale.lean:28-34,39,67,69,99`; `YM/Wilson/Law.lean:29,55,58,74,87,99`; `YM/Source/Construction.lean:38,42`; `YM/Extraction/LatticeFamily.lean:26,68,71`; `Integrate.lean:20`; `Round.lean:18,57`; `YM/Space/Configurations.lean:63,66,72`; `Patch.lean:19,25,28,31,47,59,67`; `YM/Euclid/Test.lean:18,28`; `Limits.lean:24-27`; `Orders.lean:20,27,34,40,47`; `YM/Euclid/Table.lean:55,63`; `PublicWilson.lean:25,79` | CONFIRMED | — |
| 2 | §1.1 A Thm 5.1, (10) | `assessment1.txt:334-343` | CONFIRMED | — |
| 3 | §1.2 `Order.limits`, `Ordered`, `Converges` | `Orders.lean:61-64`; `Limits.lean:32-35`; `PublicWilson.lean:85-90` | CONFIRMED | — |
| 4 | §1.3 `WilsonExistence`, `existence`, `constructed` | `YM/Nonperturbative/HeadlineSpec.lean:143-155`; `Headlines.lean:19-23`; `Construction.lean:15-31` | CORRECTED | first conjunct `C.path.levels.clock.kernel.penalty = b` was omitted; `0 < b` is a hypothesis of `existence`, not of the Prop |
| 5 | §1.4 `Properties.wilson`, `wilsonLimit`, `fromWilson`, `law_eq`, `moment_eq` | `ChallengeSpec.lean:177-178`; `HierarchyBridge.lean:44-45`; `WilsonBridge.lean:43,49,62-67` | CONFIRMED | — |
| 6 | §1.5 `Reconstructed.smooth`, `Table.Smooth`, `Hierarchy`, `Seed.kernel` | `ChallengeSpec.lean:129-130`; `Table.lean:88-89`; `Words.lean:141-148`; `YM/Spec/Closed.lean:20-26` | CONFIRMED | — |
| 7 | §1.6 `LatticeAndScale` | `checks/AcceptanceSpec.lean:34-59` | CONFIRMED | — |
| 8 | §2.1 A (11) | `assessment1.txt:345-357` | CONFIRMED | — |
| 9 | §2.2 `Bound` | `Integrate.lean:25-30` | CONFIRMED | — |
| 10 | §2.3 `LocalLattice`, `TransferLip` | `Lipschitz.lean:22-30` | CONFIRMED | — |
| 11 | §2.4 `size_done`, `completed` | `Held.lean:120-132`; `Equicontinuity.lean:181-214`; both `used` | CONFIRMED | — |
| 12 | §2.5 domain of sup bound / modulus; `someGrows`, `allGrows`, `room`, `evaluated`, `ring_bound`, `extendsBound`, `volume_oscillates` | `YM/Extraction/Gaps.lean:25-29,119-137`; `Patch.lean:67`; `Limits.lean:75`; `Integrate.lean:98`; `Lipschitz.lean:116,140` | CONFIRMED | — |
| 13 | §2.6 constants $A^n$, $4n\,A^n/(R/4)$ | `Held.lean:54-59,74-77,116-132`; `Equicontinuity.lean:48-53,66-72,115-121,166-167,198-214` | CONFIRMED | — |
| 14 | §3.1 `center`, `Tiling`, `chamber`, `copy`, `rootTest`, `root_fraction` | `YM/Cells/Packing.lean:34-46`; `YM/Cells/Tiling.lean:19-36,220-227` | CONFIRMED | — |
| 15 | §3.2 `Interior` | `YM/Cells/Cut.lean:109-113`; `YM/Lattice/Path.lean:135,192-197` | CONFIRMED | — |
| 16 | §3.3 `centeredBudget`, `Wcmain` | `Center.lean:21-23,38-40` | CONFIRMED | quantifier order $\forall d,R,\varepsilon\ \exists A\ \forall m\ \forall^\infty N\ \forall p\ \forall v$ as stated |
| 17 | §3.4 `CenteredBook`, `CellHyp`, `CenterPort`, `Wcmain.projects`, `CenterPort.book` | `Center.lean:25-34,42-66`; `Packing.lean:68-79` | CORRECTED | `CellHyp.centered`: hypotheses `0 < ε`, `0 < R` and the conjunct `∃ h : m ≤ N` inside `late` were dropped |
| 18 | §3.5 `gardena`, `tent`, `expense`, `coastwise`, `occurs` | `YM/MergeProof/Gardens.lean:9-40`; `Balloon.lean:10-47`; `Baskets.lean:19,34-36`; `Glacier.lean:11,24-33`; `YM/Overlay/Prior.lean:15-23`; all four lemmas `used` | CORRECTED | the blanket "context hypotheses" differ per lemma (`include` lines); `coastwise` needs only `0<a`, `Stock.Tabs`; `occurs` needs only `C.Makes`, `Geyser`, and its `B` is a `Census V` |
| 19 | §3.6 `tallies`, `spacer`, `treasury`; alternative route `outside` | `YM/Overlay/Terminal.lean:30,37,51,117`; `Supplier.lean:66,85`; `YM/Vac/Treasury.lean:29-37`; tsv rows `Stock.Stops.centering`, `Stock.est`, `Lane.pays`, `Metered.rootwise`, `Input.bank` = `outside` | CONFIRMED | — |
| 20 | §3.7 structural inputs; `band`, `Running`, `reaches`, `path_shared` | `Construction.lean:71-115`; `YM/RG/History.lean:79,107,213-240` | CORRECTED | hypotheses stated per lemma: `continuousO`, `localO`, `translation` unconditional; `invariant` needs `C.Makes`; `rotated`, `reality`, `constant` need `C.Makes` ∧ `C.ref d ≤ N` |
| 21 | §3.8 uniformity in $p$ | `Center.lean:38-40`; `Packing.lean:81-84`; `YM/FullVolume/Finale/Program.lean:22-31`; `Held.lean:136-137` | CONFIRMED | — |
| 22 | §4.1 `Cut`, `Positive`, `reflected_positive`, `positive_weight`, `step_positive`, `portPos`; proof reading; `.gauge` unused | `Cut.lean:40-72,116-117`; `YM/Slice/Reflection.lean:52-114`; `YM/Slice/Positive.lean:19-54,81`; `YM/Slice/Gate.lean:72-98`; `YM/Analysis/Nonnegative.lean:90`; `grep '\.gauge'` over `YM/{Cells,Slice,TimeKernel,Extraction,Wilson}` (hits only in `YM/Cells/Interior.lean`) | CONFIRMED | — |
| 23 | §4.2 `schwarz`, `cauchy`, `fold_both`, `existence`, `maximize`, `tiles`, `adds`, `Seam`, `laws`, `seamless`, `planted`, `pathway`, `trip`, `fits_budget` | `YM/Cells/Polar.lean:14,70,91-96`; `Flood.lean:24,110`; `Chess.lean:32,80-81,108-110`; `Certificate.lean:14-24`; `Packing.lean:81-84`; `Embedded.lean:17,25-27`; `Slide.lean:60-62,89-92`; `Held.lean:74-114`; `YM/Cells/Proximity.lean:53`; `Around.lean:24,42,57,95` | CONFIRMED | — |
| 24 | §4.3 `Brick`, `value`, `pulse`, `word`, `cores`, `cycle`, `closed`, `closed_eval`, `partition_seen`, `selects`, `column` | `YM/Slice/Sequence.lean:16-55,155-156`; `YM/TimeKernel/Trace.lean:21-25,76`; `YM/Slice/Calendar.lean:34-38,61`; `YM/Slice/Resident.lean:74-76` | CONFIRMED | — |
| 25 | §4.3 `Tiling.enough` | `YM/Cells/Present.lean:48-49,76-81`; `YM/Complex/Gaps.lean:105` | CORRECTED | hypothesis `hq : t + T.side.val = o a` was dropped; reflection is the cut `T.locus a o` (site kind, base line `o a`) |
| 26 | §4.4 `convexStrip`, `holder_core`, `Flex`, `estimation`, `rate`, `paysNorm`, `Q`, `cost`, `leap`, `finite_lip` | `YM/Complex/Holder.lean:25-29,73-75,130-132`; `YM/Complex/Gaps.lean:22-24,37,105-112,124-126,170-176` | CONFIRMED | — |
| 27 | §4.4 `passage`, `powering`, `organized`, `primitive`, `reading`, `chrono`, `stars` | `YM/TimeKernel/Unit.lean:17-20,76-83`; `Calendar.lean:72-100`; `YM/Slice/Ordered.lean:27,68-76`; `YM/Extraction/Difference.lean:24,37,51-61,90-145` | CONFIRMED | `d = a_D/a_N` checked through `embeds_scale` (`Equicontinuity.lean:89`) |
| 28 | §5 `simultaneous`, `collect`, `oscillation`, `Meets`, `growFrom`, `localAscoli` | `YM/Extraction/Simultaneous.lean:21-23,37-40`; `Tame.lean:20-36,100-104` | CONFIRMED | no continuity hypothesis on $T_i(j,\cdot)$ in the signature |
| 29 | §5 `extendCut`, `each_oscillates`, `setMeshes`, `Meshes`, `VolumePoints`, `PointLimits`, `RawLimits`, `first_surface`, `crops`; two-step extraction; `Indices`, `components`, `fitted`, `knobs` | `Lipschitz.lean:41-52,76-105,156-184`; `Limits.lean:57-68`; `Held.lean:136-137`; `YM/Extraction/Stencil.lean:48-73`; `StepSum.lean:16` | CONFIRMED | — |
| 30 | §5 `intraperiod`, `ordinary`, `poses` | `Integrate.lean:66-68,115-117,155-158` | CONFIRMED | — |
| 31 | §5 DERIVED integrated convergence (majorant) | `Integrate.lean:70-95,119-153`; `StepSum.lean:27,63,77,80`; `Ties.lean:34,44` | CORRECTED | majorant is $\sup\lvert t\rvert\cdot D\cdot 1_{\mathrm{Fund}_p}$ in `intraperiod`, $\sup\lvert t\rvert\cdot D\cdot1_{\mathrm{supp}\,t}$ in `ordinary` |
| 32 | §5 stability under refinement, uniqueness | `Orders.lean:66,70`; `Limits.lean:39,47`; `Integrate.lean:32`; `Lipschitz.lean:32,162`; `Packing.lean:86`; `YM/Spec/Closed.lean:80` | CONFIRMED | — |
| 33 | §6 `Loc`, `currents`, `Hidden`, `aggregate`, `Live`, `old`, `closeBy`, `matchReg`, `awake`, `RawLimits.ready` | `YM/Dash/Twist.lean:56-59,94-95`; `YM/Dash/Regular.lean:91-92`; `YM/Dash/Slew.lean:13-26`; `Lipschitz.lean:194-196` | CONFIRMED | — |
| 34 | §6 DERIVED chain `rated` → `crops` → `arriving_seed` → `arriving` → `Spans` → `lifts_model` → `through_ties` → `serves` → `healthy` → `stay` → `Seed` | `YM/MergeProof/Powder.lean:48-71`; `YM/Next/RANK/Beam.lean:153-180`; `YM/Bid/Drops.lean:85-97`; `YM/Dash/Inert.lean:55-96`; `YM/Org/Input.lean:83-114`; `Closed.lean:20` | CONFIRMED | `rated` and `gardena` have immediate user `YM.PhysicalNext.Repeat.Legato.havens_log` (tsv) |
| 35 | §6 `limits_basic`, `spin`, `homogeneous`, `realPositive`, `assembles`, `RPSmear`, `PastTest`; DERIVED proofs | `YM/Extraction/Inherited.lean:39,48,53,83,124,151-163`; `Harvest.lean:20-65`; `Words.lean:127-138`; `Table.lean:71-86`; `Banks.lean:19,44,94`; `Pairs.lean:17,104` | CONFIRMED | `RPSmear` also contains the integrability clause (`Words.lean:136`) |
| 36 | §6 `Table.Capped`, `Bid.D05`, `Bid.B10`, `centered_power` | `Table.lean:97-99`; `Drops.lean:70-71`; `YM/Bid/Phase.lean:97-102`; `YM/Work/D05.lean:26-28,160`; `YM/Work/B10.lean:95`; `Beam.lean:174,178` | CORRECTED | `D05`, `B10` are `def … : Prop` (interfaces); proved instances `Work.D05.answer`, `Work.B10.answer` (both `used`); `healthy`/`arriving` take them as hypotheses, discharged in `Beam.arriving_seed` |
| 37 | §7 `PositionsUV`, `from_spec`, `positioned`, `printed`, `realUV`, `continuum_with_position_tests` | `YM/FullVolume/Profiles.lean:25-57`; `Program.lean:117-126,154-164`; `YM/FullVolume/Fields/Filled.lean:40-45`; `YM/Nonperturbative/Continuum.lean:28-48` | CONFIRMED | status added: `printed` = `outside`, `positioned` = `used` (via `Campaign.realUV`) |
| 38 | §8 review checks | `checks/ReflectionPositivity.lean:17,24,37,48`; `checks/ReflectionTransport.lean:117`; `checks/ImportedReflectionApproximation.lean:12,39,140,175` (declaration lines and line 24 only) | CONFIRMED | — |
| 39 | §9 `Loom.statement`, `spending`, `spinning` | `YM/Further/PHYSICAL_PERIOD_LIMIT_F933/Loom.lean:22,57-58,65-74`; directory has 51 entries | CORRECTED | hypothesis list completed (`Multiplicity l K`, `Reserved l π N`, `Faces`, nonzero determinants, sign conditions, four `Sealed` bounds) |
| 40 | §10 pointers (i)–(vi), spot check | `Law.lean:59,76,89,101,110`; `Calendar.lean:84-100`; `Unit.lean:77`; `Gaps.lean:171`; `Embedded.lean:17`; `YM/Cells/Interior.lean:17`; `Glacier.lean:34`; `Held.lean:25-26`; `Banks.lean:59-60`; `Difference.lean:81-82,119,125-126,144`; `Inherited.lean:163`; `Certificate.lean:21`; `Ordered.lean:72`; `History.lean:79`; `YM/Gauge/Colors.lean:184`; `YM/Gauge/Casimir.lean:174`; `Treasury.lean:115-118`; `YM/Overlay/Schedule.lean:46,90,111`; `ChallengeSpec.lean:13-14`; `HierarchyBridge.lean:16-23`; `YM/Pert/Asymptotics/RawAxis.lean:13-16`; `Program.lean:60,142-144`; `Supplier.lean:74` | CONFIRMED | — |

Weakenings looked for and not found in the items above: sequence quantifier (`Bound`, `TransferLip`, `crops`, `first_surface` hold for every `Order` $f$, and `Wcmain.projects` gives `CenterPort C f` for every $f$); volume uniformity (`Wcmain` has $\forall^\infty N\ \forall p$ with $A$ fixed before $m$; `Bound.volume`, `TransferLip.expanding` are `late`, i.e. $\forall^\infty k\ \forall^\infty j$, threshold in $j$ depending on $k$); test class (`Ordered` quantifies over all `Test n` $=C_c^\infty(\mathrm{conf}_n)$; pointwise statements only on $\mathrm{Cyc}_p$, $\mathrm{gen}_n$, as the digest states).

Not read in this check: definitions and proofs of `Geyser`, `Mix.paidL`, `Stock.Tabs.chosen`, `plumR`, `moneys`, `Migrating`, `Occupancy`, `Drake`; `Cluster`, `squall`, `derive`, `interpolated`, `sumOn`, `Purchased`, `FixedBounds`, `genuine`; `Scotia`, `Scrim`, `havens_log`; proofs (beyond the signature) of `aggregate`, `awake`, `closed_eval`, `learns`, `holder_core`, `estimation`, `finite_lip`, `passage`, `organized`, `swept`, `interior_from`, `fold_both`, `maximize`, `adds`, `trip`; `YM/Work/B10.lean` except :95; `YM/Work/D05.lean:70-175` except :160; bodies of the `checks/*.lean` theorems; the other digests in this directory.
