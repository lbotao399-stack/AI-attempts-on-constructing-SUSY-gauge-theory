# 08 — Reflection positivity in the limit, phase decomposition, OS reconstruction, Euclidean invariance

Issue #85 (october-recovery). Source: OpenAI submission of 28 October 2026.

Pointer format: `path:line  Decl.name`. Paths without prefix are relative to the submission root `submissions/openai-20261028/submission/`. Prefix `R/` is relative to the review package root `submissions/openai-20261028/`. Assessment sections refer to `assessment1.txt`.

Tags: **FORMAL** = transcribed from a Lean statement or definition. **DERIVED** = reading of definitions or of a proof body (files named). **ASSESSMENT** = from the assessment text.

Usage status quoted from `verification/declaration-usage.tsv` (`used` = in the dependency closure of a headline theorem, `outside` = not).

Notation. $E^4=\mathbb R^4$ (`E4`), axes $a\in\{0,1,2,3\}$ (`Axis`), time axis $=3$ (`timeAxis`). $\mathrm{Conf}_n=\{x\in(\mathbb R^4)^n: x_i\neq x_j\ (i\ne j)\}$ (`conf n`, `YM/Space/Configurations.lean:63`). $H_4$ = hyperoctahedral group of signed axis permutations (`Signed`, `YM/Space/Index.lean:23`). $\theta_a$ = reflection in the hyperplane $x_a=0$.

---

## 1. Lattice reflection positivity

### 1.1 Measure

**FORMAL** `YM/Wilson/Law.lean`
- `:24` `Config G n := Links (Per n) G.El` (link variables on the periodic lattice of side $n$).
- `:29` `energy U` $=\sum_{p}\mathrm{price}(U_p)$ over faces; `:31` `energy_nonneg`.
- `:55` `prior G n := Measure.pi (fun _ => G.probHaar)`; `:58` `bare β U := exp(-β·energy U)`; `:59` `bare_pos : 0 < bare β U`.
- `:74` `partition`; `:76` `partition_pos`; `:87` `law G n β := prior.withDensity (bare β / partition)`; `:89` `IsProbabilityMeasure (law G n β)`.
- `:99` `moment β F := ∫ F ∂(law G n β)`.

### 1.2 Reflection and the positive cone

**FORMAL** `YM/Cells/Cut.lean`
- `:40-45` `Cut n`: `half`, `even : n = 2·half`, `kind ∈ {site, link}`, `pos : Axis`, `baseLine : Per n`.
- `:60-66` `reflect`: $(\vartheta_C x)_{a}=2b-s-x_a$ for $a=$`pos`, $b=$`baseLine`, $s=0$ (site), $s=1$ (link); other coordinates fixed.
- `:55` `sector` $=\{x:\ \mathrm{Strict}(\text{half},(x_a-b)\bmod n)\}$; site: $0<r<w$; link: $r<w$ (`:31-33`).
- `:72` `pullC G` = pull-back of a configuration under $\vartheta_C$ (`Lattice.pull`, `YM/Lattice/Path.lean:147`).
- `:109-113` `Interior K F`: `gauge : GaugeInvariant F`, `borel : Measurable F`, `localSites : LocalOn K F`, `cost : ∃ c, ∀ U, ‖F U‖ ≤ c`. (`LocalOn`: `YM/Lattice/Path.lean:196`, $F$ depends only on links with both endpoints in $K$.)

```lean
-- YM/Cells/Cut.lean:116
def Positive (G : Gauge) {n : Side} (β : ℝ) (C : Cut n) : Prop := ∀ F : Config G n → ℂ,
    Interior C.sector F → 0 ≤ moment β (fun U => F U * star (F (C.pullC G U)))
```

### 1.3 Theorem

**FORMAL** `YM/Slice/Reflection.lean:98  YM.Slice.reflected_positive` (`used`):
$$\forall n,\ \forall G,\ \forall C:\mathrm{Cut}\,n,\ \forall\beta\ge 0:\quad \mathrm{Positive}\,G\,\beta\,C .$$
In words: for every coordinate cut (site or link plane, any axis, any base line), every gauge-invariant bounded measurable $F$ supported strictly on one side, $\ \mathbb E_\beta\big[F\cdot\overline{F\circ\vartheta_C^{*}}\big]\ge 0$.

**DERIVED** (proof body, `YM/Slice/Reflection.lean:38-114`): `moment_formula` rewrites $\mathbb E_\beta$ as $Z^{-1}\int \mathrm{bare}\cdot(\cdot)\,d\,\mathrm{prior}$ (`:106`); `board C` transports `prior` to a product measure `dwellM = postM × doorM × fieldM × fieldM` (`:108-112`; definitions `YM/Slice/Independent.lean:109-113`, `board` `:165`; `portPos` `YM/Slice/Gate.lean:94`); `readers` (`:52-56`) factorises the integrand as `rim · factors(u,x) · star(factors(u,x'))`; `link_positive` (`:58-74`) uses `NNKernel.integrated (fieldM) (portPos C β u hβ)` — positivity of the kernel produced by the crossing weights, the only place where $\beta\ge0$ is used; `partition_pos` (`:113`).

**FORMAL** `YM/Cells/Certificate.lean:14-24`
```lean
structure Seam : Prop where
  positive : ∀ C : Cut n, Positive G β C
  inequality (T : Tiling n) (F : T.Cell → Config G n → ℂ) (h : ∀ i, Interior (T.chamber 0) (F i)) :
    ‖moment β (fun x => ∏ i, T.copy i (F i) x)‖ ≤ ∏ i, T.rootTest β (F i)
  semi (T : Tiling n) (F F' : Config G n → ℂ) (H : Interior (T.chamber 0) F) (h : Interior (T.chamber 0) F') :
    T.rootTest β (F+F') ≤ T.rootTest β F + T.rootTest β F'
theorem laws (h : 0 ≤ β) : Seam G n β
```
(`inequality` = chessboard estimate; `semi` = subadditivity of the chessboard seminorm.)

**FORMAL** `YM/Cells/Packing.lean:81  YM.Cells.seamless`: `C.Makes → ∀ N p, Seam G (C.side N p) (C.beta N p)`; $0\le\beta_{N,p}$ is read from `(H.wilson.represents N p N le_rfl).band.1` (`:83-84`).

**FORMAL** `YM/Cells/Packing.lean:68-79  CellHyp C f`: `all : ∀ N p, Seam …` and `centered`:
$$\forall d\ \forall\varepsilon>0\ \forall R>0\ \exists m_0\ge \texttt{C.ref}\,d\ \exists A\ge0\ \forall m\ge m_0\ \forall\eta>0:\ \texttt{f.late}\big(N,p\mapsto \exists h: m\le N,\ \forall v,\ \|v\|\le R,\ \forall x:\ \mathrm{Interior}(\text{centred cell})(O_{N,p}(v,x))\ \wedge\ \mathrm{rootTest}_{\beta_{N,p}}(O_{N,p}(v,x))\le A\,a_m^{-d-\varepsilon}+\eta\big),$$
with `f.late A := ∀ᶠ k, ∀ᶠ j, A (f.mesh j) (f.per k)` (`YM/Extraction/Orders.lean:47`: period threshold first, then a mesh threshold that may depend on the period). $A$ and $m_0$ do not depend on $m,\eta,N,p$; the thresholds in `late` depend on $m,\eta$. `CellHyp` is a hypothesis structure: `seamless` produces its field `all`; `centered` is carried on the headline path as `Seed.copies : CellHyp C f` (`YM/Spec/Closed.lean:25`), producer outside the files read here.

---

## 2. The continuum hierarchy and the passage of RP

### 2.1 Objects

**FORMAL** `YM/Euclid/Register.lean`: `:88` `Token := Σ d, L.Ref d` (degree $d$, coefficient vector); `:50` `mirrorGroup d s` ($H_4$ on labels); `:30` `bar` (label conjugation); `:73-74` `adj d a := mirrorGroup d (mirror a) ∘ bar`.

**FORMAL** `YM/Euclid/Table.lean`
- `:55-56` `Table.value : ∀ n (d : Caps n) (x : Points n), MultilinearMap ℂ (fun i => L.Ref (d i)) ℂ`; `:63` `read x v`.
- `:71-73` `Symmetric`: $S(x\circ\pi; v\circ\pi)=S(x;v)$ for $x\in\mathrm{Conf}_n$, $\pi\in\mathfrak S_n$.
- `:75-78` `Basic`: `Symmetric`, $S_0=1$, unit labels drop out ($S(x;1_d,v)=S(\mathrm{tail}\,x;v)$ for $x\in\mathrm{Conf}_{n+1}$).
- `:80-84` `RealSpin`: `mirror`: $S(sx; s\cdot v)=S(x;v)$ for $s\in H_4$, $x\in\mathrm{Conf}_n$; `real`: $S(x;\bar v)=\overline{S(x;v)}$ for $x\in\mathrm{Conf}_n$.
- `:86` `Homogeneous`: $S(x+a;v)=S(x;v)$, $a\in\mathbb R^4$, $x\in\mathrm{Conf}_n$.
- `:88-89` `Smooth`: $x\mapsto S(x;v)\in C^\infty(\mathrm{Conf}_n)$.
- `:97-99` `Capped`: $\forall n,d,v,j\ \exists A\in\mathbb N,C\ge0\ \forall r\in(0,1]\ \forall x$ with $\min_{i\ne j}|x_i-x_j|_\infty\ge r$: $\|D^jS(x;v)\|\le C r^{-A}$.

**FORMAL** `YM/Euclid/Words.lean`
- `:20-21` `Word := List (E4 × Token)`; `:93` `expect w := S.read (positions w) (tokens w)`.
- `:58` `Positive w a := distinct w ∧ ∀ p ∈ w, 0 < p.1 a`.
- `:64` `reflect w a := act (mirror a) (conjugate w.reverse)`, i.e. $(\Theta_a w)=\big[(\theta_a x_k,\ \mathrm{adj}_a v_k),\dots,(\theta_a x_1,\mathrm{adj}_a v_1)\big]$ (`:66-68`).
- `:119` `gram a w v := S.expect (reflect w a ++ v)`.

```lean
-- YM/Euclid/Words.lean:123
def RP := ∀ a : Axis, ∀ m : ℕ, ∀ w : Fin m → L.Word, (∀ i, Positive (w i) a) → ∀ c : Fin m → ℂ,
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, star (c i) * c j * S.gram a (w i) (w j)
-- :136
def RPSmear : Prop := (∀ a : Axis, ∀ f g : PastTest L a, Integrable (S.smeared a f g)) ∧
  ∀ a : Axis, ∀ m : ℕ, ∀ w : Fin m → PastTest L a, ∀ c : Fin m → ℂ,
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, star (c i) * c j * ∫ z, S.smeared a (w i) (w j) z
-- :141
structure Hierarchy : Prop where
  laws : S.Basic        ;  spin : S.RealSpin   ;  translations : S.Homogeneous
  positive : S.RP       ;  onTests : S.RPSmear ;  smooth : S.Smooth ;  order : S.Capped
```
`PastTest L a` (`:127-131`): arity $n$, labels $v$, $f\in C_c^\infty(\mathrm{Conf}_n)$ (`Test n`, `YM/Euclid/Test.lean:18`) with $\mathrm{supp} f\subset\{x: x_{i,a}>0\ \forall i\}$; `smeared a f g (z₁,z₂) = \overline{f(z_1)} g(z_2)\,S.gram a (v_f@z_1)(v_g@z_2)` (`:133-134`). Arity $0$ and mixed arities are included.

RP is a pointwise statement on separated words at non-coincident points, for each of the four coordinate hyperplanes through $0$; other parallel planes follow from `Homogeneous`.

### 2.2 The ordered limit

**FORMAL** `YM/Extraction/Orders.lean:61-64  Order.limits f A W x`: $\forall^\infty k\ A(\mathrm{per}_k)$ and $\exists v:\ \big(\forall p,\ A(p)\Rightarrow \lim_j W(\mathrm{mesh}_j,p)=v(p)\big)\ \wedge\ \lim_k v(\mathrm{per}_k)=x$ (mesh limit at fixed period first, then period).

**FORMAL** `YM/Extraction/Limits.lean:32-35  Order.Ordered C S`: for all $n$, tokens $v$, $t\in C_c^\infty(\mathrm{Conf}_n)$: `f.limits (suitable p t) (fun N p => smears C N p v t) (∫ t(x) S(x;v) dx)`, with `smears` $=a_N^{4n}\sum_{r}t(a_N r)\,\mathbb E_{N,p}\big[\prod_i O(v_i,r_i)\big]$ (`:26-27`). `:68` `PointLimits` (pointwise limits on grids; `Meshes`, `VolumePoints` `:57-66`).

### 2.3 Transfer theorems

**FORMAL** `YM/Extraction/Harvest.lean:46  Order.realPositive` (`used`):
`(H : f.Ordered C S) (hp : C.Makes) (hd : S.Symmetric) (hx : S.Smooth) : S.RPSmear`.

**DERIVED** (proof `:46-60`, with `YM/Extraction/Pairs.lean`, `Banks.lean`, `YM/Cells/Polar.lean`):
1. `Pairing.at_integral` (`YM/Euclid/Pairing.lean:133`): $\int\mathrm{smeared}_a(Q,V)=\int (\text{withOther } Q\,V)(x)\,S(x;\text{tied }Q.v\,V.v\,a)\,dx$.
2. `H.reads` gives the ordered limit of `smears C N p (tied …) (withOther …)`.
3. `at_cut` (`YM/Extraction/Pairs.lean:104`), under the hypotheses `C.sufficient N Q.v` (i.e. `∀ i, C.ref (Q.v i).1 ≤ N`), `supported C Q p` (i.e. `tsupport Q.f ⊆ Inside C.S p n`, `YM/Extraction/Banks.lean:23`) and `C.Makes` (both conditions hold eventually along `f.fuse`, `Harvest.lean:52-56`): `smears C N p (tied Q.v V.v a) (withOther Q V) = form β_{N,p} (plane C N p a) (stem C V N p) (stem C Q N p)`, where `form β C P Q = moment β (P · star(Q∘pullC))` (`YM/Cells/Polar.lean:48`), `stem Q = Σ_r a^{4n} f(a r) ∏_i O(v_i,r_i)` (`YM/Extraction/Banks.lean:26-28`), and `plane C N p a := ⟨half, _, .site, a, 0⟩` (`Banks.lean:19`): the site plane through $0$ orthogonal to axis $a$.
4. `kept` (`Banks.lean:94`): eventually `Interior (plane …).sector (stem Q)`.
5. `posVectors` (`Harvest.lean:20`) + `(seamless hp N p).positive` ⇒ each lattice quadratic form is $\ge0$; `ge_of_tendsto` closes.

**FORMAL** `YM/Euclid/RPPeak.lean:126  Table.Pairing.at_point`: `S.Symmetric → S.Smooth → S.RPSmear → S.RP`. **DERIVED** (`:35-125`): normalised bumps `Bulb` concentrating at the word positions, continuity of the Gram kernel (`nearGram :16`).

**FORMAL** `YM/Extraction/Harvest.lean:62  Order.assembles` (`used`):
`f.Ordered C S → f.PointLimits C S → C.Makes → S.Smooth → S.Capped → S.Hierarchy`,
with `laws` from `limits_basic` (`YM/Extraction/Inherited.lean:151`), `spin` from `spin` (`:124`), `translations` from `homogeneous` (`:83`).

**DERIVED** (`Inherited.lean`): `spin` uses lattice covariance `C.oriented` (`YM/Extraction/LatticeFamily.lean:74`: $\mathbb E[\prod O(s\cdot v_i, s x_i+t)]=\mathbb E[\prod O(v_i,x_i)]$, $s\in H_4$, from `Family.rotated`, `YM/Source/Construction.lean:88`, and `moment_pull`) and `C.real_eval` (`LatticeFamily.lean:93`); `homogeneous` uses `C.anchored` (`:87`); `Symmetric` (`:152-163`) uses `C.num` and `Equiv.prod_comp` (commutativity of the product of ℂ-valued insertions under the integral); `Basic.trivial` uses $\int 1\,d\,\mathrm{law}=1$ (`:166-173`).

**FORMAL** `YM/Org/Input.lean:113  Cleaner.stay`: packaging of `assembles` used on the headline path.

---

## 3. OS Hilbert space, semigroup, slab operators

**FORMAL** `YM/OS/Schwinger.lean`
- `:26` `Future L a := {w : L.Word // Positive w a}`; `:28` `air a := []` (vacuum word).
- `:68` `nonnegative (H : S.Hierarchy) : NNKernel (fun x y : Future L a => S.gram a x y)`. (`NNKernel`: `YM/Analysis/Nonnegative.lean:18`, all finite Gram matrices positive semidefinite.)
- `:52` `twice_expect`: `S.Basic → S.RealSpin → distinct v → S.expect (reflect v i) = star (S.expect v)` (hermiticity; uses `Table.order`, i.e. permutation symmetry, and `RealSpin.mirror`, `RealSpin.real`).
- `:80` `Schwinger S a := Kernel.Gram (gram a)`; `:82` `schwinger_ready : S.Hierarchy → Nonempty (Schwinger S a)`; `:84` `nil_norm (X : Schwinger S a) : S.Basic → ‖X.plant (air a)‖ = 1`.

**FORMAL** `YM/Hilbert/Kolmogorov.lean:34-38  Kernel.Gram K`: Hilbert space `H`, `plant : X → H`, `dense : Dense (span (range plant))`, `measure : ⟪plant x, plant y⟫ = K x y`. `:67  Kernel.host : NNKernel K → Nonempty (Gram K)`. **DERIVED** (`:43-92`): pre-inner product on `X →₀ ℂ`, antilinear in the first slot, separated completion (`UniformSpace.Completion` of the seminormed space; the null space is quotiented by the completion).

Construction: $\mathcal H^{(a)}_{OS}=\overline{\mathrm{span}\{[w]: w \text{ a separated word in } \{x_a>0\}\}}$, $\langle[w],[v]\rangle=S(\Theta_a w\cdot v)$, $\Omega=[\,\emptyset\,]$. One space for each axis $a$.

**FORMAL** `YM/OS/Schwinger.lean:89-98` `travel v t` (shift by $t e_a$, $t\ge0$), `over v u` ($u\perp e_a$); `:116` `sym_time`, `:126` `sym_space` (from `Homogeneous`).

**FORMAL** `YM/OS/Flow.lean:94-106  Semigroup H a`: `E : ℝ≥0 → H.Op`, `U : Cross a → H.Op`; `E 0 = 1`, `E (t+s) = E t ∘ E s`, `‖E t‖ ≤ 1`, `(E t)† = E t`; `U` unitary group; `[E t, U s] = 0`; strong continuity of both.

**FORMAL** `YM/OS/Flow.lean:70  contract`: `S.Hierarchy → ‖timed X t p‖ ≤ ‖X.stems p‖`. **DERIVED** (`:52-89`): boundedness in $t$ from `correl` (`YM/OS/Caps.lean:102`, uses `Smooth` and `Capped`), then $d_i^2\le\|p\|\sup_j d_j$ from `symmetrical` (`:21`).

**FORMAL** `YM/OS/Dynamics.lean:57-61  Chamber S a`: `GNS : Schwinger S a`, `flow : Semigroup GNS.H a`, `atBirth : plant (travel v t) = flow.E t (plant v)`, `across : plant (over v t) = flow.U t (plant v)`. `:106  realization : S.Hierarchy → ∀ a, Nonempty (Chamber S a)`.

**FORMAL** `YM/OS/Core.lean:14` `Semigroup.ground := ⨅ t, ker (E t − 1)`; `:25` `orth` its orthogonal projection; `:38  emerges : Tendsto (fun t => S.E t x) atTop (𝓝 (S.orth x))` (proved without spectral theorem).

**FORMAL** complex-time extension: `YM/Heat/Rows.lean:61-64` `roots z x = x^z` on `spectrum (E 1)` for $\mathrm{Re}\,z>0$; `:93` `Semigroup.F z := cfcHom … (roots z)`, i.e. $F(z)=E(1)^{z}$; `:95` `norm_row : 0 < z.re → ‖F z‖ ≤ 1`; `:103` `localHeat : AnalyticOnNhd ℂ F {Re z > 0}`; `:109` `pairs : F (z+w) = F z ∘ F w`; `:122` `flip_row : (F z)† = F (star z)`; joint spectral measure `YM/Heat/Lift.lean:60` `ℚmeasure : PVM H E4`, `:102` `nonneg`: support in $\{p_a\ge0\}$.

**FORMAL** slab operators `YM/OS/Slabs.lean`
- `:19` `Slab a d w := 0<d ∧ Positive w a ∧ ∀ p ∈ w, p.1 a < d`.
- `:79` `entering h v := w ++ (v shifted by d e_a)`.
- `:101-104` `Spread V`: `place d w : H.Op` with `place d w (plant p) = plant (entering h p)`.
- `:109-113` `AllCopy`: $\forall D,R\ \exists C>0,A\ \forall w,d$ (degrees $\le D$, $\|v\|\le R$), $r\in(0,1]$, `buffer a r d w`: $\|\mathrm{place}\ d\ w\|\le C^{|w|}(|w|/r)^{A|w|}$.
- `:118` `concatenate`, `:123` `adjoints : (place d u)† = place d (opposite a d u)`, `:144` `perpendicular`, `:153-162` `Laws` (smoothness in positions, derivative = insertion of `DiffPlan.deriv`).

**FORMAL** boundedness `YM/OS/Train.lean:20  Drive.against`; `:70-71` `QRead A h`: $\forall v\ \exists B\ \forall n:\ \|S.\mathrm{gram}(\mathrm{ride}^n v,\mathrm{ride}^n v)\|\le B A^{4n}$; `:116  producer : Slab → Hierarchy → QRead S A H → 0<A → ∃ P, ‖P‖ ≤ A ∧ P (plant i) = plant (entering H i)`. Existence: `YM/OS/Halves.lean:122  irons`; contracts `Bid.Bench`, `Bid.B01`, `Bid.B02` (`YM/Bid/Phase.lean:21-37`).

---

## 4. Phase (character) decomposition

Hypotheses in force: `S.Hierarchy`; a rotation datum `R : S.Rotation` with `R.Oriented S` (Section 8). `V : Chamber S timeAxis`, `P : Spread V`.

**FORMAL** `YM/Phase/Mixture.lean`
- `:26-35` `Chamber.D := flow.ground` ($\mathcal H_0$), `omega0 ∈ D`, `UniqueHeat := ∀ v : D, ∃ z : ℂ, z • omega0 = v`.
- `:46` `Spread.atom w d := P_D ∘ (place d w) ∘ ι_D : D →L D`; `:48` `generators := {atom w d | Slab timeAxis d w}`; `:54` `algebra := (StarAlgebra.adjoin ℂ generators).topologicalClosure`.
- `:59  insertValue : ⟪ω₀, (slot w d h) ω₀⟫ = S.expect w`.

```lean
-- YM/Phase/Mixture.lean:65-86
structure Resolution where
  X : Type  -- [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  μ : Measure X
  character (x : X) : P.algebra →⋆ₐ[ℂ] ℂ
structure Out : Prop where
  abelian (x y : P.algebra) : x*y=y*x
  normalized : IsProbabilityMeasure R.μ
  support : R.μ.IsOpenPosMeasure
  onto : Function.Bijective R.character
  values (x) : Continuous (R.character x)
  weak (p : P.algebra) : Continuous (fun x => R.character x p)
  ground (p : P.algebra) : (∫ x, R.character x p ∂R.μ) = inner ℂ V.omega0 (p.val V.omega0)
```
- `:89-91` `receives R T i`: $\forall w$ separated, $\forall s\in\mathbb R^4,d$ with `Slab timeAxis d (carry w s)`: $T.\mathrm{expect}\,w=\chi_i(M_{w+s})$.
- `:113  barycenter`: `R.Out → (∀ i, R.receives (T i) i) → S.Homogeneous → distinct q → ∫ (T i).expect q ∂R.μ = S.expect q`, i.e.
$$S^{\mathrm{mix}}(w)=\int_X S^{\xi}(w)\,d\nu(\xi)\qquad(w\ \text{separated}).$$

**FORMAL** `YM/Ground/Compress.lean`: `:20` `Steady V := ∀ x : V.D, ∀ z, V.flow.U z x = x`; `:89` `M A H` (the element of the algebra of a separated word, after translation into a slab); `:71` `at_any` (independence of translation and slab width, needs `Steady`); `:129  slim`: $M_{\Theta v\cdot w}=X_v^{\dagger}X_w$ on $\mathcal H_0$ with $X_v=\mathrm{place}(v)\iota_D$; `:145  full : Steady V → DenseRange (fun p : P.algebra => p.val ω₀)`.

**FORMAL** `YM/Ground/Lean.lean:185  inert`: `S.Hierarchy → (R : Rotation S) → R.Oriented S → ∀ x : Cross a, ∀ w ∈ ground, U x w = w`. **DERIVED** (`:27-183`): `orients` (`:27`) picks a reflection $K\in O(4)$ with $Ku=\|u\|e_a$; `across_axis` (`:135`) compares $S(p\cdot q(+w+te_a))$ with $S(p\cdot q(+te_a))$ as $t\to\infty$ through `trans` (`:57`, rotation invariance) and `overtops` (`:109`, `emerges`).

**FORMAL** `YM/Ground/Permute.lean:149  adjunction`: `Steady V → S.Hierarchy → (R : Rotation S) → R.Oriented S → ∀ x y : P.algebra, x*y = y*x`. **DERIVED** (`:15-136`, `YM/Ground/Moments.lean:138 arcs`): `stage P q = ⟪ω₀, ∏ M_{q_i} ω₀⟫` is the limit of $S$ on clusters translated to infinity in time order; `alter` (`:33`) uses permutation symmetry (`Table.order`) and rotation invariance; `exchanges` (`:73`) swaps two middle clusters using only $K=k$.`ortho`, $k=$ transposition of `timeAxis` and axis $0$ in $H_4$ (`:64`); `gens` (`:95`) upgrades to operator commutation by density (`full`).

**FORMAL** `YM/Ground/Spectrum.lean:127  OS.Ground.resolution` (`used`):
`(R : Table.Rotation S) (h : R.Oriented S) (s : S.Hierarchy) (u : ℕ → P.algebra) (hu : DenseRange u) : ∃ W : P.Resolution, W.Out`.

**DERIVED** (`:17-140`, `YM/Compact/State.lean`): `Theta := characterSpace ℂ X` (`:18`); `gelfandStarTransform` (`:21,97`); metrizability from the dense sequence (`tiny :34`); $\nu:=$ `Rep.sees P ω₀` $=$ `RealRMK.rieszMeasure` of $f\mapsto\langle\omega_0,\pi(f)\omega_0\rangle$ (`YM/Compact/State.lean:82,86,103`); total mass $\|\omega_0\|^2=1$ (`:101-103`); full support from `attains` (`:115`: $p\,\omega_0=0\Rightarrow p=0$) via `supports` (`:43`). Separability input: `Bid.B12` (`YM/Bid/Phase.lean:108`).

**ASSESSMENT** §6.1 and glossary `Hierarchy.Character`, `phaseMeasure`: same construction ($\mathcal A=C^*(M_A)$, $M_A=P_0B_{s,A}|_{\mathcal H_0}$, Gelfand + Riesz–Markov–Kakutani).

---

## 5. Component theories and clustering

**FORMAL** `YM/Phase/Mixture.lean:127-148`
```lean
structure Selection (B : Table L) where
  room : Chamber B timeAxis ; unselected : Spread room ; space : unselected.Resolution
  ensemble : space.X → Table L ; atPoint : space.X
  leaps : Chamber (ensemble atPoint) timeAxis ; slabs : Spread leaps
structure Selection.Certificate … (C : Selection S) : Prop where
  lengths : Spread.Laws C.unselected P
  still : ∀ x : C.room.D, ∀ i, C.room.flow.U i x = x
  decomposition : C.space.Out
  chosen (i) : C.space.receives (C.ensemble i) i
  states (i) : (C.ensemble i).Hierarchy
  sym i : R.Oriented (C.ensemble i)
  retains i d : (C.ensemble i).null d = S.null d
  coordinates i ; calculus i ; flux i : Table.StressLaws (C.ensemble i) J P.deriv R.lie
  goes : Spread.Laws C.slabs P
  heat : C.leaps.UniqueHeat
```
Every $\xi\in X$ carries a full `Hierarchy` (including RP on all four axes), $O(4)$ invariance, the same field quotient, the same derivative and Ward laws. `heat` is asserted only at the selected point.

**FORMAL** contracts, `YM/Bid/Phase.lean`: `B07` (`:82`, existence of $\xi\mapsto S^\xi$ with `Garland`: `receives`, `Basic`, `RealSpin`, `Homogeneous`, `respects S`, `Oriented`, `Smooth`), `B08` (`:88`: `∀ i, (p i).RP ∧ (p i).RPSmear`), `B09` (`:92`: `Inclusions`, `Derivatives`, `StressLaws`), `B10`/`B11` (`:101,104`: `Capped`), `B13` (`:111`), `B14` (`:115`). Assembly: `YM/Bid/Market.lean:10  Looms`, `YM/Org/Phase.lean:60  Loom.cleanse` (`used`).

**FORMAL** `YM/Work/B08.lean:27  char_nonneg`: for a closed star subalgebra $B\subset\mathcal B(E)$, a character $\varphi$, and $x\in B$ with $x\ge0$ as an operator: $0\le\varphi(x)$ (spectral permanence). **DERIVED** `timeGram` (`:38-64`): $\sum\bar c_ic_j S^\xi.\mathrm{gram}(w_i,w_j)=\chi_\xi\big(F^\dagger F\big)$, $F=\sum c_iX_{w_i}$ (uses `slim`); `allGram` (`:105`): RP on the other three axes from the time axis by `RealSpin.mirror` with the axis transposition in $H_4$.

**FORMAL** `YM/Phase/Picks.lean:128  Retain.lift_detect` (`used`): with section data `X : Columns C S d`, `Y : X.Trials`, `Q : Y.Valid f`, `P : Spread V`, `a : P.Resolution` and the included hypothesis `H : Funds Y Q P` (`:14-15`, `include H` at `:61`): `a.Out → a.receives D v → D.Symmetric → D.respects S → D.null d = S.null d`. **DERIVED**: short-distance detector rows compared with the free table `standard C` (`:44-125`).

### 5.1 Unique vacuum: almost every, then every

**FORMAL** `YM/Phase/Unique.lean:57  Cluster.exp_real`: for each positive-time word $b$, `∀ᵐ i ∂R.μ, amplitude (D i) b = (T i).expect b • (D i).omega0` (hypotheses: `S.Hierarchy` (section variable `H`, `include H P` at `:56`), `R.Out`, `Steady V`, `∀ i, R.receives (T i) i`, `∀ i, (T i).Hierarchy`; `D : ∀ i, Chamber (T i) timeAxis` arbitrary). **DERIVED** (`:57-86`): $\int\|P_0^\xi[b]\|^2d\nu=\|P_0[b]\|^2$ by dominated convergence of $\|E^\xi_s[b]\|^2$ (`emerges`, `norm_decrease`, `champ :42`) and $\int|\chi_\xi(M_b)|^2d\nu=\|M_b\omega_0\|^2$ (`at_M :49`); hence $\int\|P^\xi_0[b]-S^\xi(b)\Omega^\xi\|^2d\nu=0$.
**FORMAL** `:91  Cluster.lifts`: for one sequence `f : ℕ → Future L timeAxis` with `∀ i, horizon (D i) f` (the same countable family has dense span in every chamber `D i`; `horizon`, `:88`), and `S.Hierarchy`, `Steady V`, `∀ i, (T i).Hierarchy`, `R.Out`, `∀ i, R.receives (T i) i`: `∀ᵐ i ∂R.μ, (D i).UniqueHeat`. `:111  selects` (same hypotheses): `∃ i, (D i).UniqueHeat`.

**FORMAL** `YM/EveryPhase/Pack.lean:117-133  Almanac F`: for every $\xi$: chamber, spread, contour, Wightman datum `actors i`, isometry `J i` into the OS chamber, with base point equal to the data of `F`. `:95  sameBound : ‖B.place d w‖ ≤ ‖A.place d w‖` (slab bounds of every character chamber dominated by the unselected ones). `:208  Almanac.almostEvery`.

**FORMAL** `YM/EveryPhase/Light.lean:208  late`: $\exists R\ \forall\xi\ \forall x\in\mathbb R^3,\ |x|>R$: `averaged (delta (L.actors i) w) x = 0` (**DERIVED** `:208-219`: local commutativity `localPairs` at spacelike separation). `:221  light_bound`: $\exists M\ \forall\xi\ \forall u\in(0,1]:\ \nu^\xi_w(\{0<E\le u\})\le Mu^2$.
**FORMAL** `YM/EveryPhase/Decay.lean:173  inverse_square`: $\exists M\ \forall\xi\ \forall s\ge1:\ 0\le\langle A,(e^{-sH}-P_0)A\rangle\le M s^{-2}$, $A$ = finite sum of compactly smeared words.
**FORMAL** `YM/EveryPhase/Vacuum.lean:51  extends_decay`: same bound with $P_0$ replaced by $|\Omega\rangle\langle\Omega|$, for **all** $\xi$. **DERIVED** (`:51-78`): the set where the bound holds is closed (continuity in $\xi$: `uniform_heat`, `sum_pair`), contains $\nu$-a.e. $\xi$ (`almostEvery`, `proj_eq :22`), and $\nu$ has full support (`univ_of_closed :42`).
**FORMAL** `:80 cluster_zero`, `:115 all_plant`: $P^\xi_{E=0}x=\langle\Omega,x\rangle\Omega$ for all $x$, all $\xi$. `:146  every (i) : (L.chambers i).UniqueHeat`. `:155  boundary_realizes (i) : (L.actors i).Realizes …`.

**FORMAL** `YM/EveryPhase/Extension.lean:51-71  Completed F L` (fields): `isTheory i` (full `Realizes` for every $\xi$), `into_onto i : Surjective (L.J i)`, `euclid i : UniqueHeat`, `mink i` ($P_{E=0}x=x\iff x\in\mathbb C\Omega$), `light`, `heat`, `commutant i B` (weak commutant of the field algebra $=\mathbb C\cdot 1$), `continued_stress i`, `depends` (continuity of $\xi\mapsto W^\xi_n(v;g)$), `at_words` ($\int S^\xi(w)d\nu=S(w)$), `at_boundary` ($\int W^\xi_n(v;g)\,d\nu=W^{\mathrm{mix}}_n(v;g)$). `:75  all_characters : ∃ L : Almanac F, Completed F L` (`used`).

**FORMAL** (review group) `R/checks/ClusterCore.lean:38  chamber_word_cluster`: `S.Basic → V.UniqueHeat → lim_{t→∞} S.gram a u (travel v t) = S.expect (reflect u a) · S.expect v`; `:50  phase_word_cluster` for every character.

**ASSESSMENT** §6.2: clustering is proved for each $S^\xi$, not for $S^{\mathrm{mix}}$; uniqueness of the infinite-volume limit is not claimed.

---

## 6. Analytic continuation and Wightman reconstruction

### 6.1 Continuation

**FORMAL** `YM/Fields/Tall.lean`: `:19-20` `Small S C` (`bar u : S.Union →ₗ H.Op`); `:25` `concretized P`: `bar p (pin d v) = P.place (p+p) [(position 0 p, ⟨d, repr v⟩)]`; `:31` `interval z t := -I*z − t`; `:33` `rip w t x := F(interval w t) ∘ U(x)`; `:44-51` `trainB`, `matrix`:
$$F_n(z,\mathbf x;v)=\big\langle\Omega,\ B_p(v_1)\,R(z_2-z_1,\mathbf x_2-\mathbf x_1)\,B_p(v_2)\cdots B_p(v_n)\,\Omega\big\rangle,\quad R(w,\mathbf x)=F(-iw-2p)\,U(\mathbf x),\quad F(\zeta)=E(1)^{\zeta},$$
valid when $\mathrm{Im}\,z_{j+1}-\mathrm{Im}\,z_j>4p$ (`lit`, `enough` `:58-60`); `:66` `Defined F`.

**FORMAL** `YM/Boundary/Contour.lean`: `:28` `strict n := {z : StrictMono (Im z_i)}`; `:54-58` `Surface` (`W n : MultilinearMap ℂ (S.Union) (Distn (Points n))`), `Waves` (`F n : Times n → SpacePoints n → MultilinearMap …`);
```lean
-- :71-77
structure Region (T : Table L) : Prop where
  together (n) (v) : ContinuousOn (fun p => P.F n p.1 p.2 v) (strict n ×ˢ univ)
  hol (n) (v) (x) : DifferentiableOn ℂ (fun z => P.F n z x v) (strict n)
  roots (n) (v : Fin n → S.Tag) (x) (y) (hy : y ∈ east n) :
    P.F n (fun i => ↑(y i)*I) x (fun i => S.pin (v i).1 (v i).2) = S.useAt T (place x y) v
-- :89-93
structure Opens (F : Surface S) : Prop where
  int … : Integrable (fun x => P.restricted v y x * f x)
  profile (n) (v) (y) (hy : y ∈ east n) (f : Joint n) :
    Tendsto (fun ε => atSlopes P v y ε f) (𝓝[>] (0:ℝ)) (𝓝 (F.W n v f))
```
`:96-100` `NonTangentialFree` (limit over all ordered heights $u\to0$); `:119-121` `Contour.From C T := heat : Region T ∧ emerges : Opens world`. `f : Joint n` are unrestricted joint Schwartz functions on $(\mathbb R^4)^n$.

**FORMAL** contracts `YM/Bid/Corners.lean:37-66` (`C01`–`C06`: existence of `Small`, `Slice`, `Waves` with `Region`; bounds; cone support of the boundary distribution), `YM/Bid/Tar.lean:20-89` (`C10`–`C21`), `YM/Bid/Grow.lean:29-54` (`C22`–`C29`); proofs bundled in `YM/Integrated.lean:182  reconstructionArcs`; `YM/Next/BOUNDARY/Stage.lean:46  contour : Bid.Pantry S T V P A → ∃ B : Contour S, B.From T`.

### 6.2 Lorentz covariance from Euclidean rotations

**FORMAL** `YM/Fields/Star.lean:22-35  Spins`, `Spins.Descends X R h`: `rail : Lorentz → S.Union ≃ₗ S.Union`, a representation; `spatial`: on spatial rotations it equals `R.act`; `boosts`: $\frac{d}{dt}\big|_0\,\mathrm{shell}(\mathrm{boost}_i(t))\,p=-i\,R.\mathrm{lie}(\mathrm{plane}(3,i))\,p$; `commutes` with the time-reflection adjoint.
**FORMAL** `YM/Bid/Corners.lean:92  Boosty`, `:95  C07` (hypotheses include `R.Oriented T`, `R.Laws V h.spin`, `K.Descends R h.spin`), `:99  C08` (strong differentiability of the Poincaré push on Schwartz space), `:103  C09 : A16 → C08 → … → Boosty R Y → Y.NonTangentialFree W → Urs W K`; `YM/Bid/Angular.lean:114-116  A16 : beamGens = ⊤` (spatial rotations and boosts generate the Lorentz group).

### 6.3 Field operators

**FORMAL** `YM/Fields/Star.lean:95-99`: `Surface.expect b`, `kernel J b c := W.expect (rev J b ++ c)`, `wordsPositive := NNKernel (W.kernel J)`. `YM/Fields/Stems.lean:20` `Soil W J := Kernel.Gram (W.kernel J)`; `:120` `starter` (field = prepend a letter; domain = range of finite word sums).

**FORMAL** `YM/Fields/System.lean:124-135`
```lean
structure Wightman.Realizes {W : Surface S} (R : Wightman S) (V : S.Rotation) (h : S.RealSpin) : Prop where
  induced : starRead R.J h          ;  letters : R.spin.Descends V h
  total : R.operators.Total         ;  adj : R.operators.sharpPair R.J
  meets : R.operators.realizes W    ;  localPairs : R.operators.commutes
  faithful : R.operators.notLost    ;  covariance : Symmetries R.spin R.action
  spectral : R.action.orbit.Spectrum R.momentum
  forward : R.momentum.region Mink.coneᶜ = 0
  unique (v) : (∀ x, R.action.orbit.translation x v = v) → ∃ z : ℂ, z • R.operators.vacuum = v
```
(`Total` `:41-45`: $\|\Omega\|=1$, dense domain, domain $=$ span of word vectors, temperedness; `sharpPair` `:47`; `notLost` `:58`; `commutes` `:88`.)

**FORMAL** `YM/Next/BOUNDARY/Core.lean:34-44  FieldCore` = `Realizes` without `unique`. `:156-161  Attachment F V U`: `acts : F.action.Intervenes U Ω` (`YM/Fields/Spectrum.lean:103-106`: $U$ isometric, intertwines translations, $U\Omega_W=\Omega_{OS}$), `smears` (heat vectors converge to $U\Psi f$). `YM/Fields/Spectrum.lean:108  Action.spectrum` (forward cone from $H\ge0$ in the OS space and Lorentz covariance), `:116  Action.only` (translation-invariant vector ⇒ multiple of $\Omega$, given `UniqueHeat`). `Core.lean:191  Attachment.with_heat : Attachment F V U → FieldCore W R h F → V.UniqueHeat → F.Realizes R h`.

**DERIVED** positivity of $W$ (`YM/Fields/Lo.lean:37-71`, `YM/Fields/Tall.lean:92-110`): `Lamp.here`: $\lim_{s,t\downarrow0}\langle \mathrm{heatCup}\,v\,s,\mathrm{heatCup}\,w\,t\rangle_{OS}=W.\mathrm{kernel}\,J\,v\,w$; `Cups.out` gives $q$ with $\langle q(x),q(y)\rangle=W.\mathrm{kernel}\,J\,x\,y$; `Outfield.safe : W.wordsPositive J`. Wightman positivity is inherited from the OS Hilbert space of the same phase.

**FORMAL** `YM/Next/BOUNDARY/Stage.lean`: `:167  establishing` (→ `∃ F : Wightman S, F.J = J ∧ F.spin = K ∧ FieldCore W X.turns h F`); `:200  compatible`; `:217  Compatible.vacuum`; `:247  after_materializes` (`used`):
`Materializes X α s.kernel.spin → K.Descends X.turns s.kernel.spin → ∃ (B D : Contour S) (F : Wightman S), F.spin = K ∧ Relativistic X α B D F s.kernel.spin ∧ Compatible … B ∧ Compatible … D`.
`Relativistic` (`YM/Spec/Closed.lean:50-54`): `allWorld : B.From S` (unselected table), `chosen : A.From (Y.ensemble Y.atPoint)`, `qt : F.Realizes (W := A.world) X.turns h`.

Status: `YM/Fields/Lo.lean:85  Boundary.harvest` and `YM/Org/Theatre.lean:86  Stage.go` are `outside`; the headline path is `establishing` + `Attachment.with_heat`.

**ASSESSMENT** glossary (`Hierarchy.H`, `theory`, `Reconstructed.axioms`): word space with inner product from Wightman boundary values; isometric map into the selected phase's OS space intertwining translations; spectrum condition from OS positivity of energy plus Lorentz covariance; vacuum uniqueness pulled back through the isometry.

---

## 7. The reconstruction theorem as stated

### 7.1 Public target (comparator)

**FORMAL** `PublicTheory.lean`: `:255-262` `WightmanTheory`; `:270-278` `W0` (`spectralRepresentation`: `charFun (energyMomentum.diagonal ψ) p = ⟪ψ, U(p)ψ⟫`; `positiveEnergy : projection forwardConeᶜ = 0`; `uniqueVacuum`); `:282-284` `W1` (`DomainAxioms` `:127-133`: $\|\Omega\|=1$, dense domain, `domain = span (range vector)`, continuity of $f\mapsto\Phi_v(f)\psi$; `AdjointAxiom` `:136-141`); `:287-307` `W2` (label representation, domain and vacuum invariance, `fieldCovariance`; `PoincareAction.coordinates : Symmetry ≃ₜ ProperLorentz × Spacetime` `:235`, `pullback` `:242-243`); `:310-311` `W3` (`LocalCommutativity` `:149-156`: operators commute on the domain when supports are spacelike separated); `:159-161` `Faithful`.

**FORMAL** `ChallengeSpec.lean:117-143  Hierarchy.Reconstructed` (fields): `axioms : T.theory.Axioms`; `faithful`; `injective d : Injective (T.toLabel d)`; `acts`; `covers`; `represents`; `normalized : IsProbabilityMeasure T.phaseMeasure`; `fullSupport : T.phaseMeasure.IsOpenPosMeasure`; `permutation` and `smooth` for $s\in\{\text{none}\}\cup X$; `characterContinuity`; 
`mixture : ∫ T.correlation (some i) a x ∂phaseMeasure = T.correlation none a x` ($x\in$ `separated n`);
`analytic : DifferentiableOn ℂ (fun z => T.continuation v z space) (orderedTube n)`, `orderedTube n = {z | StrictMono (Im z_i)}` (`:95-96`);
`root : StrictMono (time ∘ x) → T.continuation v (imaginaryTimes x) (spatialPoints x) = T.correlation (some T.selected) v x`;
`boundary : StrictMono height → Tendsto (fun r => ∫ x, T.continuation v (complexShift r height x) (spatialPoints x) * tensorTest tests x) (𝓝[>] 0) (𝓝 (vacuumExpectation …))`, where `tests : Fin n → TestFunction`, `TestFunction := SchwartzMap Spacetime ℂ` (`PublicTheory.lean:70`) and `tensorTest tests x = ∏ i, tests i (x i)` (`ChallengeSpec.lean:113-115`): the public field is stated for product tests and, for each fixed ordered direction `height`, the radial limit $r\downarrow0$; the source statements `Waves.Opens.profile` / `NonTangentialFree.corner` (`YM/Boundary/Contour.lean:92-93,99-100`) are for joint tests `f : Joint n`.

In `Reconstructed` the Hilbert space, fields and continuation are those of the single selected character `T.selected`; the other characters enter through `correlation (some i)`, `characterContinuity`, `mixture`.

**FORMAL** `HierarchyBridge.lean:79  publicReconstruction (L : EveryPhase.Almanac F) (h : EveryPhase.Completed F L) : (hierarchy F Q).Reconstructed`; `:27-42  hierarchy` (`H := stateSpace F.action`, `Character := F.α.space.X`, `phaseMeasure := F.α.space.μ`, `selected := F.α.atPoint`, `continuation := F.A.waves.F`); `PublicView.lean:102  view_axioms : A.Realizes V h → (view A).Axioms`.

### 7.2 Source headline (every character)

**FORMAL** `YM/Nonperturbative/HeadlineSpec.lean:52-71  Headline.WightmanAxioms A W`: `norm`, `dense`, `cyclic`, `tempered`, `adjoints`, `moments` ($\langle\Omega,\Phi(b)\Omega\rangle=W(b)$), `positive : W.wordsPositive A.J`, `localFields`, `symmetries`, `strong`, `spectral`, `forward`, `unique`.
`:75-81  Headline.Reconstruction F L`: `unselected : F.B.From S`; `selected : F.A.From (F.α.ensemble F.α.atPoint)`; `chosen : WightmanAxioms F.action F.A.world`; `characters (i) : WightmanAxioms (L.actors i) (L.contours i).world`; `average : ∫ (L.contours i).world.W n v g ∂μ = F.B.world.W n v g`.
`YM/Nonperturbative/Headlines.lean:19  existence` (headline `YM.Nonperturbative.existence`); `Construction.lean:15-40  YangMills.constructed` includes `∀ i, (view (L.actors i)).Axioms` (`:27,39`).

**ASSESSMENT** §6.1 Theorem 6.1: for every $\xi\in X$: (1) translation spectrum, positive energy, vacuum uniqueness; (2) common domain, regularity, adjoints, cyclicity; (3) Poincaré covariance; (4) local commutativity; (5) analytic continuation and recovery of correlations; (6) faithfulness.

---

## 8. Full Euclidean invariance

### 8.1 Discrete symmetries of the limit

**FORMAL** `YM/Extraction/LatticeFamily.lean:74  Family.oriented`: `C.Makes → (∀ i, C.ref (v i).1 ≤ N) → ∀ s : Signed, ∀ t x, C.numeric N p (move s ∘ v) (affine s t ∘ x) = C.numeric N p v x`. `YM/Source/Construction.lean:88  Family.rotated` (covariance of the renormalised lattice insertion under $H_4$ and lattice translations; `used`). Continuum consequence: `Hierarchy.spin` (`RealSpin.mirror`) and `Hierarchy.translations`.

**ASSESSMENT** §6.3, §4.3: the gauge fixing used in the RG is invariant under the discrete lattice symmetries, obtained by averaging over symmetry-breaking choices. (Source location inside the RG modules not identified by this digest; see "Not read".)

### 8.2 Definitions

**FORMAL** `YM/Euclid/Differential.lean:20-22  DiffPlan S`: `rise : Field d → Field e` ($d\le e$), `deriv d a : Field d →ₗ Field (d+1)`; `:58-64` `Inclusions T`, `Derivatives T` ($S(\partial_aB,\dots)=\partial_{x_0,a}S(B,\dots)$ on $\mathrm{Conf}$).

**FORMAL** `YM/Euclid/Stress.lean`
- `:22-24` `Rotation S`: `act d : Ortho → Field d ≃ₗ Field d`, `lie d : Ortho.Skew →ₗ[ℝ] End(Field d)`.
- `:31-42` `Rotation.Laws P H`: continuity, group law, agreement with $H_4$ (`signed`), reality, unit fixed, compatibility with `rise`, `vector` ($K\cdot\partial_a=\sum_iK_{ia}\partial_i\,K\cdot$), `infinitesimal`.
- `:46-48` `Oriented T := ∀ n v, ∀ x ∈ conf n, ∀ K : Ortho, S.useAt T (K x) (K·v) = S.useAt T x v` — full $O(4)$ invariance.
- `:57` `Stress S := Axis → Axis → S.Field 4`; `:59-62` `Conserved P H J`: $J_{ab}=J_{ba}$, $\overline{J_{ab}}=J_{ab}$, $\sum_a\partial_aJ_{ab}=0$ in `Field 5`; `:64` `Tensorial R J`; `:68` `RawTensor H J` (rank-2 tensor under $H_4$).
- `:72-73` `Window x χ`: $\chi\in C_c^\infty$, $\chi\equiv1$ near $x_0$, $x_i\notin\mathrm{supp}\chi$ ($i\ge1$).

```lean
-- YM/Euclid/Stress.lean:79-97
def shellGrad (χ) (b : Axis) (x : Points (n+1)) (q) (B : S.Field d) :=
  - ∑ a : Axis, ∫ y : E4, ((D (basis a) χ y : ℝ) : ℂ) *
    S.useAt T (Points.cons y x) (Fin.cons ⟨4,J a b⟩ (Fin.cons ⟨d,B⟩ q))
structure StressLaws (Y : ∀ d, Axis → S.Field d →ₗ[ℂ] S.Field (d+1))
    (A : ∀ d, Ortho.Skew →ₗ[ℝ] (S.Field d →ₗ[ℂ] S.Field d)) : Prop where
  translation … (w : Window x χ) (b) (d) (B) : shellGrad T J χ b x q B = S.useAt T x (Fin.cons ⟨d+1,Y d b B⟩ q)
  rotation … (w : Window x χ) (g : Ortho.Skew) (d) (B) : shellSpin T J χ g x q B = S.useAt T x (Fin.cons ⟨d,A d g B⟩ q)
```
(`shellSpin` `:84-86`: the same with the Killing field $g\,(y-x_0)$.)
$$-\sum_a\int d^4y\ \partial_a\chi(y)\,S\big(J_{ab}(y),B(x_0),\dots\big)=S\big((Y_bB)(x_0),\dots\big).$$

### 8.3 Existence of the conserved tensor

**FORMAL** `YM/Next/UV_STRESS/Tensor.lean:59` `SymSpace`, `:75` `KernelSpace H` (symmetric, real, $H_4$-tensorial, centred), `:100` `rayDiv`, `:117` `currentDiv : KernelSpace H →ₗ[ℝ] Vectors H`, `:121  linear_cons : currentDiv v = 0 ↔ Conserved V H v`.
**FORMAL** `YM/Next/UV_STRESS/Dimension.lean:153-158  FreeDiv T h p` (for the free comparison table `Bel C.book`: `onto`, `one : finrank ℝ (ker currentDiv) = 1`, `enters`, `origin : Conserved`, `sign : T.J ≠ 0`); `:165  differential_rank`: `FreeDiv T a p → W.Derivatives S → … → Approaches … → Stable … → Surjective (currentDiv W H.spin ho) ∧ finrank ℝ (ker (currentDiv W H.spin ho)) = 1`.
**FORMAL** `YM/Next/UV_STRESS/Limit.lean:129  produce_current`: `∃ J : KernelSpace H.spin, ∃ Y : Scaling S, J.val ≠ 0 ∧ currentDiv W H.spin ho J = 0 ∧ … ∧ Y.meter J.val T.J`.

**ASSESSMENT** §7.1: the conserved symmetric tensors in $F_4$ (fixed by conjugation, centred, $H_4$-tensorial, divergence zero in $F_5$) form a one-dimensional real space; normalisation fixed by the Ward identity.

### 8.4 Raw Ward identity

**FORMAL** `YM/MergeProof/West/Bravo.lean:55  annular_fieldA` (`used`): hypotheses `C.Makes`, `Cells.CellHyp C F`, `F.PointLimits C S`, `S.Hierarchy`, `V.Derivatives S`, `Conserved V H.spin J`, a smooth Killing field $U$ homogeneous of degree $p$, `D + (3+p) = d + 4`, `Aroma C`; conclusion
`∃ B : S.Field D, ∀ n q x, x ∈ conf → ∀ χ, Window x χ → flux J χ (fun y => U (y − x 0)) x q v = disc (Fin.cons ⟨D,B⟩ q) x`.
**FORMAL** `YM/MergeProof/West/Orange.lean:33  shells_law`: `… → ∃ (p : Parts S) (Y : SpinRows S), StressLaws S J p Y` ($U=e_i$, $p=0$, $D=d+1$; $U=$ orbital, $p=1$, $D=d$).
**DERIVED** (`Bravo.lean:31-89`, `West/Blanca.lean:49 tenet`, `YM/Next/UV_STRESS/Plateau.lean:14 unchanged_flux`): conservation makes the flux independent of the window; the window is shrunk to radii $r_l\to0$; short-distance bounds (`zone`, `West/Ozone.lean:21`, from `Aroma` and `CellHyp`) show that any finite linear relation among all field testers of `Field D` annihilates the flux; finite-dimensional duality (`obtainable`, `Bravo.lean:31`) and `Work.A04.finite_faithful` give $B$. The maps $p$, $Y$ are a priori unidentified.
**FORMAL** `YM/Climb/Beams.lean:66-69  Pre H V J p Y := Conserved V H.spin J ∧ RawTensor H.spin J ∧ StressLaws S J p Y`; `YM/Org/Input.lean:172-186  IR`, `UV` (`planet : Climb.Pre …`, `weak : ActLaw …`, `tables : Grill C F`); producer `YM/MergeProof/Emanate.lean:31  emanate` (`∃ M I, I.J ≠ 0 ∧ UV C F S W M I`).

Status: the lattice Haar/Wilson change-of-variables Ward modules `YM/Push/STRESS_FLUX/{Haar,Ward,Discrete,Jacobian,Weak,Surface,Scaling,Matching,…}.lean` have 0 `used` declarations in `verification/module-usage.tsv`; the headline Ward identity is the continuum statement above.

### 8.5 Decay of the stress flux; no spontaneous breaking

**FORMAL** `YM/Ward/Sum.lean:25-35`: `angular W T q K x := Σ_i [ S(…,T_K q_i,…) + Σ_b (K x_i)_b S(…,∂_b q_i,…) ]`; `commutes`; `onLine a x := ∀ i, ∃ t, x i = t • e_a`; `Collinear := ∀ a n K q x, x ∈ conf → onLine a x → angular W T q K x = 0`. `YM/Climb/Beams.lean:72` `localTurn p Y K q x` (same with raw $p$, $Y$).

**FORMAL** `YM/Next/ROTATIONS/River.lean:84  flux_value`: for `Pre H P J p Y`, $x\in\mathrm{Conf}_{m+1}$, and $F_b\in C_c^\infty$ equal to the Killing field `roll K` near every $x_i$:
$$\mathrm{localTurn}\ p\ Y\ K\ q\ x=-\int d^4y\ \sum_{a,b}\partial_aF_b(y)\,S\big(J_{ab}(y),q(x)\big).$$
(`paid_zero :67`: the integral vanishes when $F$ vanishes near all $x_i$, by conservation.)

**FORMAL** `YM/Next/ROTATIONS/Budget.lean:35  Budget a f := ∃ C ≥ 0, ∀ᶠ n, ‖f n‖ ≤ C·fuel a n` (`:15` `fuel a n := exp(n·a)`); `:51  Budget.limits : a<0 → f → 0`.
**FORMAL** `YM/Next/ROTATIONS/Yard.lean:105  blows`, `YM/Next/ROTATIONS/Route.lean:49  drained`: for `Conserved`, `RawTensor`, $a\ne b$, $x$ on a coordinate line $l$: `(∀ᶠ n, Integrable (draught x q J a b l n)) ∧ Budget (-1) (fun n => ∫ draught …)`; `YM/Next/ROTATIONS/Vanishing.lean:68  exterior_size` (`Budget (-101)` for an exterior piece).
**FORMAL** `Route.lean:57  axisTurn`, `:83  fullTurn`, and
```lean
-- YM/Next/ROTATIONS/Route.lean:114
theorem outer (P : DiffPlan S) (H : S.Hierarchy) (hp : P.Derivatives S) (hi : P.Orientation H.spin)
    (J : Stress S) (p : Parts S) (Y : SpinRows S) (h : Pre H P J p Y) :
    Bid.LineSum p ∧ ∀ K a n (q : Fin n→ S.Tag) (x : Points n), x∈conf _ → onLine a x → localTurn p Y K q x=0
```
`:123  miles : YM.Bid.Miles` (`used`).

**DERIVED** (`Route.lean:14-67`; header `YM/Next/ROTATIONS.lean:33-115`; `Switch.lean:145 alternate`; `Mode.lean:94`, `Walk.lean:37`, `Vanishing.lean:51` with `V : ∀ i, Chamber S i`): the test field `vane a b l n` is compactly supported and equals the Killing field of the $(a,b)$ rotation near the points for large $n$; cross-gradients cancel identically; the remaining exterior integrals are bounded with spectral measures `ν (V i) A` of the OS semigroups of several axes $i$ (RP chambers for all four coordinate planes), opposite reflection parities on two axes (`opp`, `alternate`), transverse moment bounds (`Moments.lean:228 point_moment`), conservation constraints (`Constraints.lean`). The flux is $O(\lambda_n^{-1})$, hence the constant `localTurn` is $0$.

**ASSESSMENT** §6.3: third part of the proof — invariance is not spontaneously broken because the stress-energy flux decays at infinity; "intricate argument using reflection positivity in multiple orthogonal planes".

### 8.6 From collinear configurations to all configurations

**FORMAL** `YM/Ward/Walk.lean:45  Still x := ∀ p K, angular W T p K x = 0`; `YM/Ward/Axis.lean:130  Ward.global`: `S.Hierarchy → W.Derivatives S → commutes W T → Collinear W T → ∀ n, ∀ x ∈ conf n, Still W T x`.
**DERIVED** (`YM/Ward/Walk.lean:15-27 channel`, `YM/Ward/Extreme.lean:103,132 last_adv, first_adv`): real-analyticity of the correlations in the position of the earliest/latest point along an axis, from the OS chamber of that axis; vanishing of all derivatives on collinear configurations; density.

### 8.7 Normalisation, group integration, result

**FORMAL** `YM/Bid/Town.lean:13-15  Miles`; `:49-50  pressured : ∃ c : ℝ, c ≠ 0 ∧ ∀ d, leaves I.p d = c • leaves V.deriv d` (uses `A04`, `A05`, `A06` and the free comparison datum `W : MaxwellData C`, `W.T.hκ : κ ≠ 0`); `YM/Climb/Beams.lean:83-87  Crystal H V J p Y c` (`positive : c ≠ 0`, `sizes : p = c·∂`, `ready : commutes V (c⁻¹•Y) ∧ Collinear V (c⁻¹•Y)`).
**FORMAL** `YM/Bid/Angular.lean`: `:74` `Brackets Y` (Lie algebra relations), `A08` (`:76`), `:102-103  A13 : AxisGens = ⊤` ($H_4$ and one-parameter subgroups generate $O(4)$), 
`:105-107  A14 : A13 → ∀ S H V, V.Inclusions S → V.Derivatives S → ∀ U : Rotation S, Port U H.spin → (∀ n x, x ∈ conf n → Still V U.lie x) → U.Laws V H.spin ∧ U.Oriented S`,
`:109-112  A15 : … → ∃ J' : Stress S, Conserved V H.spin J' ∧ Tensorial X J' ∧ StressLaws S J' V.deriv X.lie`.
**FORMAL** `YM/Org/Twist.lean:29-43  Commission` (`shape`, `scales`, `lens`, `group`, `retune`, `generate`); `:45  Commission.picks : ∃ c U J, Tab S V W I H c U J ∧ ∃ K0 : Boundary.Spins S, K0.Descends (mill W I c U) H.basis.kernel.spin`; `YM/Bid/Town.lean:159-160  station` (arguments `Miles`, `A01`–`A11`, `A13`–`A17`; `A12` is not an argument).
**FORMAL** `YM/Spec/Closed.lean:34-43  Locals X h`: `spots : X.turns.Laws …`, `motion : X.turns.Oriented S`, `conserved`, `spin : Tensorial`, `charges : StressLaws S X.energy X.derivatives.deriv X.turns.lie`.

Result: $S^{\mathrm{mix}}$ is $O(4)$-invariant on $\mathrm{Conf}_n$ with a label representation; translation Ward identity with $Y_b=\partial_b$; rotation Ward identity with $A=$ `turns.lie`. Each $S^\xi$ inherits both (`Certificate.sym`, `Certificate.flux`).

**FORMAL** `YM/Euclid/OtherPlanes.lean:77-80  ClassWords.tests`, `transported : T.Hierarchy → R.Laws P H → R.Oriented T → T.respects S → tests T R H a K b` (RP on every rotated and translated hyperplane).

Order of use: `Oriented S` is an input of the phase decomposition (`inert`, `adjunction`, `resolution`, Section 4) and of the boost construction (`C07`, Section 6.2).

---

## 9. Independent OS check of the review group

Scope (**FORMAL** headers `R/checks/CompleteOS.lean:4-5`, `R/docs/examples/OSAxioms-20261028.lean:10-19`): one scalar field (centred trace of the stress tensor), selected character, test space `ZeroDiagonalSchwartz 3 n` (Schwartz functions flat to all orders on every coincidence diagonal).

**FORMAL**
- `R/checks/Temperedness.lean:14` `schwinger F n f := ∫ targetKernel F n x · f x`; `:67  E0_tempered`; `R/checks/TargetKernel.lean:55  targetKernel_bound` ($|K_n(x)|\le B\,\mathrm{sep}(x)^{-N}$).
- `R/checks/Invariance.lean:21  E1_translation_invariant`, `:107  E1_rotation_invariant` (all $R$ with $R^{T}R=1$), `:31  E3_symmetric`, `:47  E0_reality`.
- `R/checks/ReflectionPositivity.lean:17  compact_reflection_positive` — source input `(F.phase.phase.states F.α.atPoint).onTests.2 timeAxis` (`:24`), i.e. `RPSmear` of the selected component; `:37  reflection_positive_family`; `:48  E2_reflection_positive (B : BorchersSequence 3) (hB : supports in OrderedPositiveTimeRegion) : (OSInnerProduct 3 (schwinger F) B B).re ≥ 0`.
- `R/checks/CompleteOS.lean:14  E4_cluster_norm`, `:37  E4_cluster : ClusterObligation F`, `:60  verifiedOS : OsterwalderSchraderAxioms 3`, `:62  verifiedOS_growth` (E0′), `:67  constructed_OS_family`.

**ASSESSMENT** §10, §10.1: diagonal-flat tests do not detect contact terms; the check concerns the centred-trace hierarchy only; the submission's own reconstruction supplies tempered Wightman distributions on unrestricted Schwartz tests.

---

## 10. Assembly on the headline path

**FORMAL** `YM/MergeProof/Summit.lean:17  Acme.glistens` (`used`): `Calibrated C → V.Inclusions S → V.Derivatives S → UV C f S V W I → Nonempty (Final C f S)`. **DERIVED** (`:18-30`), in this order:
1. `Bid.station W V I H Outer.miles Work.A01.answer … Work.A11.answer Work.A13.answer … Work.A17.answer` (`:18-21`; no `A12`) → `Commission`; `picks` → $c$, $U$, normalised $J$, `Tab` (contains `Locals`: $O(4)$ invariance), Lorentz label datum $K$ with `Descends`.
2. `Bid.Looms seats B01…B18` → `Loom`; `cleanse T.locality` → `Selection α`, `Materializes` (phase decomposition, components, one $\xi_*$ with `UniqueHeat`).
3. `Next.BOUNDARY.after_materializes` → contours for $S^{\mathrm{mix}}$ and $S^{\xi_*}$, Wightman datum, `Relativistic`.

`YM/Spec/Closed.lean:64-73  Final`; `YM/SharpGram/Common.lean:41  common` (adds `EveryPhase.all_characters`); `YM/Nonperturbative/Continuum.lean:52  continuum`; `Construction.lean:15  constructed`; `Solution.lean:4  jointExistence`.

---

## Not read

- Proof bodies of `Work.A01`–`A17`, `B01`–`B07`, `B09`–`B18`, `C01`–`C29` (only the contract statements in `YM/Bid/*.lean` and `Work/B08.lean:1-140` were read).
- `YM/Next/ROTATIONS/*.lean` other than `Route.lean`, `River.lean`, `Budget.lean:35-76` (signatures only for `Switch.lean:107-152`, `Vanishing.lean:68-80`, `Yard.lean:105-113`, `Axis.lean:150-175`); the estimates `mass`, `point_cost`, `line_cost`, `budget_lock`, `grant` are known only from the file header `YM/Next/ROTATIONS.lean:33-115`.
- `YM/Push/STRESS_FLUX/*.lean`: headers only; 26 of 40 modules have no `used` declaration.
- `YM/Mink/*.lean` (Lorentz and Poincaré group definitions), `YM/Heat/*.lean` beyond the lines cited, `YM/Spectral/*.lean`, `YM/Compact/State.lean` beyond `:82-103`.
- `YM/Phase/{Approx,Detect,Square}.lean`; `YM/Ground/Moments.lean` (only `arcs` signature); `YM/OS/Halves.lean` beyond statements.
- `YM/EveryPhase/{Average,Barycenter,Charge,Court,Cross,Decree,Docks,Frequency,Frost,Hot,Implement,Irreducible,Killing,Pages,Polynomials,Projection,Pure,Seeds,Shell,Slots,Strip,Surjective,Tensor,Through,Vitali}.lean` (signatures of a few lemmas only).
- `YM/Next/BOUNDARY/*.lean` other than `Stage.lean` and `Core.lean:34-44,156-197`.
- `YM/Next/UV_STRESS/*.lean` other than `Tensor.lean:55-126`, `Dimension.lean:150-185`, `Limit.lean:110-160`, `Shell.lean:1-40`; `YM/MergeProof/West/{Blanca,Ozone,Puppy,Fur}.lean` beyond the statements cited.
- The symmetric (lattice-symmetry-preserving) gauge fixing of the RG: not located in the source; only ASSESSMENT §4.3, §6.3 and the consumer statement `Family.rotated` are cited.
- `YM/Trace/*` (selection of $\xi_*$ by trace two-point behaviour; ASSESSMENT glossary `Hierarchy.selected`).
- `R/checks/{ReflectionTransport,ClusterCones,ClusterKernel,ClusterTarget,ClusterSchwartz,ClusterDomination,RemainingObligations,Temperedness}.lean` beyond theorem signatures; `R/checks/YangMills/OSRecon/*`; `R/evidence/`, `R/verification/` logs.
- Whether `Table.Capped`, `CellHyp.centered`, `Aroma`, `MaxwellData`, `ActLaw`, `Grill` are produced with the estimates claimed: producer side belongs to other digests.

---

## Dependence on the pure-gauge measure

### (i) Positivity of the Wilson Boltzmann weight / lattice law a probability measure

1. `YM/Wilson/Law.lean:58-59,76,82-96`: `bare β U = exp(−β·energy U) > 0`, `partition_pos`, `law` defined by `withDensity` of a real nonnegative density with respect to the product Haar measure, `IsProbabilityMeasure`.
2. `YM/Slice/Reflection.lean:98-114` `reflected_positive`: uses `moment_formula` (`Law.lean:110`), `partition_pos` (`:113`), real factorised weights `area`, `rim` (`:29-30,52-56`), kernel positivity `portPos C β u hβ` (`:72`), hypothesis $0\le\beta$.
3. `YM/Cells/Certificate.lean:14-24` `Seam`: chessboard inequality and seminorm for `moment β`; `YM/Cells/Packing.lean:68-79` `CellHyp.centered` (`rootTest`).
4. `YM/Extraction/Harvest.lean:20-60` `posVectors`, `realPositive`: positivity of the lattice form `form β (plane …)` for the law `law G (C.side N p) (C.beta N p)`.
5. `YM/Extraction/LatticeFamily.lean:71-72` `num`: lattice correlations are Bochner integrals of products against `law`; `YM/Extraction/Inherited.lean:166-173`: $S_0=1$ from total mass $1$.
6. `YM/OS/Schwinger.lean:84` `nil_norm` ($\|\Omega\|=1$) → `YM/Ground/Spectrum.lean:101-103` (`IsProbabilityMeasure` of the phase measure); `YM/Phase/Unique.lean:57-86` (dominated convergence in the probability measure $\nu$).
7. `YM/Cells/Cut.lean:113` `Interior.cost` (bounded observables; integrability by finiteness of the measure: `YM/Wilson/Law.lean:105`).

### (ii) Absence of Grassmann variables

1. `YM/Wilson/Law.lean:24`: configuration space is link variables only; observables are functions `Config G n → ℂ` (`YM/Cells/Cut.lean:109`).
2. Lattice reflection is $F\mapsto\overline{F\circ\vartheta^{*}}$, complex conjugation of a function (`YM/Cells/Cut.lean:117`, `YM/Cells/Polar.lean:48`).
3. `YM/Euclid/Table.lean:71-73` `Symmetric`: invariance under all permutations with no sign; proved from commutativity of the scalar product `∏ C.seen` (`YM/Extraction/Inherited.lean:152-163`, `Equiv.prod_comp`).
4. Uses of `Symmetric`/`Table.order` (`YM/Euclid/Words.lean:107`): hermiticity of the Gram kernel (`YM/OS/Schwinger.lean:52-56,68-74`); `YM/Ground/Permute.lean:33-43,73-93` (commutativity of the ground algebra); `YM/Euclid/Differential.lean:108-140` (slot independence of derivatives); `YM/Euclid/Lift.lean:108` `class_perm`.
5. `YM/Euclid/Words.lean:64` `reflect`: list reversal and label conjugation, no sign factor.
6. `YM/Ground/Permute.lean:149` `adjunction` and `YM/Ground/Spectrum.lean:127` `resolution`: commutative $C^*$-algebra, Gelfand spectrum, characters; `YM/Work/B08.lean:27` `char_nonneg`.
7. Locality as commutation for every pair of labels: `YM/Fields/System.lean:88-89` `commutes`, `YM/Fields/Stems.lean:33-34` `Regional`, `PublicTheory.lean:149-156` `LocalCommutativity`; used in `YM/EveryPhase/Light.lean:208-219` (`late`).
8. `YM/Euclid/Table.lean:55-56`: correlations are ℂ-multilinear maps of commuting label vectors.

### (iii) Reflection positivity of a bosonic measure

1. Definition on all four coordinate planes: `YM/Euclid/Words.lean:123-124,136-138,141-148`.
2. OS spaces and contraction semigroups: `YM/OS/Schwinger.lean:68,82`, `YM/OS/Flow.lean:70`, `YM/OS/Dynamics.lean:106`.
3. Slab operator bounds: `YM/OS/Train.lean:20,95,116`, `YM/OS/Halves.lean:70,122`.
4. Phase decomposition: all of Section 4 lives on `Chamber S timeAxis`; component RP `YM/Work/B08.lean:38-64,105` (`answer : Bid.B08` at `:206`).
5. Chessboard input to the raw Ward identity: `Cells.CellHyp` in `YM/MergeProof/West/Bravo.lean:55`, `West/Orange.lean:33`, `West/Blanca.lean:49`.
6. Rotation descent: `S.Hierarchy` and chambers on several axes, `YM/Next/ROTATIONS/Route.lean:114`, `Switch.lean:107,145`, `Mode.lean:94`, `Moments.lean:228`, `Vanishing.lean:68`.
7. Analyticity for `Ward.global`: `YM/Ward/Walk.lean:15-18`, `YM/Ward/Extreme.lean:103,132`.
8. Continuation and Wightman positivity: `YM/Fields/Tall.lean:33-51`, `YM/Fields/Lo.lean:37-71`, `YM/Fields/Spectrum.lean:108-121`.
9. Review check E2: `R/checks/ReflectionPositivity.lean:24`.

### (iv) The specific coupling slope

1. In the modules of this area the coupling enters only through $0\le\beta_{N,p}$: `YM/Cells/Packing.lean:81-84`, `YM/Cells/Certificate.lean:21`, `YM/Slice/Reflection.lean:98`.
2. `ChallengeSpec.lean:13-14` `WilsonRegularity.running` and `HierarchyBridge.lean:16-23` (slope $2b_0$) are not referenced by any declaration cited in Sections 2–8.
3. Indirect: the rotation chain consumes `UV C F S V W I` with `MaxwellData C`, `ActLaw` (`YM/Org/Input.lean:159-186`), `Aroma C` (`YM/MergeProof/West/Ozone.lean:16-19`), `CellHyp.centered` (`YM/Cells/Packing.lean:75-79`, exponent $-d-\varepsilon$), `Table.Capped` (`YM/Euclid/Table.lean:97-99`), `Spec.Calibrated C` (`YM/Spec/Closed.lean:58-61`); their producers are outside this area.
4. `YM/Nonperturbative/Continuum.lean:28,52`, `Construction.lean:15`: quantification over a single real parameter $b>0$ (`penalty`).

### (v) Absence of a relevant parameter

1. `YM/Wilson/Law.lean:87`: `law G n β` has one parameter; `YM/Cells/Cut.lean:116` `Positive G β C`; `YM/Extraction/Limits.lean:26-27` `smears` uses `C.S.a N`, `C.numeric N p` only.
2. `YM/Spec/Closed.lean:20-26,64-73` `Seed`, `Final`: no tuning datum other than the family `C` and the order `f`; `YM/Extraction/Orders.lean:34-36` `Order` = (mesh, period) sequences.
3. Stress tensor line: `YM/Next/UV_STRESS/Dimension.lean:153-168` (`FreeDiv.one`, `differential_rank`: kernel of the divergence on centred symmetric $H_4$-tensors in `Field 4` is one-dimensional, by comparison with the free table `Bel C.book`); `YM/Next/UV_STRESS/Limit.lean:129`.
4. Ward normalisation: one constant $c\ne0$ with $p=c\,\partial$, `YM/Bid/Town.lean:49-59`, `YM/Climb/Beams.lean:83-87`; free datum `Lighthouse` with `κ ≠ 0` (`YM/Climb/Beams.lean:24-29`).
5. Dimension counting in the raw Ward identity: `D + (3+p) = d + 4` (`YM/MergeProof/West/Bravo.lean:59`), integer degrees only.

### (vi) Restriction to gauge-invariant bosonic observables

1. `YM/Cells/Cut.lean:110` `Interior.gauge : GaugeInvariant F` is a hypothesis of lattice RP (`:116-117`); `ChallengeSpec.lean:16-18` `WilsonRegularity.invariant`.
2. Label spaces: `YM/Euclid/Register.lean:25-26,88` (`Ref d`, `Token`), ℕ-graded; `YM/Euclid/Null.lean:74` `Field d := Ref d ⧸ null d`; `YM/Euclid/Union.lean:24` `Union`. ASSESSMENT glossary `Hierarchy.Field`: gauge-invariant polynomials of engineering degree $\le d$.
3. Integer degrees: `DiffPlan.deriv : Field d → Field (d+1)` (`YM/Euclid/Differential.lean:22`), `Stress := Axis → Axis → Field 4` (`YM/Euclid/Stress.lean:57`), divergence in `Field 5` (`YM/Next/UV_STRESS/Tensor.lean:85`).
4. Single-valued group actions: `Rotation.act d : Ortho → Field d ≃ₗ Field d` (`YM/Euclid/Stress.lean:23`), `Rotation.Laws.signed` (`:35`, agreement with $H_4$), `Spins.rail : Lorentz → S.Union ≃ₗ S.Union` (`YM/Fields/Star.lean:23`), `PoincareAction.coordinates : Symmetry ≃ₜ ProperLorentz × Spacetime` (`PublicTheory.lean:235`); `A13 : AxisGens = ⊤` in `Ortho` (`YM/Bid/Angular.lean:102-103`).
5. Reality structure: `RealSpin.real` (`YM/Euclid/Table.lean:83-84`) from `C.real_eval` (`YM/Extraction/LatticeFamily.lean:93`); adjoint `adj d a = mirror a ∘ bar` (`YM/Euclid/Register.lean:73-74`); `starRead` (`YM/Fields/Star.lean:42-43`).
6. All axioms W3 / `commutes` / `Regional` are stated with commutators for every pair of labels (pointers in (ii).7).
7. Review OS check: one scalar gauge-invariant field (`R/checks/CompleteOS.lean:4-5`).

---

## Pointer check (separate agent)

Method: each cited file opened at the cited lines (`sed -n`, `grep -n`); usage status read from `verification/declaration-usage.tsv` and `verification/module-usage.tsv`. Nothing was compiled or run. Verdicts: CONFIRMED / CORRECTED / NOT FOUND. Corrections are already applied in the text above. Paths as in the header (prefix `R/` = review package).

### Corrected

| # | Item (section) | Verdict | Correction |
|---|---|---|---|
| 1 | §1.1 `YM/Wilson/Law.lean` list | CORRECTED (pointer only) | `Config` is at `:24`, `energy` at `:29`, `energy_nonneg` at `:31` (were `:23`, `:30`, `:32`); the same `:23` → `:24` fix applied in "Dependence" (ii).1. All other lines and statements as given; `law = prior.withDensity (weight β)`, `weight β U = ENNReal.ofReal (bare β U / partition G n β)` (`:82`, `:87`). |
| 2 | §1.3 `YM/Cells/Packing.lean:68-79 CellHyp.centered` | CORRECTED (incomplete) | Dropped conjunct `C.ref d ≤ m₀` and the witness `∃ h : m ≤ N` inside `f.late`; `late` made explicit (`Orders.lean:47`: `∀ᶠ k, ∀ᶠ j, A (f.mesh j) (f.per k)`). Quantifier order: $\forall d,\varepsilon,R\ \exists m_0,A\ \forall m\ge m_0\ \forall\eta>0$, then `late`. `CellHyp` is a hypothesis structure; `centered` enters the headline path through `Seed.copies` (`YM/Spec/Closed.lean:25`). |
| 3 | §2.1 `YM/Euclid/Table.lean:75-86` (`Basic.unital`, `RealSpin.mirror`, `RealSpin.real`, `Homogeneous`) | CORRECTED (dropped hypothesis) | Each identity is stated only for $x\in\mathrm{Conf}_n$ (`h : x ∈ conf n`; for `unital`, $x\in\mathrm{Conf}_{n+1}$). |
| 4 | §2.1 `Test n` pointer | CORRECTED (pointer only) | `YM/Euclid/Test.lean:18` (`abbrev Test (n) := TestFunction (patch n) ℂ ⊤`, `patch n = conf n` at `:17`), not `:14`. |
| 5 | §2.3 DERIVED step 3, `YM/Extraction/Pairs.lean:104 at_cut` | CORRECTED (dropped hypotheses) | The equality holds under `C.sufficient N Q.v`, `supported C Q p`, `C.Makes`; the first two hold eventually along `f.fuse` (`Harvest.lean:52-56`). |
| 6 | §3 `YM/OS/Schwinger.lean:84 nil_norm` | CORRECTED (dropped hypothesis) | `nil_norm (X : Schwinger S a) (H : S.Basic) : ‖X.plant (air a)‖ = 1`. |
| 7 | §5 `YM/Phase/Picks.lean lift_detect` | CORRECTED (pointer and dropped hypothesis) | Declaration is at `:128` (not `:126`). `include H` (`:61`) makes `H : Funds Y Q P` (with `Y : X.Trials`, `Q : Y.Valid f`, `X : Columns C S d`) a hypothesis of the theorem. Status `used` (immediate user `YM.Org.Phase.Loom.cleanse`). |
| 8 | §5.1 `YM/Phase/Unique.lean:57 exp_real`, `:91 lifts`, `:111 selects` | CORRECTED (dropped hypothesis) | `exp_real` also assumes `S.Hierarchy` (`include H P`, `:56`). `lifts`/`selects` assume `S.Hierarchy`, `Steady V`, `∀ i, (T i).Hierarchy`, `R.Out`, `∀ i, R.receives (T i) i` and one sequence `f` with `∀ i, horizon (D i) f`. Conclusions as given ($\nu$-a.e. $i$; existence of one $i$). |
| 9 | §7.1 `ChallengeSpec.lean:139-143 Reconstructed.boundary` | CORRECTED (scope made explicit) | Transcription was exact; added that `tests : Fin n → SchwartzMap Spacetime ℂ` enter only through the product `tensorTest`, and the limit is radial in $r$ for each fixed strictly increasing `height`. Joint tests appear only in the source-side `Opens.profile` / `NonTangentialFree.corner`. |
| 10 | §8.7 `YM/Bid/Town.lean:159-160 station`; §10 step 1 (`YM/MergeProof/Summit.lean:18-21`) | CORRECTED | Arguments are `Miles`, `A01`–`A11`, `A13`–`A17`. `A12` is not passed (`Work.A12.answer` is `used` through `YM.Maxwell.Free.maxwell_supplies`). |

### Confirmed

| # | Item (section) | Pointer verified | Remarks |
|---|---|---|---|
| 11 | §1.2 `Cut`, `reflect`, `sector`, `pullC`, `Interior`, `Positive` | `YM/Cells/Cut.lean:31-33,40-45,55,60-66,72,109-113,116-117`; `YM/Lattice/Path.lean:147,192-197` | `LocalOn X F := ∀ U V, Agrees X U V → F U = F V`, `Agrees` = equality on edges with both endpoints in `X`. `Cut` requires `n = 2·half`. |
| 12 | §1.3 `YM.Slice.reflected_positive` | `YM/Slice/Reflection.lean:15,98` | `variable {n} {G} (C : Cut n) (β : ℝ)`; `(hβ : 0 ≤ β) : Positive G β C`. Quantifiers as paraphrased. `used` (immediate user `YM.Cells.laws`). |
| 13 | §1.3 DERIVED proof body | `Reflection.lean:38-114`; `YM/Slice/Independent.lean:109-113,165`; `YM/Slice/Gate.lean:94` | `hβ` reaches only `portPos` via `insidePos` → `link_positive` (`:72`). |
| 14 | §1.3 `Seam`, `laws`; `seamless` | `YM/Cells/Certificate.lean:14-24`; `YM/Cells/Packing.lean:81-84` | Excerpt exact. |
| 15 | §2.1 `Word`, `Positive`, `reflect`, `gram`, `RP`, `RPSmear`, `PastTest`, `smeared`, `Hierarchy` | `YM/Euclid/Words.lean:20-21,58,64,66-68,93,119,123-124,127-134,136-138,141-148`; `YM/Euclid/Table.lean:29` | Excerpt exact. `RP` quantifies over all finite families of separated positive words on each of the four axes; `RPSmear` over `PastTest`s of arbitrary arity. |
| 16 | §2.1 `Symmetric`, `Smooth`, `Capped` | `YM/Euclid/Table.lean:55-56,63,71-73,88-89,97-99`; `YM/Space/Configurations.lean:70` | `Capped`: constants $A,C$ depend on $(n,d,v,j)$; uniform in $r\in(0,1]$ and in `spaced r x`. |
| 17 | §2.2 `Order.limits`, `Ordered`, `smears`, `PointLimits` | `YM/Extraction/Orders.lean:34-36,61-64`; `YM/Extraction/Limits.lean:26-27,32-35,57-68`; `YM/Extraction/Patch.lean:31` | `Ordered` is a statement about the given `f : Order` (one pair of subsequences); mesh limit at fixed period for every suitable period, then period limit. |
| 18 | §2.3 `Order.realPositive`, `Pairing.at_point`, `Order.assembles` | `YM/Extraction/Harvest.lean:20-65`; `YM/Euclid/RPPeak.lean:126-131`; `YM/Euclid/Pairing.lean:133-134` | Signatures exact; all three `used`. Conditional on `f.Ordered C S`, `f.PointLimits C S`, `S.Smooth`, `S.Capped`. |
| 19 | §2.3 DERIVED `Inherited.lean`; `Family.oriented`, `anchored`, `real_eval`, `num`; `Family.rotated` | `YM/Extraction/Inherited.lean:83,124-149,151-173`; `YM/Extraction/LatticeFamily.lean:68-99`; `YM/Source/Construction.lean:88-89` | `Symmetric` proved by `Equiv.prod_comp` under the integral (`:163`); $S_0=1$ by `C.num` and `simp` (`:172`). |
| 20 | §3 `Future`, `air`, `twice_expect`, `nonnegative`, `Schwinger`, `schwinger_ready`, `travel`, `over`, `sym_time`, `sym_space` | `YM/OS/Schwinger.lean:26,28,52-66,68-77,80,82,89-98,116,126` | — |
| 21 | §3 `Kernel.Gram`, `Kernel.host`, `NNKernel` | `YM/Hilbert/Kolmogorov.lean:34-38,67`; `YM/Analysis/Nonnegative.lean:18-19` | — |
| 22 | §3 `Semigroup`, `contract`, `Chamber`, `realization`, `ground`, `orth`, `emerges` | `YM/OS/Flow.lean:21,52,70-89,94-106`; `YM/OS/Caps.lean:102-104`; `YM/OS/Dynamics.lean:57-61,106-107`; `YM/OS/Core.lean:14,25,27,38` | Field `unitary` is `‖U t v‖ = ‖v‖`; with `uZero` and `space` over the additive group `Cross a` this is a unitary group. |
| 23 | §3 complex-time semigroup, slabs, train bound | `YM/Heat/Rows.lean:61,64,93,95,103,109,122`; `YM/Heat/Lift.lean:60,102`; `YM/OS/Slabs.lean:19,79,101-104,109-113,118,123,144,153-162`; `YM/OS/Train.lean:20,70-71,116`; `YM/OS/Halves.lean:122`; `YM/Bid/Phase.lean:21-37` | `radius` at `Slabs.lean:109`, `AllCopy` at `:111-113`. |
| 24 | §4 `D`, `omega0`, `UniqueHeat`, `atom`, `generators`, `algebra`, `insertValue`, `Resolution`, `Out`, `receives`, `barycenter` | `YM/Phase/Mixture.lean:26-35,46,48,54,59-63,65-86,89-91,113-117` | Excerpt exact. `barycenter` is for separated words only (`distinct q`). |
| 25 | §4 `Steady`, `M`, `at_any`, `slim`, `full` | `YM/Ground/Compress.lean:20,71,89,129,145` | — |
| 26 | §4 `inert`, `adjunction`, `resolution` and their DERIVED notes | `YM/Ground/Lean.lean:27,57,109,135,185`; `YM/Ground/Permute.lean:33-43,64,73-93,95,149`; `YM/Ground/Spectrum.lean:18,21,34,43,90-111,115,127-140`; `YM/Compact/State.lean:82,86,103` | `resolution` signature exact. `exchanges` uses `k.ortho`, `k = ⟨Equiv.swap timeAxis 0, _⟩`; the hypothesis consumed is still the full `R.Oriented S` (through `trans`). All three `used`. |
| 27 | §5 `Selection`, `Selection.Certificate` | `YM/Phase/Mixture.lean:127-148` | `heat : C.leaps.UniqueHeat`, `leaps : Chamber (ensemble atPoint) timeAxis`: asserted at the selected point only. |
| 28 | §5 contracts `B07`–`B14`; `Work.B08` | `YM/Bid/Phase.lean:72-117`; `YM/Work/B08.lean:27-33,38-41,105-107,206-209` | Contracts are `def … : Prop`; the instances `Work.A01…A17.answer`, `Work.B01…B18.answer`, `Work.C01…C29.answer` exist and are all `used` in `declaration-usage.tsv`, so on the headline path they are proved instances, not open hypotheses. |
| 29 | §5.1 `Almanac`, `sameBound`, `almostEvery` | `YM/EveryPhase/Pack.lean:95-100,117-133,208-212` | — |
| 30 | §5.1 `late`, `light_bound`, `inverse_square`, `extends_decay`, `cluster_zero`, `all_plant`, `every`, `boundary_realizes` | `YM/EveryPhase/Light.lean:132,208-209,221-222`; `YM/EveryPhase/Decay.lean:173-177`; `YM/EveryPhase/Vacuum.lean:22,42,51-78,80,115,146,155`; `YM/EveryPhase/Polynomials.lean:14,83,85` | Constants $R$, $M$ are uniform in the character $i$ (quantifier `∃ M, … ∀ i`). `extends_decay`: $\forall s\ge1\ \forall i$. `finite w` = every letter compactly supported. |
| 31 | §5.1 `Completed`, `all_characters` | `YM/EveryPhase/Extension.lean:51-71,75-80` | `used` (immediate user `YM.SharpGram.common`). |
| 32 | §5.1 `chamber_word_cluster`, `phase_word_cluster` | `R/checks/ClusterCore.lean:38-41,50-55` | Clustering along the reflection axis only (`travel v t`). |
| 33 | §6.1 `Small`, `concretized`, `interval`, `rip`, `trainB`, `matrix`, `enough`, `lit`, `Defined` | `YM/Fields/Tall.lean:19-20,25-26,31,33,44-51,58-60,66-67` | `enough y p` also requires $0<p<1$. |
| 34 | §6.1 `strict`, `Surface`, `Waves`, `Region`, `Opens`, `NonTangentialFree`, `Contour.From`; contract locations | `YM/Boundary/Contour.lean:28,54-58,71-77,89-93,96-100,119-121`; `YM/Bid/Corners.lean:37-65`; `YM/Bid/Tar.lean:20-89`; `YM/Bid/Grow.lean:29-54`; `YM/Integrated.lean:182`; `YM/Next/BOUNDARY/Stage.lean:46` | Excerpts exact. |
| 35 | §6.2 `Spins`, `Descends`, `Boosty`, `C07`–`C09`, `A16` | `YM/Fields/Star.lean:22-35`; `YM/Bid/Corners.lean:92-106`; `YM/Bid/Angular.lean:114-116` | — |
| 36 | §6.3 `Wightman.Realizes`, `Total`, `sharpPair`, `notLost`, `commutes`, `FieldCore`, `Attachment`, `Intervenes`, `spectrum`, `only`, `with_heat` | `YM/Fields/System.lean:41-45,47-48,58,88-89,124-135`; `YM/Next/BOUNDARY/Core.lean:34-44,156-161,191-194`; `YM/Fields/Spectrum.lean:103-121` | `Attachment` has a third field `linked` (`:158`). |
| 37 | §6.3 `establishing`, `compatible`, `Compatible.vacuum`, `after_materializes`; `Relativistic`; `harvest`/`Stage.go` status | `YM/Next/BOUNDARY/Stage.lean:167-170,200-203,217-218,247-255`; `YM/Spec/Closed.lean:50-54`; `YM/Fields/Lo.lean:67,85` | `after_materializes` signature exact, `used` (immediate user `Acme.glistens`). `YM.Boundary.harvest`, `YM.Org.Show.Stage.go`: `outside`. |
| 38 | §7.1 `PublicTheory.lean` W0–W3; `Reconstructed`; `hierarchy`, `publicReconstruction`; `view_axioms` | `PublicTheory.lean:127-161,215,235,242-243,255-311`; `ChallengeSpec.lean:95-96,117-143`; `HierarchyBridge.lean:27-42,79-84`; `PublicView.lean:102-103` | Field list of `Reconstructed` complete. |
| 39 | §7.2 `WightmanAxioms`, `Reconstruction`, `existence`, `constructed` | `YM/Nonperturbative/HeadlineSpec.lean:52-71,75-81`; `YM/Nonperturbative/Headlines.lean:19-28`; `Construction.lean:15-40` | `constructed`: `∀ p : Extraction.Order, ∃ q S (F : Final C (p.refine q) S) …` — the table is obtained after a refinement `q` of each requested order. |
| 40 | §8.2 `DiffPlan`, `Inclusions`, `Derivatives`, `Rotation`, `Laws`, `Oriented`, `Conserved`, `Tensorial`, `RawTensor`, `Window`, `shellGrad`, `shellSpin`, `StressLaws` | `YM/Euclid/Differential.lean:20,58,61`; `YM/Euclid/Stress.lean:22-24,31-42,46-48,57,59-62,64-66,68-70,72-73,79-97`; `YM/Space/Orthogonal.lean:20` | `Ortho := Matrix.unitaryGroup Axis ℝ` (full $O(4)$). |
| 41 | §8.3 `SymSpace`, `KernelSpace`, `rayDiv`, `currentDiv`, `linear_cons`, `FreeDiv`, `differential_rank`, `produce_current` | `YM/Next/UV_STRESS/Tensor.lean:59,75,100,117,121`; `Dimension.lean:153-158,165-168`; `Limit.lean:129-133` | — |
| 42 | §8.4 `annular_fieldA`, `shells_law`, `Pre`, `IR`, `UV`; STRESS_FLUX status | `YM/MergeProof/West/Bravo.lean:31,55-61`; `West/Orange.lean:33-36`; `YM/Climb/Beams.lean:66-69`; `YM/Org/Input.lean:159-186`; `verification/module-usage.tsv` | `∃ B : S.Field D` precedes `∀ n q x χ`. 26 of the 40 `YM.Push.STRESS_FLUX.*` modules have 0 `used` declarations, including `Haar`, `Ward`, `Discrete`, `Jacobian`, `Weak`, `Surface`, `Scaling`, `Matching`. |
| 43 | §8.5 `angular`, `commutes`, `onLine`, `Collinear`, `localTurn`, `flux_value`, `paid_zero`, `Budget`, `blows`, `drained`, `exterior_size`, `axisTurn`, `fullTurn`, `outer`, `miles` | `YM/Ward/Sum.lean:25-35`; `YM/Climb/Beams.lean:72-74`; `YM/Next/ROTATIONS/River.lean:66-68,84-87`; `Budget.lean:15,35,51`; `Yard.lean:105-107`; `Route.lean:49-51,57-58,83-85,114-116,123`; `Vanishing.lean:51,68-72` | `outer` excerpt exact. |
| 44 | §8.6 `Still`, `Ward.global`, `channel`, `last_adv`, `first_adv` | `YM/Ward/Walk.lean:15-19,45`; `YM/Ward/Axis.lean:130-131`; `YM/Ward/Extreme.lean:103-105,132-134` | `global`: `S.Hierarchy → W.Derivatives S → commutes W T → Collinear W T → ∀ x ∈ conf n, Still W T x`; `used`. |
| 45 | §8.7 `Miles`, `pressured`, `Crystal`, `Brackets`, `A08`, `A13`, `A14`, `A15`, `Commission`, `picks`, `Locals`, `tests`/`transported` | `YM/Bid/Town.lean:13-15,49-59`; `YM/Climb/Beams.lean:24-29,83-87`; `YM/Bid/Angular.lean:74-78,102-112`; `YM/Org/Twist.lean:29-52`; `YM/Spec/Closed.lean:34-43`; `YM/Euclid/OtherPlanes.lean:77-81` | `A14`, `A15` transcriptions exact. |
| 46 | §9 review checks | `R/checks/ReflectionPositivity.lean:17-33,37-44,48-53`; `R/checks/CompleteOS.lean:4-5,14,37,60,62,67`; `R/checks/Invariance.lean:21,31,47,107-110`; `R/checks/Temperedness.lean:14,67`; `R/checks/TargetKernel.lean:55-58`; `R/docs/examples/OSAxioms-20261028.lean:10-19` | Source input of E2 is `(F.phase.phase.states F.α.atPoint).onTests.2 timeAxis` (`:24`). |
| 47 | §10 `glistens` and order of use; `Loom.cleanse`; `common`, `continuum`, `constructed`, `jointExistence` | `YM/MergeProof/Summit.lean:17-30`; `YM/Org/Phase.lean:60-75`; `YM/SharpGram/Common.lean:41`; `YM/Nonperturbative/Continuum.lean:28,52`; `Construction.lean:15`; `Solution.lean:4` | Apart from item 10. In `cleanse` the selected point is the `∃ i` of `Cluster.selects` (`:72`). |
| 48 | "Dependence on the pure-gauge measure", sampled pointers: (i).1,2,5,6,7; (ii).1–5,7; (iii).1–4,7,8; (iv).1–3; (v).2,4; (vi).1,2,4,5 | `YM/Wilson/Law.lean:58-59,76,82-96,105,110`; `YM/Euclid/Register.lean:25-26,30,50,73-74,88`; `YM/Euclid/Null.lean:74`; `YM/Euclid/Union.lean:24`; `YM/Euclid/Lift.lean:108`; `YM/Fields/Stems.lean:33-34`; `ChallengeSpec.lean:13-18`; `HierarchyBridge.lean:16-23`; `YM/MergeProof/West/Ozone.lean:16-19` | — |

### Not found

None.

### Not checked by this agent

- ASSESSMENT items.
- §8.5 DERIVED paragraph beyond the signatures listed in item 43 (`Switch.lean`, `Mode.lean`, `Walk.lean`, `Moments.lean`, `Constraints.lean`, file header `YM/Next/ROTATIONS.lean`).
- §8.4 DERIVED paragraph (`West/Blanca.lean`, `West/Ozone.lean:21 zone` body, `Plateau.lean`), §6.3 DERIVED (`Lamp.here`, `Cups.out`), §5 `YM/Bid/Market.lean:10 Looms`, §6.1 `C01`–`C06`, `C10`–`C29` statements (locations only), `Emanate.lean:31`.
- Proof bodies in general: only statements, variable/`include` contexts and the proof lines named above were read.
