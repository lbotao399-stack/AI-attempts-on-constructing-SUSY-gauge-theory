# 06 — Renormalized local observables and the fixed-volume ultraviolet limit

Issue #85 (october-recovery). Area: field labels, lattice representatives, renormalized insertions, their transport through the RG steps, fixed-volume UV convergence (assessment Theorem 4.1).

Path conventions. Unprefixed paths are relative to `submissions/openai-20261028/submission/`. Prefix `pkg:` is relative to `submissions/openai-20261028/`. `ASM` is the assessment text `assessment1.txt` (section, line range of the text extraction). Tags: **[FORMAL]** transcribed from a Lean statement; **[DERIVED]** reading of definitions / proof terms in the files named; **[ASSESSMENT]** from the assessment.

---

## 0. Notation

| symbol | Lean | pointer |
|---|---|---|
| $G$ | `G : Gauge` (public: `g : YangMills.GaugeGroup`, `g.core`) | `WilsonBridge.lean:10` |
| $N$ (UV index), $p$ (volume index), $m$ (RG level, $0\le m\le N$) | `N p m : ℕ` | `YM/RG/History.lean:204-206` |
| $L_m$ (block ratio, odd, $\ge 3$) | `Schedule.block m` | `YM/Lattice/Scale.lean:29-31` |
| $a_m=\big(\prod_{k<m}L_k\big)^{-1}$, $a_0=1$, $a_{m+1}=a_m/L_m$, $a_m\to0$ | `Schedule.a`, `a_zero`, `a_step`, `shrinks` | `YM/Lattice/Scale.lean:39,99,101,103,108` |
| $P_p$ (physical period, $4\mid P_p$, strictly increasing) | `Schedule.period p` | `YM/Lattice/Scale.lean:32-34` |
| $\ell_{m,p}=P_p\,a_m^{-1}$, $a_m\ell_{m,p}=P_p$ | `Schedule.side m p`, `span_side` | `YM/Lattice/Scale.lean:67,169` |
| $\Lambda_{m,p}=(\mathbb Z/\ell_{m,p})^4$ | `Site (S.side m p)` | `PublicWilson.lean:11` |
| $\beta_{N,p}(m)$; bare $\beta_{N,p}:=\beta_{N,p}(N)$ | `History.β N p m`, `Family.beta` | `YM/RG/History.lean:211`, `YM/Source/Construction.lean:38` |
| $\mu_{N,p}$ | `Wilson.law G (C.side N p) (C.beta N p)` | `YM/Wilson/Law.lean:55-99` |
| $\langle F\rangle_{N,p}=\int F\,d\mu_{N,p}$ | `moment`, `Family.omega` | `YM/Wilson/Law.lean:99`, `YM/Source/Construction.lean:40` |
| $b=\dfrac{11\,C_{\mathfrak g}}{24\pi^2}$ | `Gauge.slopeConstant` | `YM/Gauge/Colors.lean:184` |
| $\hat\beta_m=\bar\beta+b\log a_m^{-1}$ | `Calendar.hatBeta`, `Schedule.scale` | `YM/RG/History.lean:79`, `YM/Lattice/Scale.lean:115` |
| $\theta_m=\hat\beta_m^{-1/2}\exp\!\big((\log\log\hat\beta_m)^2\big)$ | `Calendar.threshold` $=$ `hatCoupling*monitor` | `YM/RG/History.lean:80,81,83` |
| $B_m=\lceil(\log\hat\beta_m)^2\rceil$ | `Calendar.coverSize`, `(Levels.budget m).B` | `YM/RG/History.lean:82,145` |

[FORMAL] `YM/Wilson/Law.lean:58,74,85,87`:
$$d\mu_{\ell,\beta}(U)=\frac{e^{-\beta E(U)}}{Z_{\ell,\beta}}\prod_{e}dh(U_e),\qquad Z_{\ell,\beta}=\int e^{-\beta E}\,d\mathrm{prior},\qquad \mathrm{prior}=\bigotimes_e h\ \ (h=\text{probability Haar}).$$
Public form `wilsonEnergy` $E(U)=\sum_{x}\sum_{i<j}\big(1-\mathrm{Re}\,\mathrm{tr}\,U_{x;ij}/(n+1)\big)$, `PublicWilson.lean:20-33`; identification `law_eq`, `WilsonBridge.lean:43`.

---

## 1. Field labels and grading

### 1.1 Jets
[FORMAL] `YM/Labels/Jet.lean:19,22,39`. For $j\ge0$,
$$\mathrm{Raw}_j=\{A:\{0,1,2,3\}\to \mathrm{Mult}^{\,j+1}(\mathbb R^4;\mathfrak g)\},\qquad \mathrm{Taylor}_j=\Big\{A\in \mathrm{Raw}_j:\ A_i\ \text{symmetric},\ \ \sum_i z_iA_i(z,\dots,z)=0\ \ \forall z\in\mathbb R^4\Big\}.$$
Comment at `Jet.lean:18`: "`j` denotes weight `j+2`, polynomial position degree `j+1`, slot degree one". $\mathrm{Jet}=\prod_{j\ge0}\mathrm{Taylor}_j$ (`YM/Labels/Polynomial.lean:28`).
Actions: colour `Taylor.paint u` $=\mathrm{Ad}_u\circ A$ (`Jet.lean:56`), orthogonal `Taylor.turn g` (`Jet.lean:69`), commuting (`turn_paint`, `Jet.lean:114`).

### 1.2 Polynomial labels, bidegree
[FORMAL] `YM/Labels/Polynomial.lean:23-35,51-61,101-112`.
- $\mathrm{Key}=\{(j,\alpha):j\ge0,\ \alpha<\dim_{\mathbb R}\mathrm{Taylor}_j\}$; $\mathrm{Pol}=\mathbb C[\mathrm{Key}]$ (`MvPolynomial (Key G) ℂ`); `read A : Pol →ₐ ℂ` evaluates at the real coordinates of a jet $A$; `eval_ext`: $p=q\iff \forall A,\ \mathrm{read}_A p=\mathrm{read}_Aq$ (`:38`).
- $\mathrm{generation}(j,\alpha)=j+2$; $\mathrm{bidegree}(j,\alpha)=(j+2,1)$; $\mathrm{height}(\text{monomial})=\sum(\text{generation})$.
- $\mathrm{limited}_d=\mathrm{span}\{\text{monomials of height}\le d\}$ (finite-dimensional, `:96`).
- $\mathrm{invariantSpace}=\{p:\ \mathrm{read}_{\mathrm{Ad}_uA}\,p=\mathrm{read}_A\,p\ \ \forall A,\ \forall u\in G\}$.
- $V_d:=\mathrm{Label}\,G\,d=\mathrm{limited}_d\cap\mathrm{invariantSpace}$; $\mathrm{raiseLabel}:V_d\hookrightarrow V_e$ for $d\le e$ (`:119`); unit $1\in V_d$ (`:122`).

[FORMAL] `YM/Labels/Grading.lean:17,50,87,108`. $\mathrm{Grade}(w,f)\subset V_d$: weighted-homogeneous of bidegree $(w,f)$ ($w$ = engineering weight, $f$ = number of jet factors); `decompose`: $v=\sum_{w,f\le d}\mathrm{gradePart}_{(w,f)}v$; `power_le`: $f\le w$ on monomials (`:81`); `scalar_grade`: $\mathrm{Grade}(w,0)\subset\mathbb C\cdot1$.

### 1.3 Frames, coefficient spaces, tokens
[FORMAL] `YM/Labels/Basis.lean:50-57,102-111`. `Frame G d`: basis $(e_i)_{i\in I_d}$, $I_d=\mathrm{Fin}(\mathrm{extra}+1)$, of $V_d$ with $e_0=1$, $\overline{e_i}=e_i$ (`realForm`), $e_i\in\mathrm{Grade}(\mathrm{grades}\,i)$ (`pure`), $(\mathrm{grades}\,i)_1\le d$ (`bound`). `Frames G`: one frame per $d$ with $\mathrm{raiseLabel}(\text{basis}_d)\subset\text{basis}_{d+1}$ (`coherent`). Existence `frame_exists` (`:83`), choice `frames G` (`:107`).

[FORMAL] `YM/Labels/Reference.lean:17-28,52,58,83,123,128`. $\mathrm{Coeff}_d=\mathbb C^{I_d}$; `coords` $:V_d\simeq\mathrm{Coeff}_d$; $e0=\delta_0$;
$$(\mathrm{scaled}\,t\;x)_j=t^{f_j}x_j,\quad (w_j,f_j)=\mathrm{grades}\,j;\qquad \mathrm{core}(x)=x-x_0\delta_0;\qquad \mathrm{coeffSize}(x)=\sum_j|x_j|;$$
`factors_pos`: $j\ne0\Rightarrow f_j\ge1$; `act s` = orthogonal action in coordinates, commuting with `scaled` (`scaling`, `:96`).

[FORMAL] `YM/Euclid/Register.lean:17-28,88-93`, `YM/Extraction/LatticeFamily.lean:20`. `C.book : Register G` with grid `C.labels`, `space d` $=a_{\mathrm{ref}(d)}$. $\mathrm{Ref}\,d=\mathrm{Coeff}_d$; $\mathrm{Token}=\Sigma_{d}\,\mathrm{Ref}\,d$; `scalar d` $=a_{\mathrm{ref}(d)}^{\,d}\,\delta_0$; `move s`, `conjugate`, `reflectedToken a`. Public: `WilsonFamily.Token := C.book.Token` (`WilsonBridge.lean:29`).

### 1.4 Quotient fields
[FORMAL] `YM/Euclid/Null.lean:31-37,74,87`, `YM/Euclid/Lift.lean:58-72`. For a table $S$ (`Table`, `YM/Euclid/Table.lean:55`: $S.\mathrm{value}\,d\,x$ multilinear on $\prod_i\mathrm{Ref}(d_i)$),
$$\mathrm{null}_d(S)=\{v\in\mathrm{Ref}\,d:\ S.\mathrm{read}\,x\,(\langle d,v\rangle,B)=0\ \ \forall n,\ \forall B\in\mathrm{Token}^n,\ \forall x\in\mathrm{conf}(n+1)\},\qquad \mathrm{Field}_d(S)=\mathrm{Ref}\,d/\mathrm{null}_d(S).$$
`Tag` $=\Sigma_d\mathrm{Field}_d$; `classTokens`; `representative` (linear section); `at_project` (`Lift.lean:71`, two tables $S,T$): $S.\mathrm{useAt}\,T\,x\,(\mathrm{classTokens}\circ v)=T.\mathrm{read}\,x\,v$ for $x\in\mathrm{conf}\,n$ under `T.Symmetric` and `T.respects S`; used with $T=S$, `respects` $=$ `fun _ => le_rfl` (`HierarchyBridge.lean:54`). Public `Hierarchy.Field := S.Field`, `project := S.classTokens` (`HierarchyBridge.lean:31,33`).

[ASSESSMENT] ASM §3 (lines 148-198), §4.1 (225-233): weight of curvature 2, derivative +1, $V_d$ finite-dimensional, $F_d=V_d/N_d$; names `YangMills.WilsonFamily.Token`, `YangMills.Hierarchy.Field`.

`YM/Fields/*.lean` (7 modules) concern operators on the reconstructed Hilbert space (module headers), not lattice labels. [DERIVED: headers of `YM/Fields/{Lo,Motion,Spectrum,Star,Stems,System,Tall}.lean`]

---

## 2. Lattice representatives $L_v$

[FORMAL] `YM/Source/Local.lean:31-40,55-62`. For $d$, jet $J$, $h\in\mathbb R$, link $l=(y,i)\in\mathbb Z^4\times\mathrm{Axis}$:
$$\mathcal A^{(d)}_i(x)=\sum_{j<d-1}(J_j)_i(x,\dots,x),\qquad A_l(t)=h\,\mathcal A^{(d)}_i\big(h(y+t\,\hat\imath)\big),$$
$$u_l(0)=1,\quad \tfrac{d}{dt}\,\mathrm{mat}(u_l(t))=\mathrm{mat}(u_l(t))\,\mathrm{colorMat}(A_l(t)),\qquad \mathrm{links}(d,J,h)_l=u_l(1).$$
`Hol` = a choice of such flows; uniqueness `SolvesLink.unique` (`:42`); existence `hol G := Classical.choice (Hol.exists_ode G)` (`YM/Next/FOUNDATIONS/Primary.lean:92`).

[FORMAL] `YM/Source/Local.lean:82-89`. $\mathrm{scaleJet}(J,t)_i=t^{i+2}J_i$.
$$\mathrm{Projects}\,H\,p\,F:\iff\forall J:\ f(h):=F(\mathrm{links}(d,J,h)),\ g(h):=\mathrm{read}_{\mathrm{scaleJet}(J,h)}\,p\ \text{ are } C^d \text{ at } 0\ \text{ and }\ f^{(k)}(0)=g^{(k)}(0)\ \ \forall k\le d.$$

[FORMAL] `YM/Source/Local.lean:92-114`. `SectionData F`: a finite stencil $\Sigma\subset\mathbb Z^4$ and a linear map $\mathrm{evalC}:\mathrm{Coeff}_d\to\mathbb C[\,\mathrm{mat}(U_e)_{ab},\overline{\mathrm{mat}(U_e)_{ab}}:e\subset\Sigma\,]$;
$$\mathrm{evaluate}\,c\,U=\mathrm{aeval}(\mathrm{entry}\,U)(\mathrm{evalC}\,c),\qquad \mathrm{places}\,c\,o\,U=\mathrm{evaluate}\,c\,(\mathrm{expandAt}\,o\,U),\qquad \mathrm{footprint}\,o=\mathrm{wrap}(\Sigma)+o.$$

[FORMAL] `YM/Source/Local.lean:140-147`, `SectionData.Sound H`:
```lean
structure Sound (H : Hol G) : Prop where
  anchored : 0 ∈ C.stencil
  stable (s : Signed) : C.stencil.image s.act = C.stencil
  gaugeInvariant (c) : GaugeInvariant (C.evaluate c)
  unit : C.evaluate F.e0 = 1
  Hpart (s : Signed) c U : C.evaluate c (pull s 0 U) = C.evaluate (F.act s.ortho c) U
  ordinary_real c U : C.evaluate (star c) U = star (C.evaluate c U)
  projects (c) : Projects H (F.coords.symm c) (C.evaluate c)
```
Existence: `localSection G d := (learns G).builds.choose`, `sound d` (`YM/Next/FOUNDATIONS/Primary.lean:98-104`), from `Integrated.source_sections`.

Notation used below: for $j\in I_d$, $\ L_{e_j}(x;U):=(\mathrm{localSection}\,d).\mathrm{places}\,(\delta_j)\,x\,U$; $L_c=\sum_jc_jL_{e_j}$ (`eval_linear`, `Local.lean:132`).

[DERIVED: `Local.lean:82-89`, `Polynomial.lean:51-57`] For $c$ with $\mathrm{coords}^{-1}c\in\mathrm{Grade}(w,f)$: $g(h)=h^{w}\,\mathrm{read}_J(\mathrm{coords}^{-1}c)$, so `projects` reads $L_c(\mathrm{links}(d,J,h))=h^{w}\,\mathrm{read}_J(\mathrm{coords}^{-1}c)+o(h^{d})$.

[ASSESSMENT] ASM §4.1 (lines 234-250): $L_v$ gauge-invariant local lattice polynomial, linear in $v$, on a fixed finite pattern of edges, Taylor-matched through order $d$; "does not assign $L_v(0;U)=1-\frac1m\mathrm{Re\,Tr}\,U_{\mu\nu}$".

---

## 3. Renormalized insertions

[FORMAL] `YM/Source/Construction.lean:24-42`:
```lean
structure Family (G : Gauge) where
  path : History G
  params : Hol G
  labels : Frames G
  localSection (d : ℕ) : SectionData (labels.level d)
  ref : ℕ → ℕ
  factory (d N p : ℕ) : TransferData (labels.level d) path N p
...
def O (N p) {d : ℕ} (v : C.label d) := (C.factory d N p).cylinder (C.localSection d) v
```
[FORMAL] `YM/Source/Insertion.lean:73-87`: `TransferData` = (`entries : ∀ m, Coeff → Coefficient F (side m p)`, `terminal : Coeff ≃ₗ[ℂ] Coeff`);
$$\mathrm{initial}(c)(o;U)=a_N^{-d}\;\mathrm{places}\big(\mathrm{scaled}(\theta_N^{-1})\,c\big)\,o\,U,\qquad \mathrm{cylinder}(v)=\mathrm{initial}(\mathrm{terminal}^{-1}v).$$
[FORMAL] `pkg:docs/examples/OctoberChain.lean:78-94` (`bareCoefficients`, `actual_insertion_formula`, proof `rfl`):
$$O_{N,p}(v)(x;U)=a_N^{-d}\,L_{\,\mathrm{scaled}(\theta_N^{-1})\,T_{d,N,p}^{-1}v}(x;U),\qquad T_{d,N,p}:=(\texttt{C.factory d N p}).\texttt{terminal}.$$
[DERIVED: `Reference.lean:58-64`, `Local.lean:132`] In the frame:
$$I_{N,p}(v,x;U)=O_{N,p}(v)(x;U)=\sum_{j\in I_d}c_j(N,p;v)\,L_{e_j}(x;U),\qquad c_j(N,p;v)=a_N^{-d}\,\theta_N^{-f_j}\,\big(T_{d,N,p}^{-1}v\big)_j .$$
[FORMAL] `OctoberChain.lean:113-118,130-140`: `every_primary_is_represented` ($\forall c\ \exists v\ \forall x$: $O_{N,p}(v)(x)=a_N^{-d}L_c(x)$); `nonconstant_primary_survives`.

[FORMAL] properties of $O$, `YM/Source/Construction.lean`:
| statement | name | line | hypotheses |
|---|---|---|---|
| $O_{N,p}(v)(o;\tau_bU)=O_{N,p}(v)(o+b;U)$ | `translation` | 71 | none |
| $O(\bar v)=\overline{O(v)}$ | `reality` | 74 | `Makes`, $\mathrm{ref}\,d\le N$ |
| $O(\mathrm{act}_s v)(\mathrm{affine}\,s\,b\,o;U)=O(v)(o;\mathrm{pull}\,s\,b\,U)$, $s$ signed permutation | `rotated` | 88 | `Makes`, $\mathrm{ref}\,d\le N$ |
| $O(a_{\mathrm{ref}(d)}^{\,d}\delta_0)(o)=1$ | `constant` | 100 | `Makes`, $\mathrm{ref}\,d\le N$ |
| gauge invariance | `invariant` | 104 | `Makes` |
| locality on `footprint o` | `localO` | 109 | none |
| continuity; $\mathbb C$-linearity in $v$ | `continuousO`, `linearO` | 114, 117 | none |

[FORMAL] `YM/Source/Construction.lean:44-62`, `Family.Makes`: `wilson : C.path.Selected`; `sections d : (localSection d).Sound params`; `stages d`: $d+3\le J(\mathrm{ref}\,d)$ and $\forall m\ge\mathrm{ref}\,d$: $d+1\le\mathrm{order}_m$, $d\le\mathrm{power}_m$; `places`: $\mathrm{ref}\,d\le N\Rightarrow 20(|x_i|+1)\le\ell_{N,p}$ on the stencil; `priced`: $\mathrm{ref}\,d\le N\Rightarrow$ `Regular` and `supBounds` of $L_{e_i}$ with constant $\mathrm{columns}_N\,\theta_N^{f_i}$; `calibrated`: $\mathrm{ref}\,d\le N\Rightarrow(\mathrm{factory}\,d\,N\,p).\mathrm{Based}\ \mathrm{params}\ (\mathrm{localSection}\,d)\ (\mathrm{ref}\,d)$.

[FORMAL] finite moments, `YM/Extraction/LatticeFamily.lean:26,68,71`, `WilsonBridge.lean:49`:
$$\texttt{C.numeric N p v r}=\int\prod_{i=1}^nO_{N,p}(v_i)(r_i;U)\,d\mu_{N,p}(U),\qquad \texttt{(wilsonFamily C).finiteMoment N p v x = C.numeric N p v x}.$$

[ASSESSMENT] ASM §4.2 eq. (5) (lines 254-272): $I_{N,p}(v,x;U)=\sum_jc_j(N,p;v)L_{v_j}(x;U)$, coefficients linear in $v$, "include powers of the spacing", "formula ... in terms of the lattice RG transformations", name `YangMills.WilsonFamily.insertion`.

---

## 4. Transport of insertions through the RG steps

### 4.1 Vacuum representation (input from the RG area; only what is used here)
[FORMAL] `YM/RG/History.lean:165-179,204-240`. `Rep G ℓ` = (`path`, `clip`, `activities`, `p : BudgetPoint`, `beta`, `v`);
$$\mathrm{exponent}_R(U)=v\,|\Lambda|-\mathrm{inChannels}(U)-\mathrm{additive}(U),\qquad \mathrm{eval}_R(U)=e^{\mathrm{exponent}_R(U)}\,\mathrm{gas}_R(U).$$
`History.Selected`: `path_shared`; `represents` ($m\le N\Rightarrow$ `Conv`: `vac`, `clip`, `good` (Lawful), `band`: $\beta_{N,p}(m)\in[\hat\beta_m/2,2\hat\beta_m]$); `starts`: $v_{N}=0$, $\mathrm{eval}_{N,p,N}=e^{-\beta_{N,p}E}$; `steps` ($m<N$): $\mathrm{eval}_{N,p,m}=\mathrm{push}_m(\beta_{N,p}(m+1))\,\mathrm{eval}_{N,p,m+1}$ and $|\beta_{N,p}(m+1)-\beta_{N,p}(m)-b\log L_m|\le\mathrm{drift}_{m+1}$; `reaches`: $\beta_{N,p}(0)=\bar\beta$; `running`.
[FORMAL] `YM/RG/Block.lean:71-79,158-163`, `YM/RG/Push.lean:37`: $(\mathrm{push}_\beta F)(V)=\int \rho_\beta(U,V)\,F(U)\,d\mathrm{prior}_f(U)$; `IsKernel β G` (a structure of hypotheses; instance `Levels.transition_mass`, `History.lean:158`): $\rho_\beta\ge0$, $\int\rho_\beta(U,V)\,d\mathrm{prior}_c(V)=1$, jointly measurable, bounded; `push_integral` (hypotheses `IsKernel β G`, `Integrable F prior_f`): $\int\mathrm{push}_\beta F\,d\mathrm{prior}_c=\int F\,d\mathrm{prior}_f$. `partition_eq` (`History.lean:242`; hypotheses `Selected`, $m\le N$): $\int\mathrm{eval}_{N,p,m}\,d\mathrm{prior}=Z_{N,p}$.

### 4.2 Transported coefficient
[FORMAL] `YM/Source/Insertion.lean:26-50`. `Coefficient F ℓ` = (`x : Coeff`, `support : ℕ → Support`, `regular, forced : ℕ → Config → ℂ`). For a rep $R$, site $o$, section $C$:
$$\mathcal E_P(U)=x_0+\mathrm{masked}\big(\theta_R,\ \mathrm{footprint}\,o,\ L_{\mathrm{scaled}(\theta_R^{-1})\,\mathrm{core}\,x}(o;\cdot)\big)(U)+\sum_{i}\mathrm{masked}(\theta_R,\mathrm{support}_i,\mathrm{regular}_i)(U)\quad(\texttt{exponentialEntry}),$$
$$\mathrm{marked}_P(R,b)(U)=\mathbf 1[\text{admissible}(U,b)]\sum_{i\in b}\mathrm{forced}_i(U)\prod_{j\in b\setminus i}K_j(U),$$
$$\mathrm{density}_P(o,C,R)(U)=\mathrm{eval}_R(U)\,\mathcal E_P(U)+e^{\mathrm{exponent}_R(U)}\sum_{b}\mathrm{marked}_P(R,b)(U)\qquad(\text{comment: "eq:Jma spelled out with }\lambda^2=0\text{"}).$$
[FORMAL] `Insertion.lean:52-61`, `Format o A R`: `smooth` (`Regular`), `origin`, `identity_null` ($\mathrm{regular}_i(1)=0$), `projects` (non-wrapping support $\Rightarrow$ `PiVanish d o (regular i)`: $h\mapsto\mathrm{regular}_i(\mathrm{testLinks}(d,o,J,h))$ is $C^d$ at 0 with vanishing derivatives of order $\le d$, `Local.lean:77`), `forcing`, `carried`, `invariant` (`GaugeInvariant (forced i)`), `supported`, `borel`.
[FORMAL] `Insertion.lean:63-68`, `remBound o R ϰ budget`: $\exists a,b\ge0$, $a+b\le\text{budget}$, $\varkappa>0$, summable mass bounds for `regular` (total $\le a$) and for `forced` (total $\le\varkappa b$).

### 4.3 The transfer certificate
[FORMAL] `YM/Source/Insertion.lean:89-114`, `TransferData.Based A C r` ($r$ = reference level; $P_m(c):=\mathrm{entries}\,m\,c$, $R_m:=\mathrm{rep}\,N\,p\,m$):
```lean
  ref : r ≤ N
  format : ∀ m, r ≤ m → m ≤ N → ∀ v, (T.entries m v).Format 0 A (H.rep N p m)
  cap : ∀ m, r ≤ m → m ≤ N → ∀ v, (T.entries m v).remBound 0 (H.rep N p m)
      (Real.sqrt (H.levels.clock.forcedAllowance m))
      ((H.levels.params m).columns * F.coeffSize (F.core (T.entries m v).x))
  bare_coord v : (T.entries N v).x = v
  bare_germ v : (T.entries N v).regular = 0
  encode v U : (T.entries N v).density 0 C (H.rep N p N) U =
    ((H.S.a N : ℂ)^d) * ((H.rep N p N).eval U : ℂ) * initial C H N p v 0 U
  unnormalized m : r ≤ m → m < N → ∀ v, (T.entries m v).density 0 C (H.rep N p m) =
      ((H.S.block m).val : ℂ)^d • (H.levels.clock.op m p).push (H.β N p (m+1))
        ((T.entries (m+1) v).density 0 C (H.rep N p (m+1)))
  reads v : (T.entries r v).x = T.terminal v
```
remaining fields: `back` ($\mathrm{coeffSize}\,x_{m+1}\le\mathrm{columns}_{m+1}\,\mathrm{coeffSize}\,x_m$), `front` ($\mathrm{coeffSize}\,x_m\le\mathrm{columns}_{m+1}L_m^{d}\,\mathrm{coeffSize}\,x_{m+1}$), `linear`, `unit_coord` ($x_m(a_N^d\delta_0)=a_m^d\delta_0$), `realForm`, `orients`.

[DERIVED: `Insertion.lean:77-110` (`encode`, `unnormalized`), `History.lean:237` (`Selected.starts`), `Scale.lean:103`] Under `Based` and `Selected`, with $c\in\mathrm{Coeff}_d$ and $r\le m\le N$ (push at step $k$ taken with $\beta_{N,p}(k+1)$):
$$\mathrm{density}_{P_m(c)}(0,C,R_m)=a_m^{\,d}\;\big(\mathrm{push}_m\circ\cdots\circ\mathrm{push}_{N-1}\big)\Big(e^{-\beta_{N,p}E}\cdot\mathrm{initial}(c)(0;\cdot)\Big).$$

[FORMAL] renormalization condition: `Family.normalized` (`YM/Source/Construction.lean:65`), acceptance clause `insertion_readout` (`pkg:checks/AcceptanceSpec.lean:55-57`), walkthrough `insertion_has_the_prescribed_reference_value` (`pkg:docs/examples/LatticeAndScale-20261028.lean:105-109`):
$$\texttt{C.Makes},\ \ \mathrm{ref}\,d\le N\ \Longrightarrow\ \big(P_{\mathrm{ref}\,d}(T_{d,N,p}^{-1}v)\big).x=v\qquad\forall v\in\mathrm{Coeff}_d,\ \forall p.$$
[DERIVED: `Insertion.lean:111`, `Construction.lean:65-68`] $T_{d,N,p}$ is the map $c\mapsto x$-coordinate of the transported coefficient at level $\mathrm{ref}\,d$; $O_{N,p}(v)$ is the bare insertion whose level-$\mathrm{ref}(d)$ coordinate equals $v$.

[FORMAL] `YM/Next/RANK/Insiders.lean:22`, `YM/MergeProof/Badlands.lean:31-33`, `YM/MergeProof/Cashew.lean:54`: transported data of a renormalized label $v$ at level $k$,
$$\mathrm{parcel}(d,k,N,p,v)=P_k(T_{d,N,p}^{-1}v),\qquad \mathrm{indexX}_k=a_k^{-d}\,\mathrm{stepUp}\big(\mathcal E_{\mathrm{parcel}_k}\big),\qquad \mathrm{Ktone}_k=a_k^{-d}\,\mathrm{floatUp}\big(\mathrm{profile}(\mathrm{parcel}_k.\mathrm{forced})\big).$$

[ASSESSMENT] ASM §11 items 1-4 (lines 885-899): common unit $a(0)=1$; $\beta_{N,p}(0)=\beta_{\rm ref}>0$; kinetic normalization; "for a degree-$d$ label $v$, its normalized coefficient at the fixed reference level $r(d)$ equals $v$, independently of cutoff and volume, whenever $N\ge r(d)$".

---

## 5. Statements of the fixed-volume ultraviolet limit

### 5.1 Test functions, domains, smeared moments
[FORMAL] `YM/Space/Configurations.lean:63`, `YM/Euclid/Test.lean:17-28`: $\mathrm{conf}\,n=\{x\in(\mathbb R^4)^n:\ x_i\ne x_j\ (i\ne j)\}$; $\mathrm{Test}\,n=C_c^\infty(\mathrm{conf}\,n;\mathbb C)$ (`TestFunction (patch n) ℂ ⊤`), joint (not product) tests; $t.\mathrm{applyTo}\,K=\int t(x)K(x)\,dx$.
[FORMAL] `YM/Extraction/Patch.lean:19-31`:
$$\mathrm{Inside}_{p}=\{x:\ |x_i^a|<P_p/2\ \ \forall i,a\},\quad \mathrm{suitable}_p(t):\iff\mathrm{tsupport}\,t\subset\mathrm{Inside}_p,$$
$$\mathrm{NoHit}_{p,n}=\{x:\ \forall i\ne j\ \exists a:\ x_i^a-x_j^a\notin P_p\mathbb Z\},\qquad \mathrm{Cyclic}_{p,n}=\{x:\ \forall i\ne j\ \forall a:\ x_i^a-x_j^a\notin P_p\mathbb Z\}.$$
`no_wrap_hit` (`:47`): on $\mathrm{Inside}_p$, $\mathrm{NoHit}_{p,n}=\mathrm{conf}\,n$.
[FORMAL] `YM/Extraction/Limits.lean:24-27`, `PublicWilson.lean:50-81`, `WilsonBridge.lean:57`:
$$\mathrm{smears}(N,p,v,t)=a_N^{4n}\sum_{r\in\Lambda_{N,p}^n}t\big(a_N\,\mathrm{lift}(r_1),\dots,a_N\,\mathrm{lift}(r_n)\big)\ \Big\langle\prod_iO_{N,p}(v_i)(r_i)\Big\rangle_{N,p}=\texttt{(wilsonFamily C).smear N p v t}.$$
[ASSESSMENT] ASM §4.3 eq. (6) (lines 276-290): $C_{N,p}(\mathbf v;f)$, support away from coincidences and strictly inside $((-L_p/2,L_p/2)^4)^n$, joint test function.

### 5.2 Convergence of smeared moments (two ordered limits)
[FORMAL] `YM/Extraction/Orders.lean:20-64`, `YM/Extraction/Limits.lean:32-35`. `Sequence` = strictly monotone $\mathbb N\to\mathbb N$; `Sequence.full = id`; `Order = (mesh, per)`;
$$f.\mathrm{limits}\,A\,W\,x:\iff(\forall^\infty k:\ A(\mathrm{per}\,k))\ \wedge\ \exists\,\mathrm{row}:\ \big(\forall p,\ A(p)\Rightarrow\lim_{j}W(\mathrm{mesh}\,j,p)=\mathrm{row}\,p\big)\wedge\lim_k\mathrm{row}(\mathrm{per}\,k)=x,$$
$$f.\mathrm{Ordered}\,C\,S:\iff\forall n,\ \forall v\in\mathrm{Token}^n,\ \forall t\in\mathrm{Test}\,n:\ f.\mathrm{limits}\,\big(\mathrm{suitable}_\cdot(t)\big)\,\big(\mathrm{smears}(\cdot,\cdot,v,t)\big)\,\Big(\int t(x)\,S.\mathrm{read}\,x\,v\,dx\Big).$$
Public form with the mesh fixed to the full sequence: `WilsonFamily.Converges s` (`PublicWilson.lean:85-90`) is the unfolded `limits` with `mesh = id`, `per = s`; `fromWilson` (`WilsonBridge.lean:62`): `(Order.mk .full s).Ordered C S → (wilsonFamily C).Converges s (fun v x => S.read x v)` (this implication only; no converse and no statement for `mesh ≠ full`); `wilsonLimit` (`HierarchyBridge.lean:44`; hypothesis `(Order.mk .full s).Ordered C S`) $\Rightarrow$ `Hierarchy.Properties.wilson` (`ChallengeSpec.lean:178`). Headline form: $(\texttt{Order.mk Sequence.full per}).\mathrm{Ordered}\,C\,S$, i.e. the inner limit is along all $N$.

### 5.3 Positional theorem (assessment Theorem 4.1, kernel part)
[FORMAL] `YM/FullVolume/Profiles.lean:25-36`:
```lean
def PositionsUV (C : Family G) (e : Extraction.Sequence) :=
  ∀ (p n : ℕ) (v : Fin n → C.book.Token),
   ∃ f : Points n → ℂ, ContDiffOn ℝ ∞ f (NoHit C.S p n) ∧
     (∀ t : Test n, suitable C.S p t → Tendsto (fun j => Order.smears C (e j) p v t) atTop (𝓝 (t.applyTo f))) ∧
     ∀ l : List (Reach n),
       let F N := squall (C.S.a N) l (lifted C N p v)
       let g := derive f (l.map Reach.where_)
       Cluster C e p n F g ∧
       Meets (NoHit C.S p n) (fun j => interpolated C.S (e j) (F (e j))) g ∧
       ∀ t : Test n, suitable C.S p t →
         Integrable (fun x : Points n => t x * g x) ∧
         Tendsto (fun j => sumOn F C.S p (e j) t) atTop (𝓝 (t.applyTo g))
```
with [FORMAL]:
- $\mathrm{lifted}(N,p,v)(b)=\texttt{C.numeric N p v}(\mathrm{wrap}\circ b)$, $b\in(\mathbb Z^4)^n$ (`YM/Extraction/Integrate.lean:20`);
- `Reach n` = (slot–axis $(i,a)$, `back`, `fore` $\in\mathbb N$, `back+fore>0`); $\mathrm{difference}_u(t)F(x)=\big((\mathrm{back}+\mathrm{fore})\,t\big)^{-1}\big(F(x+\mathrm{fore}\,e_{i,a})-F(x-\mathrm{back}\,e_{i,a})\big)$; `squall t l` = iterated differences (`YM/FullVolume/Strings.lean:16-38`);
- $\mathrm{derive}\,f\,[\,]=f$, $\mathrm{derive}\,f\,(a{::}l)(x)=D(\mathrm{derive}\,f\,l)(x)[\mathrm{Dir}\,a]$ (`YM/FullVolume/Wish.lean:17-19`);
- $\mathrm{Cluster}\,C\,e\,p\,n\,F\,g$: $g$ continuous on $\mathrm{NoHit}$ and $\forall x\in\mathrm{NoHit}$, $\forall q:\mathbb N\to(\mathbb Z^4)^n$, $\forall s\to\infty$: $a_{e(s_i)}q_i\to x\Rightarrow F_{e(s_i)}(q_i)\to g(x)$ (`Strings.lean:55-58`);
- $\mathrm{Meets}\,U\,T\,S$: $S$ continuous on $U$ and $\forall K\subset U$ compact, $\forall\varepsilon>0$, $\forall^\infty i$, $\forall x\in K$: $|T_i(x)-S(x)|<\varepsilon$ (`YM/Extraction/Tame.lean:28-31`);
- `interpolated` = multilinear interpolation on mesh cubes (`YM/FullVolume/Panes.lean:52`); `sumOn` = Riemann sum over fundamental-cell representatives (`YM/FullVolume/Smears.lean:22`).

Reading with $e=\mathrm{id}$ [DERIVED: the definitions above]: for all $p,n,v$ there is $S_p(v;\cdot)=f\in C^\infty(\mathrm{NoHit}_{p,n})$ such that (a) $\lim_{N\to\infty}\mathrm{smears}(N,p,v,t)=\int t\,f$ for every suitable $t$; (b) every normalized finite-difference of the lattice kernel converges, locally uniformly on $\mathrm{NoHit}_{p,n}$ and along arbitrary grid sequences, to the corresponding partial derivative of $f$; (c) the same in smeared form. Quantifiers: $f$ depends on $(p,n,v)$ only; thresholds in $N$ depend on $(p,n,v,l,K,\varepsilon)$ resp. $(p,n,v,l,t)$. No rate appears in the statement.

[FORMAL] headline occurrences: `YM.Nonperturbative.continuum_with_position_tests` (`YM/Nonperturbative/Continuum.lean:28-39`): hypotheses `hG : G.Simple`, `hb : 0 < b`; with `R := fundedRun hG hb` (a `let`: one fixed `Run`, not an existential): `R.family.path.levels.clock.kernel.penalty = b` $\wedge$ $\forall$ order $p$ $\exists q,S,F,L,Q,M$: `(Order.mk Sequence.full (p.refine q).per).Ordered R.family S ∧ FullVolume.PositionsUV R.family Sequence.full ∧ …` (the conjunct `PositionsUV` does not involve $p,q,S$); `YangMills.constructed` (`Construction.lean:15-31`); `WilsonExistence` (`YM/Nonperturbative/HeadlineSpec.lean:143-155`); review clauses `ordered`, `public_limit`, `positions_uv` (`pkg:checks/AcceptanceSpec.lean:46-48`); walkthrough `every_field_word_has_lattice_origin` (`pkg:docs/examples/OctoberChain.lean:172-188`).

### 5.4 Bare coupling
[FORMAL] `ChallengeSpec.lean:12-14`, `HierarchyBridge.lean:16-23`, `YM/Pert/Asymptotics/RawAxis.lean:13-16`: `WilsonRegularity.running`:
$$\exists\,\text{slope}>0\ \ \forall\varepsilon>0\ \ \forall^\infty N\ \ \forall p:\ \Big|\frac{\beta_{N,p}}{\log a_N^{-1}}-\text{slope}\Big|<\varepsilon,\qquad\text{witness } \text{slope}=2b_0=\frac{11C_{\mathfrak g}}{24\pi^2}\ (\texttt{b0\_normalizes}),$$
proved in `regular (C) (hg : g.IsSimple) (h : C.Makes) : WilsonRegularity (wilsonFamily C)` (`HierarchyBridge.lean:16`) from `zeroUp_bound` (hypothesis `C.Makes`): $\forall\varepsilon>0\ \forall^\infty m\ \forall N\ge m\ \forall p$: $|\beta_{N,p}(m)/\log a_m^{-1}-2b_0|<\varepsilon$, itself from `Selected.running`.

[ASSESSMENT] ASM Theorem 4.1, eqs. (7)-(9) (lines 291-326): sequences $(a_N)$, $(L_p)$, $(\beta_{N,p})$ supplied by the construction; $\limsup_N\sup_p|\beta_{N,p}/\log a_N^{-1}-11C_{\mathfrak g}/24\pi^2|=0$; $S_p(\mathbf v;f)=\lim_NC_{N,p}(\mathbf v;f)$ along the entire spacing sequence; kernel $S_p(\mathbf v;x)$ $C^\infty$ where $x_i-x_j\notin L_p\mathbb Z^4$; "shows that the sequence $C_{N,p}(\mathbf v;f)$ is Cauchy in $N$"; no universality in the spacing sequence; names `YangMills.WilsonRegularity.running`, `YangMills.Hierarchy.Properties.wilson`, `YangMills.WilsonFamily.denominator`.

---

## 6. Proof structure of §5.3

Usage status (column `headline_witness` of `verification/declaration-usage.tsv`): all declarations of 6.1-6.4 below are `used` by `YM.Nonperturbative.continuum_with_position_tests`, entering through `Campaign.realUV` → `FullVolume.Final.jewelOf17` (`YM/RG17/Joint.lean`) → `Jewel.fullMesh` → `R2IGoals.fromFunded` (`YM/R2I/Campaign/Accepted.lean:150`). [DERIVED: `declaration-usage.tsv` rows for the modules `YM.FullVolume.{Profiles,Strings,Tuned,Wish,Region,Panes,Smears,Literal,Discrete,Finale.Program}`, `YM.FullVolume.Fields.{Filled,Seat,Timber,Peat,Flight}`]

### 6.1 Reduction
[FORMAL] `YM/FullVolume/Profiles.lean:42`: `positioned : FixedBounds C → Purchased C e → PositionsUV C e`.
[FORMAL] `YM/FullVolume/Discrete.lean:10-16,50-52`: $\mathrm{gKernel}(v,l,N,p)=\Delta^{a_N}_{l}\,\mathrm{lifted}(N,p,v)$, $\ (\Delta^{t}_{u}F)(x)=t^{-1}(F(x+u)-F(x))$ (`YM/FullVolume/Skein.lean:19-21`);
```lean
structure FixedBounds (C : Family G) : Prop where
    bounds (n : ℕ) (v : Fin n→ C.book.Token)(l:List (MotionIndex n))(r:ℝ) : 0<r→ ∃ B:ℝ, 0≤B ∧
      ∀ᶠ N in atTop, ∀ p:ℕ,∀ x:Positions n, spaceout C r (N,p) (wrap (C.side N p) ∘ x) → ‖gKernel C v l N p x‖ ≤ B
```
$\mathrm{spaceout}\,C\,r\,(N,p)\,x:\iff\forall u\ne v:\ r\le a_N\,\mathrm{separation}(x_u,x_v)$ (`YM/FullVolume/Cohort.lean:37`). The bound is uniform in $p$.
[FORMAL] `YM/FullVolume/Tuned.lean:16-19,58`: $\mathrm{evaluate}(e,p,v,l)_i(x)=\mathrm{gKernel}(v,l,e_i,p)\big(\lceil x/a_{e_i}\rceil\big)$;
$$\mathrm{Purchased}\,C\,e:\iff\forall n,p,v,\ \forall x\in\mathrm{Cyclic}_{p,n}:\ \big(\mathrm{evaluate}(e,p,v,[\,])_i(x)\big)_{i}\ \text{is Cauchy}.$$

Steps of `positioned` [DERIVED: `Profiles.lean:42-47`, `Strings.lean:61-92`, `Wish.lean:22-81`, `Tuned.lean:21-125`, `Region.lean:36-77`, `Tame.lean:20-60`, `Panes.lean:64-77`, `Smears.lean:38-82`]:
1. `FixedBounds.confines` (`Region.lean:36`): compact $K\subset\mathrm{NoHit}_{p,n}$ $\Rightarrow$ $\sup_{a_Nx\in K}|\mathrm{gKernel}(v,l,N,p)(x)|\le B$ eventually (via `Gaps.some`, `gridSeparation`, `YM/Extraction/Gaps.lean:63,151`).
2. `localLip` (`:42`): bounds on $(j{::}l)$ give a uniform Lipschitz bound for $\mathrm{gKernel}(v,l,N,p)$ on a neighbourhood of $K$. `taylor` (`:58`): bounds on $(j{::}l)$ and $(i{::}j{::}l)$ give $|f(y)-f(x)-\sum_j P_j(x)(y-x)_j|\le B|y-x|^2$ on the grid.
3. `circulating` (`Tuned.lean:38`): `oscillation (NoHit) (evaluate …)` (asymptotic equicontinuity on compacts, `Tame.lean:20`).
4. `growFrom` (`Tame.lean:35`): oscillation + pointwise Cauchy on a dense set $\Rightarrow\exists f$, `Meets NoHit T f`. `established` (`Tuned.lean:60`) applies it with $D=\mathrm{Cyclic}$ (dense: `almostCyclic`, `YM/Extraction/Ties.lean:34`).
5. `from_previous` (`Tuned.lean:72`): `Tuned … l f` $\Rightarrow\exists g$, `Tuned … (a::l) g` (difference quotients over steps $q\le k_i\le2q$ plus `taylor`). `honors` (`Wish.lean:22`): $f$ is Fréchet differentiable on `NoHit` with derivative assembled from the limits of $(i{::}l)$. `augments` (`Wish.lean:61`): $\exists f$, $\forall l$ `Tuned … l (derive f l)` and `ContDiffOn ℝ ∞ f NoHit`.
6. `Cluster.earned`, `Cluster.tides`, `reachable` (`Strings.lean:61,77,90`): passage from forward differences (`gKernel`) to general `Reach` differences (`applies`, `:43`).
7. `held` (`Panes.lean:64`): `Cluster` $\Rightarrow$ `Meets` for the interpolant. `pudding` (`Smears.lean:49`): `Cluster` + `usable` (uniform bound on $\mathrm{tsupport}\,t$) + dominated convergence (`tendsto_integral_filter_of_dominated_convergence`) $\Rightarrow$ convergence of `sumOn`; `at_probe` (`Profiles.lean:38`) identifies `sumOn (lifted)` with `smears`.

### 6.2 `FixedBounds` for the constructed family
[FORMAL] `YM/FullVolume/Literal.lean:62`: `genuine (R : Run G) (h : G.Simple) : FixedBounds R.family`.
[DERIVED: `Literal.lean:24-62`, `Cohort.lean:34-71`, `Rent.lean:19-28`, `Hits.lean:16-21`, `Discrete.lean:27`, `YM/Cells/{Tiling.lean:222-227,Embedded.lean:25-38,Certificate.lean:14-24,Packing.lean:81-84}`]
- `actuate` (`Discrete.lean:27`): a forward difference of the $n$-point kernel in slot $j$ equals the moment with slot $j$ replaced by `farther` $(F,a)$: $(N,p,o)\mapsto a_N^{-1}(F(o+\hat a)-F(o))$.
- `Affords F u` (`Rent.lean:19`): `Stencil F` and $\forall^\infty m\ \forall^\infty(N,p)\in\texttt{mesh}$ (`mesh := comap Prod.fst atTop`, `YM/FullVolume/Sluggish.lean:13`, i.e. $\exists N_0\ \forall N\ge N_0\ \forall p$): $m\le N$, $F_{N,p}(0)$ interior to the chamber of the centred tiling at scale $a_m$, and $\mathrm{rootTest}(\beta_{N,p})(F_{N,p}(0))\le u_m(N,p)$, where (`Tiling.lean:226`) $\mathrm{rootTest}_T(\beta)(F)=\big|\big\langle\prod_{c\in T.\mathrm{Cell}}T.\mathrm{copy}_c\,F\big\rangle\big|^{1/|T.\mathrm{Cell}|}$. `Funded F` $:=\exists u$ depending on $m$ only.
- `cohort` (`Cohort.lean:39`): `Makes`, `Affords (F j) (u j)` for all $j$, $r>0$ $\Rightarrow\forall^\infty k\ \forall^\infty(N,p)\ \forall z$ $r$-separated: $|\langle\prod_jF_j(z_j)\rangle_{N,p}|\le\prod_ju_j(k,(N,p))$; proof by `Tiling.planted` (`Embedded.lean:25`) with `seamless` (`Packing.lean:81`): `Seam G (C.side N p) (C.beta N p)`, from `Cells.laws (h : 0 ≤ β)` and `Slice.reflected_positive` (`YM/Slice/Reflection.lean:98`).
- `Run.financed` (`Literal.lean:24`): `Funded (hops (Bid.upper R.family w) l)` for bounded coefficient sequences $w$ and every list $l$ of axes; inputs `R.again hG` (`Ties`), `Tucked.up`, `prepared_rows`, `improved`, `Funded.primaries`.

### 6.3 `Purchased` for the constructed family: pointwise Cauchy in $N$
[FORMAL] `YM/FullVolume/Fields/Filled.lean:30,40,45`:
- `sees`: for $x$ with $\mathrm{ancestor}(x)$ $:\iff\exists k:\ x=a_k\lceil x/a_k\rceil$ (`Eves.lean:12`; dense, `:13`) and $x\in\mathrm{NoHit}_{p,n}$: $\big(\texttt{evaluate R.family Sequence.full p v [] i x}\big)_i$ is Cauchy. Hypotheses: `T.Winter`, `Pillars R T`, `Jams.Wild R.kit.shape R.alloy.delay`.
- `purchased : FullVolume.Purchased R.family Sequence.full` (from `sees` + `growFrom` + `circulating (genuine …)`).
- `realUV : PositionsUV R.family Sequence.full := positioned _ (genuine …) (purchased …)`.

Quantity shown Cauchy [DERIVED: `Fields/Seat.lean:29-45`, `Fields/Peat.lean:18-25`, `Fields/Filled.lean:30-38`]: with $o_m:=\mathrm{wrap}\circ\lceil x/a_m\rceil\in\Lambda_{m,p}^n$ (`robe`), tokens $v_i=(d_i,z_i)$,
$$\Pi_N:=\Big\langle\prod_{i=1}^nO_{N,p}(z_i)(o_{N,i})\Big\rangle_{N,p}=\texttt{pilot}\ (\text{full mode})\qquad(\texttt{absolute},\ \texttt{Seat.lean:31}).$$

[FORMAL] `YM/FullVolume/Fields/Timber.lean:74`: `Rising.arrives (hk : k ≤ r) (a : U.Mode) : CauchySeq fun n => pilot (C' n) v z p (f n) o s a`. Hypotheses carried as section variables (`Timber.lean:14-19,38-39,49,68-72`): `hG : G.Simple`; `b : Bandage X C K`; `J : Rising X q f p k`; `hx : Jams.Wild X.shape A.delay`; `hz : Nest X Y`; `hc : ∀ i, Tenable b J T hz (v i) ψ`; `hr : ∀ i, ψ (v i) ≤ r`; `hh : ∀ᶠ n in atTop, Ponds (wen q ψ T n) K u π φ δ ζ p' (D n) p r (f n)`; `hp : ∀ i, 0 < ζ (v i) r`; `hm : ∀ N, Migrating (A.B.bake.make (q N)) r p (f N) o`; `hZ : Occupancy (o r) (p' r)`; `hO : ∀ j ≥ r, Drake U (A.B.a.budget j).B (o j)`.
Structure of its proof [DERIVED: `Timber.lean:51-103`, `Seat.lean:38-45`]. Base level $r$ with $\psi(d_i)\le r$ ($\psi=\mathrm{ref}$ in `wen`) and $k\le r$; $B_j^2\le\mathrm{separation}(o_{j,i},o_{j,i'})$ for every $j\ge r$ and $i\ne i'$ (`hO`; supplied in `cinema`, `Seat.lean:39-44`, from `Eves.positions`, `Eves.lean:47`, which is $\forall^\infty m$); $o_{m+1}=\mathrm{embed}\circ o_m$ for $r\le m<N$ (`Migrating`, `Eves.turns`). For $r<j<N$ put (`Peat.lean:24`, `Flight.lean:21`, `YM/MergeProof/Accent.lean:43`)
$$\mathrm{Cr}_j(N):=\texttt{Cresting}=\mathrm{stamp}_{N,p,j}\big(\mathrm{restore}(R_j)(\theta_j)(\chi_j)\,0\,0\big),\qquad \mathrm{stamp}_{N,p,m}(P)(i)=\frac1{Z_{N,p}}\int(P\,U).\mathrm{part}\,i\ d\mathrm{prior},$$
$$\mathrm{restore}(R)(\Phi)(\omega)\,H\,K\,(U)=e^{\mathrm{exponent}_R(U)}\ \mathrm{pass}\Big(\textstyle\sum_i\lambda_i\Phi_i(U)+\sum_SH_S(U)\Big)\cdot\mathrm{field}\Big(\mathrm{bar}_R(U)+\textstyle\sum_i\lambda_i\omega_i(U)+K(U)\Big),$$
$\theta_{j,i}=\mathrm{indexX}_j$, $\chi_{j,i}=\mathrm{Ktone}_j$ of §4.3; $\lambda_i$ commuting square-zero markers (`YM/Marker/Console.lean:22-40`), `pass` = truncated exponential (`YM/Marker/Truncated.lean:29`), `.part i` = coefficient of the marker set $i$; $H,K$ = terms with every non-zero part on $\ge2$ markers (`rises`, `Accent.lean:37`).
- (a) `Sever.echoes` (`Peat.lean:42`): $|\Pi_N-\mathrm{Cr}_j(N)|\le\mathrm{refreeze}/(\mathrm{brisk}(B_j)/2)$ for $r<j<N$ (§6.5).
- (b) `Rising.latter` (`Timber.lean:58`): for fixed $j\ge r$, $N\mapsto\mathrm{Cr}_j(N)$ is Cauchy; via `Confluence.laven` (`Fields/Ivy.lean:37`), `reply` (`Ivy.lean:23`): $\mathrm{Cr}_j(N)=\int\mathrm{toll}\,d\mathrm{prior}\big/\mathrm{lack}(R_j)$, $\mathrm{lack}(R)=\int e^{-R.\mathrm{scalar}}\mathrm{eval}_R\,d\mathrm{prior}$ (`Fields/Cement.lean:14-16`), with $0<\mathrm{till}\le\mathrm{lack}$ (`Fields/Till.lean:19-20,52`).
- (c) `Timber.lean:83-86`: $\mathrm{brisk}(B_j)\to\infty$ from $\hat\beta_j\to\infty$ (`Gauge.slopeConstant_pos hG`, `Schedule.divergent`) and `Work.E01.radiusB_tendsto`.
- $\varepsilon/4$ argument, `Timber.lean:90-103`: choose $j$ with $\mathrm{refreeze}/(\mathrm{brisk}(B_j)/2)\le\varepsilon/4$, then $N,N'$ large.

### 6.4 Inputs from the induction
[DERIVED: `Fields/Capital.lean:19-73`, `Fields/Cement.lean:20-57`, `Fields/Basin.lean:10-73`, `Gables/Honors.lean:30-76`, `Glide/Vac.lean:31-89`, `Glide/Triumph.lean:37`, `Fields/Pond.lean:22-65`, `YM/MergeProof/{Wicket.lean:17-43,Paddle.lean:12-37,Biscuit.lean:29-34}`, `Cross.lean:65-75`]

For (b) — convergence at a fixed level $m$ as $N\to\infty$:
- `Helmet A p f q k` (`Honors.lean:30-35`): `sails` ($f\to\infty$); `costa i`: $\big(\beta_{N,p}(i)\big)_N$ Cauchy for $i\ge k$; `earns i` ($i\ge k$): $\exists V:\mathbb N\to\texttt{Show (stageP a i p)}$ Cauchy with $\mathrm{activities}_{f(n),p,i}=(V_n).\mathrm{proper}$ for all $n$ with $i\le f(n)$; `cfront`, `rises`.
- `helmed` (`Honors.lean:62`): `Winter T → Helmet R.alloy p id (fun _ => R.T.history) 0`.
- `Campaign.Winter.convergence` (`Vac.lean:46-49`):
```lean
  convergence (p : ℕ) (Z : ∀ N, Contest N p T.L) (b : ℝ) :
    Tendsto (fun i => (Z i).bonusB) atTop (𝓝 b) → ∀ m : ℕ, ∃ u v,
      Tendsto (fun N => (Z N |>.trail m).beta) atTop (𝓝 u) ∧
      Tendsto (fun N => Window.coats T.gains (halls T p N) (Z N) m) atTop (𝓝 v)
```
proved in `offers` (`Vac.lean:65-74`) from `Lark.Glide.Window.allB` (`Glide/Triumph.lean:37`; uses `thinning`/`tendsto_subseq`, `awaiting`, `accord`).
- `Rising.flooded` (`Capital.lean:31`) $\Rightarrow$ `Flux` (`Cement.lean:20-25`): eventually `Lawful`; fixed `p`, `clip`; activities Cauchy in `Show`; $\beta$ Cauchy; path data converging (`Rios`). `Flux.lawsT`, `fanned`, `lacks` (`Cement.lean:30,50,56`): `Confluence` of $e^{\mathrm{exponent}-\mathrm{scalar}}$ and of $e^{-\mathrm{scalar}}\mathrm{eval}$; $\mathrm{lack}(R_N)$ Cauchy.
- `Rising.grow` (`Capital.lean:55`, from `Branch.stays`): for $m\ge\psi(d)$, $N\mapsto\mathrm{parcel}(d,m,N,p,y).x$ is Cauchy and the remainder data ("coins") are Cauchy; `hail` (`:57`): `Confluence` of $\mathrm{indexX}_m$ and $\mathrm{Ktone}_m$ in $N$; `creditP` (`:62`): $\sup_N\mathrm{paid}(d,m,N,p,y)<\infty$.
- `Confluence f` (`Basin.lean:10-12`): $\exists b\ \forall^\infty i\ \forall x:|f_i(x)|\le b$ and $\forall t>0\ \exists N\ \forall n,m\ge N\ \forall x:\ |f_n(x)-f_m(x)|\le t$ (uniform Cauchy); `Confluence.account` (`:70`): for a probability measure $\mu$ and $\forall^\infty i$ `AEStronglyMeasurable (f i) μ`, $\int f_i\,d\mu$ is Cauchy.

For (a) — transport bounds uniform in $N$:
- `Ponds C W u ψ φ δ ζ r D p k N` (`Pond.lean:22-28`) $\Leftarrow$ `Geyser.pond` (`:29`) $\Leftarrow$ `Scrim.costs` (`Biscuit.lean:29-34`) $\Leftarrow$ `Run.Ties.scrim` (`Cross.lean:68`) $\Leftarrow$ `Run.again` (`Cross.lean:73`).
- `Ponds.past` (`Pond.lean:32`): produces, for each source $i$, `Nectar` (`Wicket.lean:38-43`): `writes` ($\mathrm{eval}_{N}\cdot F_i=\mathrm{manifest}_{N,i}$), `feeds` ($\mathrm{manifest}_{m,i}=\mathrm{push}_m(\beta_{N,p}(m+1))\,\mathrm{manifest}_{m+1,i}$ for $k\le m<N$), `sways` (one-step `Tale` bounds), `patent`, `stocked`; and identifies the transported forced profiles with $\mathrm{Ktone}$.
- `Retain` (`Fields/Tarry.lean:16-19`): one-step vacuum data (`Volant`, `Duty`) with `GaugeDoor`s $D$; `Brine` (`Paddle.lean:33-37`): $\varphi_m,\delta_m>0$, $1\le\delta_m\varphi_m e^{B_m/128}$, $B_{m+1}^2\le L_mB_m^2$, $8\le B_m$; `Matchup` (`Wicket.lean:24-29`); weights $w_{m+1}=\varphi_mw_m$ (`march`, `Paddle.lean:12`).

### 6.5 Rate
[FORMAL] `YM/FullVolume/Fields/Peat.lean:42`:
```lean
lemma echoes (a:B.Mode): ‖pilot C d s p N o g a-Cresting C d s p N j o g a‖ ≤ refreeze C.path.levels p k x y a Z/(brisk (P j).B/2)
```
(hypotheses, `Peat.lean:35-39`: `Ponds`, `Sound`, $\mathrm{ref}(d_i)\le k$, $Z_i\cdot\mathrm{paid}(d_i,k,N,p,s_i)\le\zeta(d_i,k)$, $Z_i>0$, `Occupancy`, `Drake` at levels $k$ and $j$, `Migrating`, $k<j<N$, $0\le\mathrm{supportExponent}_j-2$, $2<\mathrm{brisk}(B_j)$, `Vault` bounds $x,y$ at level $k$ and $t,v$ at level $j$, measurability, `Selected`).
[FORMAL] `Fields/Sever.lean:16`, `Fields/Flight.lean:28`, `YM/Marker/Weight.lean:74`, `YM/Vac/Treasury.lean:29`:
$$\mathrm{brisk}(u)=e^{u/64},\qquad \mathrm{refreeze}(A,p,k,x,y,t,s)=\frac{\exp\big(|\Lambda_{k,p}|\,\mathrm{treasury}(A,k)+|V|\,(x+y+2)\big)}{\prod_{i\in t}s_i}.$$
[DERIVED: the two displays, `History.lean:79,82,145`] For $k<j<N$:
$$\big|\Pi_N-\mathrm{Cr}_j(N)\big|\ \le\ 2\,\mathrm{refreeze}(\cdot,p,k,\cdot)\ \exp\!\Big(-\tfrac1{64}\big\lceil(\log\hat\beta_j)^2\big\rceil\Big),\qquad\hat\beta_j=\bar\beta+b\log a_j^{-1},$$
In `echoes` the constant is $\mathrm{refreeze}(\cdot,p,k,x,y,a,Z)$, where $x,y$ are the hypothesised `Vault` bounds at level $k$ for the given $N$ and $Z$ satisfies $Z_i\,\mathrm{paid}(d_i,k,N,p,s_i)\le\zeta(d_i,k)$; it does not involve $j$. Independence of $N$ is obtained only in `arrives` (`Timber.lean:75-81`): $Z_i=\zeta(d_i,r)/(|w_i|+1)$ with $w_i\ge\sup_N\mathrm{paid}$ (`creditP`), and $\exists x,y\ \forall^\infty N$: `Vault` at level $r$ (`ships`); the bound is then applied for $\forall^\infty N$ (`Timber.lean:95-99`). Dependence on $p$ and $k$ through $|\Lambda_{k,p}|=(P_p/a_k)^4$ and $\mathrm{treasury}(A,k)$. Side conditions on $j$: $8\le B_j$ (`Brine.support`, used at `Peat.lean:60`), $2<\mathrm{brisk}(B_j)$, $0\le\mathrm{supportExponent}_j-2$.
Mechanism [DERIVED: `Fields/Flight.lean:10-17,49-68`, `Fields/Sever.lean:32-40`]: `omissions`: $Y(z):=\mathrm{stamp}_{N,p,j}\big(\mathrm{restore}(R_j)(\theta_j)(\chi_j)(zP_0)(zP_1)\big)$ is holomorphic on $|z|<\mathrm{brisk}(B_j)$ and bounded there by `refreeze` (push down to level $k$: `Retain.waft`, `charges`); `touch`: $|Y(1)-Y(0)|\le b/(S/2)$ for $|Y|\le b$ on $|z|<S$, $S>2$ (Cauchy estimate); $Y(1)=$ level-$j$ image of $\Pi_N$ (`gust_sum`, `equality`, `Peat.lean:30,62-63`), $Y(0)=\mathrm{Cr}_j(N)$; `worth` (`Sever.lean:32`): a non-zero term carrying $\ge2$ markers has support of cover number $\ge B_j/64$ when the sources are $B_j^2$-separated (`Drake.spread`, `Paddle.lean:22-23`).
No rate is stated or used for step (b) of §6.3 (`Confluence`, `CauchySeq`, `Tendsto` only), and none appears in `PositionsUV`, `Ordered`, `Converges`. [DERIVED: statements cited in §5, §6.3, §6.4; review-package comments `pkg:docs/examples/LatticeAndScale-20261028.lean:148` ("not ... a convergence rate") and `pkg:docs/examples/OctoberChain.lean:162-163` ("does not assert interchange of the limits, a rate, or uniqueness across volume subsequences")]

### 6.6 From `PositionsUV` to `Ordered` with the full UV sequence
[FORMAL] `YM/FullVolume/Finale/Program.lean:117-126`: `from_spec`: `Nonempty (Spec.Final R.family f S)` and `PositionsUV R.family Sequence.full` $\Rightarrow$ `(Order.mk Sequence.full f.per).Ordered R.family S` (row limits along `f.mesh` from `Seed.ordered`, `YM/Spec/Closed.lean:22`, identified with the full-sequence limits by `tendsto_nhds_unique`).
Parallel route, not on the path of `continuum_with_position_tests`: `YM.UVExtension.Reports.useFull` / `full_tests` (`YM/UVExtension/Reports/Ultraviolet.lean:50-69`, hypothesis `Oasis.Floral`), status `used` with witness `YM.SharpGram.habitat`; `UVExtension.Reports.ultraviolet` and `FullVolume.Final.july`, `withUV`, `printed` have status `outside`. [DERIVED: `declaration-usage.tsv`]

---

## 7. Dependence on the pure-gauge measure

(i) Positivity of the Wilson Boltzmann weight / probability law.
- `YM/Wilson/Law.lean:58-99`: `bare_pos`, `partition_pos`, `law` as `withDensity (ofReal (bare/partition))`, `IsProbabilityMeasure (law G n β)`; `PublicWilson.lean:29-33` (`wilsonLaw`).
- `YM/Cells/Certificate.lean:21`, `YM/Cells/Packing.lean:81-84`: `Seam` requires $0\le\beta_{N,p}$ (from `Conv.band`, `fits.delayed`).
- `YM/Cells/Tiling.lean:226`: `rootTest` $=|\langle\cdot\rangle|^{1/|\mathrm{Cell}|}$; `Rent.lean:19-22` (`Affords`).
- `YM/RG/Block.lean:158-163`: `IsKernel.positive`, `total` (probability kernel $\rho_\beta\ge0$); `YM/RG/History.lean:242` (`partition_eq`).
- `YM/FullVolume/Fields/Flight.lean:21,31-36`: `stamp` divides by $Z_{N,p}$; `charges` uses `partition_pos`, `History.partition_eq`, `Overlay.beta_positive` (`YM/Overlay/Engine.lean:31`), `History.nonnegative`.
- `Fields/Ivy.lean:22,37-39`, `Fields/Cement.lean:16,56`, `Fields/Till.lean:19-20,52`, `Fields/Timber.lean:61-62`: quotient by $\mathrm{lack}(R_j)$ with lower bound $0<\mathrm{till}\le\mathrm{lack}$; `Finale/Program.lean:145` (`Jewel.costs`: $\exists c>0\ \forall N\ge m:\ c\le\mathrm{stripped}$).
- `Fields/Basin.lean:70` (`Confluence.account`: `IsProbabilityMeasure μ`, applied to `prior`); `Fields/Tarry.lean:46` (`Tour.bright … |>.ne'`).
- `YM/RG/History.lean:176-179`: `Rep.eval` real-valued, $e^{\mathrm{exponent}}\cdot\mathrm{gas}$.

(ii) Absence of Grassmann variables.
- Configuration space and reference measure: `Config G n` (links only), `prior = Measure.pi (fun _ => G.probHaar)` (`YM/Wilson/Law.lean:55`).
- Insertions are $\mathbb C$-valued functions: `SectionData.evalC : Coeff →ₗ MvPolynomial (Index G S) ℂ` in link matrix entries (`YM/Source/Local.lean:92-105`); moments are integrals of `Finset.prod` (`PublicWilson.lean:54-57`, `LatticeFamily.lean:32-33,68-72`).
- Labels: commutative `MvPolynomial (Key G) ℂ` over jets of the connection only (`YM/Labels/Polynomial.lean:27-29`); bidegree $(w,f)$ with a single slot-degree $f$ (`:53`).
- Source algebra: "commuting square-zero markers", `Poly R := R.Mode → ℂ` (`YM/Marker/Console.lean:5-13,40`); `Poly.pass` (`Truncated.lean:29`).
- Permutation symmetry: `Table.Symmetric` (`YM/Euclid/Table.lean:71-73`) used in `same_place`, `each_place` (`Null.lean:44-57`), `at_project` (`Lift.lean:71`), `wilsonLimit` (`HierarchyBridge.lean:54`).
- `Rep` = (`path`, `clip`, `activities`, `p`, `beta`, `v`), `eval : Config → ℝ` (`YM/RG/History.lean:165-179`); `Coefficient.regular/forced : ℕ → Config G n → ℂ` (`Insertion.lean:26-30`); `StepData.push` integrates over `Config G f` only (`Block.lean:77-79`).

(iii) Reflection positivity of a bosonic measure.
- `YM/Slice/Reflection.lean:98` (`reflected_positive (hβ : 0 ≤ β) : Positive G β C`), `YM/Cells/Cut.lean:109-117` (`Positive`: $0\le\langle F\cdot\overline{F\circ\vartheta}\rangle$ for all $F$ with `Interior C.sector F`, i.e. `GaugeInvariant F`, `Measurable F`, `LocalOn C.sector F`, $\sup_U|F(U)|<\infty$), `YM/Cells/Chess.lean` (chessboard), `YM/Cells/Certificate.lean:14-24` (`Seam.inequality`, `semi`), `YM/Cells/Embedded.lean:25` (`planted`).
- Entry into this area: `FullVolume.cohort` (`Cohort.lean:39,65`) → `financed` (`:68`) → `funding` (`Literal.lean:42,59`) → `genuine` (`:62`) → `FixedBounds` → `circulating`, `localLip`, `taylor`, `usable` (§6.1 steps 1-5, 7) and `purchased` (`Filled.lean:42`).
- `Tiling.copy` (`Tiling.lean:222-224`): reflected copies with complex conjugation (`star`) on odd cells.
- In the files read for §6.3-6.5 (`Fields/{Filled,Seat,Timber,Peat,Flight,Sever,Basin,Ivy,Cement,Capital,Eves,Pond,Tarry}.lean`) no reference to `Seam`, `Positive`, `rootTest` occurs other than `genuine` in `Filled.lean:42,45`.

(iv) The specific coupling slope.
- `YM/Gauge/Colors.lean:184` ($b=11C_{\mathfrak g}/24\pi^2$), `YM/Gauge/Casimir.lean:174` (`slopeConstant_pos`).
- `YM/RG/History.lean:79-86` ($\hat\beta_m$, $\theta_m$, $B_m$, `allowance`, `forcedAllowance`, `loopCap` are functions of $\hat\beta_m$), `:218` (`Conv.band`), `:226` (`Transfer` drift relative to $b\log L_m$), `:229` (`Running`).
- Insertion normalization: `Source/Insertion.lean:79` ($\mathrm{scaled}(\theta_N^{-1})$), `:93` ($\sqrt{\mathrm{forcedAllowance}_m}$); `Construction.lean:60-61` (`priced` with $\theta_N^{f_i}$).
- `Fields/Timber.lean:84-86` ($\hat\beta_j\to\infty$ via `slopeConstant_pos`, giving $\mathrm{brisk}(B_j)\to\infty$); `Fields/Eves.lean:32-33` (`price` via `Push.Corrected.Grows.walls`: $B_{i+1}^2\le2B_i^2$ eventually); `Paddle.lean:36` (`Brine.split`).
- `HierarchyBridge.lean:18`, `Pert/Asymptotics/RawAxis.lean:13-16` (`running` slope $2b_0$).

(v) Absence of a relevant parameter (e.g. a fermion mass).
- `YM/RG/History.lean:165-171`: the only scalars of `Rep` are `beta`, `v`; `:239` `Selected.reaches`: single condition $\beta_{N,p}(0)=\bar\beta$; `:223-227` `Transfer`: recurrence for $\beta$ only.
- `Glide/Vac.lean:39-41` (`Winter.beta`, `unique`: a `Contest N n T.L` is determined by `bonusB` on levels $\le N$); `Finale/Program.lean:57-68` (`successful`, `wins`: $\exists!\,\beta$ bare coupling for given level-0 target); `Gables/Honors.lean:34-35` (`Helmet.costa`, `earns`: Cauchy data are $\beta$ and activities); `Stage/Crests.lean:35-36` (`Campaign.center`).
- `pkg:checks/AcceptanceSpec.lean:51-52` (`common_coupling`), `:58-59` (`calibrated_reset`).
- Label side: `Labels/Polynomial.lean:51` ($\mathrm{generation}\ge2$), `Labels/Reference.lean:52` (`factors_pos`), `Source/Insertion.lean:112` (`unit_coord`), `Construction.lean:100` (`constant`): the only weight-0 direction is the unit.

(vi) Restriction to gauge-invariant bosonic observables.
- `Labels/Polynomial.lean:103-112` (`invariantSpace`, `Label`); `Source/Local.lean:143` (`Sound.gaugeInvariant`), `:149` (`placed_invariant`); `Source/Construction.lean:104` (`Family.invariant`); `ChallengeSpec.lean:16-18` (`WilsonRegularity.invariant`).
- Transport: `Source/Insertion.lean:59` (`Format.invariant`); `YM/MergeProof/Accent.lean:15` (`Borne.turns : GaugeInvariant f`); `YM/RG/History.lean:126-128` (`BlockControl.gauge`); `GaugeDoor` arguments in `Retain`, `Ponds`, `Nectar` (`Fields/Tarry.lean:11`, `Pond.lean:16`, `Wicket.lean`).
- Reflection-positivity and chessboard inputs are stated for `Interior` functions only (`YM/Cells/Cut.lean:109-113`, field `gauge : GaugeInvariant F`): `Positive` (`Cut.lean:116-117`), `Seam.inequality` (`Certificate.lean:16`), `Tiling.planted` (`Embedded.lean:25-27`), `Affords` (`Rent.lean:21`) all carry `Interior (·) F`.
- Reality/hypercubic covariance used in the calibration: `Insertion.lean:113-114` (`realForm`, `orients`), `Local.lean:145-146` (`Hpart`, `ordinary_real`).
- Test class: `Test n` supported in `conf n` (`Euclid/Test.lean:17-18`); kernels only on `NoHit` (`Profiles.lean:27`).

---

## 8. Not read

- Proofs behind the inputs of §6.4: `Lark.Glide.Window.allB`/`accord`/`bankA` (`YM/FullVolume/Glide/*` beyond `Vac.lean`, `Triumph.lean:34-41`), `Branch.stays`, `Branch.composing` body (`Gables/Major.lean:54-63` only skimmed), `Stationary.Artes.*`, `Contest`, `Show`, `cloud`, `Window.coats`.
- `Scrim`/`Geyser`/`Moonlit`/`Freightage`/`Fiesta`/`Cherry`/`Banks`/`Carol`/`Tale`/`Volant`/`Duty` (only field lists at the cited lines); `Sever.paidB`, `garnish`, `Retain.waft`, `Frost.upper`, `desal`, `gust_*` (`YM/FullVolume/Fields/{Cloak,Shave,Cowl,Inlay,Lofts,Till}.lean` mostly unread).
- Definition of `Jams.Wild` (`YM/FullVolume/Sym/*`), `Pillars`, `Campaign.Sky`, `Bandage`, `Nest`, `Boutique`, `Factor`, `Alloy`, `Metals`, `Rolls`, `Bolt`.
- `Run.financed` inputs: `Tucked`, `Sluggish`, `Coin`, `prepared_rows`, `improved`, `Funded.primaries` (`YM/FullVolume/{Sluggish,Hits,Rent,Moneys,Cross,Forge}.lean` beyond the cited lines).
- Chessboard proof internals (`YM/Cells/{Chess,Polar,Flood,Tiling}.lean` beyond the cited lines) and `YM/Slice/Reflection.lean` beyond the statement.
- `Activities`, `PathData`, `masked`, `Regular`, `supBounds`, `mass`, `SumBudget`, `UsesFinal`, `Nonwrapping` (`YM/RG/{Activities,ActivityBounds,Masks,PathActions,Bounded,Measurable,Patch}.lean`).
- Existence of sound sections: `Integrated.source_sections` (`YM/Integrated.lean`), `Bid.Learns`, `Hol.exists_ode` (`YM/Source/ODE.lean`), `YM/Source/{Drops,Preservation}.lean`.
- `YM/Labels/Action.lean` (`tensor`, `realBar`, `changed`).
- `YM/UVExtension/**` (509 modules) except `Reports/Ultraviolet.lean`, `Limits.lean:1-59`, `Oasis/Flora.lean:1-80`; `YM/UVNext/**` (96 modules; directory listing only); `YM/UVExt/*.lean` (headers only); `YM/FullVolume/**` other than the files cited (653 modules in the directory).
- `YM/Fields/*.lean` beyond module headers.
- `YM/Nonperturbative/HeadlineSpec.lean:1-99`; `PublicTheory.lean`, `PublicView.lean`; `fundedRun`, `constructionRun`, `R2IGoals.Broad` (`YM/R2I/**`), `jewelOf17` (`YM/RG17/Joint.lean`).
- `pkg:checks/*.lean` other than `AcceptanceSpec.lean`; `pkg:docs/examples/*` other than `OctoberChain.lean`, `LatticeAndScale-20261028.lean`; `pkg:evidence/**`, `pkg:verification/**`.
- Assessment sections other than §1-§4, §9.4, §11 (first part).
- Infinite-volume step (`Order.limits` outer limit, `Table.Smooth` on `conf n`, `PointLimits`, `VolumePoints`).

---

## Pointer check (separate agent)

Method: each cited file opened at the cited lines with `sed`/`rg`; statuses read from `verification/declaration-usage.tsv`. Verdicts: CONFIRMED / CORRECTED (digest text edited in place above) / NOT FOUND. No item was NOT FOUND.

| # | item (section) | pointers opened | verdict | correction |
|---|---|---|---|---|
| 1 | §0 `Schedule.block/period/side/a/a_zero/a_step/shrinks/scale`, `hatBeta`, `hatCoupling`, `monitor`, `coverSize`, `threshold`, `budget.B`, `slopeConstant`, `Family.beta`, `History.β` | `YM/Lattice/Scale.lean:28-34,39,67,99-115`; `YM/RG/History.lean:79-86,141-146,211`; `YM/Gauge/Colors.lean:184`; `YM/Source/Construction.lean:38` | CONFIRMED | — |
| 2 | §0 `prior`, `bare`, `partition`, `law`, `moment`; `wilsonEnergy`, `law_eq` | `YM/Wilson/Law.lean:55-99`; `PublicWilson.lean:20-33`; `WilsonBridge.lean:43` | CONFIRMED | — |
| 3 | §1.1-1.2 `Raw`, `radial`, `Taylor`, `Key`, `Jet`, `Pol`, `read`, `eval_ext`, `generation`, `bidegree`, `limited`, `invariantSpace`, `Label`, `raiseLabel`, `unit` | `YM/Labels/Jet.lean:18-39`; `YM/Labels/Polynomial.lean:23-61,96-122` | CONFIRMED | — |
| 4 | §1.3 `Frame`, `coords`, `e0`, `factors_pos`, `scaled`, `act`, `scaling`, `core`, `coeffSize`; `Register`, `Ref`, `scalar`, `Token`, `move`, `conjugate`, `reflectedToken`; `Family.book` | `YM/Labels/Basis.lean:50-57`; `YM/Labels/Reference.lean:17-28,52-64,83-97,123-128`; `YM/Euclid/Register.lean:17-28,88-93`; `YM/Extraction/LatticeFamily.lean:20` | CONFIRMED | — |
| 5 | §1.4 `null` (`criterion`), `Field`, `representative`, `classTokens`, `useAt`, `at_project` | `YM/Euclid/Null.lean:31-37,74-90`; `YM/Euclid/Lift.lean:58-72`; `HierarchyBridge.lean:31,33,54` | CORRECTED | `at_project` is a two-table statement $S.\mathrm{useAt}\,T\,x\,(\mathrm{classTokens}\circ v)=T.\mathrm{read}\,x\,v$ with hypotheses `T.Symmetric`, `T.respects S`, $x\in\mathrm{conf}\,n$; hypothesis `respects` had been dropped (trivial for $T=S$) |
| 6 | §2 `potential`, `partConnection`, `SolvesLink`, `Hol`, `links`, `PiVanish`, `scaleJet`, `Projects`, `SectionData`, `evaluate`, `places`, `footprint`, `eval_linear`, `Sound` | `YM/Source/Local.lean:31-40,55-62,74-89,103-114,132,140-147` | CONFIRMED | — |
| 7 | §3 `Family`, `O`, `TransferData`, `initial`, `cylinder`; `bareCoefficients`, `actual_insertion_formula` (`rfl`), `every_primary_is_represented`, `nonconstant_primary_survives` | `YM/Source/Construction.lean:24-42`; `YM/Source/Insertion.lean:73-87`; `pkg:docs/examples/OctoberChain.lean:78-95,113-118,130-140` | CONFIRMED | — |
| 8 | §3 table (`translation`, `reality`, `rotated`, `constant`, `invariant`, `localO`, `continuousO`, `linearO`) and `Family.Makes` | `YM/Source/Construction.lean:44-62,71-117` | CONFIRMED | hypotheses per row as listed in the digest |
| 9 | §3 `numeric`, `num`, `moment_eq`, `finiteMoment` | `YM/Extraction/LatticeFamily.lean:26,68-72`; `WilsonBridge.lean:49-55`; `PublicWilson.lean:54-57` | CONFIRMED | — |
| 10 | §4.1 `Rep`, `exponent`, `eval`, `Conv`, `Transfer`, `Running`, `Selected`; `push`, `IsKernel`, `push_integral`, `partition_eq` | `YM/RG/History.lean:158,165-179,204-249`; `YM/RG/Block.lean:71-79,158-163`; `YM/RG/Push.lean:37-39` | CORRECTED | $\rho_\beta\ge0$, $\int\rho_\beta\,d\mathrm{prior}_c=1$ are fields of the hypothesis structure `IsKernel` (instance `transition_mass`); `push_integral` needs `IsKernel`, `Integrable F`; `partition_eq` needs `Selected`, $m\le N$ |
| 11 | §4.2 `Coefficient`, `maskedTerm`, `exponentialEntry`, `marked`, `density`, `Format`, `remBound` | `YM/Source/Insertion.lean:26-68`; `YM/Source/Local.lean:77-79` | CONFIRMED | sums over $i$, $b$ are `∑'` |
| 12 | §4.3 `TransferData.Based` (all 14 fields) | `YM/Source/Insertion.lean:89-114` | CONFIRMED | — |
| 13 | §4.3 [DERIVED] $\mathrm{density}_{P_m(c)}=a_m^{d}\,(\mathrm{push}_m\circ\cdots\circ\mathrm{push}_{N-1})(e^{-\beta E}\,\mathrm{initial}(c))$, $r\le m\le N$ | `Insertion.lean:105-110`; `History.lean:237`; `Scale.lean:103` | CONFIRMED | recomputed: `encode` + `starts` at $m=N$; `unnormalized` gives the factor $L_m^{d}$ per step; $a_N\prod_{m\le k<N}L_k=a_m$ |
| 14 | §4.3 `Family.normalized`, `insertion_readout`, `insertion_has_the_prescribed_reference_value` | `YM/Source/Construction.lean:65-68`; `pkg:checks/AcceptanceSpec.lean:55-57`; `pkg:docs/examples/LatticeAndScale-20261028.lean:105-109` | CONFIRMED | — |
| 15 | §4.3 `parcel`, `indexX`, `Ktone` | `YM/Next/RANK/Insiders.lean:22`; `YM/MergeProof/Badlands.lean:31-33`; `YM/MergeProof/Domino.lean:22-23`; `YM/MergeProof/Weathervane.lean:10,15`; `YM/MergeProof/Cashew.lean:54` | CONFIRMED | `radiant z m x f = z • stepUp m x f`, `sunny R u m x z = z • floatUp m x (profile R.activities u)`, `alto = (a_k^d)⁻¹` |
| 16 | §5.1 `conf`, `Test`, `applyTo`, `Inside`, `suitable`, `NoHit`, `Cyclic`, `no_wrap_hit`, `cells`, `smears`, `smear_eq` | `YM/Space/Configurations.lean:63`; `YM/Euclid/Test.lean:17-28`; `YM/Extraction/Patch.lean:19-57`; `YM/Extraction/Limits.lean:24-27`; `PublicWilson.lean:50-81`; `WilsonBridge.lean:57-60` | CONFIRMED | — |
| 17 | §5.2 `Sequence`, `Order`, `limits`, `Ordered`; `Converges`, `fromWilson`, `wilsonLimit` | `YM/Extraction/Orders.lean:20-64`; `YM/Extraction/Limits.lean:32-35`; `PublicWilson.lean:85-90`; `WilsonBridge.lean:62-67`; `HierarchyBridge.lean:44-56`; `ChallengeSpec.lean:178` | CORRECTED | `limits`/`Ordered` confirmed with quantifier order $(\forall^\infty k\,A(\mathrm{per}\,k))\wedge\exists\mathrm{row}\,(\forall p,\,A(p)\Rightarrow\cdots)\wedge\cdots$; "public equivalent" replaced: `fromWilson` is the single implication `(Order.mk .full s).Ordered C S → Converges s`, mesh fixed to `full` |
| 18 | §5.3 `PositionsUV`; `lifted`, `Reach`, `difference`, `squall`, `derive`, `Cluster`, `Meets`, `interpolated`, `sumOn`; reading (a)-(c) and dependence of thresholds | `YM/FullVolume/Profiles.lean:25-36`; `YM/Extraction/Integrate.lean:20`; `YM/FullVolume/Strings.lean:16-38,55-58`; `YM/FullVolume/Wish.lean:17-19`; `YM/Extraction/Tame.lean:28-31`; `YM/FullVolume/Panes.lean:52`; `YM/FullVolume/Smears.lean:22`; `YM/Extraction/Round.lean:18,57` | CONFIRMED | $\exists f$ after $\forall p,n,v$ and before $\forall t$, $\forall l$; fixed $p$ (no uniformity in $p$); tests restricted to `suitable`; no rate |
| 19 | §5.3 headline `continuum_with_position_tests`; `constructed`; `WilsonExistence`; clauses `ordered`, `public_limit`, `positions_uv`; `every_field_word_has_lattice_origin` | `YM/Nonperturbative/Continuum.lean:28-48`; `Construction.lean:15-31`; `YM/Nonperturbative/HeadlineSpec.lean:143-155`; `pkg:checks/AcceptanceSpec.lean:46-48`; `pkg:docs/examples/OctoberChain.lean:172-188` | CORRECTED | hypotheses `G.Simple`, `0 < b` and the conjunct `penalty = b` added; `R := fundedRun hG hb` is a `let`, not $\exists$ |
| 20 | §5.4 `WilsonRegularity.running`, `regular`, `b0`, `b0_normalizes`, `zeroUp_bound` | `ChallengeSpec.lean:12-14`; `HierarchyBridge.lean:16-23`; `YM/Pert/Asymptotics/RawAxis.lean:13-30` | CORRECTED | hypotheses of `regular` (`g.IsSimple`, `C.Makes`) and of `zeroUp_bound` (`C.Makes`) added; quantifier order $\exists\,\mathrm{slope}>0\ \forall\varepsilon\ \forall^\infty N\ \forall p$ confirmed |
| 21 | §6 usage statuses and chain `realUV → jewelOf17 → Funded.jewel → fromFunded → continuum_with_position_tests` | `verification/declaration-usage.tsv` (rows for the 25 modules of §6.1-6.5; 43 named declarations); `YM/RG17/Joint.lean:102-111`; `YM/R2I/Campaign/Accepted.lean:89-91,150-165` | CONFIRMED | intermediate link `R2I.Funded.jewel` (`Accepted.lean:89`) between `jewelOf17` and `fromFunded`; `jewelOf17` discharges `Winter` by `offers T hC hJ` from `Locrian R`, `Jams.Wild` |
| 22 | §6.1 `positioned`, `gKernel`, `delta`, `FixedBounds`, `spaceout`, `evaluate`, `Tuned`, `Purchased` | `YM/FullVolume/Profiles.lean:42-47`; `YM/FullVolume/Discrete.lean:10-16,50-52`; `YM/FullVolume/Skein.lean:19-24`; `YM/FullVolume/Cohort.lean:37`; `YM/FullVolume/Tuned.lean:16-19,58` | CONFIRMED | `positioned` is conditional on `FixedBounds C`, `Purchased C e`; `FixedBounds`: $\forall n,v,l,r>0\ \exists B\ \forall^\infty N\ \forall p\ \forall x$ (uniform in $p$; separated configurations only) |
| 23 | §6.1 steps 1-7 (`confines`, `localLip`, `taylor`, `circulating`, `growFrom`, `established`, `from_previous`, `honors`, `augments`, `earned`, `tides`, `reachable`, `held`, `usable`, `pudding`, `at_probe`) | `YM/FullVolume/Region.lean:36-77`; `Tuned.lean:38-125`; `YM/Extraction/Tame.lean:20-36`; `Wish.lean:22-81`; `Strings.lean:61-92`; `Panes.lean:64-68`; `Smears.lean:38-52,81`; `YM/Extraction/Ties.lean:34`; `YM/Extraction/Gaps.lean:63,151` | CONFIRMED | — |
| 24 | §6.2 `genuine`, `funding`, `financed` (both), `actuate`, `farther`, `hops`, `Affords`, `Funded`, `rootTest`, `copy`, `cohort`, `planted`, `seamless`, `Seam`, `laws`, `reflected_positive` | `YM/FullVolume/Literal.lean:24-62`; `Discrete.lean:27-45`; `YM/FullVolume/Hits.lean:16-21`; `YM/FullVolume/Rent.lean:19-28`; `YM/FullVolume/Sluggish.lean:13`; `YM/Cells/Tiling.lean:222-227`; `Cohort.lean:39-71`; `YM/Cells/Embedded.lean:25-27`; `YM/Cells/Packing.lean:81-84`; `YM/Cells/Certificate.lean:14-24`; `YM/Slice/Reflection.lean:98` | CORRECTED | definition of the filter `mesh = comap Prod.fst atTop` added to `Affords` (it is what makes the bounds uniform in $p$); rest confirmed |
| 25 | §6.3 `sees`, `purchased`, `realUV`; `ancestor`, `dense`; `robe`, `absolute` | `YM/FullVolume/Fields/Filled.lean:22-45`; `YM/FullVolume/Fields/Eves.lean:12-14`; `YM/FullVolume/Fields/Seat.lean:29-33` | CONFIRMED | `purchased`, `realUV` carry the same three hypotheses `T.Winter`, `Pillars R T`, `Jams.Wild R.kit.shape R.alloy.delay` as `sees` |
| 26 | §6.3 `Rising.arrives` | `YM/FullVolume/Fields/Timber.lean:14-19,38-39,49,68-74`; `Seat.lean:38-45`; `Eves.lean:47-52`; `YM/MergeProof/Paddle.lean:20-23` | CORRECTED | section-variable hypotheses added; separation hypothesis is `hO : ∀ j ≥ r, Drake U (budget j).B (o j)` (all levels $j\ge r$), not only $B_r^2\le\mathrm{separation}$ at level $r$ |
| 27 | §6.3 (a) `echoes`, (b) `latter`, `laven`, `reply`, `mid`, `lack`, `till`, `tills`, `lingers`, `taps`, (c) and the $\varepsilon/4$ argument | `YM/FullVolume/Fields/Peat.lean:24-25,35-42`; `Timber.lean:58-66,83-103`; `YM/FullVolume/Fields/Ivy.lean:22-25,37-39`; `YM/FullVolume/Fields/Cement.lean:14-16`; `YM/FullVolume/Fields/Till.lean:19-20,52` | CONFIRMED | `latter` hypotheses: $k\le j$, $r\le j$; $j$ chosen with $j>r$, $\mathrm{brisk}(B_j)>2$, $F_0/(\mathrm{brisk}(B_j)/2)\le\varepsilon/4$ (`Timber.lean:92`) |
| 28 | §6.4 (b) `Helmet`, `helmed`, `Winter` (`beta`, `unique`, `convergence`), `offers`, `Rising`, `flooded`, `Flux`, `lawsT`, `fanned`, `lacks`, `Tenable`, `grow`, `hail`, `creditP`, `Confluence`, `account` | `YM/FullVolume/Gables/Honors.lean:30-35,62-76`; `YM/FullVolume/Glide/Vac.lean:31-49,65-74`; `YM/FullVolume/Fields/Capital.lean:19-63`; `Cement.lean:20-57`; `YM/FullVolume/Fields/Basin.lean:10-12,70-73` | CORRECTED | `earns`: equality of activities only for $n$ with $i\le f(n)$; `account`: hypothesis $\forall^\infty i$ `AEStronglyMeasurable (f i) μ` added; rest confirmed |
| 29 | §6.4 (a) `Ponds`, `Geyser.pond`, `Ponds.past`, `Scrim`, `Ties`, `again`, `Nectar`, `Matchup`, `Moonlit`, `Retain`, `Brine`, `march`, `Migrating`, `Drake` | `YM/FullVolume/Fields/Pond.lean:22-33`; `YM/MergeProof/Biscuit.lean:29-34`; `YM/FullVolume/Cross.lean:65-75`; `YM/MergeProof/Wicket.lean:17-43`; `YM/FullVolume/Fields/Tarry.lean:16-20`; `YM/MergeProof/Paddle.lean:12-37` | CONFIRMED | — |
| 30 | §6.5 `echoes`, `brisk`, `refreeze`, `toll`, `treasury`, `stamp`, `charges`, `omissions`, `touch`, `worth`; [DERIVED] rate | `Peat.lean:35-64`; `YM/FullVolume/Fields/Sever.lean:16,32-36`; `YM/FullVolume/Fields/Flight.lean:10-17,21,28,31-36,49-68`; `YM/Marker/Weight.lean:74`; `YM/Vac/Treasury.lean:29-37`; `Timber.lean:75-99` | CORRECTED | formulas confirmed ($\mathrm{brisk}(u)=e^{u/64}$, `refreeze` as displayed); the sentence on $N$-independence replaced: in `echoes` $x,y,Z$ are hypotheses for the given $N$; uniformity in $N$ comes from `creditP` and `ships` inside `arrives` and holds for $\forall^\infty N$; side conditions on $j$ added |
| 31 | §6.6 `from_spec`; `full_tests`, `useFull`; statuses `outside` of `ultraviolet`, `july`, `withUV`, `printed` | `YM/FullVolume/Finale/Program.lean:117-126`; `YM/UVExtension/Reports/Ultraviolet.lean:50-69`; `declaration-usage.tsv` | CONFIRMED | — |
| 32 | §7 (iii) `Positive`, `Interior`; last bullet (no `Seam`/`Positive`/`rootTest` in the 13 `Fields` files) | `YM/Cells/Cut.lean:109-117`; `rg` over `YM/FullVolume/Fields/{Filled,Seat,Timber,Peat,Flight,Sever,Basin,Ivy,Cement,Capital,Eves,Pond,Tarry}.lean` | CORRECTED | `Positive` quantifies over `Interior C.sector F` only (gauge-invariant, measurable, local, bounded); corresponding bullet added under (vi). The last bullet is confirmed as a textual statement about those 13 files (only hits: `Filled.lean:42,45`); the provenance of the inputs `(R.again h).1.scrim`, `T.Winter`, `Pillars R T` consumed at `Filled.lean:31-37` was not traced |
| 33 | §7 (i), (iv), (v) sample: `IsKernel.positive/total`, `Overlay.beta_positive`, `charges`, `Jewel.costs`, `Confluence.account`, `Eves.price`, `Brine.split`, `successful`, `wins`, `Winter.beta/unique`, `common_coupling`, `calibrated_reset`, `Table.Symmetric`, `Census`, `Poly` | `YM/RG/Block.lean:158-163`; `YM/Overlay/Engine.lean:31-32`; `Flight.lean:31-36`; `Program.lean:57-68,145-146`; `Basin.lean:70`; `Eves.lean:32-46`; `Paddle.lean:36`; `Vac.lean:39-41`; `pkg:checks/AcceptanceSpec.lean:51-52,58-59`; `YM/Euclid/Table.lean:71-73`; `YM/Marker/Console.lean:6-40` | CONFIRMED | — |

Totals: 33 items checked; 23 CONFIRMED; 10 CORRECTED (5, 10, 17, 19, 20, 24, 26, 28, 30, 32); 0 NOT FOUND.

Weakness checks requested (results, with pointers):
- Existence of some sequence vs all sequences: `PositionsUV C e` is stated for one extraction `e`; the headline instance is `e = Sequence.full` (`Continuum.lean:36`), so the fixed-volume limit is along all $N$. The outer (volume) limit in `Ordered` is along `(p.refine q).per`, a subsequence chosen after the requested order $p$ (`Continuum.lean:31-35`).
- Fixed volume vs uniform in volume: `PositionsUV` is $\forall p$ with $f$ and all thresholds depending on $p$ (`Profiles.lean:26-36`); the $p$-uniform statements among those checked are `FixedBounds.bounds` (`Discrete.lean:51-52`), `WilsonRegularity.running` (`ChallengeSpec.lean:13-14`), `History.Running` and `Conv.band` (`History.lean:218,229-230`), `zeroUp_bound` (`RawAxis.lean:15-16`) and the `mesh`-filter statements (`Rent.lean:19-22`, `Cohort.lean:39-40`).
- Separated tests vs all tests: `Test n` $=C_c^\infty(\mathrm{conf}\,n)$ and `suitable` (`Test.lean:17-18`, `Patch.lean:31`); kernel statements on `NoHit` only (`Profiles.lean:27,32-33`); `FixedBounds` only on `spaceout` configurations.
- Conditional interfaces vs proved instances: conditional — `positioned` (`FixedBounds`, `Purchased`), `from_spec` (`Nonempty (Spec.Final …)`, `PositionsUV`), `echoes` (hypotheses at `Peat.lean:35-39`), `arrives` (item 26), `sees`/`purchased`/`realUV` (`Winter`, `Pillars`, `Jams.Wild`), `genuine` (for a `Run`, a structure with fields `makes`, `bought`, `carries`, `books`, `Cross.lean:30-48`), `Based`/`Makes`/`Selected`/`Sound` (structures of hypotheses); proved instance — `continuum_with_position_tests` for `fundedRun hG hb` under `G.Simple`, `0 < b` only.
