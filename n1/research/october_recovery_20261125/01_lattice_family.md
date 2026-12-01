# 01 — The Wilson lattice family and its schedules (October submission)

Issue #85 (october-recovery), area `01_lattice_family`. Read-only recovery; nothing in the October tree was run or modified.

## 0. Pointer conventions and tags

- `S/` = `submissions/openai-20261028/submission/` (submitted Lean source, relative to the October repository root).
- `R/` = `submissions/openai-20261028/` (review package: `docs/`, `checks/`).
- `A§x` = section `x` of the review group's assessment (plain-text extraction `assessment1.txt`); `A-App.A` = its "Lean statement glossary".
- Tags: **FORMAL** = transcribed from a Lean statement or definition; **DERIVED** = reading of definitions or of a proof body (files named); **ASSESSMENT** = from the assessment text.
- "used / outside" = status column of `S/verification/declaration-usage.tsv` (used on the way to one of the 17 headline theorems, or not).

Notation fixed here and used throughout:

| symbol | Lean | pointer |
|---|---|---|
| $D=n+1$ | `Gauge.repDim` | `S/YM/Gauge/MatrixGroup.lean:73` |
| $s(u)=1-\mathrm{Re}\,\mathrm{tr}\,u/D$ | `Gauge.price` | `S/YM/Gauge/MatrixGroup.lean:112` |
| $b_m$ (block ratio of step $m{+}1\to m$) | `Schedule.block m` | `S/YM/Lattice/Scale.lean:29` |
| $D_N=\prod_{k<N}b_k$ | `Schedule.denominator N` | `S/YM/Lattice/Scale.lean:39` |
| $a_N=1/D_N$ | `Schedule.a N` | `S/YM/Lattice/Scale.lean:99` |
| $\sigma_N=\log(1/a_N)$ | `Schedule.scale N` | `S/YM/Lattice/Scale.lean:115` |
| $L_p$ | `Schedule.period p` | `S/YM/Lattice/Scale.lean:32` |
| $\ell_{N,p}=L_pD_N$ | `Schedule.side N p` | `S/YM/Lattice/Scale.lean:67` |
| $C_{\mathfrak g}$ | `Gauge.casimir` | `S/YM/Gauge/Colors.lean:180` |
| $s_{\mathfrak g}=11C_{\mathfrak g}/(24\pi^2)$ | `Gauge.slopeConstant` | `S/YM/Gauge/Colors.lean:184` |
| $b_0=11C_{\mathfrak g}/(48\pi^2)$ | `Pert.Asymptotics.b0` | `S/YM/Pert/Asymptotics/RawAxis.lean:13` |
| $\bar\beta$ | `Calendar.bar` | `S/YM/RG/History.lean:67` |
| $\hat\beta_m=\bar\beta+s_{\mathfrak g}\sigma_m$ | `Calendar.hatBeta m` | `S/YM/RG/History.lean:79` |
| $\beta_{N,p}(m)$ | `History.β N p m` | `S/YM/RG/History.lean:211` |
| $\beta_{N,p}=\beta_{N,p}(N)$ | `Family.beta N p` | `S/YM/Source/Construction.lean:38` |
| $\kappa$ | `KernelChoices.penalty` | `S/YM/RG/Patch.lean:38` |
| $\delta_m$ | `(Levels.params m).drift` | `S/YM/RG/History.lean:52` |
| $J(m)$ | `Calendar.J m` | `S/YM/RG/History.lean:72` |

## 1. Gauge groups

**1.1 (FORMAL)** `YangMills.GaugeGroup`, `S/PublicTheory.lean:25–33`. Data $(n,\mathsf G,\mathfrak g)$: $n\in\mathbb N$; $\mathsf G\le U(n+1)$ a subgroup, closed in $U(n+1)$ (`imageClosed`); $\mathfrak g\subseteq M_{n+1}(\mathbb C)$ a real subspace with (`generates`)
$$X\in\mathfrak g\iff\forall t\in\mathbb R,\ \exp(tX)\in\mathsf G .$$

**1.2 (FORMAL)** `GaugeGroup.IsSimple`, `S/PublicTheory.lean:39–45`:
$$\big(\exists X,Y\in\mathfrak g,\ XY-YX\ne0\big)\ \wedge\ \forall I\subseteq\mathfrak g\ \text{real subspace},\ \big(\forall X\in\mathfrak g,\forall Y\in I,\ XY-YX\in I\big)\Rightarrow I=0\ \vee\ I=\mathfrak g .$$

**1.3 (FORMAL)** Internal copy: `YM.Gauge` (`S/YM/Gauge/MatrixGroup.lean:23–26`: $n$, `imageGroup`, `closed_imageGroup`); `Gauge.Generates`, `Gauge.lie`, `Gauge.Simple` (`S/YM/Gauge/Lie.lean:26, 126, 179`). Bridge `GaugeGroup.core`, `GaugeGroup.coreSimple` (`S/WilsonBridge.lean:10–17`).

**1.4 (DERIVED; files 1.1–1.3)** No hypothesis on $\mathsf G$ beyond 1.1–1.2: no connectedness, no $\det=1$, no simple connectedness; the representation is the given inclusion $\mathsf G\subseteq U(D)$.

**1.5 (FORMAL)** $SU(2)$ instance: `SUtwo` ($n=1$, carrier $\{X\in U(2):\det X=1\}$), `S/YM/Next/FOUNDATIONS/SU2.lean:36`; `YangMills.su2`, `su2Simple`, `su2Theory` (`S/ConcreteSU2.lean:8, 12, 15`).

**1.6 (FORMAL)** Colour normalization. `Gauge.Color` $=\mathbb R^{\dim\mathfrak g}$ (Euclidean), `colorMat : Color → Mat` with (`trace_color`, `S/YM/Gauge/Colors.lean:71`)
$$-\mathrm{Re}\,\mathrm{tr}\big(\mathrm{colorMat}(c)\,\mathrm{colorMat}(d)\big)=D\,\langle c,d\rangle .$$
`Gauge.ad` (`Colors.lean:136`), `Gauge.casimir` (`Colors.lean:180`): $C_{\mathfrak g}:=-\frac1{\dim\mathfrak g}\sum_i\mathrm{tr}\big(\mathrm{ad}_{e_i}\mathrm{ad}_{e_i}\big)$, $e_i$ the standard basis of `Color`.
`Gauge.trace_adjoint` (`S/YM/Gauge/Casimir.lean:140`): if $\mathsf G$ is `Simple`, $-\mathrm{tr}(\mathrm{ad}_x\mathrm{ad}_y)=C_{\mathfrak g}\langle x,y\rangle$ for all $x,y$. `casimir_pos`, `slopeConstant_pos` (`Casimir.lean:160, 174`): `Simple` $\Rightarrow C_{\mathfrak g}>0$, $s_{\mathfrak g}>0$.

**1.7 (DERIVED; not a Lean statement)** From 1.6 and the identity $\mathrm{tr}(\mathrm{ad}_X\mathrm{ad}_Y)=2N\,\mathrm{tr}(XY)$ on $\mathfrak{su}(N)\subset M_N(\mathbb C)$ with $\langle X,Y\rangle=-\frac1N\mathrm{tr}(XY)$: $C_{\mathfrak{su}(N)}=2N^2$; for $SU(2)$: $C=8$, $s_{\mathfrak g}=11/(3\pi^2)$. `rg casimir` over `S/YM/Examples`, `S/YM/Next/FOUNDATIONS`, `S/*.lean`, `R/checks`, `R/docs/examples` finds no declaration evaluating `casimir` on `SUtwo`. `R/checks/ImportedAFGauge.lean:51,124` uses a different field `casimirAdj = n` for $SU(n)$; no theorem relating it to `Gauge.casimir` was found (`R/checks/AFSourceBridge.lean:44` uses only `casimir_pos`).

## 2. The finite lattice law

**2.1 (FORMAL)** `S/PublicWilson.lean:10–33`.
- `Site l` $=(\mathbb Z/l)^4$, `Configuration g l` $=(\mathrm{Site}\,l\times\{0,1,2,3\})\to\mathsf G$ (one group element per positively oriented link), `Directions` $=\{(i,j):i<j\}$.
- `plaquette U x i j` $=U(x,i)\,U(x+e_i,j)\,U(x+e_j,i)^{-1}\,U(x,j)^{-1}$.
- `wilsonEnergy U` $=\sum_{x\in\mathrm{Site}\,l}\ \sum_{i<j}\ s\big(\mathrm{plaquette}\,U\,x\,i\,j\big)$: $6\,l^4$ terms, each positively oriented plaquette once.
- `wilsonLaw g l β haar` $=$ `(Measure.pi fun _ => haar).withDensity (fun U => ENNReal.ofReal (e^{-β E(U)} / ∫ e^{-β E} d prior))`:
$$d\mu_{l,\beta}(U)=Z^{-1}e^{-\beta\,\mathcal E(U)}\prod_{e}dh(U_e),\qquad \mathcal E=\texttt{wilsonEnergy},\quad Z=\int e^{-\beta\mathcal E}\prod_e dh .$$

**2.2 (FORMAL)** Internal copy `S/YM/Wilson/Law.lean`: `Config` (24), `energy` (29), `prior` $=\prod$ `probHaar` (55), `bare β U` $=e^{-\beta\,\mathrm{energy}\,U}$ (58), `partition` (74), `weight` (82), `law` (87), `IsProbabilityMeasure (law G n β)` for every real $\beta$ (89), `moment β F` $=\int F\,d\,\mathrm{law}$ (99), `moment_formula` (110). Haar: `Gauge.probHaar := Measure.haarMeasure ⊤` with `IsHaarMeasure`, `IsProbabilityMeasure`, right- and inverse-invariance (`S/YM/Gauge/MatrixGroup.lean:187–209`). `price_range` (141): $0\le s(u)\le2$. `site_card` (`S/YM/Lattice/Site.lean:32`): $\lvert\mathrm{Site}\,n\rvert=n^4$.

**2.3 (FORMAL)** Identification public = internal: `YangMills.energy_eq`, `law_eq` (`S/WilsonBridge.lean:32, 43`): `wilsonEnergy U = YM.Wilson.energy U`, `wilsonLaw g l β g.core.probHaar = YM.Wilson.law g.core l β`.

**2.4 (FORMAL, review)** Comparison with the independent `lgt` definitions, `R/checks/LGTWilsonBridge.lean`: `plaquette_eq` (46), `action_eq` (67):
$$\texttt{wilsonAction}_{\rm lgt}(\beta)(U)=\beta\,D\cdot\texttt{wilsonEnergy}(U),$$
`law_preserving` (107): the reindexing `configEquiv` is measure preserving from `ymMeasure … β` to `wilsonLaw g l (β·D) probHaar`; `expectation_eq` (130). On the constructed family: `YMReview.Acceptance.finite_law_on_family` (`R/checks/CombinedAcceptance.lean:13`). Hence $\beta_{\rm submission}=D\,\beta_{\rm lgt}$ (also `R/docs/examples/LatticeAndScale-20261028.lean:41–59`).

**2.5 (ASSESSMENT, A§3–§4, eqs. (2),(3))** With $\langle X,Y\rangle_{\mathfrak g}=-D^{-1}\mathrm{Re}\,\mathrm{Tr}(XY)$ and formal action $\frac1{2g^2}\int\sum_{\mu<\nu}\lVert F_{\mu\nu}\rVert_{\mathfrak g}^2$, "β should be interpreted as $\beta=1/g_0^2$, where $g_0$ is the cutoff coupling".

## 3. The Wilson family: public structure and internal carrier

**3.1 (FORMAL)** `YangMills.WilsonFamily g`, `S/PublicWilson.lean:35–46`:

```lean
structure WilsonFamily (g : GaugeGroup) where
  period : ℕ → ℕ+
  denominator : ℕ → ℕ+
  periodStrict : StrictMono fun p => (period p).val
  denominatorStrict : StrictMono fun N => (denominator N).val
  beta : ℕ → ℕ → ℝ
  haar : Measure g.image
  probability : IsProbabilityMeasure haar
  invariantHaar : haar.IsHaarMeasure
  Token : Type
  insertion (N p : ℕ) : Token → Site (period p * denominator N) →
    Configuration g (period p * denominator N) → ℂ
```

`mesh N` $=1/\texttt{denominator}\,N$ (50); `place N p y` $=\big(\texttt{mesh}\,N\cdot\mathrm{valMinAbs}(y_i)\big)_i\in\mathbb R^4$ (51); `finiteMoment N p labels x` $=\int\prod_i\texttt{insertion}\,N\,p\,(\texttt{labels}\,i)(x_i)\,d\,\texttt{wilsonLaw}\,g\,(\ell_{N,p})\,(\texttt{beta}\,N\,p)\,\texttt{haar}$ (54–57).

**3.2 (FORMAL)** Test functions and the ordered limit, `S/PublicWilson.lean:59–90`. `separated n` $=\{x\in(\mathbb R^4)^n: x\ \text{injective}\}$ (open); `SeparatedTest n` $=C_c^\infty(\texttt{separated}\,n;\mathbb C)$; `suitable p t` $:\iff\mathrm{tsupp}\,t\subseteq\{x:\forall i,a,\ -L_p/2<x_{i,a}<L_p/2\}$;
$$\texttt{smear}\,N\,p\,v\,t=a_N^{4n}\sum_{x\in(\mathrm{Site}\,\ell_{N,p})^n}t\big(\texttt{place}(x_1),\dots,\texttt{place}(x_n)\big)\cdot\texttt{finiteMoment}\,N\,p\,v\,x .$$
`Converges volumeOrder unselected` $:\iff\forall n,\forall v,\forall t$: $\big(\forall^\infty k,\ \texttt{suitable}(\texttt{volumeOrder}\,k)\,t\big)$ and $\exists\,\texttt{row}:\mathbb N\to\mathbb C$ with $\forall p,\ \texttt{suitable}\,p\,t\Rightarrow\lim_{N\to\infty}\texttt{smear}\,N\,p\,v\,t=\texttt{row}\,p$ (full sequence in $N$) and $\lim_{k\to\infty}\texttt{row}(\texttt{volumeOrder}\,k)=\int t(x)\,\texttt{unselected}\,v\,x\,dx$.

**3.3 (FORMAL)** Target and construction statements.
- `YangMills.JointExistence` (`S/ChallengeSpec.lean:186–188`): $\forall g,\ g.\texttt{IsSimple}\Rightarrow\exists C:\texttt{WilsonFamily}\,g,\ \texttt{WilsonRegularity}\,C\wedge\forall p:\mathbb N\to\mathbb N\ \text{strictly increasing},\ \exists q\ \text{strictly increasing},\ \exists T:\texttt{Hierarchy}\,C,\ T.\texttt{Properties}(p\circ q)$.
- `YangMills.constructed` (`S/Construction.lean:15–31`): $\forall g,\ g.\texttt{IsSimple}\Rightarrow\forall b>0,\ \exists C:\texttt{YM.Family}\,g.\texttt{core}$ with `C.path.levels.clock.kernel.penalty = b` $\wedge$ `C.Makes` $\wedge$ `WilsonRegularity (wilsonFamily C)` $\wedge\ \forall p:\texttt{Extraction.Order},\ \exists q,S,F,L,Q,M,X,\ (\dots)$. The family $C$ is chosen after $b$ and before $p$.
- `YangMills.jointExistence` (`S/Solution.lean:4–10`) instantiates `constructed` at $b=1$.
- Internal form `Nonperturbative.Headline.WilsonExistence G hG b` (`S/YM/Nonperturbative/HeadlineSpec.lean:143–155`), proved by `Nonperturbative.existence` (`S/YM/Nonperturbative/Headlines.lean:19`).

**3.4 (FORMAL)** Internal carrier `YM.Family G`, `S/YM/Source/Construction.lean:24–30`:

```lean
structure Family (G : Gauge) where
  path : History G
  params : Hol G
  labels : Frames G
  localSection (d : ℕ) : SectionData (labels.level d)
  ref : ℕ → ℕ
  factory (d N p : ℕ) : TransferData (labels.level d) path N p
```

with `S := path.levels.S`, `side := S.side`, `beta N p := path.β N p N`, `O N p v := (factory d N p).cylinder (localSection d) v` (lines 34–42), and the predicate `Family.Makes` (44–62): `wilson : path.Selected`; `sections d : (localSection d).Sound params`; `stages d : d+3 ≤ J (ref d) ∧ ∀ m ≥ ref d, d+1 ≤ order_m ∧ d ≤ power_m`; `places`: $\forall d,N,p,\ \texttt{ref}\,d\le N\Rightarrow\forall x\in\texttt{stencil}_d,\forall i,\ 20(\lvert x_i\rvert+1)\le\ell_{N,p}$; `priced`; `calibrated d N p : ref d ≤ N → (factory d N p).Based params (localSection d) (ref d)`.

**3.5 (FORMAL)** Bridge `YangMills.wilsonFamily C` (`S/WilsonBridge.lean:20–30`): `period := C.S.period`, `denominator := C.S.denominator`, `beta := C.beta`, `haar := g.core.probHaar`, `Token := C.book.Token`, `insertion N p v x := C.seen v x`. `moment_eq`, `smear_eq`, `fromWilson` (49, 57, 62): `finiteMoment = C.numeric`, `smear = Extraction.Order.smears`, and `(Order.mk .full s).Ordered C S → (wilsonFamily C).Converges s (fun v x => S.read x v)`.

## 4. Schedules $a_N$, $L_p$

**4.1 (FORMAL)** `YM.Schedule`, `S/YM/Lattice/Scale.lean:28–34`: `block : ℕ → ℕ+` with $b_m$ odd and $b_m\ge3$; `period : ℕ → ℕ+` with $4\mid L_p$ and $p\mapsto L_p$ strictly increasing. Derived objects and facts (same file): $D_0=1$, $D_{k+1}=D_kb_k$ (39–41); `den_strict` (60); `side m p` $=L_pD_m$ (67); `radius p` $=L_p/2$ (69); `side_four`: $4\mid\ell_{m,p}$ (76); `a_zero`: $a_0=1$ (101); `a_step`: $a_{m+1}=a_m/b_m$ (103); `shrinks`: $a_m\to0$ (108); `scale_zero`, `scale_succ`: $\sigma_0=0$, $\sigma_{m+1}=\sigma_m+\log b_m$ (122, 124); `divergent`: $\sigma_m\to\infty$ (117); `span_side`: $a_m\,\ell_{m,p}=L_p$ (169); `places_period`: `place x i ∈ (−L_p/2, L_p/2]` (173); `Gentle` $:\iff\log b_m/\sigma_m\to0$ (129); `mesh_inequality`: `Gentle` $\Rightarrow\exists c>0,\forall m,\ c\,a_m^2\le a_{m+1}$ (133).

**4.2 (FORMAL)** Stage calendar `RG.Calendar G` (`S/YM/RG/History.lean:64–73`): `schedule`, `kernel : KernelChoices`, `bar` with $\bar\beta>0$, `stage : ℕ → Stage`, `factor : ℕ → ℕ+`, `theta`, `J` with $J(m)\ge4$. Derived (79–86): $\hat\beta_m=\bar\beta+s_{\mathfrak g}\sigma_m$; `hatCoupling m` $=\hat\beta_m^{-1/2}$; `monitor m` $=\exp\big((\log\log\hat\beta_m)^2\big)$; `coverSize m` $=\lceil(\log\hat\beta_m)^2\rceil$; `threshold m` $=\hat\beta_m^{-1/2}\,\texttt{monitor}\,m$; `allowance m` $=\hat\beta_m^{-11/10}$; `forcedAllowance m` $=\exp(-\texttt{monitor}(m)^{1/5})$; `loopCap m` $=2\,\texttt{monitor}(m)^{\theta(J(m))}$.

**4.3 (FORMAL)** `Calendar.Fits` (`S/YM/RG/History.lean:97–118`), the constraints tying schedule to stages:
`mesh : schedule.Gentle`; `sameFactor m : factor (J (m+1)) = block m`; `monotoneL`: `factor` nondecreasing; `mono`: $J$ nondecreasing; `stepSlow m`: $J(m+1)\le J(m)+1$; `deep`: $J(m)\to\infty$; `deepOrder`, `deepPower`, `deepExp` (104–106): $m\mapsto$ `(params m).order`, `(params m).power`, `(params m).supportExponent` nondecreasing; `delayed m`: $1<\hat\beta_m$; `smallField m`: `threshold m ≤ 1`; `sizeT m p`: $100(\texttt{coverSize}\,m+1)\le\ell_{m,p}$; `fitsPatch m p`: $100((J(m{+}1)+3)\,b_m+1)\le\ell_{m+1,p}$ (unfolding `Patch.radius := (P.J+3)*P.L`, `S/YM/RG/Patch.lean:51`, and `Calendar.op`, `History.lean:88–91`); `thetaRange`, `thetaMono`; `driftSmall m`: $\delta_{m+1}/\log b_m\le J(m+1)^{-2}$; `logCost m`.
`RG.Levels G` (131–134) $=$ (`clock : Calendar G`, `fits`, `blocks : ∀ m p, clock.BlockControl m p`).

**4.4 (DERIVED; `S/YM/Price/Intent.lean`, `S/YM/Price/Waits.lean`, `S/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Pane/Divisors.lean`)** How the schedule is produced.
- Block lengths: `Rolls p` (`Intent.lean:50–53`) is a sequence $L_j\in\mathbb N^+$, nondecreasing, with `Large p j (L j)` (39–48): $L_j$ odd, $L_j\ge3$, $L_j\ge\texttt{floorL}\,j$, and for $j\ge\texttt{first}$: $\delta^{(j)}/\log L_j\le s_{\mathfrak g}/4$ (`kick`), $\delta^{(j)}/\log L_j\le j^{-2}$ (`slow`), $\log(1+\texttt{paths}+\texttt{width}^{-1}+\texttt{columns}+\texttt{relaxation}+\texttt{supportExponent})/\log L_j\le j^{-2}$ (`fits`), where $\delta^{(j)}$ is the drift of stage $j$. Existence: `Rolls.exists_rolls` (79), by taking $L_j$ odd and large (`eventually_large`, 55); uses $s_{\mathfrak g}>0$.
- Plateau allocation: `Program` (`Waits.lean:22–28`): $J:\mathbb N\to\mathbb N$ with $J(0)=J(1)=0$, nondecreasing, $J(i+1)\le J(i)+1$, $J\to\infty$; `Program.exhaust` (41).
- The calendar actually built, `Program.book M Y` (`Waits.lean:89–104`):

```lean
def book (M : ℕ) (Y : Bar W) : Calendar G where
  kernel := p.kernel
  stage := p.profile
  bar := Y.value
  factor := w.L
  theta := T.theta
  J m := p.first+E.J m
  schedule := {
    block i := w.L (p.first+E.J (i+1))
    block_large i := (w.large _).size
    block_odd i := (w.large _).odd
    period i := page (M+i)
    period_strict i j hij := by change 4*_ < (4:ℕ)*_; omega
    period_four i := by simp [page] }
```

  (proof fields `bar_pos`, `adm` omitted from the excerpt) with `page M = 4(M+1)` (`Waits.lean:87`). So, for this witness, $b_i=L_{\texttt{first}+E.J(i+1)}$ (constant on plateaus of $J$, nondecreasing in $i$), $L_p=4(M+p+1)$, $\bar\beta=Y.\texttt{value}$.
  Scope (pointer check): `Program.book` occurs only in the statement of `extent_scale` (`Waits.lean:110`, about `schedule.scale`) and inside the proofs of the existential lemmas `Wait.ready` (`Waits.lean:153`) and `Wait.engine` (`Divisors.lean:42`); the statement of `Wait.engine` exports `Paid B a ∧ AsDivisors a.S` only, and the headline run is `(constructionRun hG hb).choose` (`S/YM/Independent/ConstructionRun.lean:30–31`). No statement containing $L_p=4(M+p+1)$ was found (`rg` for `page`/`book` over `S/`). Formal for the levels $a$ of the headline family: $4\mid L_p$, $p\mapsto L_p$ strictly increasing (`Schedule.period_four`, `period_strict`); `Paid.periods : B.minLength ≤ L_i`; `Paid.bar : a.clock.bar = Y.value`; `Paid.lengths` with `Fits.sameFactor`: $b_m=$ `w.L (a.clock.J (m+1))` (as used in `Drifting.pay`, `S/YM/Shoot/Reach.lean:78`); `Fits.monotoneL`, `Fits.mono`: $b_m$ nondecreasing; `Fits.mesh`.
- `Wait.engine` (`Divisors.lean:26`): $\forall B:\texttt{Wait}\,Y$, `G.Simple` $\Rightarrow\exists a:\texttt{Levels}\,G,\ \texttt{Paid}\,B\,a\wedge\texttt{AsDivisors}\,a.S$; its proof takes `A := E.book M Y` with `M := B.minLength + sup_{i≤n} Y.bill p.first (s i)` (`Divisors.lean:41–42`), and derives `Fits` there (`Divisors.lean:83–108`: `driftSmall` from `Large.slow`, `logCost` from `Large.fits`, `deep` from `Program.forever`, `mesh` from `Bar.enters`, `delayed`/`smallField` from `Bar.good`/`Bar.threshold`; the same derivation appears in `Wait.ready`, `Waits.lean:194–219`). `AsDivisors S` $:\iff\forall c\in\mathbb N^+,\forall z,\exists p\ge z,\ c\mid L_p$ (`Divisors.lean:21`).
- `Paid B a` (`Intent.lean:145–162`) records `a.clock.kernel = p.kernel`, `a.clock.bar = Y.value`, `a.clock.stage = p.profile`, `a.clock.factor = w.L`, period lower bound `B.minLength ≤ L_i`, volume and window requirements.
- `Bar W` (`Intent.lean:123–127`): `value` with $1<\texttt{value}$, `W.betaEntry p.first ≤ value`, and $\forall x\ge\texttt{value},\ x^{-1/2}\exp((\log\log x)^2)\le1$; `Bar.exists_above` (`S/YM/Price/Length.lean:19`): values above any prescribed bound exist.
- Headline route (proof bodies read): `Nonperturbative.existence` → `Independent.constructionRun` (`S/YM/Independent/ConstructionRun.lean:14`) → `selectRunWithTreasuryPeriod_preselected_quote_orders_postnumeric(_of_prediction)` (`S/YM/Integration/NativePreselectedPostnumericPeriodRun.lean:99, 49`) → `allFactorWithTreasuryPeriod_preselected_quote_orders_postnumeric_of_prediction` (`S/YM/Integration/NativePreselectedPostnumericPeriodClock.lean:44`), where the levels are obtained by `Wait.engine Y hG` (line 153) and the kernel by `YM.Axial.viable G β h` (line 66).

**4.5 (ASSESSMENT, A-App.A, entries `WilsonFamily.period`, `.denominator`)** "$L_p=4(M+p+1)$, where $M\in\mathbb N$ is fixed sufficiently large"; "$D_N=\prod_{k<N}b_k$, where $b_N\ge3$ is odd and $b_{N+1}\ge b_N$. It also ensures $\log b_N/\log D_N\to0$"; A§4.3: "there is no universality result for the types of sequences of spacings $a_N\to0$".

**4.6 (FORMAL, review)** `YMReview.CommonScale.reference_spacing`: $a_0=1$; `physical_side`: $a_N\ell_{N,p}=L_p$ (`R/checks/CommonScaleAudit.lean:14, 16`).

## 5. The couplings $\beta_{N,p}$

**5.1 (FORMAL)** Represented histories, `S/YM/RG/History.lean`. `Rep G n` (165–171): `path`, `clip`, `activities`, `p : BudgetPoint`, `beta : ℝ`, `v : ℝ`; `Rep.exponent U = v·|Site n| − path.inChannels clip p beta U − activities.additive p U` (176); `Rep.eval U = exp(exponent U) · activities.gas p U` (179), a real function on `Config G n`. `History G` (204–206): `levels : Levels G`, `rep (N p m) : Rep G (levels.S.side m p)`.

**5.2 (FORMAL)** `History.Conv`, `Transfer`, `Running`, `Selected` (`S/YM/RG/History.lean:213–240`):

```lean
def Transfer (N p m : ℕ) :=
  let C := A.levels.clock
  (A.rep N p m).eval = (C.op m p).push (A.β N p (m+1)) (A.rep N p (m+1)).eval ∧
  |A.β N p (m+1) - A.β N p m - G.slopeConstant*Real.log (A.S.block m).val| ≤
    (C.params (m+1)).drift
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

`Conv N p m` contains `band : β N p m ∈ [ĥβ_m/2, 2ĥβ_m]` (218) and `good : (rep N p m).Lawful …` (216). In words, for every $(N,p)$:
$$\rho_{N,p,N}=e^{-\beta_{N,p}(N)\,\mathcal E},\quad v_{N,p,N}=0;\qquad \rho_{N,p,m}=\mathsf P_{m,p}\big[\beta_{N,p}(m{+}1)\big]\rho_{N,p,m+1}\ (m<N);\qquad\beta_{N,p}(0)=\bar\beta ,$$
with $\rho_{N,p,m}=$ `(rep N p m).eval` and $\mathsf P_{m,p}[\beta]=$ `(clock.op m p).push β` (§6).

**5.3 (FORMAL)** `History.partition_eq` (`History.lean:242`): `Selected` $\Rightarrow\forall m\le N,\ \int\rho_{N,p,m}\,d\,\texttt{prior}_{\ell_{m,p}}=Z(\ell_{N,p},\beta_{N,p}(N))$.

**5.4 (FORMAL)** Shooting interface, `S/YM/Shoot/Criteria.lean`: `Curve P T X` (51–57: $x\mapsto(T x).\texttt{beta}$ and $x\mapsto(Tx).v$ continuous on $X$, fixed address sets, activity continuity in the `deviation` sense); `band a m` $=[\hat\beta_m/2,2\hat\beta_m]$ (63); `Recipe a` (67); `Lives` (74); `Recipe.Relays N m p u v` (88–91): `link : u.eval = (op m p).push v.beta v.eval`, `drift : |v.beta − u.beta − s_g log b_m| ≤ δ_{m+1}`, `continues`; `Recipe.Starter N p u` (93–96): `u.v = 0`, `u.eval = bare u.beta`, `inits`; `Recipe.Issues N p` (99–106):
- `initial`: $\exists F:\mathbb R\to\texttt{Rep}$, `Curve (budget N) F (band N)` $\wedge\ \forall\beta\in\texttt{band}\,N$: `(F β).beta = β` $\wedge$ `Lives R N N p (F β)` $\wedge$ `Starter N p (F β)`;
- `advances`: $\forall m<N,\ \forall l\le u,\ \forall Q$, `Curve (budget (m+1)) Q [l,u]` $\Rightarrow\big(\forall x\in[l,u],\ \texttt{Lives}\,R\,N\,(m{+}1)\,p\,(Qx)\wedge(Qx).\texttt{beta}\in\texttt{band}(m{+}1)\big)\Rightarrow\exists T$, `Curve (budget m) T [l,u]` $\wedge\ \forall x\in[l,u]$, `Lives R N m p (T x)` $\wedge$ `Relays N m p (T x) (Q x)`.

`Competes R p N m t` (`S/YM/Shoot/Reach.lean:95–98`): `prices`, `fromTop : Starter N p (t N)`, `persists`. `Drifting a` $:\iff\forall i,\ \delta_{i+1}/\log b_i\le s_{\mathfrak g}/4$ (`Reach.lean:70`); `Drifting.pay : Paid B a → Drifting a` (73) from `Large.kick`.

**5.5 (FORMAL)** `FullVolume.Arc R p N m` (`S/YM/FullVolume/Arc.lean:58–67`), with `low a m` $=\tfrac34\bar\beta+\tfrac58s_{\mathfrak g}\sigma_m$, `high a m` $=\tfrac54\bar\beta+\tfrac32s_{\mathfrak g}\sigma_m$ (21–22):

```lean
structure Arc (p N m) where
  left : ℝ
  right : ℝ
  replay : ℝ → Trail a p
  nonempty : left ≤ right
  trials : ∀ x∈Icc left right, Competes R p N m (replay x)
  top : ∀ x∈Icc left right,(replay x N).beta=x
  priced i : m ≤ i → i ≤ N → Curve (a.budget i) (fun x => replay x i) (Icc left right)
  lower : (replay left m).beta=low a m
  upper : (replay right m).beta=high a m
```

- `Arc.bought` (95): `R.Issues N p` $\Rightarrow$ `G.Simple` $\Rightarrow$ `Drifting a` $\Rightarrow\forall m\le N$, `Nonempty (Arc R p N m)`.
- `Arc.covers` (71): for `Y : Arc R p N 0`, `nearby a` $=[\texttt{low}\,a\,0,\texttt{high}\,a\,0]=[\tfrac34\bar\beta,\tfrac54\bar\beta]\subseteq\{(Y.\texttt{replay}\,x\,0).\texttt{beta}:x\in[\texttt{left},\texttt{right}]\}$.
- `centers` (25): $\bar\beta\in\mathrm{int}(\texttt{nearby}\,a)$.
- `deep_margin` (40): `Drifting a`, `Competes R p N 0 t`, `(t 0).beta ∈ nearby a` $\Rightarrow\forall m\le N,\ \tfrac34\hat\beta_m\le(t\,m).\texttt{beta}\le\tfrac54\hat\beta_m$.

**5.6 (DERIVED; proof bodies of `Arc.bought`, `Arc.covers` in `Arc.lean:71–128`, `narrow` in `Reach.lean:18–49`)** Lemma structure of the shooting. Downward induction on $m$ from $N$ (`Nat.decreasingInduction`): at $m=N$ restrict `Issues.initial` to $[\texttt{low}\,N,\texttt{high}\,N]\subseteq\texttt{band}\,N$ (`fits`, `Arc.lean:31`); step $m{+}1\to m$: apply `Issues.advances` on the current interval, then `crosses` (`Arc.lean:75`: `G.Simple`, `Drifting a` and `Relays N i p u v` give $v.\beta=\texttt{low}(i{+}1)\Rightarrow u.\beta<\texttt{low}\,i$ and $v.\beta=\texttt{high}(i{+}1)\Rightarrow\texttt{high}\,i<u.\beta$), then `narrow` (intermediate value theorem on a compact interval: a subinterval $[z,w]$ with $f(z)=d$, $f(w)=u$, $f([z,w])\subseteq[d,u]$). `covers` is `intermediate_value_Icc` applied to $x\mapsto(\texttt{replay}\,x\,0).\texttt{beta}$. The parameter $x$ is the bare coupling (`Arc.top`).

**5.7 (DERIVED; `S/YM/FullVolume/Stage/Rods.lean:26–47`, `S/YM/Integration/RG05Preconstruction/PeriodConstruction.lean:30–46`)** Definition of $\beta_{N,p}$ on the headline route. `FullVolume.rodB`: for each $(p,N)$ take an `Arc … p N 0` (`Arc.bought` with `Issues` from `Lyrics.supplier`, `S/YM/FullVolume/C/Songbook.lean:76`), choose $k_{p,N}\in[\texttt{left},\texttt{right}]$ with `(replay k 0).beta = bar` (`covers` + `centers`; `choose`, line 31), put `history N p := replay k_{p,N}`; then `Selected` is assembled (lines 39–45) with `reaches := hz` and `running := trajectory U … hP`. `engageWithCustodyFactor` takes this `Bolt` (line 40) and builds the `Run`; `Run.family.path = Issue.trail T = ⟨A.B.a, T.history⟩` (`S/YM/FullVolume/Cross.lean:53`, `S/YM/Extra/SOURCE_HISTORIES/Issue.lean:102`, `S/YM/Shoot/Race.lean:56`). Consequently
$$\beta_{N,p}=\beta_{N,p}(N)=k_{p,N},\qquad \beta_{N,p}(0)=\bar\beta,$$
i.e. $\beta_{N,p}$ is a bare coupling for which the level-0 coefficient of the represented RG trajectory equals $\bar\beta$; it is selected by the intermediate value theorem (with `Classical.choose`), not by an explicit backward recursion. Bounds: $\beta_{N,p}(m)\in[\tfrac12\hat\beta_m,2\hat\beta_m]$ for $m\le N$ (`Selected.represents`, `Conv.band`); the hypotheses of `deep_margin` (5.5) hold for `history N p` (`Bolt.sticks`, `S/YM/Org/Input.lean:57–62`; `Drifting.pay A.B.valid` with `Directed.valid : Paid I a`, `S/YM/PCalc/Band.lean:29`; `centers`), which gives $\tfrac34\hat\beta_m\le\beta_{N,p}(m)\le\tfrac54\hat\beta_m$. Since `rodB` and `engageWithCustodyFactor` are existential and the headline run is `(constructionRun hG hb).choose`, the formal carrier of $k_{p,N}$ for the headline family is the `Run` field `tuning : FullVolume.Chosen kit T` (`S/YM/FullVolume/Cross.lean:41`; `Chosen`, `S/YM/FullVolume/Rods.lean:53–58`): `arc p N : Arc (still X) p N 0`, `beta p N ∈ Icc (arc p N).left (arc p N).right`, `central : (arc p N).replay (beta p N) = T.history N p`; with `Arc.top` this gives $\beta_{N,p}(N)=$ `tuning.beta p N`. The header of `Arc.lean` (lines 8–10) states that the construction is about forward curves only and "Doesn't say the *inverse* is a function". The alternative assemblers `RG.Shoot.Recipe.races` (`Race.lean:67`, used) / `successful` (`Reach.lean:156`, used; shoots with `floorBeta`/`ceilBeta`, `Reach.lean:57–58`) and `Extension.UV.all_nearby` (`S/YM/Extension/UV/Shoot.lean:132`, outside; target $b$ with $\lvert b-\bar\beta\rvert\le\min(\bar\beta/2,\ s_{\mathfrak g}\log b_0/4)$) have the same structure.

**5.8 (FORMAL, review)** `YMReview.CommonScale.reference_coupling`, `positive_common_reference`, `shared_kinetic_paths` (`R/checks/CommonScaleAudit.lean:23, 31, 36`): under `C.Makes`, $\forall N,p,\ \beta_{N,p}(0)=\bar\beta>0$, and `(rep N p m).path = (rep N q m).path` for $m\le N$. `calibrated_reset` (67): from `Spec.Final`, $\exists\alpha:\mathbb N\to\mathbb N\to\mathbb R,\ \forall N,m,p,\ m<N\Rightarrow\lvert\beta_{N,p}(m)-\beta_{N,p}(m{+}1)-\alpha(N,m)\rvert\le1$ ($\alpha$ independent of $p$).

**5.9 (ASSESSMENT, A-App.A `WilsonFamily.beta`; A§11 item 2)** "For each cutoff $N$ and volume $p$, the construction chooses the bare coupling $\beta_{N,p}$ so that, after $N$ RG steps, the resulting coupling equals a fixed reference value $\bar\beta$."

## 6. The blocking kernel and the penalty $\kappa$

**6.1 (FORMAL)** `RG.KernelChoices` (`S/YM/RG/Patch.lean:37–45`): reals `penalty`, `frame_cut`, `predictor_cut`, `axial_factor`, all $>0$. `Axial.viable` (`S/YM/Branch/Pick.lean:137`): $\forall G,\forall\kappa>0,\ \exists C:\texttt{KernelChoices},\ C.\texttt{penalty}=\kappa\wedge\forall P:\texttt{Patch},\ P.\texttt{Branches}\,C\,G$ (witness $\langle\kappa,\delta,\varepsilon,16\rangle$ with $\delta,\varepsilon$ from `RG.frame_unique`, `RG.predictor_unique`, `S/YM/Branch/Uniform.lean:18, 58`).

**6.2 (FORMAL)** One step fine $f\to$ coarse $c$, `S/YM/RG/Block.lean`. `StepData c f` (22–25): `patch`, `kernel`, `sizes : f = c · patch.L`. With `prediction U t : Config G c` (44), `likelihood U t ≥ 0` (`likelihood_pos` 114, no hypothesis) and, under `S.patch.Branches S.kernel G`, $\sum_t\texttt{likelihood}\,U\,t=1$ (`chosen` 123):

```lean
def penaltyWeight (β : ℝ) (v : G.El) := Real.exp (-β * S.kernel.penalty * G.price v)
def penaltyZ (β : ℝ) (G : Gauge) := ∫ v : G.El, S.penaltyWeight β v ∂G.probHaar
def noise (β : ℝ) (Q V : Config G c) :=
  ∏ b, (S.penaltyZ β G)⁻¹ * S.penaltyWeight β (V b * (Q b)⁻¹)
def density (β : ℝ) (U : Config G f) (V : Config G c) :=
  ∑ t, S.likelihood U t * S.noise β (S.prediction U t) V
def push {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (β : ℝ) (F : Config G f → X) (V : Config G c) :=
  ∫ U : Config G f, S.density β U V • F U ∂(prior G f)
```

$$K_\beta(U,V)=\sum_t\texttt{likelihood}(U,t)\prod_{b}\frac{\exp\!\big(-\beta\,\kappa\,s(V_b\,Q_b(U,t)^{-1})\big)}{\int_{\mathsf G}\exp(-\beta\kappa\,s(v))\,dh(v)},\qquad(\mathsf P[\beta]F)(V)=\int K_\beta(U,V)\,F(U)\prod_e dh(U_e).$$
`IsKernel β G` (158–163): $K_\beta\ge0$, jointly measurable, bounded above ($\exists C,\forall U,V,\ K_\beta(U,V)\le C$), $K_\beta(U,\cdot)$ `prior`-integrable and $\int K_\beta(U,V)\,d\,\texttt{prior}(V)=1$ for every $U$; `isKernel` (203): `S.patch.Branches S.kernel G` $\Rightarrow\forall\beta\in\mathbb R$, `S.IsKernel β G`; `push_integral` (`S/YM/RG/Push.lean:37`): `S.IsKernel β G` $\Rightarrow\int\mathsf P[\beta]F\,d\,\texttt{prior}_c=\int F\,d\,\texttt{prior}_f$ for `prior`-integrable $F$ with values in a complete normed space.

**6.3 (FORMAL)** `Calendar.op m p : StepData (side m p) (side (m+1) p)` with `kernel := S.kernel`, `patch.L = block m`, `patch.J = J (m+1)` (`S/YM/RG/History.lean:88–91`); `Calendar.BlockControl m p` (120–128): `branches`, hypercubic covariance `symmetric`, gauge covariance `gauge` of `density`; `Levels.transition_mass` (158).

**6.4 (DERIVED; 6.1–6.3, 3.3, `S/YM/Integration/NativePreselectedPostnumericPeriodClock.lean:66,175`)** Role of the penalty in the theorem. $\kappa$ is the coefficient, in units of the running $\beta$ of the fine level, of the single-link weight $\exp(-\beta\kappa\,s(V_bQ_b^{-1}))$ coupling each coarse link $V_b$ to its predicted block value $Q_b$. `constructed`/`WilsonExistence` quantify $\forall b>0$ and return a family whose calendar has `kernel.penalty = b`; the equality is obtained from `Paid.kernel` and `Axial.viable` (`…PeriodClock.lean:175`: `(congr_arg KernelChoices.penalty (B.valid.kernel.trans hX)).trans hb`). The other three kernel constants are produced inside `viable`; $\bar\beta$, the block lengths, $M$ and the stages are chosen by the construction after $\kappa$. The public `JointExistence` does not mention $\kappa$; `Solution.lean` uses $\kappa=1$; the review statement `CombinedAcceptance g hg b` (`R/checks/AcceptanceSpec.lean:172–176`) keeps the parameter.

## 7. The running statement

**7.1 (FORMAL)** `YangMills.WilsonRegularity.running`, `S/ChallengeSpec.lean:13–14`:

```lean
  running : ∃ slope : ℝ, 0 < slope ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, ∀ p, |C.beta N p / Real.log (C.mesh N)⁻¹ - slope| < ε
```

$$\exists b_*>0\ \ \forall\varepsilon>0\ \ \exists N_0\ \ \forall N\ge N_0\ \ \forall p:\qquad\Big\lvert\frac{\beta_{N,p}}{\log(1/a_N)}-b_*\Big\rvert<\varepsilon .$$

**7.2 (FORMAL)** `YangMills.regular (C : Family g.core) (hg : g.IsSimple) (h : C.Makes) : WilsonRegularity (wilsonFamily C)` (`S/HierarchyBridge.lean:16–25`); witness $b_*=2b_0=s_{\mathfrak g}=11C_{\mathfrak g}/(24\pi^2)$ (line 18; `b0_normalizes : 2*b0 G = G.slopeConstant`, `S/YM/Pert/Asymptotics/RawAxis.lean:14`); positivity from `Gauge.casimir_pos`.

**7.3 (FORMAL)** `Pert.Asymptotics.zeroUp_bound` (`RawAxis.lean:15–16`): `C.Makes`, $\varepsilon>0\Rightarrow\forall^\infty m,\ \forall N,p,\ m\le N\Rightarrow\lvert\beta_{N,p}(m)/\sigma_m-2b_0\rvert<\varepsilon$. (7.2 is the case $m=N$.)

**7.4 (FORMAL)** `RG.Shoot.trajectory` (`S/YM/Shoot/Race.lean:23–24`): for `H : History G`,
$$\big(\forall N,p,\ \beta_{N,p}(0)=\bar\beta\big)\ \Rightarrow\ \big(\forall N,p,j,\ j<N\Rightarrow H.\texttt{Transfer}\,N\,p\,j\big)\ \Rightarrow\ H.\texttt{Running}.$$

**7.5 (DERIVED; proof bodies `HierarchyBridge.lean:16–25`, `RawAxis.lean:15–30`, `Race.lean:23–53`, `S/YM/PCalc/Band.lean:57–63`, `S/YM/FullVolume/Stage/Rods.lean:34–45`)** Lemma chain for 7.1.
1. `regular`: `filter_upwards [zeroUp_bound C h hε] with N hN; exact fun p => hN N p le_rfl`, using `Family.beta N p = path.β N p N` and `log (mesh N)⁻¹ = S.scale N` definitionally.
2. `zeroUp_bound`: from `hc.wilson.running (ε/4)` (field `Selected.running`, i.e. $\lvert\beta_{N,p}(m)-\bar\beta-s_{\mathfrak g}\sigma_m\rvert\le\tfrac\varepsilon4\sigma_m$ for $m\le N$, $m$ large) and `Schedule.divergent` ($\sigma_m\ge4(\lvert\bar\beta\rvert+1)/\varepsilon$ eventually): $\lvert\beta-s_{\mathfrak g}\sigma_m\rvert<\varepsilon\sigma_m$, divide by $\sigma_m>0$.
3. `Selected.running` is produced by `trajectory` (in `rodB`, `Rods.lean:45`; also in `Recipe.races`, `Race.lean:82`).
4. `trajectory`: (a) by induction on $i\le N$ with `scale_succ`, $\lvert\beta_{N,p}(i)-\hat\beta_i\rvert\le\texttt{βCost}(i):=\sum_{k=1}^{i}\delta_k$, using $\beta_{N,p}(0)=\bar\beta=\hat\beta_0$ and the second clause of `Transfer`; (b) `Fits.deep` gives $J(m{+}1)^{-2}\to0$, so $\exists j,\forall m\ge j,\ J(m{+}1)^{-2}\le\varepsilon/2$; (c) `Fits.driftSmall` gives $\delta_{i+1}\le\tfrac\varepsilon2\log b_i$ for $i\ge j$, hence $\texttt{βCost}(i)\le\texttt{βCost}(j)+\tfrac\varepsilon2(\sigma_i-\sigma_j)$; (d) `Schedule.divergent` gives $\texttt{βCost}(j)\le\tfrac\varepsilon2\sigma_i$ eventually. The bounds $\delta_k$, $J$, $\sigma$ depend on the level only, which gives uniformity in $(N,p)$.
5. Second clause of `Transfer` (= `Relays.drift`): `Directed.links` (`Band.lean:57–63`) combines `Directed.Move.δ : |u.beta − v.beta − B.kin.alpha N m| ≤ 1` (`Band.lean:55`) with `Kin.Planned.kinetic : m < N → |M.alpha N m + G.slopeConstant * log (block m)| + 1 ≤ (params (m+1)).drift` (`S/YM/PCalc/Loop.lean:110`).
6. `Fits.driftSmall` and `Fits.deep` come from the schedule (4.4: `Large.slow`, `Program.forever`).

**7.6 (FORMAL)** `Pert.Asymptotics.comparison` (headline; `RawAxis.lean:36`): under `C.Makes`, `G.Simple`, for sequences $N_i,k_i$ with $i\le N_i$ eventually, $\beta_{N_i,k_i}(i)^{-1/2}\sqrt{\log(1/a_i)}\to(2b_0)^{-1/2}$.

**7.7 (ASSESSMENT, A§4.3 Thm 4.1 eq. (7); A-App.A `WilsonRegularity.running`; A§7.4)** $\lim_{N\to\infty}\sup_p\big\lvert\beta_{N,p}/\log(a_N^{-1})-11C_{\mathfrak g}/(24\pi^2)\big\rvert=0$; "The construction uses $b_*=2b_0=11C_{\mathfrak g}/(24\pi^2)$, where $C_{\mathfrak g}$ is the adjoint Casimir constant".

## 8. Local lattice insertions

**8.1 (FORMAL)** Labels. `Labels.Taylor G j` (`S/YM/Labels/Jet.lean:19–39`): radial-gauge Taylor coefficients of a $\mathfrak g$-valued potential (`Raw G j := Axis → Tensor.T E4 G.Color (j+1)`, symmetric, $\sum_iz_iA_i(z,\dots,z)=0$); `Key G`, `Pol G := MvPolynomial (Key G) ℂ`, `generation k = k.1+2`, `bidegree k = (k.1+2, 1)` (`S/YM/Labels/Polynomial.lean:27–53`); `limited G d` (weight $\le d$), `invariantSpace G` (invariant under the adjoint action on all jets), `localFields G d = limited G d ⊓ invariantSpace G`, `Label G d` (60, 103, 109, 112; finite-dimensional, 114). `Labels.Frame G d` (`S/YM/Labels/Basis.lean:50–57`): a basis of `Label G d` indexed by `Fin (extra+1)`, first element the unit, each element real and of pure bidegree `grades i` $=(w_i,f_i)$ with $w_i\le d$; `Frames G` (102), `Labels.frames G` (107). `Frame.Coeff := Fin (extra+1) → ℂ`, `coords`, `e0`, `scaled t x j = t^{f_j} x_j`, `core`, `coeffSize` (`S/YM/Labels/Reference.lean:18, 20, 28, 58, 123, 128`).

**8.2 (FORMAL)** Tokens. `Register G` (`S/YM/Euclid/Register.lean:17–20`): `grid : Frames G`, `space d > 0`; `Register.Ref d := (grid.level d).Coeff`; `Register.Token := (d : ℕ) × L.Ref d` (88); `Register.scalar d = space(d)^d • e0` (28). `Family.book := ⟨C.labels, fun d => C.S.a (C.ref d), _⟩` (`S/YM/Extraction/LatticeFamily.lean:20`). So `(wilsonFamily C).Token` $=\{(d,c):d\in\mathbb N,\ c\in\mathbb C^{\dim\texttt{Label}\,G\,d}\}$.

**8.3 (FORMAL)** Local sections, `S/YM/Source/Local.lean`. `UsedEdges S` $=\{(y,\mu):y\in S,\ y+e_\mu\in S\}$ for a finite $S\subset\mathbb Z^4$; `Index G S = UsedEdges S × Fin D × Fin D × Bool`; `entry U k` = the matrix entry `G.mat (U k.1) k.2.1 k.2.2.1` or its conjugate; `Formula G S := MvPolynomial (Index G S) ℂ` (92–99).

```lean
structure SectionData (F : Frame G d) where
  stencil : Finset Cover
  evalC : F.Coeff →ₗ[ℂ] Formula G stencil
```

`evaluate c U = aeval (entry U) (evalC c)` (110); `places c o U = evaluate c (expandAt o U)` with `expandAt o U (y,μ) = U (wrap y + o, μ)` (112; `S/YM/Lattice/Path.lean:224`); `footprint o = stencil.image (wrap n · + o)` (114); `placed_local : LocalOn (footprint o) (places c o)` (128); `eval_linear` (132). `SectionData.Sound H` (140–147): $0\in$ `stencil`; `stencil` stable under signed permutations; `gaugeInvariant c : GaugeInvariant (evaluate c)`; `unit : evaluate e0 = 1`; `Hpart`; `ordinary_real`; `projects c : Projects H (coords.symm c) (evaluate c)`. `Projects` (85–89): for every jet $J$, $h\mapsto F(\texttt{links}\,d\,J\,h)$ and $h\mapsto\texttt{read}(\texttt{scaleJet}\,J\,h)\,p$ are $C^d$ at $0$ with equal derivatives of orders $\le d$ at $h=0$, where `links d J h` are the parallel transports along positive links of the polynomial potential $h\cdot\texttt{potential}_d(J)(h\,\cdot)$ (`Hol`, 55–62) and `scaleJet J t i = t^{i+2} J_i` (82). Construction choices: `Next.Foundations.hol`, `localSection`, `sound` (`S/YM/Next/FOUNDATIONS/Primary.lean:92, 101, 103`).

**8.4 (FORMAL)** The insertion. `Source.initial` and `TransferData.cylinder` (`S/YM/Source/Insertion.lean:77–79, 87`), `Family.O` (`Construction.lean:42`), `Family.seen t y := C.O N p t.2 y` (`LatticeFamily.lean:26`):

```lean
def initial (C : SectionData F) (H : RG.History G) (N p : ℕ) (v : F.Coeff)
    (o : Site (H.S.side N p)) : Config G (H.S.side N p) → ℂ :=
  ((H.S.a N : ℂ)^d)⁻¹ • C.places (F.scaled (H.levels.clock.threshold N)⁻¹ v) o
def cylinder (C : SectionData F) (v : F.Coeff) := initial C H N p (T.terminal.symm v)
```

`YMReview.Chain.actual_insertion_formula` (`R/docs/examples/OctoberChain.lean:92–95`, proved by `rfl`; `bareCoefficients` at line 78):
$$I_{N,p}\big((d,v),x;U\big)=\texttt{C.O N p v x U}=a_N^{-d}\cdot\texttt{places}\Big(\texttt{scaled}(\theta_N^{-1})\big(T_{N,p,d}^{-1}v\big)\Big)(x;U),$$
$\theta_N=$ `clock.threshold N` $=\hat\beta_N^{-1/2}\exp((\log\log\hat\beta_N)^2)$, $T_{N,p,d}=$ `(C.factory d N p).terminal : Coeff ≃ₗ[ℂ] Coeff`.

**8.5 (FORMAL)** Regularity clauses, `S/ChallengeSpec.lean:15–22`, and their proofs in `regular` (`S/HierarchyBridge.lean:17, 24–25`):
- `continuous (N p v x) : Continuous (C.insertion N p v x)` ← `Family.continuousO` (`Construction.lean:114`).
- `invariant`: $\forall N,p,v,x,\ \forall t:\mathrm{Site}\to\mathsf G,\ \forall U$: `insertion (fun e => t e.1 * U e * (t (e.1 + e_{e.2}))⁻¹) = insertion U` ← `Family.invariant` (`Construction.lean:104`; needs `C.Makes`, via `Sound.gaugeInvariant`).
- `localSupport`:

```lean
  localSupport (v : C.Token) : ∃ stencil : Finset (Axis → ℤ), ∀ N p (x : Site (C.period p * C.denominator N)),
    let sites := stencil.image fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x
    ∀ U V, (∀ e, e.1 ∈ sites → e.1 + Pi.single e.2 1 ∈ sites → U e = V e) →
      C.insertion N p v x U = C.insertion N p v x V
```

  witness `(C.localSection v.1).stencil` (depends on the degree $d=v.1$ only, not on $N,p,x$) ← `Family.localO` (`Construction.lean:109`).

**8.6 (FORMAL)** Further identities of the insertions (`S/YM/Source/Construction.lean`): `translation` (71): `C.O N p v o (translate b U) = C.O N p v (o+b) U`; `reality` (74), `rotated` (88) under `Makes` and `ref d ≤ N`; `constant` (100): `ref d ≤ N → C.O N p (C.refUnit d) o = 1`, `refUnit d = a_{ref d}^d • e0`; `linearO` (117): $v\mapsto$ `C.O N p v o` is $\mathbb C$-linear. `Family.numeric`, `num` (`LatticeFamily.lean:68, 71`): `numeric N p v r = ∫ ∏ i, seen (v i) (r i) U ∂law G _ (C.beta N p)`.

## 9. The renormalization coefficients $c_j(N,p;v)$

**9.1 (FORMAL)** `Source.Coefficient F n` (`S/YM/Source/Insertion.lean:26–30`): `x : F.Coeff`, `support`, `regular`, `forced`; `Coefficient.density o C R U` (48–50) $=$ `R.eval U * exponentialEntry … + exp(R.exponent U) * ∑' b, marked R b U`. `TransferData F H N p` (73–75): `entries : ∀ m, F.Coeff → Coefficient F (H.S.side m p)`, `terminal : F.Coeff ≃ₗ[ℂ] F.Coeff`.

**9.2 (FORMAL)** `TransferData.Based A C r` (`Insertion.lean:89–114`), selected fields (for $T$ at $(N,p)$, reference level $r\le N$):
- `bare_coord v : (T.entries N v).x = v`; `bare_germ v : (T.entries N v).regular = 0`;
- `encode v U : (T.entries N v).density 0 C (H.rep N p N) U = a_N^d * (H.rep N p N).eval U * initial C H N p v 0 U`;
- `unnormalized m : r ≤ m → m < N → ∀ v, (T.entries m v).density 0 C (H.rep N p m) = (b_m : ℂ)^d • (op m p).push (H.β N p (m+1)) ((T.entries (m+1) v).density 0 C (H.rep N p (m+1)))`;
- `reads v : (T.entries r v).x = T.terminal v`;
- `back`, `front`: $\texttt{coeffSize}(x_{m+1}(v))\le\texttt{columns}_{m+1}\,\texttt{coeffSize}(x_m(v))$ and $\texttt{coeffSize}(x_m(v))\le\texttt{columns}_{m+1}\,b_m^{\,d}\,\texttt{coeffSize}(x_{m+1}(v))$ for $r\le m<N$;
- `linear`, `unit_coord`, `realForm`, `orients`, `format`, `cap`.

**9.3 (FORMAL)** `Family.normalized` (`Construction.lean:65–68`): `C.Makes`, `C.ref d ≤ N` $\Rightarrow$ `((C.factory d N p).entries (C.ref d) ((C.factory d N p).terminal.symm v)).x = v`. Review: `CommonScale.reference_insertion`, `same_insertion_readout` (`R/checks/CommonScaleAudit.lean:52, 57`).

**9.4 (FORMAL)** `TransferData.integral_marked` (`S/YM/Source/Preservation.lean:100–104`): `H.Selected`, `T.Based A C r`, $r\le m\le N\Rightarrow$
$$\int\big(T.\texttt{entries}\,m\,(T^{-1}v)\big).\texttt{density}\ d\,\texttt{prior}_{\ell_{m,p}}=a_m^{\,d}\,Z(\ell_{N,p},\beta_{N,p})\ \mathbb E_{\mu_{N,p}}\big[I_{N,p}((d,v),0;\cdot)\big].$$

**9.5 (DERIVED; 8.3, 8.4, `eval_linear`, `Frame.scaled_apply` at `Reference.lean:63`)** Explicit form. Let $e_1,\dots,e_k$ be the standard basis of `Coeff` at degree $d$, $P_{d,j}(x;U):=\texttt{places}\,e_j\,x\,U$ (a polynomial in the matrix entries and conjugates of the links with both endpoints in $x+\texttt{stencil}_d$), $f_j=(\texttt{grades}\,j).2$. Then
$$I_{N,p}\big((d,v),x;U\big)=\sum_{j=1}^{k}c_j(N,p;v)\,P_{d,j}(x;U),\qquad c_j(N,p;v)=a_N^{-d}\,\theta_N^{-f_j}\,\big(T_{N,p,d}^{-1}v\big)_j ,$$
linear in $v$. For $N\ge r(d)=$ `C.ref d` and under `Makes`, $T_{N,p,d}$ is the map $v\mapsto x_{r(d)}(v)$: bare coefficient vector at level $N$ $\mapsto$ leading coefficient at level $r(d)$ of the inserted density transported by the recursion `unnormalized` (9.2). No hypothesis in `Makes` constrains `factory d N p` when $N<r(d)$.

**9.6 (DERIVED; `S/YM/Integration/RG05Preconstruction/PeriodConstruction.lean:45`, `S/YM/FullVolume/Gables/Pillar.lean:43`)** On the headline route the `TransferData` family (`Run.stories`) and `Makes` are produced by `Bandage.coming` (statement: `∃ S : ∀ d N p, TransferData …, (Family.mk …).Makes ∧ …`); proof not read.

**9.7 (ASSESSMENT, A§4.2 eq. (5); A-App.A `WilsonFamily.insertion`)** "$I_{N,p}(v,x;U)=\sum_jc_j(N,p;v)L_{v_j}(x;U)$"; "RG transport gives an invertible linear map from coefficients at lattice spacing $a_N$ to coefficients at a fixed reference spacing $a_{r(d)}$, where $r(d)\le N$ and only depends on $d$. The construction applies its inverse to $c$ … and then applies coordinate-dependent rescaling factors"; "The code defines this map and proves its invertibility, but does not provide explicit formulas for the inverse's matrix entries"; "$I_{N,p}((d,c),x;U)=a_N^{-d}\sum_j\tilde c_{N,p,j}P_{d,j}(x;U)$".

## 10. Dependence on the pure-gauge measure

Locations only.

**(i) Positivity of the Wilson Boltzmann weight / the lattice law is a probability measure**
- `wilsonLaw` is defined through `ENNReal.ofReal (density U / ∫ density)` (`S/PublicWilson.lean:29–33`); same in `Wilson.weight` (`S/YM/Wilson/Law.lean:82`).
- `bare_pos`, `partition_pos`, `IsProbabilityMeasure (law G n β)`, `moment_formula` (`Law.lean:59, 76, 89, 110`); `continuous_integrable`, `bounded_integrable` (101, 105) and `Family.integrableR` (`S/YM/Extraction/LatticeFamily.lean:28`) use finiteness of the law.
- `prior` is a product of probability Haar measures (`Law.lean:55–56`); `law_pull`, `law_gauge`, `moment_pull` (`S/YM/Wilson/Symmetry.lean:93, 97, 106`).
- Blocking kernel: `penaltyZ_pos`, `likelihood_pos`, `noise_mass`, `density_positive`, `IsKernel` (`positive`, `total`), `isKernel` (`S/YM/RG/Block.lean:60, 114, 146, 165, 158–163, 203`); `push_slice`, `push_integral` (`S/YM/RG/Push.lean:17, 37`).
- Effective densities are real: `Rep.beta : ℝ`, `Rep.v : ℝ`, `Rep.eval = exp(exponent) * gas` (`S/YM/RG/History.lean:170–179`); `Selected.starts : eval = bare β` (237); `partition_eq` (242).
- Normalized insertions divide by $Z>0$: `integral_marked` uses `partition_pos` (`S/YM/Source/Preservation.lean:108`); `Based.encode` multiplies by `(rep N p N).eval` (`Insertion.lean:105`).
- Real ordered couplings: `Conv.band` (`History.lean:218`), `Fits.delayed : 1 < hatBeta m` (107), `hatCoupling = (sqrt hatBeta)⁻¹` (80), `band` (`S/YM/Shoot/Criteria.lean:63`); the intermediate value theorem on real $\beta$: `narrow` (`S/YM/Shoot/Reach.lean:18–49`), `Arc.covers` (`S/YM/FullVolume/Arc.lean:71–73`).

**(ii) Absence of Grassmann variables**
- Configuration space is `(Site l × Axis) → g.image` only (`S/PublicWilson.lean:12`; `Wilson.Config`, `Law.lean:24`).
- `WilsonFamily.insertion : Token → Site _ → Configuration g _ → ℂ` (`PublicWilson.lean:45–46`); `finiteMoment` is an integral of a product of such functions against `wilsonLaw` (54–57).
- `SectionData.evalC : Coeff →ₗ MvPolynomial (Index G stencil) ℂ`, variables = link matrix entries and conjugates (`S/YM/Source/Local.lean:92–105`).
- Labels are polynomials in jets of a $\mathfrak g$-valued potential only (`S/YM/Labels/Jet.lean:19–39`, `Polynomial.lean:27–29, 109`).
- `StepData.push` integrates over `prior G f` (product Haar) only (`Block.lean:77–79`); `Rep`, `Coefficient` hold functions `Config G n → ℝ` / `→ ℂ` (`History.lean:165–179`, `Insertion.lean:26–30`).

**(iii) Reflection positivity of a bosonic measure**
- Not used in any declaration read for §§2–9 (law, schedule, shooting, running, insertion definition).
- Inputs of this area to later reflection arguments: $4\mid L_p$ (`Schedule.period_four`, `side_four`, `Scale.lean:33, 76`) used by `Cells.half`, `Cells.original` (`S/YM/Cells/Packing.lean:26–30`) and `S/YM/Extraction/Round.lean:97, 119`; odd blocks (`block_odd`, `oneStep_odd`, `toDepth_odd`, `Scale.lean:30, 81, 92`); `energy_pull`, `bare_pull` (`Law.lean:45, 65`); `BlockControl.symmetric` (`History.lean:122`); `Family.reality`, `Family.rotated` (`Construction.lean:74, 88`); `Register.adj`, `reflectedToken` (`Register.lean:73, 93`); `Extraction.Banks.reflectedK` (`S/YM/Extraction/Pairs.lean:17`): `seen (reflectedToken K.pos v) (K.reflect P) u = star (seen v P (K.pullC G u))` under `Makes` and `ref v.1 ≤ N`.

**(iv) The specific coupling slope $s_{\mathfrak g}=11C_{\mathfrak g}/(24\pi^2)$**
- Definitions: `Gauge.slopeConstant` (`Colors.lean:184`), `b0`, `b0_normalizes` (`RawAxis.lean:13–14`), `Calendar.hatBeta` (`History.lean:79`).
- Enters hypotheses: `Transfer` (`History.lean:226`), `Relays.drift` (`Criteria.lean:90`), `Kin.Planned.kinetic` (`S/YM/PCalc/Loop.lean:110`), `Large.kick` (`S/YM/Price/Intent.lean:43`), `Drifting` (`Reach.lean:70`).
- Shooting windows: `floorBeta`, `ceilBeta`, `limits`, `gates` (`Reach.lean:57–58, 60, 81`); `low`, `high`, `fits`, `deep_margin`, `crosses` (`Arc.lean:21–22, 31, 40, 75`); `Extension.UV.jump`, `margin` (`S/YM/Extension/UV/Shoot.lean:13–14`).
- Sign: `slopeConstant_pos` (requires `Simple`) used in `limits`, `fits`, `gates`, `crosses`, `Rolls.eventually_large` (`Intent.lean:72`), `Wait.engine` (`Divisors.lean`, `hge`), `Bar.allocated`, `Bar.enters` (`S/YM/Price/Length.lean:64, 90`).
- Output: `regular` (`HierarchyBridge.lean:18`), `zeroUp_bound`, `comparison` (`RawAxis.lean:15, 36`).
- A statement matching a computed coefficient to the slope: `HorizCalc` contains `|alphaPay i Y + G.slopeConstant * Real.log L.val| ≤ D` (`S/YM/Next/STATIONARY/Level/Transition.lean:20–23`); not read further.

**(v) Absence of a relevant parameter such as a fermion mass**
- `WilsonFamily.beta : ℕ → ℕ → ℝ` is the only action parameter of the public family (`PublicWilson.lean:40`); `wilsonLaw` takes one real $\beta$ (29).
- `Rep` carries the scalars `beta`, `v` only (`History.lean:170–171`); `Selected.starts` fixes `v = 0` at the top (237); `Selected.reaches` is the single renormalization condition (239); `Calendar.bar : ℝ` (67).
- The shooting is one-parameter: `Curve P (T : ℝ → Rep G n) (X : Set ℝ)` (`Criteria.lean:51`), `Issues.initial` over `band a N ⊂ ℝ` (100–101), `Arc.left/right : ℝ`, `Arc.top` (`Arc.lean:59–64`), `intermediate_value_Icc` (`Reach.lean:23, 31, 39, 46`; `Arc.lean:72`), `choose` of one real $k_{p,N}$ (`Rods.lean:31`).
- `trajectory` controls one scalar recursion (`Race.lean:23–53`); `Directed.Move.δ` and `Kin.alpha (N m : ℕ) : ℝ` are scalar (`Band.lean:55`, `Loop.lean:75`).
- Review: `normalized_kinetic_metric`, `normalized_loop_jets` (`R/checks/CommonScaleAudit.lean:40, 44`) record the remaining normalizations as conditions on `PathData`, not as tuned parameters.

**(vi) Restriction to gauge-invariant bosonic observables**
- `WilsonRegularity.invariant` (`ChallengeSpec.lean:16–18`); `Family.invariant` (`Construction.lean:104`); `SectionData.Sound.gaugeInvariant`, `placed_invariant` (`Local.lean:143, 149`); `Lattice.GaugeInvariant` (`S/YM/Lattice/Path.lean:135`).
- Labels: `invariantSpace`, `localFields` (`Polynomial.lean:103, 109`).
- Inserted-density remainders: `Coefficient.Format.invariant : GaugeInvariant (P.forced i)` (`Insertion.lean:59`).
- Action and kernel: `energy_gauge`, `bare_gauge` (`Law.lean:52, 68`), `law_gauge` (`Symmetry.lean:97`), `BlockControl.gauge` (`History.lean:126–128`).
- Tokens are pairs (degree, coefficient vector of an invariant polynomial) (`Register.lean:88`); the insertion is $\mathbb C$-valued (`PublicWilson.lean:45–46`).

## 11. Not read

- Proofs of `Recipe.Issues` on the headline route: `Lyrics.supplier`, `Graces.hops`, `Chord.acquires`, `Spring.moves` (the one-step RG theorem and the continuity of the step in the bare coupling).
- The producer of `Kin.Planned` (in particular of `kinetic`) on the headline route and the computation behind `|α + s_g log b| ≤ …` (`HorizCalc`, `alphaPay`, `S/YM/Next/STATIONARY/*`); `S/YM/Progress/JOINT_CALENDAR/Kinetics.lean` was opened but its declarations are "outside".
- `Bandage.coming` (proof), `Work.G08.answer`, `Extra.Histories.Issue.press` (outside): construction of `TransferData`, invertibility of `terminal`, and of `Makes.priced`, `Makes.calibrated`.
- `Patch.Branches`, `Patch.frame`, `Patch.predict`, `frameMass`, `predictorMass` (`S/YM/RG/Patch.lean:99–210`), `RG.frame_unique`, `RG.predictor_unique`: the gauge-fixing/averaging map $Q(U,t)$ inside the kernel.
- `PathData`, `Activities`, `BudgetPoint`, `Rep.Lawful`, `Clip`, `Stage` semantics (`S/YM/RG/Activities.lean`, `ActivityBounds.lean`, `PathActions.lean`, `Bounded.lean`, `Masks.lean`).
- `plentifulWithPrediction`, `SharpGram.Dense.loadBoth`, `Pert.Dense.slim_wait_for`, and the remaining body of `allFactorWithTreasuryPeriod_…_of_prediction` beyond lines 44–170; `Run` fields other than `T`, `stories`, `makes`; `Campaign`, `Pillars`, `R2I.Funded`.
- `Spec.Final`, `Extraction.Order.Ordered` proofs, `FullVolume.PositionsUV`, `Table`, `Hierarchy` (continuum side); the lattice reflection-positivity theorem and `R/checks/ReflectionPositivity.lean` beyond its first 40 lines.
- `S/YM/Source/Drops.lean`, `S/YM/Source/ODE.lean`, `S/YM/Labels/Action.lean`, `S/YM/Labels/Grading.lean` beyond line 40, `S/YM/Lattice/{Box,Crossing,Foliation,Route,Subdivision,Support}.lean`.
- `S/PublicView.lean`, `S/TraceBridge.lean`, `S/ContactBridge.lean`, `S/ContactSpec.lean`, `S/Verify*.lean`; `R/docs/examples/` other than `LatticeAndScale-20261028.lean` and lines 1–140 of `OctoberChain.lean`; `R/checks/` other than `LGTWilsonBridge.lean`, `CommonScaleAudit.lean`, `AcceptanceSpec.lean`, `AFSourceBridge.lean`, lines 13–36 of `CombinedAcceptance.lean`.
- Assessment sections 5, 6, 8–10, 12 and Appendix A after the entry `Hierarchy.Character`.
- `declaration-usage.tsv` was used only through its `status`, `headline_witness`, `immediate_user` columns for the declarations cited; no independent check that every "used" declaration lies on the path to `YangMills.constructed` specifically (the witness column names one of the 17 headlines).

## Pointer check (separate agent)

Each cited Lean file was opened at the cited lines (read-only; `sed`/`rg` only). Verdicts: CONFIRMED / CORRECTED / NOT FOUND. Checked: 51 numbered FORMAL/DERIVED items (1.1–1.7, 2.1–2.4, 3.1–3.5, 4.1–4.4, 4.6, 5.1–5.8, 6.1–6.4, 7.1–7.6, 8.1–8.6, 9.1–9.6), the notation table of §0 and the line pointers of §10. CONFIRMED 47, CORRECTED 4, NOT FOUND 0. ASSESSMENT items were not graded (quotes of 2.5, 4.5, 7.7, 9.7 located at `assessment1.txt:221, 319, 1123, 1176–1179, 1212`).

### Corrected (digest edited in place)

| item | pointer | defect | corrected statement |
|---|---|---|---|
| 4.3 | `Calendar.Fits`, `S/YM/RG/History.lean:97–118` | field list incomplete | fields `deepOrder`, `deepPower`, `deepExp` (104–106): $m\mapsto$ `(params m).order`, `.power`, `.supportExponent` are `Monotone`. Full field list: `mesh, sameFactor, monotoneL, mono, stepSlow, deep, deepOrder, deepPower, deepExp, delayed, smallField, sizeT, fitsPatch, thetaRange, thetaMono, driftSmall, logCost`. |
| 4.4 | `Program.book`, `S/YM/Price/Waits.lean:89–104`; `Wait.engine`, `…/Pane/Divisors.lean:26`; `fundedRun`, `S/YM/Independent/ConstructionRun.lean:30–31` | witness property stated as property of the constructed schedule | $L_p=4(M+p+1)$ and the block formula hold for the witness `E.book M Y` used inside the proof of `Wait.engine : ∃ a : Levels G, Paid B a ∧ AsDivisors a.S`. The statement exports only `Paid B a ∧ AsDivisors a.S`; the headline run is `(constructionRun hG hb).choose`. Formal for the headline levels: `period_four`, `period_strict`, `Paid.periods`, `Paid.bar`, `Paid.lengths`+`Fits.sameFactor` ($b_m=$ `w.L (J (m+1))`), `Fits.monotoneL`, `Fits.mono`, `Fits.mesh`. Line range of the `Fits` derivation: `Divisors.lean:83–108` (was 83–104). |
| 5.6 | `Arc.crosses`, `S/YM/FullVolume/Arc.lean:75–76` | dropped hypothesis | `crosses (h : G.Simple) (K : Drifting a) (hu : R.Relays N i p u v) : (v.beta = low a (i+1) → u.beta < low a i) ∧ (v.beta = high a (i+1) → high a i < u.beta)`; `G.Simple` enters through `slopeConstant_pos` (line 80). |
| 6.2 | `StepData.chosen`, `isKernel`, `IsKernel`, `S/YM/RG/Block.lean:123, 203, 158–163`; `push_integral`, `S/YM/RG/Push.lean:37` | dropped hypothesis; incomplete field list | `chosen (h : S.patch.Branches S.kernel G) (U) : ∑ t, S.likelihood U t = 1`; `isKernel (h : S.patch.Branches S.kernel G) (β : ℝ) : S.IsKernel β G`; `likelihood_pos` (114) has no hypothesis. `IsKernel` fields: `positive`, `meas`, `bound : ∃ C, ∀ U V, density β U V ≤ C`, `integrable`, `total`. `push_integral [CompleteSpace X] (h : S.IsKernel β G) (F) (hf : Integrable F (prior G f))`. On the family the hypothesis is supplied by `BlockControl.branches` through `Levels.transition_mass` (`History.lean:158–159`). |

### Confirmed

| item | declarations opened (file:line) | remarks |
|---|---|---|
| §0 table | `MatrixGroup.lean:73, 112`; `Scale.lean:29, 32, 39, 67, 99, 115`; `Colors.lean:180, 184`; `RawAxis.lean:13`; `History.lean:52, 67, 72, 79, 211`; `Construction.lean:38`; `Patch.lean:38` | `Side := ℕ+` (`S/YM/Lattice/Site.lean:17`) |
| 1.1, 1.2 | `GaugeGroup`, `IsSimple`, `S/PublicTheory.lean:25–33, 39–45` | `ideal ≤ lieAlgebra` present in 1.2 |
| 1.3 | `Gauge` (`MatrixGroup.lean:23–26`); `Generates`, `lie`, `Simple` (`Lie.lean:26, 126, 179`); `core`, `coreSimple` (`WilsonBridge.lean:10–17`) | |
| 1.4 | 1.1–1.3 | no further field in `GaugeGroup`/`Gauge` |
| 1.5 | `SUtwo` (`SU2.lean:36`); `su2`, `su2Simple`, `su2Theory` (`ConcreteSU2.lean:8, 12, 15`) | |
| 1.6 | `trace_color` (`Colors.lean:71`), `ad` (136), `casimir` (180), `trace_adjoint` (`Casimir.lean:140`), `casimir_pos` (160), `slopeConstant_pos` (174) | the last three require `G.Simple`, as stated |
| 1.7 | `rg casimir` over the listed directories; `R/checks/ImportedAFGauge.lean:51, 124`; `R/checks/AFSourceBridge.lean:44` | no evaluation of `Gauge.casimir` on `SUtwo` found; $C_{\mathfrak{su}(N)}=2N^2$ rechecked by hand from 1.6 |
| 2.1 | `plaquette`, `wilsonEnergy`, `wilsonLaw`, `S/PublicWilson.lean:20–33` | |
| 2.2 | `S/YM/Wilson/Law.lean:24, 29, 55, 58, 74, 82, 87, 89, 99, 110`; `probHaar` (`MatrixGroup.lean:187–209`); `price_range` (141); `site_card` (`Site.lean:32`) | `probHaar := Measure.haarMeasure G.allElements`, `allElements := ⟨⟨univ, _⟩, _⟩` (183–184) |
| 2.3 | `energy_eq`, `law_eq`, `S/WilsonBridge.lean:32, 43` | |
| 2.4 | `plaquette_eq`, `action_eq`, `law_preserving`, `expectation_eq`, `R/checks/LGTWilsonBridge.lean:46, 67, 107, 130`; `finite_law_on_family`, `R/checks/CombinedAcceptance.lean:13` | |
| 3.1 | `WilsonFamily`, `mesh`, `place`, `finiteMoment`, `S/PublicWilson.lean:35–57` | excerpt verbatim |
| 3.2 | `separated`, `SeparatedTest`, `suitable`, `smear`, `Converges`, `S/PublicWilson.lean:59–90` | quantifiers: $\forall n,v,t$; $\exists\,\texttt{row}$ after $t$; $\forall p$ suitable, limit over the full sequence $N\to\infty$; then limit along `volumeOrder` |
| 3.3 | `JointExistence` (`ChallengeSpec.lean:186–188`); `constructed` (`Construction.lean:15–31`); `jointExistence` (`Solution.lean:4–10`); `WilsonExistence` (`HeadlineSpec.lean:143–155`); `existence` (`Headlines.lean:19`) | `Extraction.Order` = (`mesh`, `per` : `Sequence`) (`S/YM/Extraction/Orders.lean:20–36`) |
| 3.4 | `Family`, abbreviations, `Makes`, `S/YM/Source/Construction.lean:24–62` | |
| 3.5 | `wilsonFamily`, `moment_eq`, `smear_eq`, `fromWilson`, `S/WilsonBridge.lean:20–30, 49, 57, 62` | |
| 4.1 | `Schedule` and lemmas, `S/YM/Lattice/Scale.lean:28–34, 39–41, 60, 67, 69, 76, 101, 103, 108, 117, 122, 124, 129, 133, 169, 173` | |
| 4.2 | `Calendar`, `S/YM/RG/History.lean:64–73, 79–86` | `allowance = hatCoupling^(11/5)` |
| 4.6 | `reference_spacing`, `physical_side`, `R/checks/CommonScaleAudit.lean:14, 16` | |
| 5.1 | `Rep`, `exponent`, `eval`, `History`, `History.lean:165–171, 176, 179, 204–206` | |
| 5.2 | `Conv`, `Transfer`, `Running`, `Selected`, `History.lean:213–240` | excerpt verbatim; `Running` is uniform in $(N,p)$ |
| 5.3 | `partition_eq`, `History.lean:242` | |
| 5.4 | `Curve`, `band`, `Recipe`, `Lives`, `Relays`, `Starter`, `Issues` (`S/YM/Shoot/Criteria.lean:51–57, 63, 67, 74, 88–91, 93–96, 99–106`); `Competes`, `Drifting`, `Drifting.pay` (`S/YM/Shoot/Reach.lean:95–98, 70, 73`) | `Issues` is a hypothesis structure; no instance is asserted in 5.4 |
| 5.5 | `low`, `high`, `centers`, `deep_margin`, `Arc`, `covers`, `bought`, `S/YM/FullVolume/Arc.lean:21–22, 25, 40, 58–67, 71, 95` | |
| 5.7 | `rodB` (`S/YM/FullVolume/Stage/Rods.lean:26–47`); `engageWithCustodyFactor` (`…/PeriodConstruction.lean:30–46`), called at `S/YM/Integration/NativePreselectedPostnumericPeriodRun.lean:67`; `Lyrics.supplier` (`Songbook.lean:76`); `Run.family` (`Cross.lean:53`); `Issue.trail` (`Issue.lean:102`); `Recipe.make` (`Race.lean:56`); `Plato.SimpleR`, `Plato.firm` (`S/YM/FullVolume/Gain/Motion.lean:59–60`); `races` (67), `successful` (`Reach.lean:156`), `all_nearby` (`Extension/UV/Shoot.lean:132`, `NearTarget` 15, `margin` 14) | pointers added in place: `Bolt` (`S/YM/Org/Input.lean:57–62`), `Directed.valid` (`S/YM/PCalc/Band.lean:29`), `Chosen` (`S/YM/FullVolume/Rods.lean:53–58`), `Run.tuning` (`Cross.lean:41`) |
| 5.8 | `reference_coupling`, `positive_common_reference`, `shared_kinetic_paths`, `calibrated_reset`, `R/checks/CommonScaleAudit.lean:23, 31, 36, 67` | |
| 6.1 | `KernelChoices` (`Patch.lean:37–45`); `Axial.viable` (`S/YM/Branch/Pick.lean:137`) | |
| 6.3 | `Calendar.op`, `BlockControl`, `transition_mass`, `History.lean:88–91, 120–128, 158` | `Patch.radius` (`Patch.lean:51`) |
| 6.4 | `…PeriodClock.lean:66, 153, 175`; `CombinedAcceptance` (`R/checks/AcceptanceSpec.lean:172–176`) | order of choices in `…PeriodClock.lean:66–153`: kernel (66), sheet (76), rolls (99), protection (117), bar (147), wait (152), levels (153) |
| 7.1 | `WilsonRegularity.running`, `S/ChallengeSpec.lean:13–14` | $\forall p$ inside `∀ᶠ N` |
| 7.2 | `regular`, `S/HierarchyBridge.lean:16–25`; `b0_normalizes`, `RawAxis.lean:14` | requires `C.Makes`, `g.IsSimple` |
| 7.3 | `zeroUp_bound`, `RawAxis.lean:15–16` | |
| 7.4 | `trajectory`, `S/YM/Shoot/Race.lean:23–24` | |
| 7.5 | proof bodies `HierarchyBridge.lean:16–25`, `RawAxis.lean:15–30`, `Race.lean:23–53, 82`, `Rods.lean:45`; `Move.δ`, `Directed.links` (`S/YM/PCalc/Band.lean:55, 57–63`); `Kin.Planned.kinetic` (`S/YM/PCalc/Loop.lean:110`) | |
| 7.6 | `comparison`, `RawAxis.lean:36`; status `headline` in `declaration-usage.tsv` | hypotheses `C.Makes`, `G.Simple`, `∀ᶠ i, i ≤ N i` |
| 8.1 | `Jet.lean:19–39`; `Polynomial.lean:27–29, 51–53, 60, 103, 109, 112, 114`; `Frame` (`Basis.lean:50–57`), `Frames`, `frames` (102, 107); `Reference.lean:17–20, 28, 58, 123, 128` | |
| 8.2 | `Register`, `scalar`, `Token` (`S/YM/Euclid/Register.lean:17–20, 28, 88`); `Family.book` (`LatticeFamily.lean:20`) | |
| 8.3 | `potential`, `partConnection`, `Hol`, `links`, `scaleJet`, `Projects`, `UsedEdges`, `Index`, `entry`, `Formula`, `SectionData`, `evaluate`, `places`, `footprint`, `placed_local`, `eval_linear`, `Sound`, `S/YM/Source/Local.lean:31, 34, 55–62, 82, 85–89, 92–147`; `expandAt` (`Path.lean:224`); `hol`, `localSection`, `sound` (`Primary.lean:92, 101, 103`) | |
| 8.4 | `initial`, `cylinder` (`S/YM/Source/Insertion.lean:77–79, 87`); `Family.O` (`Construction.lean:42`); `seen` (`LatticeFamily.lean:26`); `bareCoefficients`, `actual_insertion_formula` (`R/docs/examples/OctoberChain.lean:78, 92–95`) | |
| 8.5 | `continuous`, `invariant`, `localSupport` (`S/ChallengeSpec.lean:15–22`); `continuousO`, `invariant`, `localO` (`Construction.lean:114, 104, 109`) | the stencil is chosen before $N,p,x$ |
| 8.6 | `translation`, `reality`, `rotated`, `constant`, `linearO` (`Construction.lean:71, 74, 88, 100, 117`); `numeric`, `num` (`LatticeFamily.lean:68, 71`) | |
| 9.1, 9.2 | `Coefficient`, `density`, `TransferData`, `Based`, `Insertion.lean:26–30, 48–50, 73–75, 89–114` | `Based` is a hypothesis structure |
| 9.3 | `normalized` (`Construction.lean:65–68`); `reference_insertion`, `same_insertion_readout` (`R/checks/CommonScaleAudit.lean:52, 57`) | |
| 9.4 | `integral_marked`, `S/YM/Source/Preservation.lean:100–104` | |
| 9.5 | `scaled`, `scaled_apply` (`Reference.lean:58–64`); `eval_linear` (`Local.lean:132`); `Based.reads` (`Insertion.lean:111`) | every $N$-dependent field of `Makes` carries `ref d ≤ N` |
| 9.6 | `Bandage.coming` (`S/YM/FullVolume/Gables/Pillar.lean:43`); `…/PeriodConstruction.lean:45` | statement only |
| §10 | all cited lines opened; additionally `Symmetry.lean:93, 97, 106`; `Cells/Packing.lean:26–30`; `Extraction/Round.lean:97, 119`; `Register.lean:73, 93`; `Extraction/Pairs.lean:17`; `Extension/UV/Shoot.lean:13–14`; `Price/Length.lean:19, 64, 90`; `Next/STATIONARY/Level/Transition.lean:20–23`; `Lattice/Path.lean:135` | declarations exist at the cited lines |

### Not read (pointer check)

- Proof bodies beyond those listed above; in particular `Lyrics.supplier` beyond its first lines, `Bandage.coming` beyond lines 43–48, `plentifulWithPrediction`; of `Muse.Plato` (`S/YM/FullVolume/Gain/Motion.lean:49–60`) only the fields `SimpleR : G.Simple` (59) and `firm : Drifting A.B.a` (60), used at `Rods.lean:27–28`.
- `S/YM/Extraction/Limits.lean` beyond `Ordered` (32–35); `Extraction.Order.smears`, `suitable`.
- `Tensor.Sym`, `Tensor.diagonal`, `Grade`, `realBar`, `unit` in `S/YM/Labels/`.
- Assessment text other than the five quoted lines.
