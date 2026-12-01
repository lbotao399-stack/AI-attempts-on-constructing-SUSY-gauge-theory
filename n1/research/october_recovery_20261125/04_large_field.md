# 04 — Small-field / large-field decomposition and cluster expansion (October submission)

Source root: `submissions/openai-20261028/submission/`; every path below is relative to it unless it starts with `docs/` or `checks/`.
Tags: **FORMAL** = transcribed from a Lean statement; **DERIVED** = reading of definitions/proof structure (files named); **ASSESSMENT** = from the assessment text.
"used" / "outside" = column `status` of `verification/declaration-usage.tsv` (reached / not reached by the 17 headline theorems of `verification/joint-headlines.txt`).
`L` after a path is the source line. Abbreviations: E6 = `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/`, NL = `YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/`, AS = `YM/Push/ABSOLUTE_SUMS/`, SM = `YM/Push/SECTOR_MEASURE/`, LFR = `YM/SectorNext/LARGE_FIELD_REMAINDERS/`, GSC = `YM/SectorNext/GAUSSIAN_SECTOR_CHANGE/`.

## 0. Notation

| symbol | Lean | pointer |
|---|---|---|
| $\mathrm{Config}(n)$, $d\mu_n=\prod_e dh(U_e)$ (probability Haar) | `Config G n`, `prior G n` | `YM/Wilson/Law.lean` L55–56 |
| $s(u)=1-\mathrm{Re\,tr}\,u/\dim\rho$ | `G.price` | `YM/Gauge/MatrixGroup.lean` L112 |
| $\mathrm{ch}(u)=\lVert u-1\rVert_{HS}/\sqrt{\dim\rho}$, $\mathrm{ch}^2=2s$ | `G.chord`, `chord_price` | same, L115, L117 |
| $U_p$ plaquette holonomy | `faceValue U p` | used in `flags`, `YM/RG/Masks.lean` L36 |
| $\mathrm{halo}_M(X)=\{y:\exists x\in X,\ d(x,y)\le M\}$ | `halo` | `YM/Lattice/Support.lean` L43 |
| $N_M(X)$ = least number of $M$-balls with connected union covering $X$ | `coverNumber M X` | same, L71 |
| $\mathrm{SumBudget}(f,c)$: $f\ge0$, $f$ summable, $\sum f\le c$ | `SumBudget` | `YM/RG/Activities.lean` L59 |
| $b_0=11C_A/(24\pi^2)$ | `G.slopeConstant` | `YM/Gauge/Colors.lean` L184 |
| $\langle\cdot\rangle$ = average over the signed lattice group | `averaged` | `SM/Oriented.lean` L152 |

## 1. Large-field set and representation at one scale

**1.1 Large-field set (FORMAL, `YM/RG/Masks.lean`, used).** $\mathrm{touched}(p)$ = sites visited by the boundary of plaquette $p$ (L29).

$$\mathrm{flags}_t(U)=\{x:\ \exists p,\ x\in\mathrm{touched}(p),\ t<\mathrm{ch}(U_p)\}\quad(\texttt{flags},\ L34)$$

$$\mathrm{Healthy}_t(X,U)\iff X\cap\mathrm{flags}_t(U)=\emptyset\ (L41),\qquad \mathrm{masked}_t(P,F)=\mathbf 1_{\mathrm{Healthy}_t(P,\cdot)}F\ (L70).$$

`gauge_flags` (L43): $\mathrm{flags}_t(U^g)=\mathrm{flags}_t(U)$. `flags_open` (L47), `healthy_closed` (L53). `UsesFinal t P F` (L84): $U|_P=V|_P\ \wedge\ P\cap\mathrm{flags}_t(U)=P\cap\mathrm{flags}_t(V)\Rightarrow F(U)=F(V)$. `inspected P` (L88) $=P\cup\bigcup\{\mathrm{touched}(p):\mathrm{touched}(p)\cap P\ne\emptyset\}$; `UsesFinal.allReads` (L108): `UsesFinal t P F` ⇒ $F$ local on `inspected P`.

**1.2 Budget point (FORMAL, `Masks.lean` L125–166).** `BudgetPoint` $=(\text{power}\ge2,\ \text{order}\ge6,\ a=\text{supportExponent}>0,\ B>0,\ 0<t\le1)$.
`mass P c` $=e^{a N_B(P)}c$ (L144). `dirBound o A` (L141): $\lVert A_e\rVert\le t\,(1+d(e,o))^{\text{power}}$ for all links $e$.
`Regular P F` (L154): $F$ local on $P$, Borel, gauge invariant, $C^{\text{order}}$ in left increments $A\mapsto F(e^{A}U)$ at $A=0$ for every $U$ with $\mathrm{Healthy}_t(P,U)$.
`supBounds o P F c` (L164): $c\ge0$ and $\lVert\partial_{A_1}\cdots\partial_{A_l}F(U)\rVert\le c$ for all healthy $U$, $l\le\text{order}$, all $A_j$ with `dirBound o`.

**1.3 Activities (FORMAL, `YM/RG/Activities.lean`, used).**
`Activities G n` (L62): $\mathrm{reg}_i=(o_i\in X_i)$ (L37), $\mathrm{forced}_i=(Y_i,\ \emptyset\ne I_i\subseteq Y_i,\ \text{extraTest}_i)$ (L42), $E_i,K_i:\mathrm{Config}(n)\to\mathbb R$, $i\in\mathbb N$.

- `RegularFamily` (L70): $E_i$ `Regular` on $X_i$; $E_i(1)=0$; if $X_i$ nonwrapping then $D^2[A\mapsto E_i(e^A\cdot1)](0)[x,y]=0$ for all affine directions $x,y$ (`IsAffineDirection` L30, `logHessian` L34).
- `ForcedFamily` (L77): $K_i$ gauge invariant, Borel, `UsesFinal` on $Y_i$; `permit`: $K_i(U)\ne0\Rightarrow Y_i\cap\mathrm{flags}_t(U)=I_i\ \wedge\ \text{extraTest}_i(U)$ (`eligible` L54).
- `EBound δ` (L98): $\exists b$: `supBounds o_i X_i E_i b_i` $\forall i$ and $\forall x$: $\mathrm{SumBudget}\big(i\mapsto \mathbf 1_{o_i=x}\,e^{aN_B(X_i)}b_i,\ \delta\big)$.
- `KBound w` (L102): $\exists b\ge0$: $\sup_U|K_i(U)|\le b_i$ $\forall i$ and $\forall x$: $\mathrm{SumBudget}\big(i\mapsto\mathbf 1_{x\in Y_i}\,e^{aN_B(Y_i)}b_i,\ w\big)$.
- `Valid δ w` (L106) = `RegularFamily` ∧ `ForcedFamily` ∧ lattice-symmetry transport `Moves` (L87) ∧ `EBound δ` ∧ `KBound w`.

$$\mathrm{admissible}(U,b)\iff \{Y_i\}_{i\in b}\ \text{pairwise disjoint}\ \wedge\ \bigcup_{i\in b}I_i=\mathrm{flags}_t(U)\quad(L114)$$

$$\mathrm{gas}(U)=\sum_{b\subset\mathbb N\ \text{finite}}\mathbf 1_{\mathrm{admissible}(U,b)}\prod_{i\in b}K_i(U)\ (L125,129),\qquad \mathrm{additive}(U)=\sum_i\mathrm{masked}_t(X_i,E_i)(U)\ (L131,132).$$

`gas_one` (L135): $\mathrm{flags}_t(U)=\emptyset\Rightarrow\mathrm{gas}(U)=1$.
`gasSeries`, `ESeries` (`YM/RG/ActivityBounds.lean` L56, L76): under `Valid`, both series are dominated term by term, uniformly in $U$, by a summable sequence.

**1.4 Effective density (FORMAL, `YM/RG/History.lean` L165–199, `YM/RG/PathActions.lean`, used).**

```lean
def exponent (U : Config G n) : ℝ :=
  R.v * Fintype.card (Site n) - R.path.inChannels R.clip R.p R.beta U - R.activities.additive R.p U
def eval (U : Config G n) := Real.exp (R.exponent U) * R.activities.gas R.p U
```

`inChannels` (PathActions L241) $=\langle\mathrm{principal}\rangle$; `principal` (L236) $=\beta\big(\sum_p\mathrm{baseTerm}(U,p)+\sum_x(\text{cubic}+\text{quartic})\big)+\sum_x\text{loop}$;
`baseTerm` (L221) $=\mathrm{clipped}_t(\mathrm{ch}(U_p))+\mathbf 1_{\mathrm{kept}(x_p,U)}\lVert\ell^U(p)\rVert^2/2$;
`clipped c t s` (L218) $=c_{\rm direct}s^2/2$ if $s\le t$, $=c_{\rm linear}\,t\,s$ if $s>t$ (`Clip` L139: $0<c_{\rm linear}<c_{\rm direct}/16$);
`kept c t x U` (L210): $\forall p$, $\mathrm{ch}(U_p)\le t\,e^{d(x,p)/\text{relaxation}}$;
cubic/quartic/loop atoms enter as `Atom.placed` (L107) $=\mathrm{masked}_t(\text{footprint},\text{unmasked})$.
`Rep.Lawful σ C Λ δ w` (History L181) = `PathData.Bounds` (PathActions L173) ∧ `Valid δ w`. `Rep.envelope` (L195): `Lawful` ⇒ `eval` Borel and bounded.

## 2. Thresholds as functions of the running coupling

**FORMAL (`YM/RG/History.lean` L79–86, used).** $s_m=\log(1/a_m)$ (`Schedule.scale`, `YM/Lattice/Scale.lean` L115).

| quantity | definition | Lean |
|---|---|---|
| $\hat\beta_m$ | $\bar\beta+b_0 s_m$ | `hatBeta` |
| $\hat g_m$ | $\hat\beta_m^{-1/2}$ | `hatCoupling` |
| $P_m$ | $\exp\big((\log\log\hat\beta_m)^2\big)$ | `monitor` |
| $B_m$ | $\lceil(\log\hat\beta_m)^2\rceil$ | `coverSize` |
| $t_m$ (small-field threshold) | $\hat g_mP_m$ | `threshold` |
| $\delta_m$ (regular budget) | $\hat g_m^{11/5}$ | `allowance` |
| $w_m$ (forced budget) | $\exp(-P_m^{1/5})$ | `forcedAllowance` |
| $\Lambda_m$ (loop cap) | $2P_m^{\theta(J_m)}$ | `loopCap` |

`Calendar.Fits` (L97): `delayed`: $\hat\beta_m>1$; `smallField`: $t_m\le1$; `sizeT`: $100(B_m+1)\le$ side. `Levels.budget m` (L141) = `BudgetPoint` with $B=B_m$, $t=t_m$, stage-dependent order/power/exponent.
`History.Conv N p m` (L213): `rep N p m` has $p=$ `budget m`, clip $=$ `(params m).clip`, is `Lawful (width, paths, Λ_m, δ_m, w_m)`, and $\beta_{N,p,m}\in[\hat\beta_m/2,\,2\hat\beta_m]$.
`Transfer` (L223): $\mathrm{eval}_m=\mathrm{push}_{\beta_{m+1}}(\mathrm{eval}_{m+1})$ and $|\beta_{m+1}-\beta_m-b_0\log L_m|\le\text{drift}$.
`Selected` (L234): `path_shared`: $m\le N\Rightarrow$ `(rep N p m).path = (rep N q m).path`; `represents`: $m\le N\Rightarrow$ `Conv N p m`; `starts`: $v_N=0$, $\mathrm{eval}_N=e^{-\beta_N\,\mathrm{energy}}$ (`Wilson.bare`, `YM/Wilson/Law.lean` L58); `steps`: $m<N\Rightarrow$ `Transfer N p m`; `reaches`: $\beta_0=\bar\beta$; `running` (`Running`, L229: $\forall\varepsilon>0\ \forall^\infty m\ \forall N,p$: $m\le N\Rightarrow|\beta_{N,p,m}-\hat\beta_m|\le\varepsilon s_m$). `partition_eq` (L242): `Selected` ⇒ $\int \mathrm{eval}_m\,d\mu=Z_{N}(\beta_N)$ for $m\le N$.

**One-step variables (FORMAL, `YM/Pressure/Seeds.lean` L22–27, used).** Coarse hat coupling $x$, block side $L$:
$B(x)=\lceil(\log x)^2\rceil$ (`radiusB`), $y=x+b_0\log L$ (`betaF`), $t_c(x)=x^{-1/2}e^{(\log\log x)^2}$ (`temp`), $t_f=t_c(y)$ (`fiery`), $T_{\rm large}=(y^{-1/2})^{98/100}$ (`largeT`); $P_f=e^{(\log\log y)^2}$ (`fineMonitor`, `AS/Delay.lean` L24); $\mathrm{bill}(x)=1+B(x)+(\log y)^2$ (`AS/Delay.lean` L26).
FORMAL (`Pressure/Seeds.lean` L166–181 `notation_ticket`; E6 `Intake.lean` L67 `clock_next`): at step $m+1\to m$: $x=\hat\beta_m$, $y=\hat\beta_{m+1}$, $t_c=t_m$, $t_f=t_{m+1}$, $B(x)=B_m$.

**Summary of cutoffs used in one step (FORMAL, pointers in §4–§7).**

| object | condition | pointer |
|---|---|---|
| fine plaquette seed | $p\in\text{costs}\Rightarrow\mathrm{ch}(U_p)\ge t_f/4$; $p\notin\text{costs}\Rightarrow\mathrm{ch}(U_p)\le t_f/2$ | `SM/Cells.lean` L53–55 |
| coarse bond (noise) seed | $b\in\text{aisles}\Rightarrow\mathrm{ch}(V_bQ_b^{-1})\ge Wt_f$; else $\le2Wt_f$ | L56–58 |
| coarse flag seed | $\text{flags}=\mathrm{flags}_{t_c}(V)$ (strict $>t_c$) | L59 |
| very large seeds | $\mathrm{ch}>T_{\rm large}$ (`swell`, `drives`, `spend`) | `Pressure/Seeds.lean` L64–68 |
| frozen links | endpoint parent in $\mathrm{halo}_{10B}(\text{place}(A))$ | E6 `Shell.lean` L54; GSC `Shell.lean` L38 |
| active-link amplitude | $\mathrm{cone}_a(u_e)=\chi\big((\lVert u_e\rVert/(a t_f))^2\big)$: $=1$ for $\lVert u_e\rVert\le at_f$, $=0$ for $\ge 2at_f$ | E6 `Caps.lean` L23; `SM/Profile.lean` L85–106 |
| Gaussian coordinate | `watch`: $|z_i|\le\xi\,t_f\,\beta^{1/2}$ within distance $B$ | E6 `Peak.lean` L42 |
| plot / assessed / annulus radii | $5B$, $2B$, $(D{+}5)B$ | `Pressure/Seeds.lean` L52, L60–63; LFR `Clean.lean` L49 |
| packet stencils | $200B$, $300B$, $304B$; letter halo $l\ge500$ | E6 `Steam.lean` L37–46; `OptionCost.lean` L67–68 |

## 3. Block kernel

**FORMAL (`YM/RG/Block.lean`, used).** `StepData c f` (L22). Tags $k=(\text{site frames},\text{bond points})$ (`Choices` L34); $Q=\mathrm{prediction}(U,k)\in\mathrm{Config}(c)$ (L44); $\ell(U,k)\ge0$ (`likelihood` L49, `likelihood_pos` L114); $\sum_k\ell(U,k)=1$ under `S.patch.Branches S.kernel G` (`chosen` L123):

$$\mathrm{noise}_\beta(Q,V)=\prod_{b}Z_{\rm pen}(\beta)^{-1}e^{-\beta\,\mathrm{penalty}\,s(V_bQ_b^{-1})}\ (L68),\quad \mathrm{density}_\beta(U,V)=\sum_k\ell(U,k)\,\mathrm{noise}_\beta(Q(U,k),V)\ (L71),$$

$$\mathrm{push}_\beta F(V)=\int \mathrm{density}_\beta(U,V)\,F(U)\,d\mu_f(U)\quad(L77).$$

`IsKernel β G` (L158, structure): $\mathrm{density}\ge0$, jointly measurable, bounded above, $V\mapsto\mathrm{density}_\beta(U,V)$ integrable, $\int\mathrm{density}_\beta(U,V)\,d\mu_c(V)=1$. `push_integral` (`YM/RG/Push.lean` L37): `IsKernel β G`, $F$ integrable ⇒ $\int\mathrm{push}_\beta F\,d\mu_c=\int F\,d\mu_f$.

## 4. Small-field / large-field decomposition of one step

**4.1 Seeds (FORMAL, `YM/Pressure/Seeds.lean` L34–46; `YM/Pressure/Rows.lean` L55; `YM/Pressure/Cost.lean` L187; used).**
`Stores S` $A=(\text{costs}\subset\{\text{fine plaquettes}\},\ \text{aisles}\subset\{\text{coarse bonds}\},\ \text{flags}\subset\{\text{coarse sites}\})$; $|A|=$ `shares` $=|\text{costs}|+|\text{aisles}|+|\text{flags}|$ (L46); `place` = coarse sites of all seeds (L42); `dome b` $=\mathrm{halo}_b(\text{place})$ (L44).
`toll U p` $=\mathrm{ch}(U_p)$; `wire Q V b` $=\mathrm{ch}(V_bQ_b^{-1})$.

**4.2 Sector conditions (FORMAL, `SM/Cells.lean` L51, used).** `Seeded A U k V x W`:

$$\forall p:\ p\in\text{costs}\Rightarrow \tfrac{t_f}{4}\le\mathrm{ch}(U_p),\quad p\notin\text{costs}\Rightarrow\mathrm{ch}(U_p)\le\tfrac{t_f}{2};$$
$$\forall b:\ b\in\text{aisles}\Rightarrow Wt_f\le\mathrm{ch}(V_bQ_b^{-1}),\quad b\notin\text{aisles}\Rightarrow \mathrm{ch}(V_bQ_b^{-1})\le2Wt_f;\qquad \text{flags}=\mathrm{flags}_{t_c}(V).$$

`Stores.Plot A U k V x W` (`Pressure/Seeds.lean` L51) = the same three conditions restricted to plaquettes/bonds/sites meeting `dome (5 B(x))`, plus positive frame mass of the tags $k$ there. `Seeded.plot` (Cells L77): `Seeded` ∧ $\ell(U,k)>0$ ⇒ `Plot`. `booking` (L87), `booking_seeded` (L101): the record with strict thresholds $t_f/4$, $Wt_f$ is `Seeded`.
FORMAL (module comment, `SM/Cells.lean` L8): "`Stores.Plot` is a **prerequisite**, not a disjoint partition."

**4.3 Partition of unity (FORMAL, `SM/Profile.lean`, used).**
`Allocation G S x W` (L30): $\mathrm{bill}(A,k,U,V)\ge0$, $\sum_A\mathrm{bill}=1$, Borel, $\mathrm{bill}\ne0\Rightarrow$ `Seeded`.
`Chi` (L85): $\chi\in C^\infty$, antitone, values in $[0,1]$, $\chi=1$ on $(-\infty,1]$, $\chi=0$ on $[4,\infty)$.
`share s r d` (L126) $=\prod_{i\in s}\big(1-\chi((r_i/d)^2)\big)\prod_{i\notin s}\chi((r_i/d)^2)$; `share_sum` (L133): $\sum_s=1$; `share_cuts` (L145): share $\ne0$, $d>0$, $r_i\ge0$ ⇒ $(i\in s\Rightarrow d<r_i)\wedge(i\notin s\Rightarrow r_i<2d)$.
`distribute` (L171): $\mathrm{bill}(A)=\mathbf 1_{\mathrm{flags}_{t_c}(V)=A.\text{flags}}\cdot\mathrm{share}(A.\text{costs},\mathrm{toll}\,U,t_f/4)\cdot\mathrm{share}(A.\text{aisles},\mathrm{wire}(Q,V),Wt_f)$; `profiles` (L178): this is an `Allocation` for $W>0$, $t_f>0$. `hard` (L68): indicator of `booking`.
`flagged` (L56): $\mathrm{bill}(A,k,U,V)\ne0$, $i\in\mathrm{flags}_{t_f}(U)$ ⇒ $\exists p\in A.\text{costs}$, $i\in\mathrm{touched}(p)$.

**4.4 Exact decomposition of the push (FORMAL, `SM/Decompose.lean` L72–104, `SM/Output.lean` L41–104, used).**
`Forest` $F$ of the block structure (tree gauge); `F.drape a` = configuration with tree links $=1$ and free links $a$; `tagTotal F g` $=\sum_k\int g(k,a)\,da$ (L72); `column A F V g` $=\sum_k\int \mathrm{bill}(A,k,\mathrm{drape}\,a,V)\,g(k,a)\,da$ (L86).
`Allocation.partitions` (L96): `S.patch.Branches S.kernel G`, $g(k,\cdot)$ integrable for every $k$ ⇒ $\sum_A\mathrm{column}(A)=\mathrm{tagTotal}$.
`drape_integrable` (Output L41): $g$ integrable and gauge invariant ⇒ $a\mapsto g(\mathrm{drape}\,a)$ integrable.
`push_columns` (Output L102): under `S.patch.Branches S.kernel G`, for every `Allocation` $D$, forest $F$, $\beta$, every integrable **gauge-invariant** $g$ and every $V$:
$$\sum_A \mathrm{output}_{D,F,\beta}(g,A)(V)=\mathrm{push}_\beta g\,(V).$$

**4.5 Frozen / active links inside a sector (FORMAL, used).**
E6 `Shell.lean` L54–56: `frozen A B p` $\iff$ $\mathrm{ends}(p)\cap A.\mathrm{dome}(10B)\ne\emptyset$; `active F A B p` $\iff p\notin F.\text{trunks}\ \wedge\ \neg$`frozen`.
GSC `Shell.lean` L38–43: `chill A x F i` $\iff$ parent of an endpoint of the free link $i$ lies in $A.\mathrm{dome}(10B(x))$; `Frozen A x F`, `Active A x F` = free links with / without `chill`.
GSC `Shell.lean` L51 `Standing D J d k V`: for every slice point $u$ with $\mathrm{bill}(A,k,\mathrm{drape}\,u,V)\ne0$ and $\ell>0$, every $i\in$ `Active`: $\exists a$, $\lVert a\rVert\le d$, $a\in\mathrm{ball}(0,J.\text{radius})$, $e^{a}\,(\mathrm{replica}\,V)_i=u_i$.
E6 `Coat.lean` L49–68: `Coat T F` $=(\text{seeds}:\texttt{Stores},x,\chi,\text{width},V,k,Y)$; `Hot` = `active F seeds B(x)`; `view u i` $=e^{u_i}(\mathrm{replica}\,V)_i$ if `Hot i`, $=Y_i$ otherwise; `input u` $=F.\mathrm{drape}(\mathrm{view}\,u)$.
E6 `Peak.lean` L37–43: `gStep β` $=\beta^{-1/2}$; `liftA β z` $=\mu+\beta^{-1/2}\,\mathrm{atmos}(z)$; `watch x ξ β B z` $\iff |z_i|\le\xi\,t_f\,\beta^{1/2}$ for all coordinates $i$ within distance $B$ of $x$.
E6 `Issue.lean` L63–69 (`GrantBodies.safety`, field of a structure): for every forest $F$ and coat $X$ with $X.x=x$, $X.\text{width}=o.K$, `X.manifest`, and under `Stamp T`: for a coarse site $i$ not in $\mathrm{halo}_{30B}(\text{seeds})$, $\beta>0$, $z$ with `watch i ξ β B z`, $U=\mathrm{input}(\mathrm{liftA}_\beta z)$: site-tag mass $=1$, $\mathrm{ch}(U_p)<t_f/4$ for all $p$ with parent $i$, bond-tag mass $=1$ and $\mathrm{ch}(V_bQ_b^{-1})<Wt_f$ for the bonds at $i$.

## 5. Large-field suppression

**5.1 Work decomposition (FORMAL, `YM/Pressure/Rows.lean` L94–164, used).** `Tube` (L94) = (towers $R$, fine path data and clip, coarse path data and clip). `crown` (L68) $=$ path-truncated $\mathbf 1_{\rm kept}\lVert\ell\rVert^2/2$ + `clipped`; `monetary` (L112) $=\mathrm{penalty}\cdot\mathrm{wire}^2/2$; six local works `workF, workI, workC, workL, workN, workD` (L122–140):

$$\textstyle\sum\text{workF}+\sum\text{workI}+\sum\text{workC}+\sum\text{workN}+\sum\text{workL}+\sum\text{workD}=\sum_p\mathrm{crown}^{\rm up}(U,p)+\sum_b\mathrm{monetary}(Q,V,b)-\sum_p\mathrm{crown}^{\rm down}(V,p)\quad(\texttt{locates},\ L145).$$

`Stores.assessed` (`Pressure/Seeds.lean` L79–85) = the same six sums restricted to cells/bonds whose coarse position lies in `dome (2B(x))`, with path-length cutoff `till x` $=B(x)/100000$ (L77).

**5.2 Central large-field estimate: energy per seed (FORMAL, `YM/Pressure/Seeds.lean` L114–131; proved `YM/Next/FLUCTUATIONS/Grants.lean` L24 `grants`, via `YM/Integrated.lean` L222 `pressure_grants`, `YM/Bid/Energy.lean` L155 `issues`; used).**

```lean
def cash (L : Side) (W κ : ℝ) := P.Serves L W fun S T _ A x U k V =>
      κ*(fiery G x L)^2 * A.shares ≤ A.assessed T x U (S.prediction U k) V
structure Grants (P : Teller G) : Prop where
  precedes : ∃ i : ℕ, ∀ L : Side, i ≤ L.val → ∀ᶠ W : ℝ in atTop,
    ∃ κ : ℝ, 0<κ ∧ P.cash L W κ
theorem grants (P : Teller G) : Teller.Grants P
```

Unfolded (`Serves` L120, `live` L114, `Teller` L89, `Funds` L101): $\forall P$ (`Teller G`: kernel choices, two stages, $j$, $\eta>0$, $C$) $\exists i_0\ \forall L\ge i_0\ \forall^{\infty}W\ \exists\kappa>0\ \forall^\infty x$, for all $c,f$, all `StepData` with block side $L$ and $100(1+B(x))\le c$, all `Tube` $T$ with `P.Funds S T`, all forests $F$, stores $A$, and all $U,k,V$:
$$\big(U_e=1\ \forall e\in F.\text{trunks}\big)\ \wedge\ \mathrm{Plot}(A,U,k,V,x,W)\ \Longrightarrow\ \kappa\,t_f(x)^2\,|A|\ \le\ \mathrm{assessed}_A(T,x,U,Q(U,k),V).$$
FORMAL (comment at L127): "energy per seed, before tails in output channels and before reusing Θ for any E input extension. This alone NOT enough to start expansion."
`points_grant` (`SM/Oriented.lean` L37, used): the same with conclusion `PointCharge T x W κ` (L29) and $0<W$, $0<x$, $0<t_f$.
`notation_ticket` (`Pressure/Seeds.lean` L166, used): for `B : Directed G I Z K Q`, `Ringing K F W`, and each stage pair $(j,i)$ with `C.first` $\le i\le j\le i+1$: $\exists\mu>0$ (depending on $(j,i)$) $\forall N,m,p$ with $m<N$, $J(m+1)=j$, $J(m)=i$, $S=$ `op m p`, $T=$ `ships B N m p`: slice ∧ `Plot X Y k V (hatBeta m) (F j i)` ⇒ $\mu\,t_{m+1}^2\,|X|\le\mathrm{assessed}_X(T,\hat\beta_m,Y,Q(Y,k),V)$.

Components (FORMAL, `YM/Bid/Energy.lean`; proofs `YM/Work/E01.lean` L289, `E02` L132, `E03` L228, `E04` L282, `E05` L211, `E06` L413, `E07` L115, `E08` L342, `E09` L113, `YM/Next/FLUCTUATIONS/Bare.lean` L64; every conclusion except that of `E02` has the form `P.Serves L W …`; `E02` (L49) is stated for all $(c,f,S)$ with given kernel, $L$, $J$, $100\,\mathrm{macroR}\le f$, $1<c$, tree slices $U$, all $V$, and `usable` tags; `E04`, `E06`–`E08`, `EBare`, `E09` are implications from the earlier contracts):

| contract | content | L |
|---|---|---|
| `E01` | `Payments δ`: $\text{tides}(\delta)\subseteq\text{hit}$, $|\text{flags}|\le4|\text{tides}(t_c)|$, $|\text{tides}(\delta)|\le K|\text{spend}|$, $|\text{outs}|\le KB^4|A|$, $|\text{hit}|\le KB^4|\text{spend}|$; `MacroStore`: macro-patch charge $=\sum$ multiplicity × `toll` | L27–41 |
| `E02` | `Cops`: $\mathrm{ch}(U_e(\mathrm{replica}V)_e^{-1})\le\gamma\cdot\mathrm{port}+\mathrm{wire}$ on tree-gauge slices | L44–52 |
| `E03` | `Allowance`: row/column sums and range $\le B/50$ of the transport kernels $\Phi,\Phi',N$ | L61–67 |
| `E04` | `LaneCounts`, `Maximum`: $\lVert\mathrm{shorten}\rVert\le A t$ when kept; $\lVert\mathrm{vision}\rVert,\lVert M_w\rVert\le Ct_f$, $\lVert M_v\rVert\le Ct_f/L^2$ | L74–91 |
| `E05` | `Crowds`: $t_c<\mathrm{ch}(V_p)\le\delta\Rightarrow \tfrac{c_{\rm direct}}4t_c\,\mathrm{ch}(V_p)\le\text{workC}$; $\mathrm{ch}\le t_c\Rightarrow-Bt_c^4\le\text{workC}$; $\mathrm{ch}>\delta\Rightarrow-c_{\rm linear}t_c\mathrm{ch}\le\text{workC}$ | L94–101 |
| `E06` | `Seals`: $\tfrac{c_{\rm linear}}2t_f\sum_{p\in\text{costs},\,\mathrm{ch}>t_f}\mathrm{ch}(U_p)+d\,t_f^2\,|\{p\in\text{costs}:\mathrm{ch}\le t_f\}|\le$ `tally`; $\tfrac{\rm penalty}{8}\sum_{\text{aisles}}\mathrm{wire}^2\le$ `talli` | L103–110 |
| `E07` | `Lapse`: lower bound of the linear works on hit cells by $c_{\rm linear}t_c\sum_{\text{tides}(\delta)}\mathrm{ch}(V_p)$ minus seed-proportional terms | L121–130 |
| `E08` | `Stitches`: for $p\in$ outs, $p\notin$ hit: a gauge with $\mathrm{ch}\le C B^{10}T_{\rm large}$ on radius $2B/5$, for $V$ and for $U$ | L134–140 |
| `EBare` | `Belly`: $\forall\varepsilon>0$: linear works on unhit cells $\ge-\varepsilon t_f^2|A|$ | L142–148 |
| `E09` | assembly ⇒ `Grants` | L151 |

**5.3 Insertion into the integral (FORMAL, `YM/Next/FLUCTUATIONS/Sector.lean` L52–95, L229; `SM/Grant.lean` L28–66; `SM/Oriented.lean` L29–35; used).**
`crownGap` (L52) $=\sum\mathrm{crown}^{\rm up}(U)-\sum\mathrm{crown}^{\rm down}(V)$; `unassigned A` (L56) = (all six works) − `assessed`; `incoming` (L64) $=\ell(U,k)\,\mathrm{noise}_\beta(Q,V)\,e^{-\beta\,\mathrm{crownGap}}$; `outgoing A` (L68) $=\ell(U,k)\,e^{-\beta\,\mathrm{unassigned}_A}$; `prefactor` (L71) $=Z_{\rm pen}(\beta)^{-|\text{bonds}(c)|}$; `onSector` (L74) $=\{a:\mathrm{Plot}(A,\mathrm{drape}\,a,k,V,x,W)\}$.

$$\texttt{peel\_eq (L79)}:\quad \mathrm{incoming}=\mathrm{prefactor}\cdot e^{-\beta\,\mathrm{assessed}_A}\cdot\mathrm{outgoing}_A .$$

`earn S G x κ β m` $=\mathrm{prefactor}\cdot e^{-\beta\kappa t_f^2m}$ (Grant L28).
`peel` (Sector L229): if `P.Funds S T`, $\beta\ge0$, the pointwise bound of 5.2 holds on `onSector A F x W k V` for all $k$, and $g(k,\cdot)\ge0$ is integrable for every $k$, then `onSector` is measurable, both integrands are integrable, and
$$\sum_k\int_{\rm onSector}g\cdot\mathrm{incoming}\ \le\ \mathrm{earn}(|A|)\ \sum_k\int_{\rm onSector}g\cdot\mathrm{outgoing}_A .$$
`Charged T x W κ` (Grant L34): the same for every `Allocation` column, every $\beta\ge0$ and every multiplier $g\ge0$; `charged_at` (L61); `PointCharge.charged` (Oriented L34).

**5.4 Central sector theorem (FORMAL, `SM/Presented.lean` L140–159 `portionCost`, used).**
`exposed R n` (L33) = `eval` with the cut crown removed from the exponent (`expel` L40: $\mathrm{exposed}=e^{\beta\,\mathrm{cutR}}\,\mathrm{eval}$); `sieve` (L63) $=e^{-\beta\,\langle\sum\mathrm{crown}^{\rm down}(V)\rangle}$;
`cutEntry D F T R A V` (L145) $=\mathrm{sieve}\cdot\mathrm{column}_A(\mathrm{exposed}\cdot\mathrm{enters})$; `leftOver` (L140) $=\mathrm{sieve}\cdot\mathrm{column}_A(|\mathrm{exposed}|\cdot\mathrm{leaves}_A)$; `enters` $=\ell\cdot\mathrm{noise}\cdot e^{-\beta\langle\mathrm{crownGap}\rangle}$, `leaves A` $=\ell\cdot e^{-\beta\langle\mathrm{unassigned}_A\rangle}$ (`SM/Oriented.lean` L167–183).

```lean
structure PortionCost (D : Allocation G S x W) (F : Forest S.ratio) (T : Tube G S) (κ : ℝ) (R : Rep G f) : Prop where
  envelopes A : Envelope (cutEntry D F T R A) ∧ Envelope (leftOver D F T R A)
  total V : S.push R.beta R.eval V = ∑ A, cutEntry D F T R A V
  each A V : output D F R.beta R.eval A V = cutEntry D F T R A V
  cost A V : ‖cutEntry D F T R A V‖ ≤ earn S G x κ R.beta A.shares * leftOver D F T R A V
theorem portionCost {σ C Λ δ w : ℝ} {R : Rep G f} (h : PointCharge T x W κ) (hT : P.Funds S T)
    (hR : R.Lawful σ C Λ δ w) (hl : 0 ≤ R.beta) (ht : Fits T R x) (F : Forest S.ratio)
    (D : Allocation G S x W) : PortionCost D F T κ R
```

`Fits T R x` (L58): $R.\text{path}=T.\text{up}$, $R.\text{clip}=T.\text{high}$, $R.p.t=t_f$. The proof uses `lawful_gi` (L109): `Lawful` ⇒ `R.eval` gauge invariant.

**5.5 Size of the suppression (FORMAL, LFR `Delay.lean` L35–48, `Bills.lean` L34–43; `seed`, `earned` used).**
$y=\hat\beta_f$, $g=y^{-1/2}$, $p=P_f$, $t_f=g\,p$ (`fi` L46), $y g^2=1$ (`yg2` L48). `seed x κ β m` $=\beta\kappa t_f^2m$; `earned`: $y>0$, $\beta\ge y/2$, $\kappa\ge0\Rightarrow \tfrac\kappa2P_f^2m\le\mathrm{seed}$. DERIVED (`earn`, `SM/Grant.lean` L28; `earned`): $\mathrm{earn}(m)\le\mathrm{prefactor}\cdot e^{-\kappa P_{f}^2m/2}$ for $\beta\ge y/2$.

**5.6 Gaussian change of variables on the active links (FORMAL, GSC `Change.lean` L63–137 `authorized_change`, used).**
`dyed C m Y z` (L63): with $g=\beta_R^{-1/2}$, $a=m(Y)+g z$, $U=\mathrm{physical}(A,F,V,Y,\mathrm{tape}\,a)$:
$\mathrm{dyed}=\mathrm{reserve}\cdot\mathrm{doors}\cdot\mathrm{bill}(A,k,U,V)\cdot\ell(U,k)\cdot\mathrm{exposed}(U)\cdot\exp\big(-\beta_R\langle\mathrm{residual}\rangle+\mathrm{adjustment}\big)$.
`Permitted` (L95): $C$ positive definite (`nativePos`), $\beta>0$, $m$ measurable, `Standing` (4.5), `LocalRatio J`, $0<d$, $4d<J.\text{radius}$. `cloud C` (GSC `Gaussian.lean` L31) = law of $N(0,C)$.

```lean
  result : (∫ a, D.portion A F V (fun k a => exposed R (till x) (F.drape a) * enters T R.beta x k V (F.drape a)) k a ∂F.order G) =
    prefactor S G R.beta * J.scale ^ Fintype.card (Active A x F) * chartCost C (coupling R.beta) *
      ∫ Y, (∫ z, dyed T x V k A R W F D q J d C m Y z ∂cloud C) ∂piHaar G (Frozen A x F)
theorem authorized_change … (hp : Permitted x V k A F D J d R.beta C m) … (h : R.Lawful σ n Λ δ l) (hT : P.Funds S T) :
    Licenses T x V k A R W F D q J d C m
```

`Licenses` (L127) also contains integrability of `dyed` in $z$, and jointly in $(Y,z)$ w.r.t. Haar(Frozen) ⊗ `cloud C`.

**5.7 Bound of the large-field (packet) letter (FORMAL, E6 `Steam.lean` L36–56, `Revenue.lean` L23, L99 `steam_prices`, used).**
`existSeeds A O` (Steam L27): $A.\text{place}\subseteq X.\text{seeds}.\text{place}$ and $A.\text{flags}=\mathrm{flags}_{t_c}(V)$ on $A.\mathrm{dome}(O\cdot B)$.
`steam` (L42) $=e^{\mathrm{steamLog}}\cdot\mathrm{Contract.order}\cdot\mathrm{tickets}\cdot\mathrm{profiles}\cdot\mathrm{enforce}_a(u)$ on the $300B$/$304B$ stencils of $A$; `steamLog` (L36) $=-\beta_R(\mathrm{quoteNear}+\mathrm{far\_bills})+\sum\mathrm{condensation}+\sum\mathrm{gentry}-|\mathrm{pens}|\log(\mathrm{measure\_g})$; `vapors` (L49): $\mathrm{steam}\ge0$; `steam_le` (L55).
`Pack X R Ñ l W a A v` (Revenue L23) $=\mathrm{steam}$ if `existSeeds A 300`, else $0$.

`steam_prices`: $\forall P,D,L$ (`D.Branches`), `LocalRatio Ñ`, $a,A,W>0$, $\eta,r,Q,Y,\gamma,k,\mu$ with $\gamma k\le a$: $\exists C\ge0\ \forall^\infty x$, for all $c,f,S,T,F$ and coats $X$ with $X.x=x$, $S.\text{patch}=D$, block side $L$, `Rotator` for $X$ and `X.blank`, $X.\text{width}=k$, `ShellAccess S G x W k γ`, `PointCharge T x W μ`, `Maximum A T x v` $\forall v$, and all $R$ with `Intake P T x R`, all stores $B$, all $l,u$:
$$|\mathrm{Pack}_X(R,\tilde N,l,W,a,B,u)|\ \le\ \exp\Big(\big(C\,\mathrm{bill}(x)^5-\beta_R\,\mu\,t_f^2\big)\,|B|\Big)\qquad(=\texttt{Packets.income 1 (C·bill^5) (β μ t²) |B|}).$$

**5.8 Remainder bills not reached by the headlines (FORMAL; status "outside" unless marked).**
- `annulus_pay` (LFR `Annulus.lean` L47, **used**, consumer `YM.PhysicalNext.InteractingRank.Wax.spun`): $\forall P,L,W>0,K,D$ $\exists C\ge1$, $e:\mathbb R\to\mathbb R$ with $e\ge0$ eventually and $(1+B(x))^n\,y\,e(x)\to0$ $\forall n$, such that eventually in $x$, for all $(c,f,S,T)$ with $S.\text{patch}.L=L$, $100(1+B(x))\le c$, `P.Funds S T`, and stores $O,A$ with `Wide O A D x W U k V` (LFR `Clean.lean` L48: the Plot conditions of $A$ on $O.\mathrm{dome}((D+5)B)$) on a tree slice: $\exists a$ (`Directions`, zero on tree links) such that for all windows $Q,H$ with `H.selects Q`, `Q.annulus O A D B`: `Q.charts U V a C x`, `H.written T x k V a`, and $Q.\mathrm{work}-H.\mathrm{extract}(a)\ge-e(x)\,|O|$; `H.written T x k V a'` and the same inequality for every $a'$ with `H.charts U V a' K x`.
- `shell_billed` (LFR `Haar.lean` L100): $\exists D>0\ \forall s>0$: $h(G.\mathrm{shell}\,s)\le Ds^{\dim G}$.
- `hole_price` (LFR `Bills.lean` L66): $\forall\kappa>0,H\ge0,n$: eventually in $x$, for all $S$ with block side $L$, $A$, $F$, mode $m$, $\beta\ge y/2$: $e^{\mathrm{coin}(x)|A|}\cdot\mathrm{hole}(F,A,x,s_m)\le e^{\mathrm{seed}(x,\kappa,\beta,|A|)/2}$, $\mathrm{coin}=H(1+B)^n(1+\log y)$ (L60).
- `lease` (LFR `Leases.lean` L118): $\forall P,L,W>0$ $\exists C,\gamma>0$, $D_m\ge1$: (for every mode, step $S$ with `S.patch.Branches S.kernel G`, $x$ with $y(x)>1$, allocation, forest, $V$) $\mathrm{rent}\ge0$, $\sum_A\mathrm{rent}(A)\le1$; and $\forall\kappa,\sigma,B>0$, $H\ge0$, $n$: eventually in $x$, $y>1$ and `PaidHere T x W κ σ B C γ H n D` (L77) for all $(c,f,S,T)$ with $S.\text{patch}.L=L$, $100(1+B(x))\le c$, `P.Funds S T`.

## 6. Polymer / cluster combinatorics

All FORMAL, `YM/Ac/*.lean` and AS; used. Index set $\iota$ arbitrary; supports $X:\iota\to$ finite subsets of the lattice of side $n$. FORMAL (module comment `AS/Basic.lean` L6–12): all series bounds are "unconditional absolute sums over actual addresses"; "No positivity of a physical amplitude is implicit."

**6.1 Hit condition.** `Ac.Hit X M f a γ` (`YM/Ac/Tree.lean` L12): $\forall x$: $\mathrm{SumBudget}\big(i\mapsto\mathbf 1_{x\in X_i}f_ie^{aN_M(X_i)},\gamma\big)$.
`Trees.Ready X B w a γ δ q` (`AS/Forest.lean` L31): $\gamma>0,\ \delta>0,\ 4(2B+1)^4\gamma/\delta\le q<1,\ w\ge0$, `Hit X B w (a+δ) γ` (`degreePrice`, `stretch`, `AS/Weigh.lean` L50–52; `ballCost` in `AS/Animals.lean`).

**6.2 Distinct connected sets.** `Ac.meets`, `chain`, `Spark X s` (`YM/Ac/Nodes.lean` L15–17, L49): $s\ne\emptyset$ and connected under overlap of supports. `Ac.forest` (`Tree.lean` L89): $a\ge0$, $f\ge0$, `Hit X M f (a+1) γ`, $(2M+1)^4\gamma\le1$, $\gamma\ge0$ ⇒ $\forall x$:
$$\sum_{s\ \mathrm{Spark},\ x\in\cup_{i\in s}X_i}e^{aN_M(\cup_sX)}\prod_{i\in s}f_i\ \le\ e^\gamma-1 .$$
`touch_tail` (`AS/Distinct.lean` L245): under `Ready`, $\sum_{s\ \mathrm{Spark},\ x\in\cup X_s,\ |s|\ge m+1}\prod_{i\in s}w_ie^{aN_B(X_i)}\le\gamma q^m/(1-q)$.

**6.3 Ursell coefficients and tree bound.** `blocked X i j` $\iff i=j\ \vee\ X_i\cap X_j\ne\emptyset$ (`AS/Ursell.lean` L22). For $z:\alpha\to\iota$: `pot R z` = pairs $\{i,j\}$ with $R(z_i,z_j)$ (L32); `coefficient R z` $=\varphi(z)=\sum_{g\subseteq\mathrm{pot},\ g\ \text{connected spanning}}(-1)^{|g|}$ (L35; `mass`, `AS/Graph.lean` L29).
`Graph.pay` (`AS/Graph.lean` L113): $|\varphi|\le\#\{p:\ \texttt{sprouts}\ T\ p\}$ (tree parent maps).
`trees_afford` (`AS/Weigh.lean` L192): $\gamma,\delta>0$, $w\ge0$, `Hit X B w (a+δ) γ` ⇒ $\sum_{p}\sum_{z}\text{forestWeight}(Y,p,z)\le e^{\delta N_B(Y)}\,(4(2B+1)^4\gamma/\delta)^m$.

**6.4 Cluster tails.** `Clusters ι` $=\Sigma_m(\mathrm{Option}(\mathrm{Fin}\,m)\to\iota)$, $|z|=m+1$ (`AS/Clusters.lean` L28–29); `clusters R w z` $=|\varphi(z)|\prod_iw_{z_i}/(m+1)!$ (L34); `Tests R X`: $R(i,j)\Rightarrow X_i\cap X_j\ne\emptyset$ (L59).
`log_hit_tail` (L224): `Tests`, `Ready X B w a γ δ q`, $a\ge0$ ⇒ $\forall m,x$:
$$\sum_{z:\ |z|\ge m+1,\ x\in\cup X_{z}}\frac{|\varphi(z)|}{|z|!}\prod_iw_{z_i}\,e^{aN_B(\cup_iX_{z_i})}\ \le\ \frac{\gamma q^m}{1-q}.$$

**6.5 Exact Mayer identity (central cluster-expansion theorem; `AS/Log.lean` L114 `Gas.price_log`).**
`separated`, `value R w s` $=\mathbf 1_{s\ R\text{-separated}}\prod_{i\in s}w_i$, `Hard R` (reflexive, symmetric) (`AS/Gas.lean` L11–18); `total` $=\sum_{s\ \text{finite}}$ `value`, `term R w z` $=\varphi(z)\prod w_{z_i}/|z|!$, `logSum` $=\sum_z$ `term` (`AS/FiniteLog.lean` L22–26).

```lean
theorem price_log (hr : Hard R) {n : Side} (X : ι → Support n) (B : ℕ)
    (ht : Tests R X) {a γ δ q : ℝ} (ha : 0 ≤ a)
    (h : Ready X B (fun i => ‖w i‖) a γ δ q) :
    SumBudget (fun s => ‖value R w s‖) (Real.exp ((n.val^4:ℕ)*γ)) ∧
    SumBudget (fun i => ‖term R w i‖) (((n.val^4:ℕ)*γ)*(1-q)⁻¹) ∧
    Real.exp (logSum R w) = total R w ∧ 0 < total R w ∧ Real.log (total R w) = logSum R w
```

$w:\iota\to\mathbb R$ is signed; smallness is imposed on $|w|$ only.

**6.6 Removing a region.** `cut X Y w` $=w_i\mathbf 1_{X_i\cap Y=\emptyset}$, `missing X Y w z` $=$ `term` if $\cup X_z\cap Y\ne\emptyset$, else $0$ (`AS/Absence.lean` L24–25). `restores_log` (L69): $X_i\ne\emptyset$, $a\ge0$, `Ready X B |w| a γ δ q`; with $p=\sum_z\mathrm{missing}$, $C=|Y|\gamma/(1-q)$:
$$\mathrm{total}(\mathrm{cut}_Yw)=\mathrm{total}(w)\,e^{-p},\qquad |p|\le C,\qquad e^{-C}\le\frac{\mathrm{total}(\mathrm{cut}_Yw)}{\mathrm{total}(w)}\le e^{C}.$$

**6.7 Reconnection bound (Mayer-type bound for forced letters; `AS/Omissions.lean` L48 `OmitClusters.restore`, `AS/Copies.lean` L26–31, L76).**
`Reps ι` = finite set $s\subset\iota$ with multiplicities $n_i+1$; `manyW w r` $=\prod_{i\in s}w_i^{n_i+1}/(n_i+1)!$; `card r` $=\sum(n_i+1)$; `connected X x w r` $=\mathbf 1[\mathrm{Spark}_X(s)\wedge x\in\cup_sX]\,\mathrm{manyW}(w)(r)$. `Atoms κ ι` $=\kappa\oplus\mathrm{Clusters}\,\iota$; `grade` $=d$ on $\kappa$, `clusters R u` on clusters; `test` $=Y$ on $\kappa$, $\cup X_z$ on clusters; `restores r` $\iff$ $r$ contains a $\kappa$-letter (`Omissions.lean` L31–37).
Hypotheses: $u,d\ge0$; $X_i,Y_i\ne\emptyset$; $t\ge1$; $0\le\sigma<1$; $\mu\ge0$; $A\ge0$; $\delta'>0$; `Tests R X`; `Ready X M u (A+δ') γ δ q`; `Hit Y M d (A+δ') c`; $\frac{t e^{\mu}}{1-\sigma}c+\frac{t}{1-\sigma}\frac{\gamma}{1-q}\le\eta$; $0<\eta\le\sigma$; `degreePrice M η δ'` $\le q'<1$. Conclusion, $\forall x,m$:
$$\sum_{r:\ \mathrm{restores}\ r,\ \mathrm{card}\,r\ge m}e^{A\,N_M(\cup_{r}\mathrm{test})}\ \mathrm{connected}_{\rm test}(x,\mathrm{grade})(r)\ \le\ t^{-m}\,e^{-\mu}\,\frac{\eta}{1-q'} .$$

**6.8 Packets of seeds and the grant (FORMAL).** `Seed S` = fine plaquette ⊕ coarse bond ⊕ coarse site (`AS/Packet.lean` L39); `skin l B i` $=\mathrm{halo}_{lB}(\text{points}(i))$ (L71); `connected S l B A` $\iff$ `Spark` of the seed set of $A$ under overlapping skins (L75–77); `support_reads` (L91): packet support $=A.\mathrm{dome}(lB)$.
`income C spend gain m` $=Ce^{(\text{spend}-\text{gain})m}$ (`AS/Charge.lean` L22); `fit L l B a spend gain q` (L34): $a\ge0$, $\text{stepCost}^2e^{\text{spend}-\text{gain}+a\cdot\text{seedCover}(l)}\le q<1$; `totalCharge L C l B q m` $=\text{hitCost}\cdot C\,q^{\max(1,m)}/(1-q)$ (L37).
`packet_hit` (L108): $C\ge0$, `fit`, $0\le w_A\le\mathrm{income}(C,\text{spend},\text{gain},|A|)$ on connected $A$ ⇒ `Hit (A ↦ A.dome(lB)) B (w·1_connected) a (totalCharge L C l B q 0)`.
`hatWin μ u x` $=\mu\,u\,P_f^2$, `retained` $=e^{-\mathrm{hatWin}/2}$ (`AS/Delay.lean` L28–30); `credit β μ x` $=\beta\mu t_f^2$, `Earned T μ x W` = pointwise bound of 5.2 with constant $\mu$ (`AS/Grants.lean` L44–48).

`Grant.order` (`AS/Grants.lean` L52, used): $\forall P\ \exists n\ \forall L\ge n\ \forall^\infty W$: $0<W$ and $\exists\mu>0\ \forall l,d\in\mathbb N\ \forall u>0,a\ge0,D\ge0,z<2\ \forall^\infty x$: $y>0$; `Earned T μ x W` for all admissible $(c,f,S,T)$; and $\forall\beta\ge u\,y$, $\forall\,\text{spend}\le D\,\mathrm{bill}(x)^dP_f^{z}=:\text{cost}$, $\forall\,0\le C\le e^{\text{cost}}$, with $M=\mu uP_f^2$, $q=e^{-M/2}$:
$$\texttt{fit}\ L\ l\ B(x)\ a\ \text{spend}\ (\beta\mu t_f^2)\ q\qquad\wedge\qquad\forall m:\ \mathrm{totalCharge}(L,C,l,B,q,m)\le e^{-\frac M4\max(1,m)} .$$
`Buy.quote` (`AS/Buy.lean` L31): gain $=\beta\mu t_f^2$, markSeed $=\tfrac\mu2uP_f^2$, packetRatio $=e^{-\text{markSeed}/2}$, rootHit $=e^{-\text{markSeed}/4}+\gamma$, $q=1/2$. `Buy.quoted` (L67): eventually in $x$ these satisfy `Costs.Buy` (`AS/Mixed.lean` L47) for all $\beta\ge u\,y$ under $C\le e^{\rm fee}$, $\text{spend}+2\varepsilon\,\text{extra}\le\text{fee}=D\,\mathrm{bill}^dP_f^{z}$, $0\le\gamma\le\delta/(16\,\mathrm{ballCost}(B))$.
`mixed_hit` (`AS/Mixed.lean` L155): `Hit` for finite sets of letters of the mixed alphabet `Stores S ⊕ ι` (L65) with budget `Costs.ceiling m k r T` (L61) $=\mathrm{extract}(\varepsilon,k,T,\text{markSeed}\cdot r)\cdot\mathrm{treeYield}(\text{rootHit},q,m)$ (`AS/Reserves.lean` L29, L95).

## 7. Production and bound of the $K_i$ in one step (headline route)

All items FORMAL and **used** unless marked.

**7.1 Input (E6 `Intake.lean` L23–59).** `Intake P T x R`: `Funds`, `Fits T R x`, $R$ `Lawful` with $\Lambda=2P_f$ (`loopBill`), $\delta=y^{-11/10}$ (`incomingE`), $w=e^{-P_f^{1/5}}$ (`incomingK`), $y>1$, $R.p.B=B(y)$, $\beta_R\in[y/2,2y]$. `Intake.allocation` (L57): `PointCharge` ⇒ `Charged` ∧ `PortionCost` for every forest and allocation. `intake_at` (L72): a level-$(m+1)$ `Rep` with `Lives` and $\beta\in$ band satisfies `Intake` at $x=\hat\beta_m$.

**7.2 Alphabet (E6 `Batch.lean` L28–47, `OptionCost.lean` L29, `Depot.lean` L36–65, `Alert.lean` L24–79).**
`Head S` = `Stores S` ⊕ ℕ ⊕ `LogIndex` ⊕ `WarningAt`; `Molecule S` = finite set of `Head`. `Coat.vertex` (Batch L41):

| letter | amplitude | pointer |
|---|---|---|
| packet $A$ | `Pack` if `Packets.connected S m B A`, else $0$ | `Revenue.lean` L23 |
| incoming forced index $p\in\mathbb N$ | `bag` $=K_p(\mathrm{input}\,u)\cdot\mathrm{enforce}_{2a}(u)$ | `Depot.lean` L36 |
| `LogIndex` | `raiseAir` $=e^{\mathrm{farLog}}-1$ | `Depot.lean` L60–65 |
| `WarningAt` | `detect` (`mayor`: $\mathrm{enforce}\cdot(\mathrm{rawStorm}-1)$ away from seeds; `aura`: $\mathrm{cone}_a(u_e)-1$ on hot links away from seeds) | `Alert.lean` L72–79 |

**7.3 Per-letter bounds (E6 `Issue.lean` L73–99 `Target.issue`, `Batch.lean` L82–102).**
`Target.issue`: $\exists n\ \forall L\ge n\ \forall^\infty W$: $0<W$, $\exists\mu>0\ \forall D$ (`Patch`, `Branches`) $\exists o$ (`Order G W`), $C\ge0$, $\forall^\infty x\ \forall c,f,S,T$ with $S.\text{patch}=D$, `Works P L x S T`: `GrantBodies W x μ L R o C T` and $\forall K$: `Intake P T x K` → `Stamp T` → `Invoices W x μ L R o C T K`.
`Invoices.vapors` (L78–88): $\exists k:\mathbb N\to\mathbb R$, $y:\texttt{LogIndex}\to\mathbb R$, $E\ge0$ with `Sales` (weighted hit budget of the optional letters, goal $y^{\text{rate}}$) and, for every coat with $X.x=x$, width $o.K$, `manifest`:
$$|\mathrm{bag}_i|\le k_i,\qquad |\mathrm{farLog}_p|,|\mathrm{raiseAir}_p|\le y_p,\qquad |\mathrm{Pack}_A|\le e^{(C\,\mathrm{bill}^5-\text{gain})|A|},\qquad \mathrm{dice}(\mathrm{catastrophe}_{\xi,\beta}(v))\le E^{|v|},$$
and all `detect` letters of $v$ nonzero at $z$ ⇒ $z\in\mathrm{catastrophe}(v)$. Proof terms (L100–170): `Grant.order`, `steam_prices`, `alarm_bills`, `Target.pay_for`.
`Target.costs L μ β x C` (`OptionCost.lean` L83) $=$ `Buy.quote` with $u=\tfrac12$, cap $1$, spend $C\,\mathrm{bill}^5$, $\gamma=y^{\text{rate}}$, $-\tfrac12<\text{rate}<0$ (L74–75, L81); `pay_for` (L86): eventually `Buy` for all $\beta\ge y/2$.
`Cash` (Batch L82) = the data $(\text{alarms},v,w)$ with field `quotes` = the four bounds above; `circulates` (L99): `Invoices` ⇒ `Nonempty Cash`.

**7.4 Rare Gaussian events (E6 `Many.lean` L26, L89; `ResponsePrice.lean` L28–36, L65).**
`sweep A` = `multivariateGaussian 0 A`. `rectangle`: $A\succeq0$, $v^\top Av\le M|v|^2$, $s\ge0$ ⇒ $\mathbb P(\forall i\in X,\ |z_i|\ge t)\le2^{|X|}e^{(-st+Ms^2/2)|X|}$.
`catastrophe ξ β u` (L28), `dice` (L31), `shocks` (L33). `alarm_bills` (L65): $\forall k\ \exists E$ with `Rate G L k E` (E6 `Numerics.lean` L22: $\forall v>k$, $|E(x)|\le y^{v}$ eventually) and eventually $\mathrm{dice}(\mathrm{catastrophe}_{\xi,\beta_R}(v))\le E(x)^{|v|}$.

**7.5 First gas (E6 `Manifesto.lean` L28–32, `Matter.lean` L22–41, `Density.lean` L35, L49; NL `Sward/Greenbelt.lean` L36–110).**
`roster p` = store of all seeds of the packet letters of $p$; `ground` = union of letter footprints; `joints T R d b Z`: every $p\in Z$ is `Spark` of footprints and grounds are pairwise disjoint; `covers X Z`: $\bigcup_{p\in Z}\mathrm{roster}(p).\text{flags}=\mathrm{flags}_{t_c}(V)$.
`ejections Z` $=\mathbf 1[\mathrm{joints}(Z)\wedge\mathrm{covers}(Z)]\prod_{p\in Z}\mathrm{proceedsA}(p)$. `Matter.real_push` (Density L49), for a coat $X$, a record `H : Cash W X.x μ L Q o C T R` (7.3) and `X.width = o.K`, with $V=X.V$:
$$\sum_{Z\ \text{finite set of molecules}}\mathrm{overhead}\cdot\mathrm{ejections}(Z)=\mathrm{push}_{\beta_R}(R.\mathrm{eval})(V)\qquad(\texttt{HasSum}).$$
`render` (Density L35, same hypotheses): $\sum_{p}\mathrm{overhead}\cdot\mathrm{receiptM}(p)=\mathrm{push}_{\beta_R}(R.\mathrm{eval})(X.V)$ (`HasSum` over single molecules $p$); DERIVED (proof body L36–43; `trace` L24): the sum is first identified with $\sum_A\mathrm{cutEntry}_A(V)$ for $D=$ `profiles`, then `PortionCost.total` is applied.
`overhead` $=\mathrm{levy}\cdot\mathrm{deducted}$ (E6 `Amass.lean` L26); `levy` $=\mathrm{prefactor}\cdot e^{v|\text{sites}(f)|}\cdot\mathrm{stone}$, `deducted` $=\mathrm{measure\_g}^{|\text{free links}|}e^{-\frac12\log\det(\text{plate})}$ (E6 `Fact.lean` L80–85); `overhead_pos` (Density L61).
NL: `Reserve S` = independent forest per coarse site (L36); `poolA` = average over reserves of `proceedsA` (L79); `festival Z` $=\mathbf 1[\mathrm{joints}\wedge\mathrm{permitsA}]\prod_{p\in Z}\mathrm{poolA}(p)$ (L82); `repays` (L86); `organizes` (L102): $\sum_Z\mathrm{overhead}\cdot\mathrm{festival}(Z)=\mathrm{push}_{\beta_R}(R.\mathrm{eval})(V)$.

**7.6 Thin / thick species (E6 `Colony.lean` L26–41; NL `Cadre/Sprung.lean` L27–41; `Cadre/Toll.lean` L45).**
`ThinP` $=\{p:\ \text{support}\ne\emptyset,\ \mathrm{roster}(p).\text{flags}=\emptyset\}$; `ThickP` $=\{p:\ \text{support}\ne\emptyset,\ \mathrm{roster}(p).\text{flags}\ne\emptyset\}$. Supports `smallAt`, `largeAt`; `tall A` $=\cup_{i\in A}$ `largeAt i`; `inventory A` $=\cup_{i\in A}$ flags.
`bankedPool A` $=\mathbf 1[\mathrm{inventory}(A)=\mathrm{flags}_{t_c}(V)]\cdot\mathrm{value}_{\text{blocked}}(\text{depositsPool})(A)$; `inletPool (A,U)` $=$ `bankedPool A` · $\mathrm{value}_{\text{blocked}}(\mathrm{cut}_{\mathrm{tall}A}\,\text{entriesPool})(U)$.
`coast_inPool`: $\sum_{(A,U)}\mathrm{overhead}\cdot\mathrm{inletPool}(A,U)=\mathrm{push}_{\beta_R}(R.\mathrm{eval})(V)$.

**7.7 Smallness (E6 `Fire.lean` L26–41, `Threshold.lean` L25–104).** `gross`, `goods` (L25, L37): `Hit` of `largeAt` / `smallAt` with weights `ours m k r t` at any exponent $\le Q.\exp$ and budget `ceiling m k r t`. `thinPay k` = `ours 0 k 0 0`, `broadPay k` = `ours 0 k 1 0` (L50–51); `errorPaid` (L57): $\lVert\text{entries}_i\rVert\le\text{thinPay}$, $\lVert\text{deposits}_i\rVert\le\text{broadPay}$.
`quantum m k r t` $=$ `(Q.costs L μ 1 x 0).ceiling m k r t`; `mark` $=$ markSeed; `quantum_form` (L67): $\mathrm{quantum}(r)=\mathrm{quantum}(0)\,e^{-\text{mark}\cdot r}$; `overture k` $=\mathrm{quantum}(0,k,0,0)$; `mergeScale` $=20\cdot$`overture`; `tempo` (L76): `Rate G L Q.rate mergeScale`; `certify` (L89).
`Renewed j a δ δ' H` (Fire L26): `Ready smallAt B (thinPay j) (a+δ') (overture) δ (1/2)`; `Hit largeAt B (broadPay j) (a+δ') (quantum 0 j 1 0)`; `degreePrice B mergeScale δ'` $\le\tfrac12$; mergeScale $\le\tfrac12$; $a+\delta'+\delta\le Q.\exp$. `Cash.anew` (L35): `Renewed` holds eventually in $x$ for every `Cash`.
DERIVED (NL `Rent.lean` L53 `hu` inside `eventual_resize`): $\text{mark}=\tfrac\mu4P_f^2$.

**7.8 Mayer resummation of the thin species (NL `Cadre/Toll.lean` L33–87).**
`homesteadPool` $=\mathrm{total}_{\text{blocked}}(\text{entriesPool})$ (L40), `lossesPool A` $=\mathrm{missing}(\text{smallAt},\mathrm{tall}A,\text{entriesPool})$ (L41), `siegePool A` $=$ `bankedPool A` · `homesteadPool` · $\exp\big(-\sum_z\mathrm{lossesPool}_A(z)\big)$ (L42).

```lean
lemma threshold_logPool : Real.log (H.homesteadPool χ V)= logSum H.seam (H.entriesPool χ V) ∧
    Real.exp (logSum H.seam (H.entriesPool χ V))= H.homesteadPool χ V
lemma rampartPool : HasSum (fun A => overhead (prism T α χ o.K V O) R Q.table * H.siegePool χ V A)
    (S.push R.beta R.eval V)
```

$$\mathrm{push}_{\beta_R}(R.\mathrm{eval})(V)=\mathrm{overhead}\cdot e^{\sum_z\varphi(z)\prod \text{entries}/|z|!}\ \sum_{A\subset\text{ThickP}}\mathrm{bankedPool}(A)\ e^{-\sum_{z:\ \cup X_z\cap\mathrm{tall}A\ne\emptyset}\mathrm{term}(z)} .$$

Hypotheses of both lemmas (section variables L20–21, `include p` L66): `H : Cash W α μ L Q o C T R`, `p : Renewed j a δ e H` (7.7). Proof terms: `price_log` (6.5), `restores_log` (6.6), `coast_inPool`.

**7.9 Reconnected forced activities (E6 `Powder.lean` L27–36, `Bulkhead.lean` L28; NL `Cadre/Catkin.lean` L24–72, `Cadre/Aurora.lean` L26–89).**
`Chapter` = `ThickP ⊕ Clusters ThinP`; `Chainbook` = `Reps Chapter`; `bookFoot` = `largeAt` on thick, $\cup X_z$ on clusters; `library r` $=\cup$ `bookFoot`; `colognePool` = `depositsPool` on thick, $-$`trainedPool` ($=-$`term`) on clusters.
`Fresh c` (Powder L35): thick letters have multiplicity one and are pairwise non-`blocked`; every cluster letter meets `tall` of the thick letters.
`smilesPool r` (Aurora L26) $=\mathbf 1[\mathrm{Fresh}\ \wedge\ \mathrm{Spark}(\text{bookFoot})\ \wedge\ \mathrm{statesPool}]\cdot\mathrm{manyW}(\text{colognePool})(r)$.
`canopyPool U` (L31) $=\mathbf 1[\text{Letter.Valid}\ \wedge\ \cup_{r\in U}\mathrm{inventory}(r)=\mathrm{flags}_{t_c}(V)]\prod_{r\in U}\mathrm{smilesPool}(r)$.
`bouquetPool` (Catkin L72), `convoyPool` (Aurora L77):
$$\sum_{U}\mathrm{overhead}\cdot\mathrm{homesteadPool}\cdot\mathrm{canopyPool}(U)=\mathrm{push}_{\beta_R}(R.\mathrm{eval})(V).$$
`excels j r` (Bulkhead L28) $=\mathbf 1[\mathrm{Fresh}\wedge\mathrm{Spark}]\,\mathrm{manyW}(\mathrm{grade}(\text{thinPay}_j,\text{broadPay}_j))(r)$; `excel_boundsPool` (Aurora L89): $\lVert\mathrm{smilesPool}(r)\rVert\le\mathrm{excels}_j(r)$.

**7.10 Bound of the new forced activities (E6 `Bulkhead.lean` L41–98).**
`armK Q L μ x m j` (L41) $=2^{-m}\,e^{-\text{mark}}\cdot\mathrm{mergeScale}_j\cdot(1-\tfrac12)^{-1}$.
`stocks` (L45), `bulkhead` (L61): under `Renewed j a δ e H`, $\forall m$:
$$\texttt{Ac.Hit}\ \big(\mathrm{library}\big)\ B(\alpha)\ \big(r\mapsto\mathbf 1_{m\le\mathrm{card}\,r}\ \mathrm{excels}_j(r)\big)\ a\ \big(\mathrm{armK}(m,j)\big),$$
DERIVED (proof body, `Bulkhead.lean` L48–58): obtained from `OmitClusters.restore` (6.7) with $t=2$, $\sigma=\tfrac12$, $\mu=\text{mark}$, $\eta=\mathrm{mergeScale}$, $c=\mathrm{quantum}(0,j,1,0)=\mathrm{overture}\cdot e^{-\text{mark}}$.
`dictionary_fit` (L78): $\forall\mu>0$, $A\ge0$, $0\le\delta<2$, $j,m$: eventually in $x$, $\mathrm{armK}(m,j)\le\exp\big(-A\,P(x)^{\delta}\big)$, $P(x)=e^{(\log\log x)^2}$ (`Vac.Numbers.P`, `YM/Vac/Treasury.lean` L72).
NL `Rent.lean` L34 `eventual_resize`: for $\mu>0$, a `Forecast` $A$ with $A.\text{hard}\le\mu/16$ and $c>0$: eventually in $x$, $\forall\beta$ in band of $y$: $\mathrm{armK}(0,j)\le c\cdot\max(1,A.\text{coeff})\exp\big(-A.\text{hard}\,(t_f/\beta^{-1/2})^2\big)$ (`Pairing.strong`, `YM/Progress/DIRECTED_RECIPE/Economy.lean` L45).

**7.11 Output in `Rep` format (NL `Cadre/Juveniles.lean` L23–127, `Cadre/Syllabus.lean` L103, `Song/Octet.lean` L71, `Song/Embassy.lean` L74–113; `YM/AnalyticBridge/VERIFIED_RESET_STEP/Trays.lean` L25–40).**
`Leaf` = chainbooks with nonempty inventory; new forced address `cannon i` (L27) $=(\text{support}=\mathrm{library}(i),\ \text{inventory}=\mathrm{inventory}(\text{thick letters of }i),\ \text{extraTest}=\top)$; new $K$ = `fuse` (L39) = `smilesPool` (relabelled by `X.tongs`), padded by zero letters. `collated` (L70): `fuse` gauge invariant, Borel, `UsesFinal` at $t_c$ on its support, nonzero ⇒ `eligible`. `qualified` (L127): `ForcedFamily` at threshold $t_c$. `inundated` (Syllabus L103): $\mathrm{gas}^{\rm new}(V)=\sum_U\mathrm{canopyPool}(U)$.
`chargesOut` (Juveniles L99): `Renewed`, $p.B=B(\alpha)$, $p.a+1\le a$ ⇒ $\exists k\ge\sup|K^{\rm new}|$ with `Ac.Hit (Y^new) p.B k (p.supportExponent+1) (armK Q L μ α 0 j)`.
`summon` (Octet L71): $\sum_z\mathrm{masked}_{t_c}(\mathrm{locate}\,z,\ \mathrm{sequence}_z)(V)=-\log\mathrm{homesteadPool}(V)$ (new regular activities indexed by clusters of thin molecules).
`token` $=\mathrm{prefactor}\cdot e^{v_R|\text{sites}(f)|}\cdot\mathrm{deducted}$ (Embassy L74), `weighty` $=\log(\text{token})/|\text{sites}(c)|$ (L76).
`Song.forward` (Embassy L87). Hypotheses (section variables L29–30, L78–79, `include` L80, L86): two records `H : Cash W s μ L Q o α T I`, `J : Cash W s μ L Q o α T R` with `X : Match.Alliance H J 1 0`; `N : Captain J …`; `p.threshold = temp s`; `p.order ≤ j`; `T.down.Bounds T.low σ C Λ`; `Cash.Renewed n a δ e J`. Statement: `earlyValue (posting p H) T.down T.low p (plusone H X χ γ) R.beta (weighty J χ O) γ V = S.push R.beta R.eval V`; with `earlyValue` $=$ `(frozen …).eval` $\cdot e^{-\gamma\,\mathrm{receipt}}$ (`VERIFIED_RESET_STEP/Evaluation.lean` L18–27):
$$e^{\,\mathrm{weighty}\cdot|\text{sites}(c)|-\mathrm{inChannels}^{\rm down}_{\beta_R}(V)-\mathrm{additive}^{\rm new}(V)}\ e^{-\gamma\,\mathrm{receipt}(V)}\ \mathrm{gas}^{\rm new}(V)=\mathrm{push}_{\beta_R}(R.\mathrm{eval})(V)\qquad\forall V .$$
`Song.loaded` (Embassy L108): under the hypotheses of `forward` and `p.B = radiusB s`, `preExponent p ≤ a`, `Armada Q L μ a s i B j k`, `p.power ≤ ℓ`, `WilsonStartup.Decent T.low p`, `preExponent p / p.B ≤ σ/2`, the new data satisfy `Collection.Local (posting p H) p (plusone …) H' (armK Q L μ s 0 n)` (Trays L35): regular germs `Regular` with `supBounds` and anchored budget $H'$; `ForcedFamily`; `Moves`; forced: $\exists k_i\ge\sup|K_i^{\rm new}|$ with `Ac.Hit Y^new p.B k (p.supportExponent+1) w`, $w=\mathrm{armK}$.

**7.12 From `armK` to the budgets of §2 (FORMAL pieces; assembly DERIVED from the files named).**
- `YM/AnalyticBridge/VERIFIED_RESET_STEP/Opening.lean` L36–43 (`shop`): with $\gamma=\exp(-\mathrm{kGoal}(f,y,\beta))$, $\mathrm{kGoal}=f.\text{rate}\cdot(t(y)/\beta^{-1/2})^2$ (`Economy.lean` L47): $P.g_j\le f.\text{rate}/4\ \Rightarrow\ \gamma\le\exp(-P.g_j\,P(y)^2)\ \wedge\ \gamma\le w(x)$, $w(x)=e^{-P(x)^{1/5}}$ (`YM/Next/SCHEDULE/Dues.lean` L57).
- `YM/Next/SCHEDULE/Post.lean` L43–51 (`price`): $g_i=\min(\text{rate}_{i,i},\text{rate}_{i,i-1})/8$. `Forecast.surplus` (`VERIFIED_RESET_STEP/Currency.lean` L28): $F.\text{rate}<\text{hard}$. NL `Rent.lean` L72 `Pocket.price`: $\text{hard}_{j,i}\le\mu_{j,i}/32$.
- DERIVED (NL `Rent.lean` L7–17 module comment, L34–68): the rate $\propto P_f^2$ of `Move.forced` is taken from `armK` $\le c\cdot$`strong` before passing to the exponent $\delta<2$ of `dictionary_fit`.

## 8. Same identity in abstract form (not reached by the headlines)

FORMAL, `YM/AnalyticNext/CONNECTED_LOG_IDENTITY/` (`verification/module-usage.tsv`: 0 of 402 declarations used).
`gasTerm X I D w s` $=\mathbf 1[\mathrm{Records}\ X\ I\ D\ s]\prod_{i\in s}w_i$ (`Words.lean` L41).
`exclusion` (`Covered.lean` L174): unforced $(X,w)$, forced $(Y,I,d)$, $\sum|d|<\infty$, $X_i\ne\emptyset$, `Ready X B |w| a γ δ q`, $a\ge0$ ⇒ absolute summability of the full gas terms, of `Gas.term`, of `Gas.missing X (∪_A Y) w` for every finite $A$, and of the residual series (L181–184; the identity clauses after L184 were not transcribed).

## 9. Output bounds, locality and decay

- FORMAL (`YM/PCalc/Band.lean` L49–55 `Directed.Move`, used): output of one step $m+1\to m$: `ident` $u.\mathrm{eval}=\mathrm{push}_{v.\beta}(v.\mathrm{eval})$; `forced`: `u.activities.KBound u.p` $\big(\exp(-g(J_{m+1})\,P_{m+1}^2)\big)$, $g>0$ (`PostCost.g`, `YM/PCalc/Loop.lean` L81–89); `δ`: $|\beta_u-\beta_v-\alpha_{N,m}|\le1$.
- FORMAL (`YM/UVNext/COUPLING_RESET/Advance.lean` L78–103, L175, used): `Income.catalog`: output activities `Valid (budget m) δ_m w_m` on the parameter window (`Catalog.valid`, `Catalog.lean` L28–29); `Income.pos`: $0<\mathrm{push}(Q_x.\mathrm{eval})(1)$, $0<\mathrm{push}(Q_x.\mathrm{eval})(V)$; `Remainder.forced`: the `KBound` of `Move.forced`. `advance` (L175): `PricedReset`, $m<N$, `Usable`, `Income`, `Remainder`, input `Curve (budget (m+1)) Q s` with `Lives` ⇒ $\exists d$: `Curve (budget m) T s` and $\forall x\in s$: `Move N m p (T x) (Q x)` ∧ $|d(x)|\le$ width.
- FORMAL (`Band.lean` L65 `Program`, a structure on `B : Directed`; used). Field `advances`: $\forall N,p,m<N$, $l\le u$: every `Curve (budget (m+1)) Q [l,u]` with `Lives` and $\beta\in$ band$(m+1)$ admits `Curve (budget m) T [l,u]` with `Move N m p (T x) (Q x)` for all $x\in[l,u]$. Field `begins`: $\forall N,p\ \exists F$: `Curve (budget N) F (band N)` with $(F\beta).\beta=\beta$, `Lives`, `Starter` on the band. Conditional producers: `program` (`COUPLING_RESET/Stability.lean` L67): `PricedReset B.a η q` ∧ `Supplier B η q` ⇒ `B.Program`; `worksNow` (NL `Roost/Foundry.lean` L59): `G.Simple` and a record `R : Factor A` ⇒ `A.B.Program`. The instantiation of `Factor` was not traced (consumer: `YM.UVExtension.Orchard.ministry`, `verification/declaration-usage.tsv`).
- FORMAL (`YM/Push/LOCAL_SPLITTING/Merge.lean` L147–157 `packBudget`, used; $a$ = supportExponent of the budget point, $\alpha$ = the real argument named `a` in the Lean statement; `Packs` L26: `nonempty`, `separate`, `hits`): $\alpha\ge0$, $b\ge0$, $\forall x$: $\mathrm{SumBudget}(i\mapsto\mathbf 1_{x\in Y_i}e^{aN_B(Y_i)}b_i,\ w)$ ⇒ for every finite $X$:
$$\sum_{q\ne\emptyset:\ \{Y_j\}_{j\in q}\ \text{disjoint},\ Y_j\cap X\ne\emptyset}e^{aN_B(X\cup\bigcup_{q}Y_j)}\ \alpha\prod_{j\in q}b_j\ \le\ e^{aN_B(X)}\,\alpha\,\big(e^{|X|w}-1\big)\quad(\texttt{mergePrice}).$$
- DERIVED (`Activities.lean` L98–104, `Masks.lean` L144, §2): at level $m$ each regular activity anchored at $x$ and each forced activity containing $x$ is weighted by $e^{a\,N_{B_m}(\text{support})}$ in a sum bounded by $\hat g_m^{11/5}$, resp. $e^{-P_m^{1/5}}$ (directly after a step: $e^{-gP_{m+1}^2}$); decay is in units of $B_m=\lceil(\log\hat\beta_m)^2\rceil$ lattice spacings.
- DERIVED (§7.2, §7.9–7.11; E6 `OptionCost.lean` L31, L67–68; `Matter.lean` L22–23): supports of new activities are unions of letter footprints (`areas`, `ground`, `library`), each a halo of radius $l\cdot B$ ($l=$ `Target.halo` $\ge500$) around seeds, incoming forced supports and log-letter stencils; dependence on $V$ outside the support enters only through $\mathrm{flags}_{t_c}(V)\cap$ support (`UsesFinal`, `Juveniles.collated` L70).
- DERIVED (`verification/module-usage.tsv`; one-line module headers only): `YM/SectorNext/RECONNECTED_LOCALITY` 53 of 957 declarations used (in `Gaussian`, `Radiance`, `Snug`, `Gram`); `YM/SectorNext/GAUSSIAN_SECTOR_CHANGE` 743 of 840; `YM/AnalyticNext/CONNECTED_ACTIVITY_BOUNDS` 798 of 1699; `YM/Push/LOCAL_SPLITTING` 389 of 955 (local source insertions into the vacuum representation); `YM/Compact` (`YM.Spectral.Rep`, 119 of 125) contains no large-field or polymer statement.

## 10. ASSESSMENT

- §4.3 (assessment1.txt L311–317): the proof "defines an explicit RG map for the leading (marginal) terms in the action, following the general approach of Balaban", with "a gauge fixing invariant under discrete lattice symmetries"; "bounds on the irrelevant terms are shown to propagate through this map".
- Sources paragraph (L42): "We do not claim to fully understand the proof yet."
- The assessment text has no occurrence of "large field", "small field", "polymer", "Mayer", "activity" (searched whole file).

## 11. Dependence on the pure-gauge measure

**(i) Positivity of the Boltzmann weight / probability law**
- `Wilson.bare_pos`, `partition_pos` (`YM/Wilson/Law.lean` L59, L76); `History.Selected.starts` (`YM/RG/History.lean` L237); `History.nonnegative` (`YM/Vac/Shelter.lean` L141, used): $\mathrm{eval}_m\ge0$ by induction from `bare_pos` and `density_positive`.
- `prior` = product of probability Haar measures (`Law.lean` L55–56); `IsKernel.positive`, `total`, `likelihood_pos`, `penaltyZ_pos`, `chosen` (`YM/RG/Block.lean` L159–163, L114, L60, L123).
- `Allocation.nonneg`, `sums` (`SM/Profile.lean` L32–33).
- `peel` and `Charged` require multipliers $g\ge0$ and $\beta\ge0$ (`YM/Next/FLUCTUATIONS/Sector.lean` L229–232; `SM/Grant.lean` L34–37); `PortionCost.cost` bounds $\lVert\mathrm{cutEntry}\rVert$ by a column of $|\mathrm{exposed}|\cdot\mathrm{leaves}$ (`SM/Presented.lean` L140–155).
- Gaussian change: `Permitted.nativePos : C.PosDef`, `chartCost_pos`, `cloud C` (GSC `Change.lean` L97, L152; `Gaussian.lean` L31); rare events: `sweep` is a probability measure, `rectangle` needs $A\succeq0$ (E6 `Many.lean` L26–28, L89).
- Packet letter: `vapors` $\mathrm{steam}\ge0$, `steam_le` (E6 `Steam.lean` L49, L55).
- `overhead_pos` (E6 `Density.lean` L61) used in `Song.grants` to define $v^{\rm new}=\log(\text{token})/|\text{sites}|$ (NL `Song/Embassy.lean` L76, L81–84); `0 < total` from `price_log` used in `Song.forward` (L102).
- Coupling reset: `Income.pos` (`YM/UVNext/COUPLING_RESET/Advance.lean` L81), `log` of the push at the flat configuration (L171).
- Remainder route (outside): `shell_billed` (probability Haar of a chord ball), `lease` $\sum_A\mathrm{rent}\le1$ (LFR `Haar.lean` L100, `Leases.lean` L118–122).
- Sign-independent: `price_log`, `restores_log`, `log_hit_tail`, `OmitClusters.restore` take signed $w$ with hypotheses on $|w|$ / nonnegative majorants (`AS/Log.lean` L114, `Absence.lean` L69, `Clusters.lean` L224, `Omissions.lean` L48; `AS/Basic.lean` L6–12).

**(ii) Absence of Grassmann variables**
- State space: `Config G n` (group-valued links) only; `Rep.eval : Config G n → ℝ`, `Activities.E, K : ℕ → Config G n → ℝ` (`History.lean` L165–179, `Activities.lean` L62–66).
- Sup-norm format of all bounds: `supBounds`, `KBound`, `Envelope` (`Masks.lean` L164, `Activities.lean` L102, `YM/RG/Bounded.lean` L13; `Env` lemmas `SM/Decompose.lean` L31–64).
- Fluctuation integral: real Gaussian `multivariateGaussian 0 C` on Lie-algebra coordinates of active links and Haar on frozen links (GSC `Change.lean` L133–135; E6 `Many.lean` L26); normalisation $e^{-\frac12\log\det(\text{plate})}$ in `deducted` (E6 `Fact.lean` L84–85); `liftA β z = μ + β^{-1/2} atmos z` (E6 `Peak.lean` L40).
- Large-field criterion and all sector labels are functions of plaquette chords and block-noise chords only (`flags`, `Masks.lean` L34; `Seeded`, `SM/Cells.lean` L51); the per-seed energy bound is a bound on a real-valued local action (`assessed`, `Pressure/Seeds.lean` L85).
- No file with "grassmann", "fermion", "pfaffian", "berezin" in `YM/` except `YM/Maxwell/Wick.lean` (search of the whole `YM/` tree, case-insensitive).

**(iii) Reflection positivity of a bosonic measure**
- No use found: case-insensitive search for "reflect" in `YM/SectorNext`, `YM/AnalyticNext`, AS, `YM/Push/LOCAL_SPLITTING`, SM, `YM/Pressure`, `YM/RG`, `YM/Ac`, `YM/Bid/Energy.lean`, `YM/Next/FLUCTUATIONS`, `YM/UVNext/COUPLING_RESET`, NL returns only `Pressure/Gauge.lean` L32 (path-reversal field name), a comment in LFR `AffineFaces.lean` L15, coordinate reflections in NL `Slide/{Pivot,Keys,Clock}.lean`, and a comment in NL `Meadow/Rank.lean` L5.

**(iv) Specific coupling slope**
- `G.slopeConstant` $=11C_A/(24\pi^2)$ (`YM/Gauge/Colors.lean` L184) enters `hatBeta` (`History.lean` L79), `betaF` (`Pressure/Seeds.lean` L23), `Transfer` (`History.lean` L226); hence all thresholds of §2 and the identification $\hat\beta_{m+1}=\mathrm{betaF}(\hat\beta_m,L)$ (`Pressure/Seeds.lean` L179; E6 `Intake.lean` L67).
- All "eventually in $x$" statements (`Grants`, `points_grant`, `Grant.order`, `Buy.quoted`, `steam_prices`, `Target.issue`, `Cash.anew`, `alarm_bills`, `dictionary_fit`, `eventual_resize`, `annulus_pay`) are along $y=x+b_0\log L\to\infty$ (LFR `Delay.lean` L40 `year`; E6 `Numerics.lean` L22 `Rate`); `Opening.late` uses $b_0>0$ for simple $G$ (`Gauge.slopeConstant_pos`, `YM/AnalyticBridge/VERIFIED_RESET_STEP/Opening.lean` L54).
- Band $\beta\in[\hat\beta/2,2\hat\beta]$ (`History.Conv.band` L218; `Intake.window` L49); the suppression $e^{-\beta\kappa t_f^2|A|}\le e^{-\kappa P_f^2|A|/2}$ uses $\beta\ge y/2$ and $t_f^2=P_f^2/y$ (LFR `Bills.lean` L35).

**(v) Absence of a relevant parameter**
- `Rep` carries only `beta` and `v` as scalars (`History.lean` L165–171); `Transfer` records one recursion (for $\beta$) (L223–227); the step output sets one new $v$ (`weighty`, NL `Song/Embassy.lean` L76).
- Normalisations: `RegularFamily.at_flat`, `vanish` (`Activities.lean` L72–75); `PathData.metric_zero`, `loop_jets` (`PathActions.lean` L161, L167).
- Coupling reset solves for one real dial $d$ on an interval (`COUPLING_RESET/Advance.lean` L47–56 `target`, `predictor`; L168 `balance_solve`; L175 `advance`), using two probe configurations $1$ and $V$ (`Usable` L55, `Income.surplus` L82).

**(vi) Restriction to gauge-invariant bosonic observables**
- `Regular.symmetry`, `ForcedFamily.sym`, `symtest` (`Masks.lean` L157, `Activities.lean` L78–79); `Atom.Invariant`, `Bounds.invariant` (`PathActions.lean` L99, L179).
- Tree gauge fixing: `drape_integrable` and `push_columns` require `GaugeInvariant g` (`SM/Output.lean` L41–42, L102–103); `lawful_gi` (`SM/Presented.lean` L109); all Plot/grant statements are on `SliceSet S F U` (`Pressure/Seeds.lean` L48, L114–118).
- `gauge_flags` (`Masks.lean` L43); block-gauge covariance of the kernel `BlockControl.gauge` (`History.lean` L126–128).
- New activities: `Juveniles.collated` gives `GaugeInvariant` (NL `Cadre/Juveniles.lean` L70).
- Local sources: `ForceFormat.invariant : GaugeInvariant (f i)` (`YM/Push/LOCAL_SPLITTING/Merge.lean` L68).

## 12. Not read

- Proof bodies of `YM/Work/E01.lean`–`E09.lean`, `YM/Next/FLUCTUATIONS/Bare.lean` (statements only, via `YM/Bid/Energy.lean`); `YM/Pressure/{Gauge,Macro,Route,Single}.lean`; `Cost.lean` except L187.
- LFR: all proofs; all files other than `Delay` (L18–60), `Bills` (L30–75), `Annulus` (L40–62), `Clean` (L44–66), `Haar` (L100), `Leases` (L30–40, L118–126); fields of `PaidHere`, `Use`, `Window`, `Collar*`, `Affine*`, `Bond*`, `Pair*`, `Recovery`, `CorePacket`, `Multiplier`.
- GSC: only `Change.lean` (L1–160), `Shell.lean` (L24–62), one-line headers of the other 33 files; definitions of `residual`, `adjustment`, `reserve`, `doors`, `physical`, `tape`, `chartCost`, `Gaussian.Table`, `Rows.In` not opened.
- `YM/SectorNext/VACUUM_NORMALIZATION` (26 files), `RECONNECTED_LOCALITY` (33 files; headers only).
- `YM/AnalyticNext/CONNECTED_ACTIVITY_BOUNDS` (93 files): one-line headers only. `CUBIC_MATCH`, `QUARTIC_MATCH`, `GRID_STOP_ATTENUATION`, `CALENDAR_SCENE_ADAPTER`: not opened.
- E6 (270 files): read `Intake`, `Batch`, `Issue` (L1–175), `Coat` (L1–110), `Shell` (L1–60, L120–140), `Caps` (L18–30), `Peak` (L22–60), `Alert` (L18–30, L70–90), `Depot` (L28–70), `Steam` (L1–75), `Revenue` (L1–40, L92–125), `OptionCost`, `Threshold`, `Fire`, `Bulkhead`, `Colony` (L20–45), `Matter` (L18–60), `Density` (L30–62), `Powder` (L24–40), definitions in `Manifesto`, `Amass`, `Fact`, `SalesRoot`, `Many`, `ResponsePrice`, `Numerics`. Not read: `Sales`, `Rotator`, `Works`, `Room`, `Stamp`, `Port`, `Contract.*`, `Raw.*` (forced/log footprints, `stone`, `expo`), `tickets`, `profiles`, `quoteNear`, `far_bills`, `condensation`, `gentry`, `Coat.μ`, `plate`, `atmos`, `amountP`, `reward`, `shapeW`; proofs of `steam_prices`, `Target.issue`, `alarm_bills`, `Cash.charged`.
- NL (398 files): read `Sward/Greenbelt`, `Cadre/{Sprung,Toll}`, statements in `Cadre/{Catkin,Aurora,Juveniles,Syllabus}`, `Song/{Embassy (L60–114),Octet (L71)}`, `Yearling/Shiner`, `Rent`, `Roost/Foundry` (L57–60). Not read: `Song/Tassel` (`locate`, `sequence`), `earlyValue`, `posting`, `plusone`, `Collection.receipt`, `Quotes.early`; where `at_flat` / `vanish` of the new regular activities are established; the chain from `Song.forward` / `Song.loaded` through `Boulevard.lays`, `Use.supplier`, `VerifiedReset.Return.reset` to `Remainder.forced` and `Income`.
- AS: proofs; statements of `Animals`, `Array`, `Breadth`, `Coef`, `Fees`, `Footprint`, `Labels`, `Parent`, `Partition`, `Path`, `Product`, `Reserves` (beyond L29, L95); `stepCost`, `hitCost`, `seedCover`, `forestWeight`, `sprouts`.
- `YM/Push/LOCAL_SPLITTING` (30 files): `Merge.lean` L1–172 only. SM `{Bounds,Consumer,Gauges,LabelSum,Payment,Overlap}`: not opened in this pass.
- `YM/AnalyticNext/CONNECTED_LOG_IDENTITY`: `Words.lean` L41, `Covered.lean` L174–184 only.
- `YM/Tree`, `YM/Branch`, `YM/RG/{Patch,Measurable}.lean`: definitions of `Forest.drape`, `Forest.order`, `Patch.frame`, `predict`, `replica` not read.
- `docs/examples/*.lean`, `checks/*.lean`: no statement on flags, activities or sectors found by search (`checks/Cluster*.lean` concern clustering of correlation functions); not used.
- Exact constants relating `Postage.rate`, `Forecast.hard`, $\mu$ and `PostCost.g` beyond the four lines cited in §7.12.

## Pointer check (separate agent)

Each cited file was opened at the cited lines (read-only; `sed`, `grep`). CONFIRMED = declaration exists at the pointer and the paraphrase is faithful. CORRECTED = declaration exists, paraphrase was incomplete or wrong; the text above has been edited in place. 45 items: 31 CONFIRMED, 14 CORRECTED, 0 NOT FOUND.

| # | item | files and lines opened | verdict | correction / remark |
|---|---|---|---|---|
| 1 | §1.1 `touched`, `flags`, `Healthy`, `masked`, `gauge_flags`, `UsesFinal`, `inspected`, `allReads` | `YM/RG/Masks.lean` L29–108; `YM/Lattice/Path.lean` L192–197 | CONFIRMED | `Agrees P U V`: $U_e=V_e$ for every link $e$ with both endpoints in $P$. |
| 2 | §1.2 `BudgetPoint`, `dirBound`, `mass`, `Regular`, `supBounds` | `Masks.lean` L125–166 | CONFIRMED | `Regular` has a further field `hasDerivs` (L159); `BudgetPoint` has `B_pos`. |
| 3 | §1.3 `Activities`, `RegularFamily`, `ForcedFamily`, `EBound`, `KBound`, `Valid`, `admissible`, `gas`, `additive`, `gas_one`, `gasSeries`, `ESeries` | `YM/RG/Activities.lean` L30–135; `YM/RG/ActivityBounds.lean` L50–80 | CONFIRMED | `ForcedFamily` also contains `symtest`, `meas_test`, `reads_test` for `extraTest` (L79–83). |
| 4 | §1.4 `exponent`, `eval`, `Lawful`, `envelope`, `principal`, `inChannels`, `baseTerm`, `clipped`, `kept`, `Clip`, `Atom.placed` | `YM/RG/History.lean` L165–199; `YM/RG/PathActions.lean` L104–110, L139–146, L173–183, L210–241 | CONFIRMED | |
| 5 | §2 threshold table, `Fits`, `budget` | `History.lean` L79–86, L97–116, L141–157; `YM/Lattice/Scale.lean` L115 | CONFIRMED | |
| 6 | §2 `Conv`, `Transfer`, `Selected`, `partition_eq` | `History.lean` L213–251; `YM/Wilson/Law.lean` L55–58 | CORRECTED | `Conv.clip` added. `Selected` has the further fields `path_shared` and `represents` ($m\le N\Rightarrow$ `Conv N p m`); `steps` is for $m<N$. `partition_eq` has hypothesis `Selected`. |
| 7 | §3 block kernel | `YM/RG/Block.lean` L22–163; `YM/RG/Push.lean` L26–44 | CORRECTED | `chosen` requires `S.patch.Branches S.kernel G`. `push_integral` requires `IsKernel β G`. `IsKernel` also has `meas`, `integrable`. |
| 8 | §4.1–4.2 `Stores`, `place`, `dome`, `shares`, `Seeded`, `Plot`, `Seeded.plot`, `booking`, `booking_seeded`, module comment | `YM/Pressure/Seeds.lean` L22–55; `SM/Cells.lean` L8, L51–110 | CONFIRMED | `Plot.list` concerns the site-tag frame mass only. |
| 9 | §4.3 `Allocation`, `Chi`, `share`, `share_sum`, `share_cuts`, `distribute`, `profiles`, `hard`, `flagged` | `SM/Profile.lean` L30–190 | CONFIRMED | `Allocation.borel` is conditional on `Branches` (L34). |
| 10 | §4.4 `tagTotal`, `column`, `partitions`, `drape_integrable`, `push_columns` | `SM/Decompose.lean` L72–104; `SM/Output.lean` L41–110 | CORRECTED | `partitions` and `push_columns` require `S.patch.Branches S.kernel G`; `partitions` requires $g(k,\cdot)$ integrable for every $k$. |
| 11 | §4.5 `frozen`, `active`, `chill`, `Frozen`, `Active`, `Standing`, `Coat`, `view`, `input`, `gStep`, `liftA`, `watch` | E6 `Shell.lean` L33, L54–56; GSC `Shell.lean` L38–55; E6 `Coat.lean` L49–68; E6 `Peak.lean` L37–43 | CONFIRMED | |
| 12 | §4.5 `GrantBodies.safety` | E6 `Issue.lean` L51–69 | CORRECTED | Quantified over coats with $X.x=x$, $X.\text{width}=o.K$, `X.manifest`; the displayed clause is under `Stamp T`. |
| 13 | §5.1 `Tube`, `monetary`, six works, `locates`, `assessed`, `till` | `YM/Pressure/Rows.lean` L94–150; `Seeds.lean` L57–85 | CONFIRMED | |
| 14 | §5.2 `cash`, `Grants`, `grants`, unfolded statement, `points_grant` | `Seeds.lean` L89–131; `YM/Next/FLUCTUATIONS/Grants.lean` L24; `YM/Integrated.lean` L222; `YM/Bid/Energy.lean` L151–159; `SM/Oriented.lean` L29–47 | CONFIRMED | Order $\exists i_0\,\forall L\ge i_0\,\forall^\infty W\,\exists\kappa>0\,\forall^\infty x$ verified; $\kappa$ depends on $(L,W)$; no hypothesis on $G$. |
| 15 | §5.2 `notation_ticket` | `Seeds.lean` L141–180 | CORRECTED | $\mu$ is chosen per stage pair $(j,i)$, `C.first` $\le i\le j\le i+1$; the bound is for $m$ with $J(m+1)=j$, $J(m)=i$; needs `B : Directed`. |
| 16 | §5.2 table `E01`–`E09`, `EBare` | `YM/Bid/Energy.lean` L27–159 | CORRECTED | `E02` is not of the form `P.Serves L W …`; `Payments.pushes` added; `E04`, `E06`–`E08`, `EBare`, `E09` are implications from earlier contracts. Row contents `Crowds`, `Seals`, `Lapse`, `Stitches`, `Belly` confirmed. |
| 17 | §5.3 `crownGap`, `unassigned`, `incoming`, `outgoing`, `prefactor`, `onSector`, `peel_eq`, `peel`, `earn`, `Charged`, `charged_at` | `YM/Next/FLUCTUATIONS/Sector.lean` L52–95, L229–250; `SM/Grant.lean` L28–66 | CORRECTED | `peel` (and `charged_at`) require `P.Funds S T`; conclusion of `peel` includes measurability of `onSector` and integrability. |
| 18 | §5.4 `exposed`, `expel`, `Fits`, `sieve`, `lawful_gi`, `leftOver`, `cutEntry`, `PortionCost`, `portionCost` | `SM/Presented.lean` L33–200; `SM/Oriented.lean` L152–183 | CONFIRMED | |
| 19 | §5.5 `seed`, `earned`, `fi`, `yg2`, DERIVED bound on `earn` | LFR `Delay.lean` L35–48; LFR `Bills.lean` L34–43 | CONFIRMED | DERIVED bound needs $y>0$, $\kappa\ge0$, $\beta\ge y/2$. |
| 20 | §5.6 `dyed`, `Permitted`, `Licenses`, `authorized_change` | GSC `Change.lean` L43–160 | CONFIRMED | |
| 21 | §5.7 `existSeeds`, `steamLog`, `steam`, `vapors`, `steam_le`, `Pack`, `steam_prices` | E6 `Steam.lean` L25–60; E6 `Revenue.lean` L23, L99–106; AS `Charge.lean` L22 | CONFIRMED | No sign condition on $\mu$ in `steam_prices`. |
| 22 | §5.8 `annulus_pay`, `lease` | LFR `Annulus.lean` L47–60; LFR `Clean.lean` L48; LFR `Leases.lean` L77, L118–126 | CORRECTED | Admissibility hypotheses ($S.\text{patch}.L=L$, $100(1+B)\le c$, `Funds`) added to both; `lease`: rent clause under `Branches` and $y>1$, `PaidHere` for $\kappa,\sigma,B>0$, $H\ge0$. |
| 23 | §5.8 `shell_billed`, `hole_price`, `coin` | LFR `Haar.lean` L100; LFR `Bills.lean` L58–70 | CONFIRMED | |
| 24 | §6.1–6.4 `Hit`, `Ready`, `degreePrice`, `Spark`, `forest`, `touch_tail`, `blocked`, `pot`, `coefficient`, `Graph.pay`, `trees_afford`, `Clusters`, `clusters`, `Tests`, `log_hit_tail` | `YM/Ac/Tree.lean` L12, L82–91; `YM/Ac/Nodes.lean` L15–49; AS `Forest.lean` L31; AS `Weigh.lean` L45–52, L192; AS `Animals.lean` L148; AS `Distinct.lean` L242–248; AS `Ursell.lean` L22–35; AS `Graph.lean` L113; AS `Clusters.lean` L28–59, L224 | CONFIRMED | `ballCost B = (B+B+1)^4` verified (`Animals.lean` L148). `trees_afford` is for each finite $D\subset\iota$ and $z:\mathrm{Fin}\,m\to D$. |
| 25 | §6.5 `price_log` | AS `Log.lean` L114–119; AS `Gas.lean` L11–18; AS `FiniteLog.lean` L22–26 | CONFIRMED | |
| 26 | §6.6 `cut`, `missing`, `restores_log` | AS `Absence.lean` L24–25, L69–75 | CONFIRMED | |
| 27 | §6.7 `Reps`, `manyW`, `card`, `connected`, `Atoms`, `grade`, `test`, `restores`, `restore` | AS `Omissions.lean` L31–62; AS `Copies.lean` L26–31, L76 | CONFIRMED | All 14 hypotheses and the conclusion match. |
| 28 | §6.8 `income`, `fit`, `totalCharge`, `packet_hit`, `hatWin`, `retained`, `credit`, `Earned`, `Grant.order`, `Buy.quote`, `Buy.quoted` | AS `Charge.lean` L22–38, L108; AS `Grants.lean` L44–67; AS `Delay.lean` L24–30; AS `Buy.lean` L26–80 | CONFIRMED | `quoted` also assumes $\mu,u,\delta,\varepsilon>0$, $a,D\ge0$, $z<2$, $0\le\text{extra}$, $0\le C$. `mixed_hit`, `Costs.ceiling` not opened. |
| 29 | §7.1 `Intake`, `allocation`, `clock_next`, `intake_at` | E6 `Intake.lean` L23–90 | CONFIRMED | `Intake` has a further field `exponent`. |
| 30 | §7.2 `Head`, `Molecule`, `vertex`, `bag`, `farLog`, `raiseAir`, `mayor`, `aura`, `detect` | E6 `Batch.lean` L28–47; E6 `Depot.lean` L36, L60–65; E6 `Alert.lean` L72–79 | CONFIRMED | |
| 31 | §7.3 `Target.issue`, `Invoices`, `Target`, `costs`, `pay_for`, `Cash`, `circulates` | E6 `Issue.lean` L73–112; E6 `OptionCost.lean` L62–92; E6 `Batch.lean` L82–104 | CONFIRMED | `issue` is for fixed section variables `P : Teller G`, `R : Target G P`. |
| 32 | §7.4 `sweep`, `rectangle`, `catastrophe`, `dice`, `shocks`, `alarm_bills`, `Rate` | E6 `Many.lean` L26–28, L89–91; E6 `ResponsePrice.lean` L28–36, L65–69; E6 `Numerics.lean` L22 | CONFIRMED | `alarm_bills` assumes $\xi>0$ and is for coats with `Rotator` and $R$ with `Intake`. |
| 33 | §7.5 `roster`, `ground`, `joints`, `covers`, `ejections`, `real_push`, `render`, `overhead_pos` | E6 `Matter.lean` L22–41; E6 `Manifesto.lean` L24–36; E6 `Density.lean` L21–66 | CORRECTED | `real_push`, `render` assume a record `H : Cash W X.x μ L Q o C T R` and `X.width = o.K` (L21–22). `render` states the single-molecule sum equals the push; the $\sum_A\mathrm{cutEntry}_A$ form is a proof step. NL `Greenbelt` items: line pointers L36, L79, L82, L86, L102 confirmed, statements of `repays`, `organizes` read. |
| 34 | §7.6–7.7 `ThinP`, `ThickP`, `largeAt`, `smallAt`, `tall`, `inventory`, `bankedPool`, `inletPool`, `gross`, `goods`, `thinPay`, `broadPay`, `errorPaid`, `quantum`, `mark`, `quantum_form`, `overture`, `mergeScale`, `tempo`, `certify`, `Renewed`, `anew`, `mark` $=\mu P_f^2/4$ | E6 `Colony.lean` L26–41; NL `Cadre/Sprung.lean` L27–41; E6 `Threshold.lean` L25–104; E6 `Fire.lean` L26–41; NL `Rent.lean` L53 | CONFIRMED | `anew` assumes $\mu>0$, $a\ge0$, $\delta,\delta'>0$, $a+\delta'+\delta\le Q.\exp$. |
| 35 | §7.8 `homesteadPool`, `lossesPool`, `siegePool`, `coast_inPool`, `threshold_logPool`, `rampartPool` | NL `Cadre/Toll.lean` L20–87 | CORRECTED | Hypothesis `p : Renewed j a δ e H` (`include p`, L66) made explicit; displayed identity confirmed. |
| 36 | §7.9 `Chapter`, `Chainbook`, `bookFoot`, `library`, `Fresh`, `colognePool`, `smilesPool`, `canopyPool`, `bouquetPool`, `convoyPool`, `excels`, `excel_boundsPool` | E6 `Powder.lean` L27–36; NL `Cadre/Catkin.lean` L24–27, L72; NL `Cadre/Aurora.lean` L24–31, L77–89; E6 `Bulkhead.lean` L28 | CONFIRMED | `Letter.staysOne` not opened. `convoyPool` is under `Renewed`. |
| 37 | §7.10 `armK`, `stocks`, `bulkhead`, DERIVED parameters of `restore`, `dictionary_fit`, `eventual_resize` | E6 `Bulkhead.lean` L41–98; `YM/Vac/Treasury.lean` L72; NL `Rent.lean` L34–68; `YM/Progress/DIRECTED_RECIPE/Economy.lean` L45 | CORRECTED | `dictionary_fit` and `eventual_resize` assume $\mu>0$. DERIVED identification $t=2$, $\sigma=\tfrac12$, $\mu_{\rm restore}=\text{mark}$, $\eta=\text{mergeScale}$, $c=\mathrm{quantum}(0,j,1,0)$, $q'=\tfrac12$ confirmed (L48–58). |
| 38 | §7.11 `Leaf`, `cannon`, `fuse`, `collated`, `qualified`, `inundated`, `chargesOut`, `summon`, `token`, `weighty`, `Collection.Local` | NL `Cadre/Juveniles.lean` L23–135; NL `Cadre/Syllabus.lean` L103; NL `Song/Octet.lean` L71; NL `Song/Embassy.lean` L74–84; `VERIFIED_RESET_STEP/Trays.lean` L25–40 | CONFIRMED | Padding addresses carry `extraTest = False` and $K=0$ (L38–39). |
| 39 | §7.11 `Song.forward`, `Song.loaded` | NL `Song/Embassy.lean` L26–30, L78–113; `VERIFIED_RESET_STEP/Evaluation.lean` L18–27 | CORRECTED | Hypothesis lists added (two `Cash` records with `Alliance`, `Captain`, `p.threshold = temp s`, `p.order ≤ j`, `T.down.Bounds`, `Renewed`; for `loaded` also `p.B = radiusB s`, `preExponent p ≤ a`, `Armada`, `p.power ≤ ℓ`, `Decent`, `preExponent p / p.B ≤ σ/2`). Displayed formula confirmed from `earlyValue`, `frozen`. |
| 40 | §7.12 `shop`, `kGoal`, `price`, `w`, `Forecast.surplus`, `Pocket.price` | `VERIFIED_RESET_STEP/Opening.lean` L36–58; `Economy.lean` L45–47; `YM/Next/SCHEDULE/Post.lean` L43–51; `YM/Next/SCHEDULE/Dues.lean` L57; `VERIFIED_RESET_STEP/Currency.lean` L24–28; NL `Rent.lean` L70–72 | CONFIRMED | `shop` is a `Prop`-valued definition; the quoted clause is for $p$ with `Same S p`, `p.B = cover x`, `p.threshold = plain.t x`, $|\alpha|\le$ `alphaBound`, `inBand y β`; it holds eventually in $x$ by `late` (L48) for `G.Simple`. `Pocket.price` is for `StepStages j i`. |
| 41 | §9 `Directed.Move`, `PostCost` | `YM/PCalc/Band.lean` L49–55; `YM/PCalc/Loop.lean` L80–89 | CONFIRMED | Further fields `step`, `bundle`. |
| 42 | §9 `Income`, `Remainder`, `Catalog`, `advance` | `YM/UVNext/COUPLING_RESET/Advance.lean` L47–103, L175–190; `Catalog.lean` L27–33 | CONFIRMED | `Income` and `Remainder` are hypotheses of `advance` (the docstring L66–77 states they are conditional). |
| 43 | §9 `Program`, `program`, `worksNow` | `Band.lean` L65–73; `COUPLING_RESET/Stability.lean` L55–70; NL `Roost/Foundry.lean` L22–59 | CORRECTED | The quoted statement is the field `Program.advances`; `program` proves `B.Program` from `PricedReset` ∧ `Supplier`; `worksNow` from `G.Simple` and a `Factor A` record. Instantiation not traced. |
| 44 | §9 `packBudget`, `mergePrice` | `YM/Push/LOCAL_SPLITTING/Merge.lean` L22–31, L147–165 | CORRECTED | Symbol $a$ was used both for the support exponent and for the real argument; the latter renamed $\alpha$. `Packs` fields cited. |
| 45 | §11 `History.nonnegative`; search for "grassmann/fermion/pfaffian/berezin"; search for "reflect" | `YM/Vac/Shelter.lean` L141–144; `grep -rniE` over `YM/` and over the directories listed in §11(iii) | CONFIRMED | Single hit `YM/Maxwell/Wick.lean` L10 (a comment); "reflect" hits as listed. |

Not checked in this pass: §5.2 proofs in `YM/Work/E0*.lean`; `mixed_hit`, `Costs.ceiling` (§6.8); §8; the module-usage counts of §9; §10; the pointers of §11 other than row 45.
