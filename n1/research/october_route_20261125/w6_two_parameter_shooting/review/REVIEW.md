# Independent AI review (Claude Code subagent, reviewer distinct from the author) of the W6 note, working tree of 26 November 2026

Object: `../README.md`, `../verify_coupled_reset.py`, `../coupled_reset_verification.json`. Sources opened: `S/YM/UVNext/COUPLING_RESET/Root.lean` (84 lines), `Reset.lean`, `Advance.lean`, `Stability.lean:41-47`, `S/YM/PCalc/Loop.lean:74-116`; N14 (`14_coupled_shooting.md`); ROUTE.md §1. Nothing edited outside `review/`; no commit, push or message.

Files: `review_checks.py` (numpy, seed 20261127, 29 s), `review_checks.json`, `review_checks_stdout.txt`; `replay/` (byte-identical copy of the author's script, sha256 `10ed1575…e541`, its JSON and stdout).

## 1. Verdicts

| item | verdict | content |
|---|---|---|
| §0 `Response` (`Root.lean:26-30`) | CORRECTED | transcription correct; lines are `Root.lean:27-31` |
| §0 `inverse` … `balance_solve` (`Root.lean:40-87`) | CORRECTED | statements correct; lines 42-47, 49-50, 54-58, 60-70, 80-83 (file ends at 84); `balance_solve` has `hr : 0 ≤ r` |
| §0 residual (`Reset.lean:64-65`) | CONFIRMED | $(\mathrm{base}\,x+d)\,\mathrm{leg}\,V+\mathrm{background}\,V+\mathrm{add}\,V\,x\,d-(\log H(x,1)-\log H(x,V))$ |
| §0 `response` "μ = leg(V)/2" | CORRECTED | `response` (`Reset.lean:131-140`): any $\mu>0$, hypothesis $-(\mathrm{leg}\,V-\mu)(b-a)\le\mathrm{add}(b)-\mathrm{add}(a)$ ($a\le b$) plus `hb`, `hh`, `hdial`, `hinput`; $\mu=\mathrm{leg}\,V/2$ is fixed in `Income.paidResponse` (`Advance.lean:121-137`) from `slow`, `rate` |
| §0 `correct`, `advance` use `balance_solve` on `window` | CONFIRMED | `Advance.lean:168` (`correct`, 157-173); `advance` (175-189) through `correct` |
| §0 DERIVED (parameter type enters no estimate) | CONFIRMED | `self_mem_nhdsWithin` is at `Root.lean:56`, not 48-51; the proof also uses `transport`; no estimate uses the type ℝ of $x$ |
| Def. 1.1, $n=1$ ⇔ `gain` | CONFIRMED | §3.1 |
| Lemma 1.2 | CONFIRMED | |
| Lemma 1.3 | CONFIRMED | |
| Lemma 1.4 | CONFIRMED | valid on any topological $X$ (neighbourhood form of (R4)) |
| Lemma 1.5 | CONFIRMED | $r>0$ is necessary ($r=0$, $G(0)\ne0$) |
| Theorem 1.6 | CONFIRMED | §3.1 |
| "$n=1$, $w=1$: `balance_solve` with uniqueness added" | CORRECTED | Theorem 1.6 requires $r>0$; `balance_solve` allows $r=0$ (then $F(x,0)=0$, $d=0$). Correct statement: Theorem 1.6 for $n=1$ is `balance_solve` for $r>0$ plus uniqueness and $|d(x)|\le|F(x,0)|/\mu$; $r=0$ is the trivial case |
| Lemma 2.1 | CONFIRMED | product structure used through $c,c'\in T$; extends to convex $T$ with nonempty interior (§3.4); false for general $T$, also connected with nonempty interior (R1, R2) |
| Theorem 2.2 | CONFIRMED | face inequalities, N14 Lemma 1.2 hypotheses, uniqueness, posterior, continuity re-derived (§3.3); "ϱ of Lemma 2.1" must read "ϱ with $\mu_w(\varrho)>0$". Remark: (Br) ⇒ $\varepsilon_{12}\varepsilon_{21}\le\mu_1\mu_2$ (§3.5) |
| Proposition 2.3 | CONFIRMED | (Br) is satisfiable in the example ($r_1/r_2=\varepsilon_{12}/\mu_1$); it is the only way (K) can fail under (Br) (§3.5) |
| Corollary 2.4 | CONFIRMED | its brackets are (Br) with $\varepsilon_{12}=0$ exactly |
| §3 trial definitions | GAP (minor) | not specified: (a) dependence of the body activities on $d$; (b) $\flat\Phi^{\rm trial}=0$; (c) the value of $z$ in $D_{\mu,z}$; (d) $\mathfrak m[\tfrac12\chi^TCD_{\mu,z}\chi]=\mu$ and linearity of $\mathfrak m$ (used implicitly in $F^\mu$) |
| Lemma 3.1 (i) | GAP | not a consequence of Proposition P; true by construction after stipulating (a): body activities functions of $(x,d_\beta)$ only, (b), and that the body target is $\rho_k$ (or $\rho_kf_k$ with $f_k$ from the exact $\mathcal Z_k$, not from the trial soul) (§2, O3) |
| Lemma 3.1 (ii) | CONFIRMED | |
| Lemma 3.1 (iii) | CONFIRMED | given (i) |
| "triangular: every $\varepsilon_{\mu\beta}<\infty$ admissible" | CONFIRMED | at the price $r_\mu\ge(\sup_x|F^\mu(x,0)|+\varepsilon_{\mu\beta}r_\beta)/(1-\lambda_\mu)$ |
| Theorem 3.2 | CONFIRMED (conditional) | add $r_\beta,r_\mu>0$; positivity of the body target at $1$ and $V$ (Proposition P hypotheses $(\Gamma),(R),(S)$ for the level-$(k{+}1)$ input) is used by the October contrast and is not among (I1)–(I4); §3 header "$k\ge1$" excludes $k=0$, which Proposition 4.1 uses |
| §4 "Corollary S2 needs, per level: (H1), (H2), (H4)" | CORRECTED | Corollary S2 needs (S-i), (S-ii), (H1), (H2), (H3), (H4) |
| Proposition 4.1 | FALSE as stated; CORRECTED | missing (H3), (S-i), (S-ii); $\mathrm{Relays}_k$ not defined. Counterexample and corrected statement: §2, O1, O2. The estimates for (H1), (H2), Lemma M with $z_{-,k}$, Lemma R(i), $\sigma_0>0$, $\rho_0=0$, orientation and sign of $\alpha$: CONFIRMED (§3.6) |
| Remark 4.2, first sentence | CORRECTED | the gate needs only $z_{-,k}>0$ and (P3); expansion ($z_{-,k}L_k>1$) is neither implied by $z_{-,k}>0$, $L_k\ge3$ nor used (R7) |
| Remark 4.2, last sentence | FALSE | a sign-definite negative $z$ ($z\le-z_{-,k}<0$) does not invalidate the degree argument: $\mu'_k=\varepsilon_k\mu_k$ (§3.7; R6). Only sign-indefinite $z$ does |
| Remark 4.3 | CORRECTED | `Income`, `Remainder` (`Advance.lean:78-85,97-103`) are stated for arbitrary `s`; the interval restriction is in their supplier `Supplier.hands` (`Stability.lean:44-47`) and in `Offering.holds`/`glazing` (N14 §4.3(b)); it concerns (I1)–(I4), not (I4) alone (`surplus`↔(I3), `slow`↔(I1), `catalog`↔(I2), `Remainder`↔(I4)) |
| §5 table | CONFIRMED | add (H3), (S-i), (S-ii), Proposition P hypotheses at level $k+1$ |
| §6 replay | CONFIRMED | rerun in `replay/`: exit 0, JSON identical to the committed one except `runtime_seconds` (32.39 → 32.9) |
| §7 rows 3.1, 4.1 | CORRECTED | 3.1: "proved, given the stipulations (a), (b) of O3"; 4.1: "conditional on Theorem 3.2 at all levels, (P1)–(P3), (H3), (S-i), (S-ii)" |

Main statements: Theorem 1.6 true. Theorem 2.2 true. Lemma 3.1 (ii), (iii) true; (i) true only under trial stipulations not written in the note (gap, not false). Theorem 3.2 true as a conditional statement (minor additions). Proposition 4.1 false as literally stated (missing (H3)); true after the correction of O1, O2.

## 2. Objections

**O1 (gap; statement false as written). Proposition 4.1 omits (H3), (S-i), (S-ii).** N14 Corollary S2 uses (H3) (initial map $F:W_N\to R_N$, $\beta_N\circ F=b$, $\mu_N\circ F=m$, $\mathrm{Lives}_N$, $\mathrm{Starter}$, $\mathrm{Surface}_N(F,W_N)$) and (S-i), (S-ii).
Counterexample to the literal statement: $R_k=\mathbb R^2$ ($k<N$), $R_N=\lbrace(b,m):b=\mathrm{floor}_N\rbrace$, identity readouts, step maps of the toy flow of check E. All hypotheses of Proposition 4.1 hold. Every trail has $\beta_N=\mathrm{floor}_N$ and, by (H1) and $\mathrm{drift}_{k+1}\le\frac s4l_k$,
$$\beta_{k+1}\le\mathrm{floor}_{k+1}\Rightarrow\beta_k\le\beta_{k+1}-s\,l_k+\mathrm{drift}_{k+1}\le\mathrm{floor}_{k+1}-\tfrac{3s}4l_k=\mathrm{floor}_k-\tfrac s4l_k,$$
so $\beta_0<\mathrm{floor}_0=\bar\beta$: no trail with $\beta_0=\bar\beta$.
Repair: add to the hypotheses (H3) and (S-i), (S-ii) for the two-parameter `Curve`; with (H3) the conclusion includes (C1), (C6).

**O2 (gap). $\mathrm{Relays}_k$ is not defined.** (H1), (H2) are statements about a relation. Repair:
$$\mathrm{Relays}_k(u,v):\iff\mathrm{Rel}^{\rm Oct}_k(u,v)\ \wedge\ |\beta_{k+1}(v)-\beta_k(u)-s\,l_k|\le\mathrm{drift}_{k+1}\ \wedge\ \big(|\mu_{k+1}(v)|\le\rho_{k+1}\Rightarrow\exists z\ge z_{-,k}:\ |\mu_k(u)-zL_k\mu_{k+1}(v)|\le\sigma_k\big),$$
$\mathrm{Rel}^{\rm Oct}_k$ the remaining fields of `Recipe.Relays` (`link`, `continues`, `Criteria.lean:88-91`), to be listed in (I4). Then (H1) holds by definition, (H2) by N14 Lemma M and Lemma R(i), and (H4) reduces to $\mathrm{Relays}_k(T_kx,Qx)$, which is the content of the displayed estimates in the proof. Equivalent alternative: N14 Remark 3.1. Also: (H4) is required by N14 for every nonempty compact $X\subset\mathbb R^2$; the restriction $X\subseteq W_N$ is admissible by N14 Remark 3.1 (cite it); continuity of $x\mapsto m_k(Qx)$ must be part of "admitted input family".

**O3 (gap). Lemma 3.1 (i).** Proposition P gives that the target $\rho_k=\flat\mathcal Z_k$ is fixed by the input; it says nothing about the trial. $F^\beta$ contains $\mathrm{add}(V,x,d)=(\mathrm{terms}(x,d)).\mathrm{additive}$; if the body activities depend on $d_\mu$, $\varepsilon_{\beta\mu}>0$. If the body `Rep` is to carry $\rho_kf_k$ (ROUTE §1, consequence 2) and $f_k=\mathrm{Pf}(CM_k)/\mathrm{Pf}(aC_{k-1})\langle e^{-W_k}\rangle_{M_k}$ is evaluated on the trial soul $D_{\mu,z}$, $\mu=\mathrm{base}_\mu+d_\mu$, then $\varepsilon_{\beta\mu}\ne0$ as well. Repair: state as part of the trial definition (a) $\mathrm{terms}=\mathrm{terms}(x,d_\beta)$, (b) $\flat\Phi^{\rm trial}=0$, (c) body target $\rho_k$, or $\rho_kf_k$ with $f_k$ computed from the exact $\mathcal Z_k$. Without (a)–(c) the non-triangular Theorem 2.2 (with (K)) still applies.

**O4 (minor). Remark 4.2.** (i) The gate: $\mu_{k+1}=\rho_{k+1}\Rightarrow\mu_k\ge z_{-,k}L_k\rho_{k+1}-\sigma_k=2\rho_k+\sigma_k>\rho_k$ for every $z_{-,k}>0$; $z_{-,k}L_k>1$ is not implied (e.g. $z_{-,k}=0.2$, $L_k=3$) and not needed (R7: gates hold, trail found, $\rho=(0,0.0067,0.0289,0.103,0.350)$). (ii) Sign-definite negative $z$: §3.7, R6. Repair: "$z_{-,k}>0$ gives the gate sign; a sign-definite $z\le-z_{-,k}$ is reduced to it by $\mu'_k=(-1)^{\#\lbrace j\ge k:\,z_j<0\rbrace}\mu_k$; only a $z$ that changes sign or tends to $0$ on the window invalidates the gate."

**O5 (minor). Citations in §0, §4.3.** Lines as in the table; attribution of $\mu=\mathrm{leg}/2$ to `Income.paidResponse`; Remark 4.3 as in the table.

**O6 (minor). Ranges.** Theorem 1.6 vs `balance_solve` at $r=0$; Theorem 3.2 without $r_\beta,r_\mu>0$; §3 "$k\ge1$" vs $k=0$ in Proposition 4.1; Theorem 2.2 "ϱ of Lemma 2.1".

**O7 (minor). Meaning of $\mu_k$.** Theorem 3.2 sets $\mu_k(T_kx)=\mathrm{base}_\mu(x)+d_\mu(x)$ (reference coordinate), while $F^\mu=0$ gives $\mathfrak m[\text{soul}]=\mu_k+\mathfrak m[\Phi^{\rm trial}]$. The condition $\mu_0=0$ is a condition on the reference coordinate; it coincides with $\mathfrak m[-\log E_0]=0$ only if $\mathfrak m[\Phi^{\rm trial}(x,d(x))]=0$. If $\mathfrak m[\Phi^{\rm trial}]\equiv0$ is imposed, $F^\mu$ is explicit in $d_\mu$ ($\lambda_\mu=\varepsilon_{\mu\beta}=0$).

No fatal objection.

## 3. Re-derivations

### 3.1 §1

$n=1$, $w=1$: for $a<b$, $(F(b)-F(a))(b-a)\ge\mu(b-a)^2\iff F(b)-F(a)\ge\mu(b-a)$; $a>b$: exchange; $a=b$: trivial.

Lemma 1.2: $\mu|\delta|_w^2\le\langle F(b)-F(a),\delta\rangle_w\le|F(b)-F(a)|_w|\delta|_w$ (Cauchy–Schwarz for $\langle\cdot,\cdot\rangle_w$, a positive definite form).

Lemma 1.5: $\phi(d)=(\sqrt{w_i}d_i)$, $|\phi(d)|_2=|d|_w$; $h=-rG/|G|_w:B\to\partial B$; $\phi h\phi^{-1}$ has a fixed point by (B) and scaling; $\langle G(d_\ast),d_\ast\rangle_w=-r|G(d_\ast)|_w<0$ on $|d_\ast|_w=r$.

Theorem 1.6: $|d|_w=r$: $\langle F(x,d),d\rangle_w\ge\mu r^2-|F(x,0)|_wr\ge0$.

### 3.2 Lemma 2.1

$c=(a_1,b_2)$, $c'=(b_1,a_2)$:
$$(F^1(b)-F^1(c))\delta_1\ge\mu_1\delta_1^2,\quad|F^1(c)-F^1(a)|\le\varepsilon_{12}|\delta_2|,\quad(F^2(b)-F^2(c'))\delta_2\ge\mu_2\delta_2^2,\quad|F^2(c')-F^2(a)|\le\varepsilon_{21}|\delta_1|,$$
$$\langle F(b)-F(a),\delta\rangle_w\ge\varrho^2\mu_1\delta_1^2+\mu_2\delta_2^2-(\varrho^2\varepsilon_{12}+\varepsilon_{21})|\delta_1||\delta_2|=\mu_1y_1^2+\mu_2y_2^2-2\kappa|y_1||y_2|\ge\lambda_{\min}(y_1^2+y_2^2).$$
$\lambda_{\min}>0\iff\kappa^2<\mu_1\mu_2$; $\kappa\ge\sqrt{\varepsilon_{12}\varepsilon_{21}}$ with equality at $\varrho^2=\varepsilon_{21}/\varepsilon_{12}$; $\varepsilon_{21}=0$: $\kappa=\varrho\varepsilon_{12}/2$, $\mu_w>0$ for $\varrho<2\sqrt{\mu_1\mu_2}/\varepsilon_{12}$; $\varepsilon_{12}=0$: $\varrho>\varepsilon_{21}/(2\sqrt{\mu_1\mu_2})$. Sharpness: $F=Md$, $\delta=(e_1/\varrho,e_2)$, $e$ the positive eigenvector of $\begin{pmatrix}\mu_1&-\kappa\\-\kappa&\mu_2\end{pmatrix}$: ratio $1$ (R4, $|{\rm ratio}-1|\le6\times10^{-13}$).

### 3.3 Theorem 2.2, faces

Points used: $(0,d_2),(\pm r_1,d_2),(0,0)\in T$.
$$F^1(r_1,d_2)\ge F^1(0,d_2)+\mu_1r_1\ge F^1(0,0)-\varepsilon_{12}r_2+\mu_1r_1\ge0,\qquad F^1(-r_1,d_2)\le F^1(0,d_2)-\mu_1r_1\le|F^1(0,0)|+\varepsilon_{12}r_2-\mu_1r_1\le0;$$
same for $F^2$ with $(d_1,0),(d_1,\pm r_2)$. N14 Lemma 1.2: $a^i=-r_i<r_i=b^i$, $f=F(x,\cdot)$ continuous on $T$, signs (1.1). (K) is not used for existence.

### 3.4 Lemma 2.1 on convex $T$ with nonempty interior

$a,b\in\operatorname{int}T$, $p_j=a+j\delta/n$; for $n$ large $(p_{j,1},p_{j+1,2}),(p_{j+1,1},p_{j,2})\in T$ (compactness of $[a,b]\subset\operatorname{int}T$). Lemma 2.1 per step: $\langle F(p_{j+1})-F(p_j),\delta/n\rangle_w\ge\mu_w|\delta|_w^2/n^2$; sum over $j$, multiply by $n$: $\langle F(b)-F(a),\delta\rangle_w\ge\mu_w|\delta|_w^2$; closure by (C) and $T=\overline{\operatorname{int}T}$. R3 tests this on the unit disc ($\mu_w=0.442$, 2327 of the sampled pairs have $(a_1,b_2)$ outside the disc, min ratio $1.0199$). For non-convex $T$ the lemma fails (R1, R2).

### 3.5 (Br) and (K)

$$0\le\varepsilon_{12}r_2\le\mu_1r_1-|F^1(x,0)|,\quad0\le\varepsilon_{21}r_1\le\mu_2r_2-|F^2(x,0)|\ \Rightarrow\ \varepsilon_{12}\varepsilon_{21}r_1r_2\le(\mu_1r_1-|F^1(x,0)|)(\mu_2r_2-|F^2(x,0)|)\le\mu_1\mu_2r_1r_2 .$$
Hence (Br) ⇒ $\varepsilon_{12}\varepsilon_{21}\le\mu_1\mu_2$, and $\varepsilon_{12}\varepsilon_{21}=\mu_1\mu_2$ forces $F(x,0)=0$ for all $x$ and $\varepsilon_{12}r_2=\mu_1r_1$, $\varepsilon_{21}r_1=\mu_2r_2$. Under (Br), (K) is equivalent to: $F(x_0,0)\ne0$ for some $x_0$, or one inequality of (Br) strict. Proposition 2.3 is this degenerate case. R4b: $\varepsilon_{12}\varepsilon_{21}=1.05\,\mu_1\mu_2$, $F^i=\mu_id_i-\varepsilon_{ij}\tanh d_j$: three zeros; (Br) impossible.

### 3.6 Proposition 4.1 estimates

$\beta_k(T_kx)=\beta_{k+1}(Qx)+\alpha_k+d_\beta(x)$ (October `predictor`, `Advance.lean:51`: $\beta(m)=\beta(m+1)+\alpha+d$, input at $m+1$ finer):
$$\beta_{k+1}(Qx)-\beta_k(T_kx)-s\,l_k=-(\alpha_k+s\,l_k)-d_\beta(x),\qquad|\cdot|\le|\alpha_k+s\,l_k|+r_{\beta,k}\le\mathrm{drift}_{k+1}\le\tfrac s4l_k .$$
October `kinetic` (`Loop.lean:110`): $|\alpha+s\log L_m|+1\le\mathrm{drift}_{m+1}$ with $|d|\le\mathrm{width}\le1$ (`Advance.lean:189`, `q.unit`): same form, $1\to r_{\beta,k}$.
$$|\mu_k(T_kx)-zL_k\mu_{k+1}(Qx)|\le|d_\mu(x)|+|m_k(Qx)-zL_k\mu_{k+1}(Qx)|\le r_{\mu,k}+\tau_k=\sigma_k .$$
Lemma R(i) with $z_{-,k}$: $z_{-,k}L_k\rho_{k+1}-\sigma_k-\rho_k=2(\rho_k+\sigma_k)-\sigma_k-\rho_k=\rho_k+\sigma_k$, $>0$ ($k=0$: $\sigma_0>0$; $k\ge1$: $\rho_k>0$ by induction); N14 Lemma M at fixed $k$ needs only $z_{-,k}$. $\sigma_0=\tau_0+r_{\mu,0}>0$ follows from $r_{\mu,0}>0$.

### 3.7 Negative $z$

Assume at level $k$: $|\mu_k-z_kL_k\mu_{k+1}|\le\sigma_k$ with $z_k\le-z_{-,k}<0$ on the window. $\epsilon_N=1$, $\epsilon_k=\epsilon_{k+1}\operatorname{sgn}z_k$, $\mu'_k=\epsilon_k\mu_k$, $W'_k=W_k$ (symmetric windows):
$$\mu'_{k+1}=\rho_{k+1}\Rightarrow\mu'_k=\epsilon_{k+1}\operatorname{sgn}(z_k)\,\mu_k\ge|z_k|L_k\rho_{k+1}-\sigma_k>\rho_k .$$
$c'_N=c_N=\mathrm{id}$, $c'_0(x)=(\bar\beta,0)\iff c_0(x)=(\bar\beta,0)$; Theorem S applies. R6 ($z=-0.9$, $N=4$, $L=(3,3,5,3)$): original gates fail, gates for $(-1)^{N-k}\mu_k$ hold, target hit (residual $2\times10^{-16}$) at bare $(2.49313,4.39\times10^{-4})$, trail in all windows.

## 4. Counterexamples and numerical checks (`review_checks.json`)

| id | object | result |
|---|---|---|
| R1 | $T=[-1,-\frac12]^2\cup[\frac12,1]^2$, $F=d-c_j$ on the $j$-th square | (G) $\mu_i=1$, (L) $\varepsilon_{ij}=0$ on all 17640 aligned pairs; zeros $(\mp\frac34,\mp\frac34)$ |
| R2 | $T$ = corridor of 11 closed rectangles from $[-1,-\frac12]^2$ around $[-6,6]^2$ to $[\frac12,1]^2$ (compact, connected, $T=\overline{\operatorname{int}T}$), $F=d-z_1-\lambda(d)(z_2-z_1)$, $\lambda$ continuous piecewise affine | on a grid containing all breakpoints (difference quotients are linear-fractional on each pair of pieces, extremes at grid vertices): $\mu_1=0.795$, $\mu_2=0.873$, $\varepsilon_{12}=0.153$, $\varepsilon_{21}=0.205$, $\varepsilon_{12}\varepsilon_{21}=0.031<\mu_1\mu_2=0.694$; exactly two zeros $z_{1,2}=(\mp\frac34,\mp\frac34)$. Lemma 2.1 and uniqueness need the product (or convex) structure |
| R3 | unit disc, $F=d-c-\lambda v$, $\lambda=0.12\sin(\cdot)$ on the disc plus a ramp outside | (G), (L), (K) on the disc; Lemma 2.1 on the disc (min ratio $1.0199$); second zero $(0.95,0.95)$ in $[-1,1]^2\setminus$disc; on $[-1,1]^2$: $\mu_1=-1.45$. Uniqueness is relative to $T$ |
| R4 | box, $\varepsilon_{12}\varepsilon_{21}=0.999\,\mu_1\mu_2$, sawtooth cross terms with exact slopes, 120 cases | Lemma 2.1 holds (min ratio $3.12$); one zero per case (40 Newton starts); extremal linear case ratio $1$ |
| R4b | $\varepsilon_{12}\varepsilon_{21}=1.05\,\mu_1\mu_2$ | three zeros; (Br) impossible (§3.5) |
| R5 | box $[-1,1]^2$, $F$ with (G), (L), (K), (Br) on $T$ only | zeros $(0.1,0.1)$ in $T$ and $(3.9,0.1),(0.1,3.9),(3.9,3.9)$ outside; consistent with "exactly one $d:X\to T$" |
| R6 | §3.7 | Remark 4.2 last sentence false |
| R7 | $z=0.2$, $L_k=3$ ($zL=0.6$) | gates (H2) hold with (P3); trail found |
| replay | author's script, byte-identical copy | checks A–E ok; JSON identical except runtime |

No residual with (G), (L), (K) on a box with two zeros was found; none exists by Lemma 2.1.
