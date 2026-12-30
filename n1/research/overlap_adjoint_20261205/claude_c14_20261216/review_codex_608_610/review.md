Cross-family AI review. Reviewer: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Reviewed: PRs #608,#609,#610 at their merge commits (list SHAs). No milestone change requested.

- #608 `defa47682ef26c7391035db9457d9b323d3480b1`
- #609 `f2759e34cc432ce4a0492dd0ae0aea8f9ba7b993`
- #610 `e4588bf17fd1ecb489b46f4a9473e5a046e9b6e8`

Paths relative to `n1/research/overlap_adjoint_20261205/`. `CR` = `overlap_normalization_comparator_repair_dec16.md`, `FG` = `overlap_fine_gap_mark_dec16.md`, `CQ` = `overlap_chiral_quartet_mark_dec16.md`. `CR`, `FG` unchanged between their merge commit and `e4588bf`. Own scripts and outputs: `review608_610/mine/`.

## 0. Authorship

| PR | core files | header | commits |
|---|---|---|---|
| #608 | `CR`, `check_overlap_normalization_comparator_repair_dec16.py`; banners in `overlap_toron_smooth_test_dec16.md`, `overlap_toron_perturbative_margin_dec16.md` | `CR@defa476:4` "OpenAI Codex" | 6 commits, author lbotao399-stack, no Claude trailer |
| #609 | `FG`, `check_overlap_fine_gap_mark_dec16.py` | `FG@f2759e3:4` "OpenAI Codex" | 4 commits, same |
| #610 | `CQ`, `check_overlap_chiral_quartet_mark_dec16.py` | `CQ@e4588bf:4` "OpenAI Codex" | 2 commits, same |

No core file is Claude-authored. Content overlap (attributed, `CR@defa476:18-25`): `CR` (1),(2),(4) and the $H^\sharp$ repair of §3 coincide with `claude_c14_20261216/clause3_normalization.md` §2, §4 (Claude, PR #600), same numbers $2.30,2.53,2.21\cdot10^{-4}$. For those items this review is not independent of the reviewer's own prior derivation.

## 1. PR #608

### 1.1 Claims

`CR@defa476:53-54`:
$$A=(1+ixY)^{-1},\qquad \sigma_{\min}(A)^{-2}=1+x^2\|Y\|^2,\qquad Y=Q\operatorname{Im}(D^{-1})Q^*.$$
`:64-66,73-74`: G1 $\iff$ (2) $\exists K,\epsilon\ \forall N:\ \Pr_{\mu_c}\{\det D\ne0,\ x\|Y\|\le K\}\ge\epsilon$, and $Z_c/Z_0\le((1+K^2)/\epsilon)^{3\cdot32^4}$.
`:98-106,112-113`: partial-Mirsky $\|A_{\rm flat}(0,0.1,0,0)-A_{\rm flat}(0)\|_{\rm HS}^2\ge2.30,2.53,2.21\cdot10^{-4}$ ($c=3,9,27$) $>pg_h^2/16\le(16\cdot97^2)^{-1}=6.642576\cdot10^{-6}$.
`:135-137,151-152,165-175`: $f>0\Rightarrow\sigma_{\min}(A_{\rm flat}(H^\sharp))\ge g_h$; $\Pr\{\sigma_{\min}(A)\ge g_h/2\}\ge E_\nu f-\eta_f-b_f$; under (9) $\Pr\ge p/2$, $Z_c/Z_0\le(8/(pg_h^2))^{3\cdot32^4}$.

### 1.2 Checks

(1). $V=2D-1$ unitary, $D^{-1}=2(1+V)^{-1}$, $(1+V)^{-1}+(1+V^*)^{-1}=1\Rightarrow\operatorname{Re}D^{-1}=1\Rightarrow X:=QD^{-1}Q^*=1+iY$. Woodbury: $Q(D+\alpha Q^*Q)^{-1}Q^*=X(1+\alpha X)^{-1}$,
$$A=(1+\alpha)\big(1-\alpha X(1+\alpha X)^{-1}\big)=(1+\alpha)(1+\alpha X)^{-1}=(1+\alpha)(1+\alpha+i\alpha Y)^{-1}=(1+ixY)^{-1}.$$
$A^{-1}$ normal, eigenvalues $1+ixy$ $\Rightarrow\sigma_{\min}(A)^{-2}=1+x^2\|Y\|^2$. Own check, SU(2) adjoint overlap, antiperiodic time, $4^2\cdot2^2$, random links (`mine/quartet_check_4422.out`): $\|\operatorname{Re}D^{-1}-1\|\le4.8\cdot10^{-14}$, $\|A-(1+ixY)^{-1}\|\le3.3\cdot10^{-15}$, $|\sigma_{\min}^{-2}-(1+x^2\|Y\|^2)|\le6.7\cdot10^{-16}$. Correct.

(2),(3). $\sigma_{\min}(A)\ge\tau\iff\det D\ne0,\ x\|Y\|\le K$, $\tau^2=(1+K^2)^{-1}$; $\Pr\ge\epsilon\Rightarrow E_c\sigma_{\min}^2\ge\epsilon\tau^2\Rightarrow Z_c/Z_0\le(E_c\sigma_{\min}^2)^{-l}\le((1+K^2)/\epsilon)^l$. Correct.

(4),(5). Replay PASS (29 s): $2.30178\cdot10^{-4},2.53443\cdot10^{-4},2.21433\cdot10^{-4}$. $h<\pi\Rightarrow g_h<1/97$, $p\le1$. Ratios $34.65,\ 38.15,\ 33.34$. Correct; note says "more than a factor of thirty" (`:116-117`), correct.

(6). Temporal component only: $\rho\ge\Delta(\theta_P)/N\ge h/N$, spatial angles free; input `overlap_toron_localized_event_dec16.md@e4588bf:38-58` ("Spatial flat holonomies are unrestricted"). Correct.

(7)–(10). On $\{f>0\}\cap\{\|A-A_{\rm flat}(H^\sharp)\|\le g_h/2\}$ Weyl gives $\sigma_{\min}(A)\ge g_h/2$; $0\le f\le1$:
$$\Pr\{\sigma_{\min}(A)\ge g_h/2\}\ge E_{\mu}f-b_f\ge E_\nu f-\eta_f-b_f\ge p-\big(\tfrac p8+\tfrac{8}{\pi(H-h)K_0}\big)-\tfrac p4\ge\tfrac p2,$$
$$Z_c/Z_0\le\big(\tfrac p2\cdot\tfrac{g_h^2}{4}\big)^{-l}=\big(8/(pg_h^2)\big)^{l}.$$
Correct.

### 1.3 Corrections / caveats

C1 (PR body only). "violates the old threshold by factors 34.7–38.1 for c=3,9,27": $c=27$ gives $33.3$. Range $33.3$–$38.2$.

C2 (viability, not validity). $H^\sharp$ uses "the physical temporal Polyakov loop at the terminal-source base point" (`CR@defa476:127-128`). `claude_c14_20261216/flat_distance/flat_distance.md` §3–§5 [H, one loop]: base-point angle variance $\sigma_N^2=NG_3^{(N)}(0)/\lambda\to\infty$ at $\lambda\approx2\kappa_w$ gives $b_f\ge0.44>p/4$; tree-transport phases of $Q$ give $\sqrt\lambda\|\mathcal C\|\gtrsim0.6\sqrt c$. Hence (9) third condition $b_f\le p/4$ is, at one loop, not attainable on the declared trajectories. `CR` §4 (`:190-199`) claims no proof of (9); no overclaim. `FG@f2759e3:10-16` records this via #600.

Verdict #608: **accepted with corrections** (C1 PR-body constant; C2 caveat on §3 as a perturbative target).

## 2. PR #609

### 2.1 Claims

`FG@f2759e3:25-28`: $\mathcal M_a=1_{\{\ker D\ne0\}}+\operatorname{rank}1_{\{0<D^*D<a^2/N^2\}}$.
`:39-47`: $\Pr\{\mathcal M_a=0\}\ge1-E\mathcal M_a$; on $\{\mathcal M_a=0\}$: $\det D\ne0$, $\sigma_{\min}(D)\ge a/N$.
`:63-66`: $x_c\|Y_c\|\le x_c\|D^{-1}\|\le 64N/(a(N+32))<64/a$.
`:72-87`: $E\mathcal M_a\le1-\epsilon\Rightarrow\Pr\{\sigma_{\min}(A_c)\ge(1+(64/a)^2)^{-1/2}\}\ge\epsilon$, $Z_c/Z_0\le((1+(64/a)^2)/\epsilon)^{3\cdot32^4}$.
`:123-136`: $\sigma(D(k))^2\ge\sin^2k_0/(2\sqrt5(\sqrt5+1))$ for $w<0$; on $\Delta(\theta)\ge h$, $N\sigma_{\min}(D_{\rm flat})\ge a_h=2h/(\pi\sqrt{2\sqrt5(\sqrt5+1)})$, uniformly in spatial holonomies; `:150` $a_{\pi/3}=0.1752437$.

### 2.2 Checks

(2),(3): $\mathcal M_a\in\mathbb Z_{\ge0}\Rightarrow1_{\{\mathcal M_a\ge1\}}\le\mathcal M_a$. Correct.

(4): $\|Q\operatorname{Im}(D^{-1})Q^*\|\le\|\operatorname{Im}D^{-1}\|=(\sigma_{\min}(D)^{-2}-1)^{1/2}<\sigma_{\min}(D)^{-1}$ ($D$ normal, $\operatorname{Re}D^{-1}=1$); $x_c=2/(c+1)=64/(N+32)$. Correct.

(5),(6): $\sigma_{\min}(A)^{-2}=1+x^2\|Y\|^2<1+(64/a)^2$ on $\{\mathcal M_a=0\}$; then as 1.2 (2),(3). Correct.

Sharpness of (4) at flat fields (own, `mine/flat_check.out`). $\theta=(\tfrac{\pi-\Delta}2,0,0,0)$, smooth charged mode $k=(\Delta/N,0,0,0)$:
$$N\sigma_{\min}(D)=\tfrac\Delta2,\qquad x|u|\simeq\frac{2}{c+1}\cdot\frac{2N}{\Delta}=\frac{64}{N\sigma_{\min}(D)}\cdot\frac{c}{c+1},$$
numerically ratio $x|u|\,N\sigma_{\min}/64=0.75000$ ($c=3$), $0.90000$ ($c=9$), $\Delta=0.5\ldots0.01$. The constant $64N/(a(N+32))$ in (4) is attained to leading order; on flat smooth fields the G2 event with $K$ and the fine event with $a=(64/K)\,c/(c+1)$ coincide.

(7): $\sigma^2=(R+w)/(2R)$ ($D^*D$ scalar per $k$). $w<0\Rightarrow|w|\le1$, $R\le\sqrt5$, $R-w\le\sqrt5+1$, $R+w=\sum\sin^2/(R-w)$:
$$\sigma^2\ge\frac{\sum_\mu\sin^2k_\mu}{2\sqrt5(\sqrt5+1)}\ge\frac{\sin^2k_0}{2\sqrt5(\sqrt5+1)}.$$
Correct.

(8): $w<0\Rightarrow\cos k_0>0\Rightarrow|k_0|<\pi/2$; $N k_0\in(2\mathbb Z+1)\pi+2q\theta\Rightarrow|Nk_0|\ge\Delta(\theta)\ge h$; $\sin^2k_0\ge(2k_0/\pi)^2$. Correct. $a_{\pi/3}=0.17524370$ confirmed.

C3 (weaker than main). `overlap_toron_localized_event_dec16.md@e4588bf:43-48` already has
$$\sigma_{\min}(D_{\rm flat})\ge\sin\frac{h}{2N}\ge\frac{h}{\pi N}\quad\text{on }\Delta\ge h,\ \text{spatial holonomies unrestricted}.$$
At $h=\pi/3$: $N\sin(h/2N)=0.52360$, $h/\pi=0.33333$, $a_h=0.17524$; scans $N=8,12,16,24$, random spatial angles: $\min N\sigma_{\min}/a_h=2.9857$ (`mine/flat_check.out`), $N\sin(h/2N)/a_h=2.9878$ at $N=96,288$ (`mine/sharp_flat.out`). (8) is correct but a factor $\approx3$ weaker than the bound on main and is not cited. Safe flat family unmarked for $a\le N\sin(h/2N)$, not only $a\le a_h$.

Replay PASS (2.1 s).

Verdict #609: **accepted with corrections** (C3: cite the main-line flat bound; (8) not new and weaker).

## 3. PR #610

### 3.1 Claims

`CQ@e4588bf:24-34`: $\operatorname{Pf}(C[D+u(1-D)])=\prod_{l=1}^{3V}[v_l+u^2(1-v_l)]$; for $0<a<96$, $\operatorname{rank}1_{\{0<D^*D<a^2/N^2\}}=4\#\{l:0<v_l<a^2/N^2\}$.
`:40-49`: $\mathcal Q_a=1_{\{\ker D\ne0\}}+\tfrac14\operatorname{rank}1_{\{0<D^*D<a^2/N^2\}}\in\mathbb Z_{\ge0}$, $\{\mathcal Q_a=0\}=\{\ker D=0,\ \sigma_{\min}(D)\ge a/N\}$.
`:89-101`: $\Pr\{\ker D\ne0\}+E\#\{l:0<v_l<a^2/N^2\}\le1-\epsilon\Rightarrow\Pr\{\sigma_{\min}(A_c)\ge(1+(64/a)^2)^{-1/2}\}\ge\epsilon$, same $Z_c/Z_0$ bound.
`:107-116`: $\mathcal Q_a=1_{\ker}+k$, $\mathcal M_a=1_{\ker}+4k$; example $E\mathcal Q_a=3/10$, $E\mathcal M_a=6/5$.
`:134-135`: "The remaining unconditional target is now exactly the two-list estimate in the left side of (7)".

### 3.2 Checks

Quartet multiplicity. Input `overlap_fine_susceptibility_dec14.md@e4588bf:41-48`, `overlap_weighted_marks_dec16.md@e4588bf:21-28`. Per eigenvalue $\lambda=\tfrac12(1+e^{i\phi})$ on the GW circle: $\operatorname{Re}\lambda=|\lambda|^2=v$,
$$|\lambda+u(1-\lambda)|^2=v+u^2(1-v)+2u\operatorname{Re}[\lambda(1-\bar\lambda)]=v+u^2(1-v);$$
$\gamma_5$ pairs $\lambda\leftrightarrow\bar\lambda$, adjoint antiunitary symmetry doubles each eigenspace; for $v\in(0,1)$ multiplicity $4$, Pf factor once per quartet. $v=1$ excluded: $N\ge96$, $a<96\Rightarrow a^2/N^2<1$. Own check (`mine/quartet_check_4422.out`, $4^2\cdot2^2$, three link ensembles): all $192$ interior $D^*D$ clusters have multiplicity exactly $4$ ($768=4\cdot192$). Correct.

(4)–(8): $\mathcal Q_a\in\mathbb Z_{\ge0}$, Markov, then 2.2 (4),(5). Correct. (9) and the example: $E\mathcal M_a=4\cdot\tfrac3{10}=\tfrac65$. Correct. $\mathcal Q_a\le\mathcal M_a$ pointwise, strict when $k\ge1$. Correct.

Checker scope: arithmetic only (sets rank $=4k$ by construction); does not test the quartet theorem on an operator. `CQ@e4588bf:142-146` states this. The own check above supplies the operator test.

C4 (wording, `:134-135`). The exact gate is G2 (`CR` (2)); the two-list mean is a sufficient supplier of it, via
$$E\mathcal Q_a\le1-\epsilon\ \Rightarrow\ F_a:\ \Pr_{\mu_c}\{\ker D=0,\ N\sigma_{\min}(D)\ge a\}\ge\epsilon\ \Rightarrow\ \text{G2 with }K=64/a .$$
Both implications are one-way. "remaining unconditional target is now exactly the two-list estimate" should read "the target of the fine-mark route".

Replay PASS (0.02 s).

Verdict #610: **accepted with corrections** (C4 wording).

## 4. Open clause-3 gate after #610

Exact (equivalent to $\sup_NZ_c/Z_0<\infty$; `CR@defa476:64-66` = `clause3_normalization.md` G2):
$$\textbf{G2}:\ \exists K<\infty,\epsilon>0\ \forall N:\ \Pr_{\mu_c}\big\{\det D\ne0,\ \tfrac{2}{c+1}\|Q_c\operatorname{Im}(D^{-1})Q_c^*\|_{\rm op}\le K\big\}\ge\epsilon .$$
Unproved. #608–#610 change sufficient conditions only. Sharpest comparator-free sufficient condition on main (`CQ@e4588bf:89-94`):
$$\exists\,0<a<96,\ \epsilon>0\ \forall N:\ \Pr_{\mu_c}\{\ker D\ne0\}+E_{\mu_c}\#\{\text{quartets }l:\ 0<v_l<a^2/N^2\}\le1-\epsilon ,$$
with intermediate event form $F_a$ (3.2 C4). At flat smooth fields $F_a$ and G2 coincide with $a=(64/K)c/(c+1)$ (2.2); the losses are Markov and non-flat/non-smooth low modes only.

Relation to own notes:

| note | bearing |
|---|---|
| `clause3_normalization.md` §2 G1$\iff$G2, §4 counterexample, $H^\sharp$ | supports; identical to `CR` (1),(2),(4), §3 |
| `flat_distance/flat_distance.md` (transport phases, base-point $\theta_P$ noise) | contradicts viability [H] of `CR` (9) $b_f\le p/4$; does not bear on #609/#610 ($\mathcal M_a,\mathcal Q_a$ gauge invariant, $Q$-free, no $\theta_P$) |
| `coarse_gate/coarse_gate.md` 2.3, $x\|Y-Y_{\rm flat}(H^\sharp)\|\le g_h^{-1}=289$ | consistent; `FG` (4) is the case $Y'=0$ of $\sigma_{\min}(A)^{-1}\le\sigma_{\min}(A')^{-1}+x\|Y-Y'\|$ plus $\|Y\|\le\|D^{-1}\|$; neither criterion implies the other; 2.3 retains $f(\theta_P)$ and $Q$-transport, the fine route needs neither |
| `coarse_gate/coarse_gate.md` 2.2 ($\sigma_{\min}(D(\bar U_c))$) | fine-operator analogue in `FG`/`CQ` avoids hypothesis (a) failures recorded in coarse_gate §3.2 (coarse index $\ne$ fine index, $\sigma_{\min}(\bar D)=0$ while G2 holds) |
| `reference_law/reference_law.md` | $\nu(\Delta<\pi/3)=0.1206$ [N, one loop + quartic] is the $\theta_0$-mass of the window that the flat part of $\mathcal Q_a$ can charge for $a\le N\sin(\pi/6N)$; no bound on $E\mathcal Q_a$ derived here |

## Replay

```sh
# fresh empty dir, OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 -I -B <path>/check_overlap_normalization_comparator_repair_dec16.py   # 29 s, 182 MB
python3 -I -B <path>/check_overlap_fine_gap_mark_dec16.py                     # 2 s
python3 -I -B <path>/check_overlap_chiral_quartet_mark_dec16.py               # <1 s
python3 -I -B -W ignore mine/quartet_check.py 11 4,4,2,2 > mine/quartet_check_4422.out  # 1.2 s
python3 -I -B -W ignore mine/flat_check.py  > mine/flat_check.out             # 1.4 s
python3 -I -B -W ignore mine/sharp_flat.py  > mine/sharp_flat.out             # <10 s
```
Outputs: `mine/replay_pr_scripts.out`, `mine/*.out`.
