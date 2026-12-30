Reviewer: Claude Opus 5.5 (Anthropic), cross-family review of OpenAI/Codex PRs #611–#616. Human operator: Li Botao.

Reviewed at merge commits (main, linear):

- #611 `90391b4e5a51ed61ef6d216ff67112d6cfe70da7`
- #612 `298c90719e78bae9a1403a05caed040e3254c0aa`
- #613 `ff2dd4e66b1200e422df48cbd2035f77f14ac030`
- #614 `a3907cbdd0dac3f01914f9bd83a5c75b45dae8d0`
- #615 `de632ab2bf26a97b6b91679a619786e26942b49e`
- #616 `a711b83d156c932e463dbf0fd9fb835a729651f6`

Paths relative to `n1/research/overlap_adjoint_20261205/`. Abbreviations (each file added by its PR, unchanged through `a711b83`):
`FV` = `overlap_flat_first_variation_dec16.md@90391b4`, `VW` = `overlap_visibility_weighted_gate_dec16.md@298c907`, `RM` = `overlap_reduced_mark_flat_margin_dec16.md@ff2dd4e`, `BM` = `overlap_bounded_mark_variance_dec16.md@a3907cb`, `AS` = `overlap_mark_alias_selection_dec17.md@de632ab`, `OG` = `overlap_mark_origin_average_dec17.md@a711b83`, `TP` = `overlap_terminal_prediction_dec16.md@a711b83`, `CR` = `overlap_normalization_comparator_repair_dec16.md@a711b83`. `CC` = `claude_c14_20261216/` at clone head `a1ab819`.
Own scripts/outputs: `rev611/mine/`; replays of PR checkers: `rev611/replay/`.

## 0. Independence note

Replayed (copied out of the untrusted folder, `python3 -I -B`, single thread, guard 700 MB/115 s): all six PR checkers, PASS; #611 output numbers identical to the PR body ($v=0.04886425$, gap $0.45113575$, non-toron norms $5.44,1.36,0.340\cdot10^{-8}$, toron $0.0741311$).
Independent (own code `mine/lib.py`: own adjoint overlap, chiral basis, time = axis 0 antiperiodic, own tree-transported block source $Q$ with seam signs, own mark):
`mine/t611.py` (#611 cancellation, Schur bound, #612 identity), `mine/t615.py` (#615 block covariance and alias selection, #616 origin average, comparator differentials), `mine/consts.py` (all constants of #612–#614, mpmath 30 digits).
Read only (not replayed): `TP` §3–§4 one-strength theorem and vacancy identity (used as inputs by #612–#616); `CR` §3 comparator definition.
Authorship: 6 squash commits, author lbotao399-stack, 2 commits per PR, headers "OpenAI Codex" (`FV:4`, `VW:3`–`AS:5`), no Claude trailer. Content overlap: #611 (6) is the expanded proof of `CC/fine_gap_event/fine_gap_event.md@a1ab819:71` (4.2) (Claude). For that item this review is not independent of the reviewer's prior note.

## 1. PR #611

### 1.1 Claims

`FV:29` $G=D^*D=\operatorname{Re}D$. `FV:47-48` selection $G'(0)_{(q',p'),(q,p)}=0$ unless $q'=q+r,\ p'=p+k$. `FV:57,65,71` $E=E_{(+1,p_*)}\oplus E_{(-1,-p_*)}$ (8 complex dim), $\hat A_{\mu,0}(0)=0\Rightarrow EG'(0)E=0$. `FV:96,103-106` $\|tG_1+t^2R\|\le\delta/4\Rightarrow|v(t)-v_*|\le t^2\|R\|+\frac4\delta\|tG_1+t^2R\|^2$. `FV:124-133` $\delta=\Theta(N^{-2})$; no cutoff-uniform fine-gap conclusion.

### 1.2 Checks

$V=2D-1$ unitary: $D^*D=\tfrac{2+V+V^*}{4}=\operatorname{Re}D$. Translation and constant Cartan rotation commute with $U_\theta$; $G(U)$ is equivariant, so $G'(0)[A_{k,r}]$ maps $(q,p)\to(q+r,p+k)$.
Diagonal blocks: $r=0,k=0$ = constant Cartan, removed by (5). Off-diagonal $(+1,p_*)\leftrightarrow(-1,-p_*)$: $|\Delta q|=2\notin\{0,1\}$. Hence $EG_1E=0$; all eigenvalue derivatives in the cluster vanish.
Feshbach/Schur: $P:=tG_1+t^2R$, $EG(t)E=v_*E+t^2ERE$, $EG(t)E^\perp=EPE^\perp$; Weyl $|v-v_*|\le\delta/4$; $\operatorname{dist}(v,\operatorname{spec}E^\perp G(t)E^\perp)\ge\delta-\tfrac\delta4-\tfrac\delta4=\tfrac\delta2$:
$$|v(t)-v_*|\le t^2\|R\|+\tfrac2\delta\|P\|^2\le t^2\|R\|+\tfrac4\delta\|P\|^2 .$$
(9) correct; constant $4/\delta$ conservative ($2/\delta$ suffices).
Own check (`mine/t611.out`, lattice $4\cdot4\cdot2\cdot2$, $\theta=(1.05,0.35,0.2,0.15)$): $\|G_0-\operatorname{Re}D_0\|=3.2\cdot10^{-14}$; cluster dim 8, $v_*=0.0411125$, $\delta=0.105334$; neutral colour weight in $E$: $3\cdot10^{-29}$; two random non-toron fields, $\|EG_1E\|_{\rm c.d.}=1.34,0.334,0.0836\cdot10^{-7}$ at $\epsilon=4,2,1\cdot10^{-3}$ (ratio 4, i.e. $O(\epsilon^2)$), $\|G_1\|=0.285$; constant temporal Cartan: $\|EG_1E\|=0.0670$; Schur bound holds at $t=0.02,0.05$ (hypothesis satisfied) with margin $\ge80\times$.
§3: $v_*=\Delta^2/(4N^2)(1+O(N^{-2}))$, next level $O(N^{-2})$ on compact nonresonant sets $\Rightarrow\delta=\Theta(N^{-2})$. Correct; stated as non-claim.

### 1.3 Corrections

C1 (attribution, `FV:8-10,135`). "reports numerically": `CC/fine_gap_event/fine_gap_event.md@a1ab819:71` (4.2) states the selection argument ($k=0$ Cartan only); numerics in `val_oneloop.out`. #611 adds the $|\Delta q|=2$ off-diagonal argument, the full degenerate block, and (9).
C2 (constant, optional). (9) holds with $2/\delta$.

Verdict #611: **accepted** (C1, C2 cosmetic). Gate: none changed; supplies the [R] first-order step of `CC/fine_gap_event` (L1) one-loop content; L1, L2 open.

## 2. PR #612

### 2.1 Claims

`VW:21` $K=D^{-1}-1$, $K^*=-K$. `VW:35-37` $S=x^2\sum_{0<v<1}\frac{1-v}{v}\tau_v=x^2\|QK\|_{\rm HS}^2$, $\tau_v=\operatorname{Tr}(P\Pi_v)$. `VW:56-57` $x^2\|Y\|_{\rm op}^2\le x^2\|Y\|_{\rm HS}^2\le S$, $\sigma_{\min}(A)\ge(1+S)^{-1/2}$. `VW:67-69,75,84` $\Pr\{\sigma_{\min}(A)\ge(1+R^2)^{-1/2}\}\ge1-\Pr\{\ker D\ne0\}-E[S;\ker D=0]/R^2$; under (8) $Z_c/Z_0\le\epsilon^{-1}(1+R^2)^{3\cdot32^4}$. `VW:99` $S<64^2\operatorname{rank}Q/a^2$ on the fine-gap event.

### 2.2 Checks

$\operatorname{Re}D^{-1}=1\Rightarrow K=i\operatorname{Im}D^{-1}$, $K^*=-K$. $D$ normal, eigenvalue $z$, $z+\bar z=2|z|^2$: $|z^{-1}-1|^2=\frac{1-2\operatorname{Re}z+|z|^2}{|z|^2}=\frac{1-v}{v}$, $v=|z|^2$; $KK^*=f(D^*D)$ $\Rightarrow\operatorname{Tr}(PKK^*)=\sum\frac{1-v}v\tau_v=\|QK\|_{\rm HS}^2$.
$\|QKQ^*\|_{\rm HS}\le\|QK\|_{\rm HS}\|Q^*\|=\|QK\|_{\rm HS}$. Markov on $\{\ker D=0\}$. Vacancy identity `TP:183` $Z_0/Z_c=E_c\prod_{i\le l}u_i^2$, $u_i\le1$: $Z_0/Z_c\ge\epsilon(1+R^2)^{-l}$. (10): $v\ge a^2/N^2\Rightarrow\frac{1-v}v<\frac{N^2}{a^2}$, $xN<64$, $\sum\tau_v\le\operatorname{rank}Q=n$. All correct.
Own check (`mine/t611.out`, random field, own $Q$, $x=0.4$): $\|K+K^*\|=9\cdot10^{-14}$; $S_{\rm direct}=S_{\rm spectral}=3.4492187953$; $x^2\|Y\|_{\rm HS}^2=1.2207$, $x^2\|Y\|_{\rm op}^2=0.1205$.

### 2.3 Corrections / caveats

C3 (supplier comparison, `VW:102-104`). Event level correct: $F_a\subset\{S<64^2n/a^2\}$. Supplier level not comparable: (8) needs $E_{\mu_c}[\tau_v/v]<\infty$, an inverse moment; the two-list count of #610 needs none. Under $\mu_c$ the terminal mass removes the Pfaffian suppression of $Q$-visible near-zero modes, so finiteness of $E_{\mu_c}S$ requires $\int\rho_c(\sigma)\sigma^{-2}d\sigma<\infty$ [H, not proved]. #614 (`BM:63-64`) records the same issue. "strictly stronger than the physical gate" should be read at event level only.
C4 (constant size). On the fine-gap event (10) gives $R^2=64^2n/a^2$, $n=12\cdot32^4$: $1.68\cdot10^{12}$ at $a=a_{\pi/3}$; (9) then $\le\epsilon^{-1}(1+64^2n/a^2)^l$, vs $((1+64^2/a^2)/\epsilon)^l$ from #609/#610 (HS loses $n$ inside the power, gains $\epsilon^{l-1}$).

Verdict #612: **accepted with corrections** (C3 wording/caveat). Gate: new sufficient condition (8) for G1 (equivalently G2 event with $K=R$); G0, G1, G2 open; $F_a$ bypassed, not addressed.

## 3. PR #613

### 3.1 Claims

`RM:23-25` $A_a=(1+iaxY)^{-1}$, $m_a=\tfrac14\operatorname{Tr}(1-\operatorname{Re}A_a)$, $0\le m_a\le l$. `RM:36-37` $\sup_Nd(a)<1\Rightarrow\sup_NZ_c/Z_0<\infty$. `RM:57,63,71` $x\|Y_{\rm flat}\|\le K_h=64/a_h$, $a=a_h/(256\sqrt l)$, $m_a(\rm flat)\le1/16$. `RM:90,97-99,105-106` $\sup|g'|=9/(8\sqrt3)$, $|m_a(Y)-m_a(Z)|\le C_h\|x(Y-Z)\|_{\rm HS}$, $C_h=9a_h/(4096\sqrt3)$. `RM:121-123,130,136` $d(a)\le\frac1{16}+b_a+k_a+C_he_a$; supplier $b_a+k_a+C_he_a\le\frac{15}{16}-\epsilon$. `RM:159-161` Pythagorean split of $e_a^2$.

### 3.2 Checks

$A_a=A_c[a+(1-a)A_c]^{-1}=(a(1+ixY)+1-a)^{-1}=(1+iaxY)^{-1}$ = `TP:268-270` $A(a)$; $1-\operatorname{Re}A_a=T^2(1+T^2)^{-1}$, $T=axY$; $d(a)$ of `TP:272-273` $=E_{\mu_a}m_a$ (trace linear). (2) = `TP:279-286` (6),(7). Correct.
$g'=2t/(1+t^2)^2$, $g''=0\iff t=1/\sqrt3$, $g'(1/\sqrt3)=9/(8\sqrt3)=0.6495190528$. Lidskii: $\sum|g(ax y_i)-g(ax z_i)|\le\tfrac{9a}{8\sqrt3}\|x(Y-Z)\|_1$; $\|\cdot\|_1\le\sqrt n\|\cdot\|_{\rm HS}$, $\sqrt n=2\sqrt l$, $a\sqrt n=a_h/128$ $\Rightarrow C_h=\frac{9a_h}{4096\sqrt3}$.
Flat: $m_a\le\frac14\operatorname{Tr}T^2\le\frac n4(aK_h)^2=l(aK_h)^2=\frac1{16}$.
$d=E[(1-f)m]+E[fm;\ker\ne0]+E[fm;\ker=0]$, $E[f\|R\|]\le(Ef)^{1/2}(E[f\|R\|^2])^{1/2}\le e_a$. Correct.
Constants (`mine/consts.out`): $a_h=0.1752437040$, $K_h=365.2057023$, $a=3.859596241\cdot10^{-7}$, $l(aK_h)^2=0.0625$, $C_h=2.223127435\cdot10^{-4}$. All match `RM:77-79,109`.

### 3.3 Corrections / remarks

C5 (`RM:159-166`). $E[xY\,|\,\mathcal G]$ requires integrability of $xY1_{\ker D=0}$ on $\{f>0\}$; not established ($\|xY\|$ is an inverse quantity). (14) holds whenever $e_a<\infty$ with the generalized conditional expectation on $\{f>0\}$; if $e_a=\infty$, (13) fails and (14) is vacuous. State this. #614 repairs it (`BM:61-64`).
C6 (C3 of review_608_610 not respected). `RM:49-51` uses $a_h$; main already has $N\sigma_{\min}(D_{\rm flat})\ge N\sin\frac h{2N}\ge h/\pi$ (`overlap_toron_localized_event_dec16.md@e4588bf:43-48`); $(h/\pi)/a_h=1.9021$. Valid but weaker.
R1 (comparator unnecessary at this $a$). $m_a\le\frac{a^2}4x^2\|Y\|_{\rm HS}^2\le\frac{a^2}4S$ on $\ker D=0$, hence
$$d(a)\le\tfrac{a^2}4E_{\mu_a}[S;\ker D=0]+E_{\mu_a}[m_a;\ker D\ne0],\qquad \tfrac4{a^2}=2.685\cdot10^{13}\ (h=\pi/3);$$
the flat part of $S$, $\le64^2n/a_h^2=1.678\cdot10^{12}$, reproduces exactly $\frac{a^2}4\cdot64^2n/a_h^2=\frac1{16}$. The #612 sum under $\mu_a$ is a comparator-free supplier at the same $a$.
R2 (difficulty). `TP:298-299`: $a^2\le\frac12\Rightarrow d(a)\le a^2(Z_c/Z_0-1)$. So (13) holds whenever $Z_c/Z_0\le1+\frac{15}{16}a^{-2}=6.29\cdot10^{12}$, and (13) gives $Z_c/Z_0\le C_\epsilon$, $\log_{10}C_\epsilon=4.035\cdot10^7$. (13) is G0 at fixed resolution with an $N$-independent constant loss; no reduction in difficulty follows from the rank cancellation.
R3 (C2 of review_608_610). $H^\sharp$ keeps the base-point Polyakov angle (`RM:115-117`, definition `CR:124-128`). At this $a$: $|z|\le m_a(U)+m_a(H^\sharp)\le\frac{a^2}4S(U)+\frac1{16}$ on $\{f>0,\ker D=0\}$ and $b_a\le\frac{a^2}4E_{\mu_a}[(1-f)S]+E_{\mu_a}[(1-f)m_a;\ker D\ne0]$; $b_a$ weights the resonance window by $m_a$, not by its probability, so the $b_f\ge0.44$ obstruction of `CC/flat_distance/flat_distance.md@a1ab819` §3.4 does not transfer [H]. It does break the first-order statements of #615/#616 (C7, C8).

Verdict #613: **accepted with corrections** (C5, C6). Gate: sufficient condition for $\sup_Nd(a)<1\iff$ G0 (`TP` (6)); unproved.

## 4. PR #614

### 4.1 Claims

`BM:24-25` $m_a=\frac14\operatorname{Tr}(1-\operatorname{Re}A_a)$ on all fields. `BM:56-58` $z=m_a(U)-m_a(H^\sharp)=\frac14\operatorname{Tr}\operatorname{Re}[A_a(H^\sharp)-A_a(U)]$, $|z|\le l$. `BM:82,91-94,100` $E[fz^2]=v_a+q_a$, $d(a)\le b_a+\frac1{16}+\sqrt{v_a+q_a}$. `BM:111-113,122-131` $C_\epsilon=1+(1-\epsilon)\max\{a^{-2}/\epsilon,\ a^{-2l}/(l-1+\epsilon)\}$, $\Pr_{\mu_c}\{\sigma_{\min}(A_c)\ge(2C_\epsilon)^{-1/2}\}\ge(2C_\epsilon-1)^{-1}$. `BM:142` prediction form.

### 4.2 Checks

$\operatorname{Re}A=AA^*=(1+T^2)^{-1}$. (6): $f\bar z$ $\mathcal G$-measurable, $E[z-\bar z|\mathcal G]=0$, $z$ bounded. (7): $E[fz_+]\le(Ef)^{1/2}(E[fz^2])^{1/2}$.
(9): `TP:285` $Z_c/Z_0-1\le\max\{\frac{d}{1-d}a^{-2},\frac d{l-d}a^{-2l}\}$, both increasing in $d$, $d\le1-\epsilon$ $\Rightarrow C_\epsilon$. Correct.
(10): $\Pi:=\prod u_i^2\in[0,1]$, $E\Pi\ge1/C$, $P:=\Pr\{\Pi\ge\frac1{2C}\}$: $\frac1C\le P+\frac{1-P}{2C}\Rightarrow P\ge\frac1{2C-1}$; $u_{\min}^2\ge\Pi$. Correct.
(11): $z_+\le|z-\bar z|+\bar z_+$. Correct. $\log_{10}C_\epsilon=4.0350\cdot10^7$ ($\epsilon=0.5,0.1$), `mine/consts.out`.

Verdict #614: **accepted**. C5 of #613 resolved. Same R2, R3 apply. Gate: sufficient bounded supplier for G0, explicit G1 constants $\tau=(2C_\epsilon)^{-1/2}$, $\epsilon'=(2C_\epsilon-1)^{-1}$; unproved.

## 5. PR #615

### 5.1 Claims

`AS:44` $F_a(T_{cz}U)=F_a(U)$ (transported rows, seam signs). `AS:59-73` $DF_a(H)[B_{(p,r)}]=0$ unless $e^{icp_\mu}=1$, i.e. $p_\mu=2\pi k_\mu/c$. `AS:85,93` charged and longitudinal directions vanish. `AS:101-107,117` with $H^\sharp$ of #613–#614 and the assumption $DH^\sharp(H)$ = flat-toron extraction: $Dz(H)[B]=Dz(H)[B_{\rm alias}]$.

### 5.2 Checks

$T_{cz}H=H$, $T_{cz}B_{(p,r)}=e^{\pm icp\cdot z}B_{(p,r)}$ $\Rightarrow$ (3),(4); $p=2\pi n/(32c)$, $e^{icp}=1\iff32|n$ $\Rightarrow$ (5). Constant Cartan $e^{i\phi\sigma_3}$ fixes $H$, rotates $B_{(p,\pm1)}$ by a phase $\Rightarrow$ (6). Orbit derivative $\Rightarrow$ (7). Correct.
Own check (`mine/t615.out`, $4\cdot4\cdot2\cdot2$, $c=2$, own transported $Q$ with seam signs, $x=0.4$, $a=1$):

| test | value |
|---|---|
| $F(T_{c e_0}U)-F(U)$ (crosses antiperiodic seam), $F(T_{ce_1}U)-F(U)$, random field | $0,\ 0$ |
| $F(T_{e_0}U)-F(U)$, $F(T_{e_1}U)-F(U)$ | $-9.9\cdot10^{-3},\ -3.3\cdot10^{-3}$ |
| $DF$, neutral $A_0$, $p_1=\pi/2$ (non-alias) | $-4\cdot10^{-13}$ |
| $DF$, neutral $A_0$, $p_1=\pi$ (alias) | $-8.758\cdot10^{-2}$ |
| $DF$, neutral $A_2$, $p_1=\pi/2$ / $\pi$ | $9\cdot10^{-13}$ / $-5.547\cdot10^{-2}$ |
| $DF$, charged $A_0$, alias momentum | $0$ |

### 5.3 Correction

C7 (comparator hypothesis false for the stated comparator, `AS:101-107`). $H^\sharp$ of #613–#614 uses the temporal Polyakov angle at the terminal-source base point (`CR:124-128`, `RM:115-117`, `BM:39-40`). For $\theta_P=\arg$ of $\prod_tU_0(t,x_b)$:
$$D\theta_P(H)[B]\propto\sum_tB^{(3)}_0(t,x_b)\ne0\quad\text{for every neutral temporal mode with }p_0=0,\ \text{any spatial }p ,$$
so $DF_a(H)\,DH^\sharp(H)[B]=\partial_{\theta_0}F_a(H)\,D\theta_P[B]\ne0$ on non-toron, non-alias, transverse directions. Own numbers (`mine/t615.out`, non-alias mode $A_0^{(3)}\propto\cos(\pi x_1/2+0.3)$): $\partial_{\theta_0}F_{\rm flat}=0.30914$, $D\theta_P[B]=0.95534$, $Dz[B]=-0.29534$ (base-point comparator) vs $DF[B]=-4\cdot10^{-13}$.
Repair: averaged (translation-invariant) holonomy, e.g. $\bar\theta_0=\arccos\big(\overline{\tfrac12\operatorname{Re}\operatorname{tr}P(x)}\big)$ (spatial analogues with mixed invariants for sign), smooth on the nonresonant chart; own check $D\bar\theta_0[B]=0$, $Dz[B]=-4\cdot10^{-13}$. The flat margin $fm_{\rm flat}\le f/16$ (`BM:51`) holds for any flat $H^\sharp$ with $\Delta\ge h$, so (8) of #614 is unaffected. This is C2 of review_608_610 / `CC/flat_distance/flat_distance.md@a1ab819` §3.4 in first-order form. Otherwise (9) must add $\{\text{neutral},\ \mu=0,\ p_0=0\}$ (and the spatial base-point lines) to $B_{\rm alias}$.

Verdict #615: **accepted with corrections** (C7). (2)–(7) correct as stated; (9) correct only for a toron-extraction comparator, which #613–#614 do not define. Gate: support statement; no gate change.

## 6. PR #616

### 6.1 Claims

`OG:36,43-44` $p_s(U)=p_0(T_{-s}U)$, $m_s=m_0\circ T_{-s}$, $Z_a^s=Z_a^0$, $d_s=d_0$. `OG:54-63` $\bar p,\bar m$, $\bar E\bar m=d_0$. `OG:82` one-site invariance. `OG:96` $D\bar m(H)=|S|^{-1}\sum_sDm_s(H)$. `OG:118` $D\bar z(H)=0$. `OG:144-151` bounded gate in the enlarged law.

### 6.2 Checks

(3): $\mu_\beta$ translation invariant. (5): $\int\bar p\bar m=|S|^{-1}\sum_s\int p_sm_s=Z_a^0d_0$. (7): $\sum_sp_0(T_{t-s}U)$ with $p_{s+ce_\mu}=p_s$. (8): at $H$, $p_s=p$, $m_s=m$:
$$D\bar m=\frac{m\sum Dp_s+p\sum Dm_s}{|S|p}-\frac{mp|S|\sum Dp_s}{(|S|p)^2}=\frac1{|S|}\sum_sDm_s .$$
Translation-invariant linear functional $\Rightarrow$ only $p=0$. Correct. $\bar m(H^\sharp)=m_0(H^\sharp)$ for flat $H^\sharp$ (gauge-equivalent to uniform links). (12): proof of #614 unchanged. Correct.
Own check (`mine/t615.out`): alias mode, $DF[T_{-s}B]$ over 16 origins $=\pm8.758\cdot10^{-2}$, mean $0$.

### 6.3 Correction

C8 (= C7, `OG:106-108,130`). (10) needs $DH^\sharp(H)$ = toron extraction; false for the base-point Polyakov comparator: $D\bar z[B]=-\partial_{\theta_0}\bar m(H)\,D\theta_P[B]\ne0$ (same numbers as C7, $\bar m=F$ at flat). "the same translation-invariant safe-holonomy cutoff as in #614" (`OG:130`): the #614 cutoff is a function of $\theta_P(x_b)$, not translation invariant. Replace $H^\sharp$, $f$ by averaged-holonomy versions; then (10) holds and (12) unchanged.

Verdict #616: **accepted with corrections** (C8). Gate: none changed; linear term removed in the toron-comparator chart; quadratic remainder, $\bar b,\bar v,\bar q$ open.

## 7. Gate status after #616

| gate | status | changed by #611–#616 |
|---|---|---|
| G0 $\sup_NZ_c/Z_0<\infty$ $\iff$ $\exists a:\sup_Nd(a)<1$ (`TP:279`) | open | new sufficient suppliers: `VW` (8); `RM` (13); `BM` (8); `OG` (13) |
| G1/G2 | open | `VW` (7); `BM` (10) explicit constants |
| $F_a$, two-list (#609/#610) | open | not used; `VW` C3 |
| L1, L2 (`CC/fine_gap_event`) | open | #611 = [R] first-order part of L1 |
| C14 clause 3 / C18 at B08.5 | open | no score change claimed; none warranted |

Review_608_610 corrections: C1, C4 (PR-body / wording) not applicable; C2 (base-point Polyakov) not adopted, now an error in #615/#616 (C7, C8); C3 (flat bound $h/\pi$) not adopted (C6).

## Replay

```sh
# R = .../scratchpad/c14/rev611 ; guard: 700 MB RSS / 115 s wall, single thread
cd R/replay; for f in check_*.py; do bash R/guard_v2.sh ${f%.py} $f; done   # 6 PASS, <=1 s each
cd R/mine
bash R/guard_v2.sh t611   t611.py     # 8 s, 189 MB
bash R/guard_v2.sh t615   t615.py     # 17 s, 140 MB
bash R/guard_v2.sh consts consts.py   # <1 s
```
