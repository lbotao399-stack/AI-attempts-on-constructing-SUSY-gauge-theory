Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input main `defa47682ef26c7391035db9457d9b323d3480b1`; PR #600 head `0086cca` (branch `work/305-claude-c14-regime-finetags`). Distinct (non-Anthropic) analytic review requested.

# C14 clause 3, adjoint overlap: the terminal gate against the coarse overlap $D(\bar U_c)$

Keys. `P` = `0086cca`, `R` = `defa476`. `OA` = `n1/research/overlap_adjoint_20261205/`, `CC` = `OA/claude_c14_20261216/`.
Tags: [R] proved here or cited; [N] floating-point evaluation of an exactly defined quantity; [H] one-loop / model / extrapolation.
Scripts and outputs: this directory (`c14/G2/`).

## 0. Imported

- `CC/clause3_normalization.md@P:76-86`: $\operatorname{Re}D^{-1}=1$, $Y=Q\operatorname{Im}(D^{-1})Q^*$, $A=(1+ixY)^{-1}$, $\sigma_{\min}(A)^{-2}=1+x^2\|Y\|^2$, $x=\frac2{c+1}$, $\alpha=\frac2{c-1}$; `:93-96,237-244`: G2.
- `OA/overlap_normalization_comparator_repair_dec16.md@R:60-75`: gate (2), $Z_c/Z_0\le((1+K^2)/\epsilon)^{3\cdot32^4}$; `:140-152`: (7) $\Pr_{\mu_c}\{\sigma_{\min}(A)\ge g_h/2\}\ge E_\nu f-\eta_f-b_f$, $b_f=E[f\,1\{\|A-A_{\rm flat}(H^\sharp)\|_{\rm op}>g_h/2\}]$.
- `OA/overlap_toron_localized_event_dec16.md@R:45-56`: $\sigma_{\min}(D_{\rm flat})\ge\sin\frac h{2N}$ on $\mathcal E_h$, $\sigma_{\min}(A_{\rm flat})\ge g_h=\frac h{h+96\pi}$; `OA/overlap_toron_smooth_test_dec16.md@R:25-36`: comparator with spatial links $=1$.
- `OA/uv20_exact_blocking.md@R:33-46`: $Q$ = increasing-coordinate tree transport, coefficient $\ell^{-d/2}$, $QQ^*=1$, $Q\,\mathrm{chir}=\mathrm{chir}\,Q$; `:66-78`: coarse link = ordered product of $\ell$ fine links; Haar disintegration into coarse Haar $\times$ fibre Haar.
- `CC/coarse_overlap_comparison.md@P:88-92` ($D^\flat$), `:94-99` ($\hat D$, $A(1)=s_\ell D_c$), `:101-112` ($Z^\flat$, (I-a), (I-b)), `:43-53` (free discrepancy), `:172-174` (Lemma Z).
- `CC/flat_distance/flat_distance.md@P:51-63` (Lipschitz: $\|D-D'\|\le4\varepsilon_\infty$ when $|H|,|H'|\ge2^{-1/2}$), `:158-184` (one-loop $\sqrt\lambda\|\mathcal C\|$), `:197` (transport obstruction).
- `CC/reference_law/reference_law.md@P:130-139` (ν), `:207-212` ($\nu(\Delta<\pi/3)=0.1206$, $E_\nu f=0.8421$), `:236-240` ($\sigma_N$); $\lambda=2\kappa_w=236193.3$, $\sqrt\lambda=486.0$.
- `OA/conditional_charged_pressure.md@R:3,46`: law of the straight terminal products $W$ ($=\bar U_c$) jointly with index $4k$ under the top law $=$ product Haar up to $\exp[\pm C_rV(1+\log\beta)\beta^{-1/5}]$, $V=N^4$.

## 1. Exact identity

### 1.1 One step, $\ell=c$

Any $Q$ with $QQ^*=1$; $D$ (fine, $N^4$), $\bar D:=D(\bar U_c)$ (coarse $32^4$, same kernel, thermal), both invertible:

$$
K:=\operatorname{Im}D^{-1},\quad \bar K:=\operatorname{Im}\bar D^{-1},\quad
D^\flat:=cD[1+(c-1)D]^{-1},\quad (D^\flat)^{-1}=1+iK/c,
$$

$$
\hat D^{-1}:=Q(D^\flat)^{-1}Q^*=1+iY/c,\qquad Z^\flat:=\bar DQ-QD^\flat ,
$$

$$
\bar D^{-1}Z^\flat(D^\flat)^{-1}Q^*=Q(D^\flat)^{-1}Q^*-\bar D^{-1}QQ^*=\hat D^{-1}-\bar D^{-1}=i(Y/c-\bar K),
$$

$$
\boxed{\ \tilde R:=-i\bar D^{-1}Z^\flat(D^\flat)^{-1}Q^*=\frac Yc-\bar K=\tilde R^*,\qquad Y=c(\bar K+\tilde R).\ }
$$

$s:=xc=\frac{2c}{c+1}=s_c^{-1}$, $s_c=\frac{1+c^{-1}}2$:

$$
\boxed{\ A=(1+is(\bar K+\tilde R))^{-1},\qquad A^{-1}=\bar A^{-1}+is\tilde R,\qquad A-\bar A=-is\,A\tilde R\bar A,\ }
$$

$$
\bar A:=(1+is\bar K)^{-1}=\big(s\bar D^{-1}+1-s\big)^{-1}=s_c\bar D[1+(s_c-1)\bar D]^{-1}=g_{s_c}(\bar D),\qquad
\sigma_{\min}(\bar A)^{-2}=1+s^2\big(\sigma_{\min}(\bar D)^{-2}-1\big).
$$

Normalizations: $D_c^{-1}:=c^{-1}QD^{-1}Q^*+\frac{1-c^{-1}}2=s_c+iY/c$ ⇒ $A=(1+iY/(cs_c))^{-1}=s_cD_c$;
$D_c^{-1}-\bar D^{-1}=i\tilde R-(1-s_c)=\bar D^{-1}Z^\flat(D^\flat)^{-1}Q^*-\frac{1-c^{-1}}2$ ((I-b) of `CC/coarse_overlap_comparison.md@P:108` at $\ell=c$). The factor $x=\frac2{c+1}$ enters only through $s=xc$.
Covariance (any tree with roots $cX$): $D\mapsto GDG^{-1}$, $Q\mapsto G_cQG^{-1}$, $\bar U_\mu(X)\mapsto G(cX)\bar U_\mu(X)G(cX+c\hat\mu)^{-1}$ ⇒ $A,\bar A,\bar K,\tilde R\mapsto G_c(\cdot)G_c^{-1}$, $G_c=G|_{\rm roots}$.

### 1.2 Composite $c=3^i$

$U^{(j)}$ = $j$-fold blocked field, $D_j=D(U^{(j)})$, $Q_j$: level $j-1\to j$ ($\ell=3$), $Q_c=Q_i\cdots Q_1$, $Q_{i\leftarrow j}:=Q_i\cdots Q_{j+1}$, $K_j=\operatorname{Im}D_j^{-1}$, $Z_j^\flat=D_jQ_j-Q_jD_{j-1}^\flat$:

$$
\tfrac13Q_jK_{j-1}Q_j^*=K_j+\tilde R_j,\qquad \tilde R_j=-iD_j^{-1}Z_j^\flat(D_{j-1}^\flat)^{-1}Q_j^*
$$

$$
\Rightarrow\ \frac Yc=K_i+\sum_{j=1}^{i}3^{\,j-i}\,Q_{i\leftarrow j}\tilde R_jQ_{i\leftarrow j}^*,\qquad
\|\tilde R\|\le\sum_{j=1}^i3^{\,j-i}\|\tilde R_j\|\qquad(\text{all }D_j\text{ invertible}).
$$

### 1.3 Free

$Q_0$ alias weights $|q(p)|^2=\prod_\mu\frac{\sin^2(cp_\mu/2)}{c^2\sin^2(p_\mu/2)}$, $p_m=(P+2\pi m)/c$, $k(p)=\frac{\sin p}{S+a}$:

$$
Y_0(P)=-\gamma\cdot B(P),\quad B=\sum_m|q(p_m)|^2k(p_m),\quad \bar K_0(P)=-\gamma\cdot k(P),\quad \tilde R_0(P)=-\gamma\cdot\big(B/c-k\big).
$$

On-axis $P=(P_0,0,0,0)$: only temporal aliases, $S=1$, $S+a=1-\cos p$, $k=\cot\frac p2$, $|q|^2=\frac{\sin^2(P_0/2)}{c^2\sin^2(p/2)}$; with $\theta_m=\theta+\pi m/c$, $\sum_m\csc^2\theta_m=c^2\csc^2c\theta$ ⇒ $\frac{d}{d\theta}$:

$$
\sum_{m=0}^{c-1}\cot\theta_m\csc^2\theta_m=c^3\csc^2(c\theta)\cot(c\theta)\ \Rightarrow\ \frac{B(P)}c=\cot\frac{P_0}2=k(P),\quad \tilde R_0(P)=0 .
$$

$\max_P|k|$, $\max_P|B|$ at $P=(\pi/32,0,0,0)$ ⇒ $\sigma_{\min}(A_0)=\sigma_{\min}(\bar A_0)$ exactly. `free32.py` [N]:

| $c$ | grid | $\|\tilde R_0\|=\max_P\lvert B/c-k\rvert$ | argmax $P/(\pi/32)$ | $x\|Y_0\|=s\|\bar K_0\|$ | $\sigma_{\min}(A_0)=\sigma_{\min}(\bar A_0)$ | $\max_P\|A_0-\bar A_0\|$ |
|---|---|---|---|---|---|---|
| 3 | all $P$ (symmetry-reduced) | 0.151634 | (5,6,6,6) | 30.5332 | 0.032734 | 0.178297 |
| 9 | all $P$ | 0.173519 | (5,6,6,6) | 36.6398 | 0.027283 | 0.237226 |
| 27 | 1540-point subset ($\ge$) | 0.164762 | (5,4,4,8) | 39.2570 | 0.025465 | 0.253897 |

### 1.4 Verification (`id_check.py`, dense exact overlap)

Residuals of: $\operatorname{Re}D^{-1}=1$; $A_{\rm def}=(1+\alpha)(1-\alpha QL^{-1}Q^*)=(1+ixY)^{-1}$; $(D^\flat)^{-1}=1+iK/c$; $\hat D^{-1}=1+iY/c$; (I-a); (I-b); $A=s_cD_c$; $\tilde R=\tilde R^*$; $Y/c-\bar K-\tilde R=0$; $A^{-1}=1+is(\bar K+\tilde R)$; $\bar A=g_{s_c}(\bar D)$.

| model | $c$ (tree) | field | max residual | telescoping 1.2 | $\|A(U^g)-G_cAG_c^*\|$, $\|\tilde R(U^g)-G_c\tilde RG_c^*\|$ |
|---|---|---|---|---|---|
| 2D U(1), $N=18$ | 3; 9 (3×3); 9 (one step) | free, amp 0.1, 0.3 | $\le8.7\cdot10^{-13}$ ($\det\bar D\neq0$ cases) | $1.1\cdot10^{-14}$, $1.2\cdot10^{-14}$ | $\le8.2\cdot10^{-15}$, $\le4.0\cdot10^{-13}$ |
| 2D SU(2) adjoint, $N=18$ | 3; 9 (3×3) | amp 0.1, 0.2 | $\le1.5\cdot10^{-12}$ | $3.5\cdot10^{-14}$ | $\le2.3\cdot10^{-13}$, $\le1.2\cdot10^{-12}$ |
| 4D U(1), $N=4$ | 2 | free, amp 0.2 | $\le8.8\cdot10^{-15}$ | | $5.8\cdot10^{-15}$, $6.2\cdot10^{-15}$ |

Values: 4D free $N=4,c=2$: $\|\tilde R_0\|=0.055242$ (same in `oneloop4d.py`, independent code). 2D free: $\sigma_{\min}(A_0)=\sigma_{\min}(\bar A_0)=0.175849$ ($c=3$), $0.485643$ ($c=9$).

## 2. Reduction

### 2.1 Deterministic [R]

$\det D\neq0$, $\det\bar D\neq0$, $s\ge1$:

$$
\sigma_{\min}(A)^{-1}=\|A^{-1}\|\le\|\bar A^{-1}\|+s\|\tilde R\|,\qquad
\|\bar A^{-1}\|^2=1-s^2+s^2\sigma_{\min}(\bar D)^{-2}\le s^2\sigma_{\min}(\bar D)^{-2},
$$

$$
\boxed{\ \sigma_{\min}(A)\ \ge\ \frac{1}{s\big(\sigma_{\min}(\bar D)^{-1}+\|\tilde R\|\big)}\ \ge\ \frac12\big(\sigma_{\min}(\bar D)^{-1}+\|\tilde R\|\big)^{-1},\qquad
x\|Y\|\le s\big(\|\bar K\|+\|\tilde R\|\big),\ \ \|\bar K\|=(\sigma_{\min}(\bar D)^{-2}-1)^{1/2}.\ }
$$

Check (`id_u1_2d.out`, 2D U(1) amp 0.3): $\sigma_{\min}(A)^{-1}=26.756\le42.658$ ($c=3$), $4.536\le12.427$ ($c=9$).

### 2.2 Theorem [R]

$E_a:=\{\det\bar D\ne0,\ \sigma_{\min}(\bar D)\ge\bar\tau\}$. If for all $N$

$$
\text{(a)}\ \Pr_c(E_a)\ge\epsilon,\qquad \text{(b)}\ \Pr_c\big(E_a\cap[\{\det D=0\}\cup\{\|\tilde R\|>\rho\}]\big)\le\epsilon/2,
$$

then $\Pr_c\{\det D\ne0,\ x\|Y\|\le K\}\ge\epsilon/2$ with $K=2(\bar\tau^{-1}+\rho)$ (G2), $\Pr_c\{\sigma_{\min}(A)\ge(2(\bar\tau^{-1}+\rho))^{-1}\}\ge\epsilon/2$ (G1), and

$$
\frac{Z_c}{Z_0}\le\Big[\frac{2(1+K^2)}{\epsilon}\Big]^{3\cdot32^4}.
$$

Proof: $\Pr(E_a\cap\{\det D\neq0,\|\tilde R\|\le\rho\})\ge\epsilon-\epsilon/2$; on it 2.1.

### 2.3 Inverse-side form of (7) (any comparator) [R]

$A'=(1+ixY')^{-1}$ invertible: $A^{-1}-A'^{-1}=ix(Y-Y')$ ⇒ $\sigma_{\min}(A)^{-1}\le\sigma_{\min}(A')^{-1}+x\|Y-Y'\|$. With $A'=A_{\rm flat}(H^\sharp)$ (any coarse frame $G_cA'G_c^*$), $\sigma_{\min}(A')\ge g_h$ on $\operatorname{supp}f$:

$$
\Pr_{\mu_c}\{\sigma_{\min}(A)\ge g_h/2\}\ \ge\ E_\nu f-\eta_f-b_f^{\rm inv},\qquad
b_f^{\rm inv}:=E_{\mu_c}\big[f\,1\{\det D=0\ \text{or}\ x\|Y-Y_{\rm flat}(H^\sharp)\|>g_h^{-1}\}\big].
$$

Threshold on the difference: $g_h^{-1}$ ($=289$ at $h=\pi/3$) in $x\|Y-Y'\|$, against $g_h/2$ ($=1.73\cdot10^{-3}$) in $\|A-A'\|$ for $b_f$; $\|A-A'\|=x\|A(Y-Y')A'\|\le x\|Y-Y'\|$. 2.1 is the case $Y'=c\bar K$.

## 3. Hypothesis (a): law of $\bar U_c$

### 3.1 Exact content

$O_{\bar\tau}:=\{\bar U\in SU(2)^{4\cdot32^4}:\ H_W(\bar U)\ \text{invertible},\ \sigma_{\min}(D(\bar U))>\bar\tau\}$: open, gauge invariant, $\ne\emptyset$ for $\bar\tau<0.04907=\sigma_{\min}(\bar D_{\rm free})$ ($(1+20.355468^2)^{-1/2}$, `free32_c3.out`). $\rho_N:=(\bar U_c)_*\mu_c$ on the fixed compact space. (a) with some $\bar\tau$ ⟸ (a′):

$$
\text{(a′)}\quad \inf_N\rho_N(O_{\bar\tau})>0 .
$$

Sufficient for (a′): every weak limit point $\rho_\infty$ of $(\rho_N)$ has $\rho_\infty(O_{\bar\tau})>0$ and $\rho_N(O_{\bar\tau})>0$ for each $N$ (portmanteau, $O_{\bar\tau}$ open; compactness gives tightness); or $d\rho_N/d\mathrm{Haar}\ge h_0>0$ on a fixed ball $\subset O_{\bar\tau}$. $\epsilon$ may be arbitrarily small but $N$-independent.

Flat neighbourhood [R]: $F_h$ = commuting constant coarse connections with $\Delta(\theta)\ge h$ (temporal), spatial angles arbitrary; on $32^4$, $\sigma_{\min}(D(H))\ge\sin\frac h{64}$ (`OA/overlap_toron_localized_event_dec16.md@R:45-48` at $N=32$); free kernel $S(p)^2=u^2+1-\sum_\mu(1-\cos p_\mu)^2\ge1$ ($u=\sum_\mu(1-\cos p_\mu)$) at every real momentum ⇒ $|H_W(H)|\ge1$; $\varepsilon_\infty(\bar U,H):=\min_{G}\max_\ell\|\operatorname{Ad}\bar U^G_\ell-\operatorname{Ad}H_\ell\|$; `CC/flat_distance/flat_distance.md@P:57-63` ⇒ $\|H_W(\bar U)-H_W(H)\|\le4\sqrt2\varepsilon_\infty$, and for $\varepsilon_\infty\le(1-2^{-1/2})/(4\sqrt2)=0.0518$: $|H_W(\bar U)|\ge2^{-1/2}$, $\|D(\bar U)-D(H)\|\le4\varepsilon_\infty$:

$$
\varepsilon_\infty(\bar U,F_h)\le\tfrac18\sin\tfrac h{64}\ \Rightarrow\ \sigma_{\min}(D(\bar U))\ge\tfrac12\sin\tfrac h{64}=:\bar\tau_h\qquad(h=\tfrac\pi3:\ \varepsilon_\infty\le2.05\cdot10^{-3},\ \bar\tau_h=8.18\cdot10^{-3}).
$$

### 3.2 Status of (a)

- Not implied by repo results read: `OA/conditional_charged_pressure.md@R:46` compares the law of $W=\bar U_c$ (with index) to product Haar only up to $\exp[C_rV(1+\log\beta)\beta^{-1/5}]$, $V=N^4$ (not $N$-uniform; stated there, "None of these estimates bounds the unscaled terminal-to-vacuum ratio"); `OA/uv20_exact_blocking.md@R:73-78` is the reference (Haar) disintegration only.
- ν: constant fine links $e^{iX\cdot\sigma/N}$ ⇒ $\bar U_c=e^{iX\cdot\sigma/32}$ flat, same holonomy; $\nu\{\sigma_{\min}(\bar D)\ge\sin\frac h{64}\}\ge\nu(\mathcal E_h)=1-0.1206=0.879$ ($h=\pi/3$, $N=2592$, `CC/reference_law/reference_law.md@P:207-212`) [H as a statement about $\mu_c$].
- One loop [H]: per coarse link straight-line phase (tree gauge $=$ Landau root-to-root line), $\sqrt\lambda\,\mathrm{rms}\,\bar\varphi=1.10,1.30,1.81,2.20$ ($c=2,3,4,6$, $M=2$; $1.08,1.38$ at $M=3$, $c=2,3$) $\approx0.75$–$0.9\sqrt c$ (perimeter); at $\lambda=2\kappa_w$: $\approx(1.5$–$1.9)\cdot10^{-3}\sqrt c$ per link, against $\varepsilon_\infty\le2.05\cdot10^{-3}$ required on all $4\cdot32^4$ links. Ball probability in 3.1: positive at fixed $c$, decreasing in $c$ at fixed λ. (a′) itself (no ball) open.
- Topology. Top law unrestricted (`CC/clause3_normalization.md@P:99-103,244`): index-$4k\neq0$ fields have $\det D=0$, $\sigma_{\min}(A)=0$, outside G2 and inside the exceptional set of (b). $E_a$ ⇒ $\operatorname{ind}\bar D=0$. Fine and coarse index: equal in the admissible examples, different in two non-admissible ones (`coarse_kernel.out`, `id_topo.out`, 2D U(1), $N=18$):

| fine charge | $c$ | fine $(\dim\ker D,\ \operatorname{ind})$ | coarse $(\dim\ker\bar D,\ \operatorname{ind})$ | $\max$ coarse plaquette angle | $\sigma_{\min}(A)$ |
|---|---|---|---|---|---|
| 1 | 3, 9 | (1, 1) | (1, 1) | | 0 |
| 2 | 3 | (2, 2) | (2, 2) | | 0 |
| 2 | 9 ($M=2$) | (2, 2) | (0, 0) | $\pi$ | 0 |
| 0 (amp 0.1) | 9 ($M=2$) | (0, 0) | (1, −1) | $0.797\pi$ (true flux $-1.203\pi$ wraps) | 0.364 |

Last row: $E_a$ fails while the G2 event holds ($\sigma_{\min}(D)=0.0567$). Same in 2D SU(2) adjoint, amp 0.2, $c=9$: $\sigma_{\min}(\bar D)=0$, $\sigma_{\min}(A)=0.243$ (`id_su2_2d.out`).

## 4. Hypothesis (b): size of $\tilde R$

### 4.1 One-loop model (`oneloop4d.py`) [H]

U(1) Cartan sector, adjoint charge 1, $\varphi=2a$, $\operatorname{cov}a=P_T/(\lambda|\kappa|^2)$, $k\ne0$; $N=Mc$; tree gauge ($\alpha=0$ at roots, $Q=Q_0$, $\bar\varphi_\mu(X)=\varphi^{\rm tr}_\mu(cX+(c-1)\hat\mu)$); first order exact: $\delta\operatorname{sgn}H=\sum_r\lambda_r\Phi_r(\delta H-\hat H\delta H\hat H)\Phi_r$ from the eigen-decomposition of $[1/(S_a+S_b)]$ on the distinct values of $S\in[1,7]$ (rank 11–12, error $\le3.3\cdot10^{-14}$); coarse first order dense Daleckiĭ–Kreĭn. Validation `check_fo.out` ($M=2$, $c=2$, dense finite differences): $\|\delta Y_{\rm fd}-\delta Y\|/\|\delta Y\|=2.0\cdot10^{-8}$, $\|\delta\bar K_{\rm fd}-\delta\bar K\|/\|\delta\bar K\|=3.8\cdot10^{-8}$ ($\epsilon=10^{-4}$, $\propto\epsilon^2$). $\delta\tilde R=\delta\tilde R^*$ to $\le8.5\cdot10^{-16}$.

Means (λ-free, $\sqrt\lambda\times$ first order; samples 5,5,5,3,3,3):

| $M$ | $c$ | $x\|Y_0\|$ | $\|\tilde R_0\|$ | $x\|\delta Y\|$ | $s\|\delta\bar K\|$ | $s\|\delta\tilde R\|$ | $\|\delta A\|$ root | $\|\delta A\|$ mean | $\|\delta A-\delta\bar A\|$ root / mean | $\mathrm{rms}\,\bar\varphi$ |
|---|---|---|---|---|---|---|---|---|---|---|
| 2 | 2 | 1.3333 | 0.0552 | 1.077 | 1.272 | 1.490 | 0.644 | 0.474 | 0.841 / 0.836 | 1.10 |
| 2 | 3 | 1.5000 | 0.0689 | 1.772 | 1.780 | 2.390 | 0.934 | 0.610 | 1.160 / 1.152 | 1.30 |
| 2 | 4 | 1.6000 | 0.0745 | 2.443 | 2.747 | 3.200 | 1.248 | 0.733 | 1.566 / 1.563 | 1.81 |
| 2 | 6 | 1.7143 | 0.0793 | 3.121 | 3.245 | 3.717 | 1.462 | 0.949 | 1.890 / 1.869 | 2.20 |
| 3 | 2 | 2.3094 | 0.0754 | 1.687 | 1.560 | 2.077 | 0.721 | 0.564 | 0.887 / 0.887 | 1.08 |
| 3 | 3 | 2.5981 | 0.0963 | 2.601 | 2.321 | 3.215 | 1.021 | 0.762 | 1.328 / 1.328 | 1.38 |

$\|\delta A\|$ root reproduces `CC/flat_distance/flat_distance.md@P:166-169` (0.659, 0.919, 1.266, 1.677), mean column (0.441, 0.536, 0.799, 0.840) within sample spread.

Fits $M=2$, $c=2\to6$: $s\|\delta\tilde R\|\propto c^{0.83}$, $x\|\delta Y\|\propto c^{0.97}$, $\|\delta A-\delta\bar A\|\propto c^{0.74}$, $\|\delta A\|_{\rm root}\propto c^{0.75}$, $\|\delta A\|_{\rm mean}\propto c^{0.63}$. $M=2\to3$: $s\|\delta\tilde R\|\times1.39$ ($c=2$), $\times1.35$ ($c=3$).

Readings:
- $s\|\delta\tilde R\|>x\|\delta Y\|$ in all six cases; $\|\delta A-\delta\bar A\|>\|\delta A\|_{\rm root}$ in all six: $D(\bar U)$ does not cancel the transport term and does not remove the growth in $c$.
- Mechanism: $\bar U_c$ carries the straight root-to-root line phase, rms $\propto\sqrt c$ (last column), seen by $\bar K$ linearly; $Y$ sees block-averaged tree transports (`CC/flat_distance/flat_distance.md@P:176,197`). Neither is the other's comparator beyond the gauge (frame) part.
- Frame: $\delta(A-\bar A)$ changes $\le1.1\%$ between root and mean frames ($A-\bar A$ covariant, shift $i[\beta_c,A_0-\bar A_0]$, $\|A_0-\bar A_0\|\le0.122$); $\delta A$ changes 22–41%.
- Lemma Z (`CC/coarse_overlap_comparison.md@P:172-174`) controls $Z^\flat$ on $\operatorname{ran}\Pi_t$; here $\tilde R=-i\bar D^{-1}Z^\flat(D^\flat)^{-1}Q^*$ with $\|(D^\flat)^{-1}Q^*\|^2=\|1+QK^2Q^*/c^2\|\ge1+\|Y\|^2/c^2$ ($QK^2Q^*\ge(QKQ^*)^2$): an operator bound on $\tilde R$ through $Z^\flat$ requires a bound on $QK^2Q^*$, not weaker than G2.

### 4.2 Size against the thresholds [H]

$\lambda=2\kappa_w$, $\sqrt\lambda=486.0$; one-loop values at $M\le3$, $c\le6$:

| route | requirement | value | threshold |
|---|---|---|---|
| (7), Weyl on $A$ | $\|A-A_{\rm flat}\|\le g_h/2$ | $\|\delta A\|=(0.64$–$1.46)/\sqrt\lambda=1.3$–$3.0\cdot10^{-3}$ (root); $(0.47$–$0.95)/\sqrt\lambda$ (mean) | $1.73\cdot10^{-3}$ ($h=\pi/3$): exceeded for $c\ge3$ (root), $c=6$ (mean) |
| 2.2, $D(\bar U)$ | $\|\tilde R\|\le\rho$ | $\|\tilde R_0\|+\|\delta\tilde R\|\le0.10+0.0045$; $32^4$: $\|\tilde R_0\|=0.152$–$0.174$ | $\rho$ any fixed constant |
| 2.3, flat inverse | $x\|Y-Y_{\rm flat}\|\le g_h^{-1}$ | $x\|\delta Y\|=(1.08$–$3.12)/\sqrt\lambda=2.2$–$6.4\cdot10^{-3}$ | $289$ |

$x\|\delta Y\|/x\|Y_0\|=(0.73$–$1.82)/\sqrt\lambda=1.5$–$3.7\cdot10^{-3}$. Linear fits $\sqrt\lambda\,x\|\delta Y\|\approx(0.26$–$0.31)\,cM$, $\sqrt\lambda\|\delta\tilde R\|\approx(0.18$–$0.28)\,cM$ (first order only; exponents in $c$ $0.83$–$0.97$, in $M$ $0.74$–$1.1$) give at $M=32$, $\lambda=2\kappa_w$: $x\|\delta Y\|\approx0.019\,c$, $\|\delta\tilde R\|\approx0.016\,c$; first order invalid once these reach $x\|Y_0\|\approx30$–$39$.

### 4.3 2D supplement (`oneloop2d.py`, exact overlap, $\lambda=10^6$, $M=4$, root frame) [H]

| $c$ | 2 | 3 | 4 | 6 | 9 |
|---|---|---|---|---|---|
| $x\|Y_0\|$ | 3.219 | 3.621 | 3.863 | 4.139 | 4.346 |
| $\|\tilde R_0\|$ | 0.097 | 0.120 | 0.129 | 0.135 | 0.138 |
| $\sqrt\lambda\,x\|\delta Y\|$ | 4.48 | 8.97 | 16.7 | 21.0 | 35.3 |
| $\sqrt\lambda\,s\|\delta\tilde R\|$ | 4.21 | 8.60 | 16.7 | 21.0 | 33.4 |
| $\sqrt\lambda\|\delta(A-\bar A)\|$ | 1.23 | 1.91 | 3.38 | 4.50 | 7.22 |

$\propto c$ (2D: coarse plaquette variance $\propto c^2/\lambda$); $s\|\delta\tilde R\|\approx x\|\delta Y\|$: no cancellation.

## 5. Status

| item | status |
|---|---|
| 1.1 identity $Y=c(\bar K+\tilde R)$, $A^{-1}=\bar A^{-1}+is\tilde R$, $\bar A=g_{s_c}(D(\bar U))$, shift $\frac{1-c^{-1}}2$, $s=xc$ | [R]; [N] residual $\le1.5\cdot10^{-12}$ |
| 1.2 composite telescoping | [R]; [N] $\le3.5\cdot10^{-14}$ |
| 1.3 on-axis $B/c=k$, $\sigma_{\min}(A_0)=\sigma_{\min}(\bar A_0)$ | [R]; $\|\tilde R_0\|=0.152,0.174$ ($c=3,9$) [N] |
| 2.1–2.3 deterministic bounds, reduction theorem, inverse form of (7) | [R] |
| (a) / (a′) for $\rho_N=(\bar U_c)_*\mu_c$ | open; not implied by `OA/conditional_charged_pressure.md@R:46`; ν gives $0.879$ for flat fields [H]; sup-ball supplier decays in $c$ at one loop [H]; coarse index can differ from fine index on non-admissible $\bar U$ [N, 2D] |
| (b) | open; one loop $c\le6$, $M\le3$: $\|\tilde R\|\le\|\tilde R_0\|+0.0045$ [H]; growth $\propto c^{0.83}$; Lemma Z route not weaker than G2 |
| $D(\bar U)$ removes the $\sqrt c$ transport growth | no [H]: $s\|\delta\tilde R\|\propto c^{0.83}$, larger than $x\|\delta Y\|$ |
| G1/G2 | not proved |

## Replay

From this directory, `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1`, one process at a time:

```sh
python3 id_check.py u1_2d > id_u1_2d.out        # 4 s, 0.14 GB
python3 id_check.py topo > id_topo.out          # 3 s, 0.14 GB
python3 id_check.py u1_4d > id_u1_4d.out        # 4 s, 0.26 GB
python3 id_check.py su2_2d > id_su2_2d.out      # 71 s, 0.80 GB
python3 coarse_kernel.py > coarse_kernel.out    # 3 s
python3 free32.py 3 > free32_c3.out             # 1 s
python3 free32.py 9 > free32_c9.out             # 8 s
python3 free32.py 27 subset > free32_c27s.out   # 42 s
python3 oneloop4d.py 2 2 1 5 dump > ol_M2_c2_dump.out; python3 check_fo.py 2 2 > check_fo.out   # 3 s
python3 oneloop4d.py 2 2 5 22 > ol_M2_c2.out    # 1 s
python3 oneloop4d.py 2 3 5 23 > ol_M2_c3.out    # 5 s
python3 oneloop4d.py 2 4 5 24 > ol_M2_c4.out    # 14 s, 0.22 GB
python3 oneloop4d.py 2 6 3 26 > ol_M2_c6.out    # 37 s, 0.83 GB
python3 oneloop4d.py 3 2 3 32 > ol_M3_c2.out    # 17 s, 0.36 GB
python3 oneloop4d.py 3 3 3 33 > ol_M3_c3.out    # 67 s, 1.23 GB
for c in 2 3 4 6; do python3 oneloop2d.py 4 $c 4 4$c > ol2d_M4_c$c.out; done   # <= 5 s each
python3 oneloop2d.py 4 9 3 49 > ol2d_M4_c9.out  # 42 s, 1.16 GB
```

Replayed byte-identical apart from timing lines: `id_u1_2d`, `ol_M2_c3`, `ol2d_M4_c3`, `free32_c3`, `coarse_kernel`. No interacting gauge integration.
