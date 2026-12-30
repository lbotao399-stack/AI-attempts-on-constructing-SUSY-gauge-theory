Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input main 26b129885a391399e506eb9781f6badb5f4d6e26. Distinct (non-Anthropic) analytic review requested.

# Fine tags through every degree $4j$: exact sector decomposition of $L_j$ and one-variable bounds

`M` = main `26b129885a391399e506eb9781f6badb5f4d6e26`; `OA` = `n1/research/overlap_adjoint_20261205/`.
Setting of `OA/overlap_fine_susceptibility_dec14.md@M:16-21`.

## 0. Imported statements

- [I0] `OA/overlap_fine_susceptibility_dec14.md@M:45-49`, `OA/overlap_weighted_marks_dec16.md@M:26-32,60,93-95`:
  $\operatorname{Pf}(C[D+m(1-D)])=\prod_{l=1}^{3V}[v_l+m^2(1-v_l)]=\sum_j p_{2j}m^{2j}$, $v_l\in[0,1]$ once per quartet; the number $h(U)$ of quartets with $v_l=0$ is an integer.
- [I0'] definitions `OA/overlap_fine_susceptibility_dec14.md@M:52-55,69-73,162-165`:
  $R_j=P_{2j}/(V^jZ_0)$; low $:\Leftrightarrow v\le1/\beta$ (zeros included); $\ell_j$ = part of $p_{2j}$ with at least one low mark; $L_j=R_j(1-b_{0,j})=V^{-j}Z_0^{-1}\int\ell_j\,d\mu_\beta$.
- [I1] common event $E$, $\sigma=1/[\beta(\log\beta)^2]$: failure probability $\le e^{-V\sigma}$ in every law of `OA/overlap_rectangle_moments_dec13.md@M:9-22` (`OA/overlap_threshold_erasure_dec13.md@M:62-80`; single field set for all laws `OA/overlap_rectangle_moments_dec13.md@M:72-83`). These laws include the coefficient laws $\mathbb P^{(j)}=p_{2j}\,d\mu_\beta/P_{2j}$, $1\le j\le j_{\rm f}(1/2)$ (`OA/overlap_coefficient_laws_dec13.md@M:28,50-72`).
- [I2] `OA/overlap_threshold_erasure_dec13.md@M:127-141` (3), at $h=\beta^{-1/2}$ (admissible, `:36-38`): on $E$, every field (singular included),
  $\big|V^{-1}\sum_{v_l>1/\beta}w_l-\alpha_N\big|\le Cq^2$, $w_l=(1-v_l)/v_l$.
- [I3] `OA/overlap_narrow_mark_dec13.md@M:24-31` (1): $0<c\le\alpha_N\le C$.
- [I4] `OA/massive_vacuum_bulk.md@M:10-33` (as used in `OA/overlap_fine_susceptibility_dec14.md@M:148-151`): on every admitted field at least $3V/64$ quartets have $v_l\in[1/256,255/256]$.
- [I5] `OA/overlap_fine_susceptibility_dec14.md@M:76-82` (2): $R_j-L_j=\alpha_N^j/j!+O_j(q^2)$, $L_j-C_jq\le E_{4j}\le E_{\le4j}\le C_j[q+\sqrt{R_j(L_j+q^2)}]$.

[I1], [I2], [I5] are imported as stated in the cited notes; their proofs are not re-derived here.

## 1. Notation

$$
\mathrm{Lo}=\{l:0<v_l\le1/\beta\},\quad \mathrm{Hi}=\{l:v_l>1/\beta\},\quad \mathrm{Pos}=\mathrm{Lo}\cup\mathrm{Hi},\quad
p_{\rm red}=\prod_{l\in\mathrm{Pos}}v_l ,
$$

$$
\varepsilon_k=V^{-k}e_k(w_{\mathrm{Lo}}),\ \ \varepsilon_0=1,\qquad
Y=\varepsilon_1=V^{-1}\sum_{0<v_l\le1/\beta}w_l,\qquad
A=V^{-1}\sum_{l\in\mathrm{Hi}}w_l ,
$$

$$
\zeta_h=V^{-h}Z_0^{-1}\int\mathbf 1_{\{h(U)=h\}}\,p_{\rm red}\,d\mu_\beta,\qquad
\mathbb E_{*,h}F=\frac{\int\mathbf 1_{\{h(U)=h\}}p_{\rm red}F\,d\mu_\beta}{\int\mathbf 1_{\{h(U)=h\}}p_{\rm red}\,d\mu_\beta}
\quad(\zeta_h\mathbb E_{*,h}F:=0\ \text{if}\ \zeta_h=0),
$$

$$
\Lambda_j=\sum_{k=1}^{j}\mathbb E_0\varepsilon_k+\sum_{h=1}^{j}\zeta_h\sum_{k=0}^{j-h}\mathbb E_{*,h}\varepsilon_k .
$$

$\mathbb E_0$: law $p_0\,d\mu_\beta/Z_0$, supported on $h(U)=0$.

## 2. Exact pointwise decomposition

Term of $p_{2j}$ with mark set $S$, $|S|=j$: $t_S=\prod_{S}(1-v_l)\prod_{S^c}v_l$.

$h(U)=0$: $t_S=p_0\prod_{S}w_l$, so

$$
p_{2j}=p_0e_j(w_{\mathrm{Pos}}),\qquad
\ell_j=p_0\big[e_j(w_{\mathrm{Pos}})-e_j(w_{\mathrm{Hi}})\big]
      =p_0\sum_{k=1}^{j}e_k(w_{\mathrm{Lo}})\,e_{j-k}(w_{\mathrm{Hi}}). \tag{2.1}
$$

$h(U)=h\ge1$, zero set $Z$: $t_S\ne0\Rightarrow Z\subset S$, then $t_S=p_{\rm red}\prod_{S\setminus Z}w_l$; every such $S$ contains a low mark:

$$
p_{2j}=\ell_j=\mathbf 1_{\{j\ge h\}}\,p_{\rm red}\,e_{j-h}(w_{\mathrm{Pos}})
      =\mathbf 1_{\{j\ge h\}}\,p_{\rm red}\sum_{k=0}^{j-h}e_k(w_{\mathrm{Lo}})\,e_{j-h-k}(w_{\mathrm{Hi}}). \tag{2.2}
$$

Integrate (2.1)–(2.2) against $V^{-j}Z_0^{-1}d\mu_\beta$:

$$
L_j=\sum_{k=1}^{j}\mathbb E_0\big[\varepsilon_k\,V^{-(j-k)}e_{j-k}(w_{\mathrm{Hi}})\big]
   +\sum_{h=1}^{j}\zeta_h\sum_{k=0}^{j-h}\mathbb E_{*,h}\big[\varepsilon_k\,V^{-(j-h-k)}e_{j-h-k}(w_{\mathrm{Hi}})\big]. \tag{2.3}
$$

$j=1$:

$$
L_1=\mathbb E_0Y+\zeta_1 . \tag{2.4}
$$

With $S_N=(P_2/(VP_0))\Pr_{\pi_1}(0<v\le\tau^2)$, $\tau^2=1/\beta$ (`#305/7700179530`): a positive marked label on a field with $h\ge1$ leaves a zero unmarked, $t_S=0$; hence $S_N=\mathbb E_0Y$, and (2.4) reads $L_1=S_N+\zeta_1$.

## 3. Lower bound (every admitted field)

$\beta>256$: band of [I4] $\subset\mathrm{Hi}$, $w_l\in[1/255,255]$ there, $M\ge3V/64$ labels. For $0\le n\le V/64$:

$$
V^{-n}e_n(w_{\mathrm{Hi}})\ge V^{-n}\binom{M}{n}255^{-n}\ge\frac{(M-n)^n}{n!\,255^nV^n}\ge\frac{1}{n!\,8160^n}. \tag{3.1}
$$

(2.3), (3.1), $V\ge64j$:

$$
L_j\ge c_j\Lambda_j,\qquad c_j=\frac{1}{j!\,8160^j}. \tag{3.2}
$$

## 4. Upper bound on $E$

$e_n(x)\le(\sum x)^n/n!$ (ordered power contains each distinct product $n!$ times). On $E$, [I2]–[I3]: $A\le\alpha_N+Cq^2\le C_A$ for $N\ge N_0$. Then

$$
V^{-n}e_n(w_{\mathrm{Hi}})\le\frac{A^n}{n!}\le e^{C_A},
\qquad
\mathbf 1_E V^{-j}\ell_j\le e^{C_A}\times
\begin{cases}p_0\sum_{k=1}^{j}\varepsilon_k,&h=0,\\[2pt] p_{\rm red}V^{-h}\sum_{k=0}^{j-h}\varepsilon_k,&1\le h\le j,\\[2pt] 0,&h>j.\end{cases} \tag{4.1}
$$

$$
L_j^{E}:=V^{-j}Z_0^{-1}\int_E\ell_j\,d\mu_\beta\le e^{C_A}\Lambda_j . \tag{4.2}
$$

## 5. Complement of $E$, every fixed $j$

$0\le\ell_j\le p_{2j}$, [I1] with $\mathbb P^{(j)}$:

$$
L_j^{E^c}\le V^{-j}Z_0^{-1}\int_{E^c}p_{2j}\,d\mu_\beta=R_j\,\mathbb P^{(j)}(E^c)\le e^{-V\sigma}R_j . \tag{5.1}
$$

Range: $j_{\rm f}(1/2)=\sum_l\frac{1-v_{l,\rm f}}{1+3v_{l,\rm f}}\ge\frac{1}{1024}\cdot\frac{3V}{64}$ ([I4] at free links), so fixed $j\le j_{\rm f}(1/2)$ for $N\ge N_j$.

$R_j-L_j=V^{-j}Z_0^{-1}\int p_0e_j(w_{\mathrm{Hi}})\,d\mu_\beta$ by (2.1)–(2.2); $w_l<\beta$ on $\mathrm{Hi}$, $|\mathrm{Hi}|\le3V$:

$$
R_j-L_j\le\frac{(3\beta)^j}{j!}. \tag{5.2}
$$

(4.2), (5.1), (5.2), $e^{-V\sigma}\le1/2$:

$$
L_j(1-e^{-V\sigma})\le e^{C_A}\Lambda_j+e^{-V\sigma}\frac{(3\beta)^j}{j!},
\qquad
L_j\le2e^{C_A}\Lambda_j+2e^{-V\sigma}\frac{(3\beta)^j}{j!}. \tag{5.3}
$$

$V\sigma=N^4/[\beta(\log\beta)^2]$, $\beta=\kappa\log N$: $2e^{-V\sigma}(3\beta)^j/j!\le q^2$ for $N\ge N_j$. No division by a small coefficient; no partition-function ratio enters.

## 6. One-variable form

$\varepsilon_k\le Y^k/k!$ (§4); $Y^k\le Y+Y^n$ $(1\le k\le n)$, $Y^k\le1+Y^n$ $(0\le k\le n)$:

$$
\sum_{k=1}^{j}\varepsilon_k\le(e-1)(Y+Y^j),\qquad\sum_{k=0}^{j-h}\varepsilon_k\le e\,(1+Y^{j-h}). \tag{6.1}
$$

## 7. Theorem

Hypotheses: §1.0 setting; [I1]–[I5]. For each fixed $j\ge1$ there is $N_j$ such that for $N\ge N_j$:

$$
\boxed{\begin{aligned}
&L_j=\text{(2.3)}\ \text{exactly};\qquad L_1=\mathbb E_0Y+\zeta_1,\\
&\frac{1}{j!\,8160^j}\Lambda_j\ \le\ L_j\ \le\ 2e^{C_A}\Lambda_j+q^2,\\
&L_j\le 2e^{C_A+1}\Big[\mathbb E_0(Y+Y^j)+\sum_{h=1}^{j}\zeta_h\,\mathbb E_{*,h}(1+Y^{j-h})\Big]+q^2,\\
&L_j\ge\frac{1}{j!\,8160^j}\Big[\mathbb E_0Y+\sum_{h=1}^{j}\zeta_h\Big].
\end{aligned}}
$$

$C_A=\sup_N\alpha_N+1$. Last line: $\Lambda_j\ge\mathbb E_0\varepsilon_1+\sum_h\zeta_h\mathbb E_{*,h}\varepsilon_0$.

## 8. Fine tags through degree $4j$

[I5]: $R_j\le C+L_j+Cq^2$. $\sqrt{(C+L)(L+q^2)}\le(\sqrt C+\sqrt L)(\sqrt L+q)\le C'(q+\sqrt L+L)$ for $q\le1$. With §7, $\sqrt{\Lambda_j+q^2}\le\sqrt{\Lambda_j}+q$:

$$
\boxed{\ \frac{\Lambda_j}{j!\,8160^j}-C_jq\ \le\ E_{4j}\ \le\ E_{\le4j}\ \le\ C_j\big[q+\sqrt{\Lambda_j}+\Lambda_j\big].\ } \tag{8.1}
$$

$q\to0$:

$$
E_{\le4j}\to0\iff\Lambda_j\to0;\qquad \sup_NE_{\le4j}<\infty\iff\sup_N\Lambda_j<\infty .
$$

$\Lambda_j\le\Lambda_{j+1}$; through every degree:

$$
\big(E_{\le4j}\to0\ \forall j\big)\iff\big(\mathbb E_0\varepsilon_k\to0\ \forall k\ge1,\ \ \zeta_h\mathbb E_{*,h}\varepsilon_k\to0\ \forall h\ge1,k\ge0\big).
$$

Sufficient one-variable condition, (6.1):

$$
\mathbb E_0Y^k\to0\ \ \forall k\ge1,\qquad \zeta_h\big(1+\mathbb E_{*,h}Y^k\big)\to0\ \ \forall h\ge1,k\ge0
\ \Longrightarrow\ E_{\le4j}\to0\ \ \forall j .
$$

Necessary: $\mathbb E_0Y\to0$, $\zeta_h\to0$ $\forall h$.

## 9. Where the proposed equivalence fails

Proposed (`c14/frontier.md` §5.1): "$L_j\to0\ \forall j$ iff $Y\to0$ in every $L^j(\mu_0)$ and every $\zeta_h\to0$".

(i) $\Rightarrow$ for $\mathbb E_0Y^j$, $j\ge2$: not a consequence of (2.3). One low label with $w=W$, $h=0$: $\varepsilon_1=Y=W/V$, $\varepsilon_k=0$ $(k\ge2)$,

$$
\frac{Y^j}{\sum_{k=1}^{j}\varepsilon_k}=\Big(\frac WV\Big)^{j-1}\xrightarrow{W\to\infty}\infty .
$$

The two-sided variable is $\Lambda_j$ (distinct low labels), not $Y^j$.

(ii) $\Leftarrow$ with $\zeta_h\to0$ only: sector term $\zeta_h\mathbb E_{*,h}\varepsilon_{j-h}$ (e.g. $j=2,h=1$: $\zeta_1\mathbb E_{*,1}Y$) is not bounded by $\zeta_h$; the low-band variable on the charged sectors must be controlled separately, under $\mathbb E_{*,h}$, not $\mathbb E_0$.

(iii) Tail step of §5.1 sketch ($p_{2j}\le p_{m}/m^{2j}$ with $\log(Z_m/Z_0)\le CV(\cdots)$): not used. (5.1) uses the coefficient law $\mathbb P^{(j)}$ of [I1] directly, valid for every $1\le j\le j_{\rm f}(1/2)$, with the high part paid by (5.2).

## 10. Exact checks

`check_fine_tags_one_variable.py` (Fractions, 120 random fields, $3V=9$ quartets, $\beta=300$, zero sectors $h\le3$, low labels down to $v\sim10^{-5}$): brute-force subset sums $=$ mass polynomial; (2.1), (2.2) and $p_{2j}=0$ $(j<h)$; $e_k\le(\sum)^k/k!$; (4.1) constants with partial $e^{A}$; (6.1); band lower bound $e_n\ge\binom Mn255^{-n}$, band $\subset\mathrm{Hi}$; (5.2) pointwise; $\binom Mn n!\,32^n\ge V^n$ for $M\ge3V/64$, $V\ge64n$; (2.3) exactly for $j=1..4$ and (2.4) on a weighted discrete measure; $S_N$ zero on singular fields; §9(i) ratio $1.1\cdot10^{5},10^{11},10^{17}$. Output `check_fine_tags_one_variable.out`; $0.8$ s, 19 MB.
