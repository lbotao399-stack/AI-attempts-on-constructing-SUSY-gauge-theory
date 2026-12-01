Independent AI review (Claude Code subagent, reviewer distinct from the author) of W1 note at the working-tree state of 25 November 2026

Reviewed (unchanged during the review, committed at `f01793f`):
`README.md` sha256 `1baf6c66…fa91`, `verify_body_soul.py` `31306c92…66b3`, `body_soul_verification.json` `ccacb45d…03d4`. Context: `ROUTE.md` §1, `15_majorana_block.md` §1 (definitions, §1.5 proofs), JDN §1 (1)–(3).

Files of this review: `review_checks.py` (own code, numpy only, does not import the author's script), `review_checks.json`, `review_checks_stdout.txt`, `author_rerun.txt`, this file. Replay: `python3 -I -B review_checks.py` → 98/98 checks, 9.8 s (numpy 2.2.6, Python 3.13.2, seed 771125).

## 1. Verdicts

| item | verdict | basis |
|---|---|---|
| §0 $Z_A=(-1)^{n/2}\operatorname{Pf}A$; $n=12\lvert\Lambda\rvert\Rightarrow Z_A=\operatorname{Pf}A$ | CONFIRMED | $n=2$: $\Omega_A=a\psi_1\psi_2$, $Z=-a$; Grassmann $n=8,12$: rel. $5.7\times10^{-16}$ |
| §0 (P1), (P2), (P4), (B1) | CONFIRMED | cited from N15 §1.5; N15 proofs checked: (P4) via $M=2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$, $\det M=(-1)^N=1$, $\tfrac N2+\tfrac{N(N-1)}2=\tfrac{N^2}2$ even (see m6) |
| §0 (B2), (B3) | CONFIRMED | $\chi_{\rm top}\psi_I=\psi_I\chi_{\rm top}$ for $n_\chi$ even |
| R.0(a) | CONFIRMED | $\operatorname{Pf}C=c_{12}c_{34}-c_{13}c_{24}+c_{14}c_{23}=-1$; $B=-\mathbf 1\otimes\varepsilon$, $\det B=(\det(-\varepsilon))^2=1$; $C\gamma_5C^{-1}=(\gamma_3\gamma_2\gamma_1\gamma_0)^T=\gamma_5$; NUM residuals 0 |
| R.0(b) | CONFIRMED | lattice $3^4$, 3 fields, 4 $(m,a)$: residuals 0 |
| R.0(c) | CONFIRMED | $CM$ antisym. $\iff M^T=CMC^{-1}$; $\gamma_5C=B$, $C^{-1}\gamma_5=B^{-1}$ |
| R.0(d) | CONFIRMED | $\lVert(Q\psi)(X)\rVert\le L^{-2}\sum_{B(X)}\lVert\psi(x)\rVert\le(\sum_{B(X)}\lVert\psi(x)\rVert^2)^{1/2}$, $\lvert B(X)\rvert=L^4$; NUM $\lVert Q\rVert\le1$ |
| Def. $J$ | CONFIRMED | $B_\Lambda$ signed permutation: $(B\psi)_{1..4}=(-\psi_2,\psi_1,-\psi_4,\psi_3)$ |
| R.1(a) | CONFIRMED | $J=\mathfrak c\circ\sigma_B$, both multiplicative; NUM $J(FG)-J(F)J(G)=0$ |
| R.1(b) | CONFIRMED | $\sigma_X\sigma_Y=\sigma_{YX}$, $B^2=-1$; NUM $J^2F-PF=0$ |
| R.1(c) | CONFIRMED | intertwiner space $\lbrace S:S\gamma_\mu S^{-1}=\overline{\gamma_\mu}\rbrace=\mathbb CB$ (NUM dim 1); $S\bar S=-\lvert c\rvert^2$ |
| R.1(d) | CONFIRMED | NUM $\tilde J(FG)-\tilde J(G)\tilde J(F)=1.5\times10^{-16}$ |
| R.2 | CONFIRMED | $B^T\overline{CM}B=CB^{-1}\bar MB$; NUM $J(\Omega_A)-\Omega_{B^T\bar AB}=0$ |
| R.3(a), (b) | CONFIRMED | $\sigma_B(\psi_{\mathcal I})=\det B_\Lambda\,\psi_{\mathcal I}=\psi_{\mathcal I}$ (NUM by explicit products); NUM residuals 0 |
| R.4 | CONFIRMED | hypothesis "$F$ even" redundant (m3) |
| R.5(a)–(e) | CONFIRMED | $J(\chi-Q\psi)=B_c(\chi-Q\psi)$; finite real-coefficient series; NUM $J\log E-\log E\le5\times10^{-18}$ |
| R.6 | CONFIRMED | for the exact recursion (m5) |
| Def. N | CONFIRMED | $\sum_{(i_1..i_p)}\lvert F_p\rvert=\sum_{\lvert I\rvert=p}\lvert F_I\rvert$ |
| N.1(i)–(v) | CONFIRMED | NUM (i): max ratio 0.906 |
| S.1 | CONFIRMED | shift computation re-derived (§3); NUM rel. $2.2\times10^{-16}$, both generator orders |
| S.2 | CONFIRMED | $(-1)^{q(2q-1)}=(-1)^q$; NUM all monomials $n=8$ (4 matrices), $n=12$ (2 matrices), 320 arbitrary tuples with repeats: $\le6.2\times10^{-16}$ |
| S.3 (det and Pf) | CONFIRMED | Pf part: $\lvert\operatorname{Pf}G\rvert^2=\lvert\det G\rvert$ by (P4), valid; NUM $\max\lvert\det G\rvert/\prod\lVert u\rVert\lVert v\rVert=0.998$ (3000 samples) |
| S.4 | CONFIRMED | $S_{ij}=\langle e_i,M^{-1}C^{-1}e_j\rangle$, no normality used; NUM non-normal $M$ (departure $\lVert[M,M^\dagger]\rVert/\lVert M\rVert^2\in[0.13,0.25]$), all 2048 even $I$: ratios 0.880 (column form), 0.644 ($\lVert M^{-1}\rVert$), 0.488 ($\gamma$); $n=48$: 0.329 |
| S.5 | CONFIRMED | NUM $\lvert\langle F\rangle\rvert/\lvert F\rvert_\Gamma\le0.656$ |
| S.6 | CONFIRMED | $\langle\psi_{x,1234}\rangle=\operatorname{Pf}(-C/\mu)=-\mu^{-2}$; NUM $V=1,2,3$ exact; also valid in the 3-colour algebra (m4) |
| S.7 | CONFIRMED | |
| S.7′ | CONFIRMED | uses $(\Gamma)$ ($\det M\ne0$) and $(R)$ (reality of $g(t)$) |
| S.8 | CONFIRMED | A.1–A.3 |
| S.9 | CONFIRMED | $CB=B^{-T}C$, (P1), $\det B_\Lambda=1$; NUM $n=12..96$: phase $\le2.3\times10^{-16}$, $\lvert\log\text{ratio}-\tfrac12\log\det M\rvert\le5.7\times10^{-14}$, homotopy imaginary part $\le3.6\times10^{-16}$; non-$B$-real control phase error 0.03–0.79 |
| §3 Setting | CONFIRMED | |
| C.1 | CONFIRMED | re-derived (§3); NUM rel. $2.2\times10^{-16}$ (scalar), $3.6\times10^{-16}$ ($2\times2$ $\mathcal A$) |
| C.2 | CONFIRMED | NUM unrolled sum $4.4\times10^{-16}$; $\lambda(\mathcal A_j)\in[1/j,1]$ (300 random chains); Pf formula $6.4\times10^{-16}$ |
| C.3 | CONFIRMED | NUM sequential − one-shot $\le1.3\times10^{-16}$ (two sub-steps, $W\ne0$) |
| C.4 | CONFIRMED | NUM $\rho^{(1)}-\rho^{(0)}f^{(1)}$, $\flat\mathcal Z^{(2)}-\rho^{(1)}f^{(2)}$ $\le3.2\times10^{-16}$ with canonical split of $\mathcal Z^{(1)}$; $\overline{D^{(1)}}-BD^{(1)}B^{-1}=0$ |
| one-shot alternative | CONFIRMED | $D'_k$ formula re-derived (§3); NUM $f^{(1)}f^{(2)}-\mathbf f\le3.4\times10^{-16}$ |
| C.5 | CONFIRMED | exact identity (§3); NUM 4000 random $\mathcal N$ (3999 with $H$ indefinite), adversarial search: no violation |
| C.5 applied ($\operatorname{Re}D'\ge\mathsf s_a(\operatorname{Re}D)$) | CONFIRMED | direction correct, equivalent to $\operatorname{Re}(M^{-1})\le(\operatorname{Re}M)^{-1}$; NUM 1500 samples (401 with $\operatorname{Re}D$ indefinite), min gap $1.6\times10^{-14}$; reverse inequality violated by up to 1121 (control) |
| C.6 | CONFIRMED | push-through $Q(\delta+aQ^TQ)^{-1}Q^T=(\delta+aQQ^T)^{-1}QQ^T$; $\delta_i^{-1}=\delta_{i-1}^{-1}+a^{-1}$ |
| NUM after C.6 ($m\le0$) | CONFIRMED | $U=\mathbf 1$: $QQ^T=1$, constant mode $D'=a-a^2/(m+a)=am/(a+m)$ |
| (K), (M), (J) | CONFIRMED as assumptions | OPEN-3 |
| P′ items 1–5 | CONFIRMED | $(-1)^{(81^j-1)\lvert\Lambda_{k-1}\rvert}=1$ |
| P′ item 6(i) | CORRECTED | m1 |
| P′ item 6(ii), 7 | CONFIRMED | |
| §5 rows "Gram inequality", "norm" | CONFIRMED | against JDN (1)–(3): monomial decomposition has size $h^{\lvert I\rvert}$, so JDN norm $\le\lvert\cdot\rvert_h$; JDN (3) at $T=0$, scalar part, gives S.5 |
| §5 other rows (JDN (10), §2, §4; DLN §1) | not checked | outside the material read |
| §6 replay | CONFIRMED | rerun 274/274, JSON identical except `runtime_seconds` (`author_rerun.txt`) |
| §6 P1, C1 tables | CONFIRMED (arithmetic) | $f=\frac{\operatorname{Pf}(C_fM)}{\operatorname{Pf}C_f}\langle e^{-W}\rangle$ per row; $\mathbf f=f^{(1)}f^{(2)}$ per row; $\mathcal A_2=1/1.81$ |
| §7 OPEN-1 | CORRECTED | m2 |
| §7 OPEN-2, OPEN-3 | CONFIRMED | stated as open |
| A.1 | CONFIRMED | NUM $\operatorname{Re}D_W-[m+\tfrac12\sum(T_\mu-1)^\dagger(T_\mu-1)]\le2.7\times10^{-15}$ |
| A.2 | CONFIRMED | $\kappa_X(\ell)\le L^3\sum_{s=1}^hs=L^3(L^2-1)/8$; NUM $\lambda_{\min}(Q^TQ+27\sum_\mu(T_\mu-1)^T(T_\mu-1))=72.39,\ 30.06,\ 1.0000,\ 73.56$ ($3^4$ Haar, near id., $U=\mathbf 1$; $6\cdot3^3$ seam 5) |
| A.3 | CONFIRMED | NUM $\lambda_{\min}\operatorname{Re}M\ge m+\min(a,1/54)$ in all 12 rows; equality at $U=\mathbf 1$, $(m,a)=(-0.005,0.01)$ |
| header "each is re-derived below or in Appendix A" | CORRECTED | m6 |

No item FALSE. No GAP.

## 2. Objections

m1 (minor). P′ item 6(i). "1–4 with $M_k\to\mathbf M_k$" applied to item 2 drops a factor. Corrected:
$$f_k=\mathbf f_k=a^{-6\lvert\Lambda_{k-1}\rvert}\det(\mathcal A_{j,\rm col})^{-2}(\det\mathbf M_k)^{1/2}\langle e^{-W_k}\rangle_{\mathbf M_k},\qquad 1\le\det(\mathcal A_{j,\rm col})^{-2}\le j^{6\lvert\Lambda_{k-1}\rvert},$$
$$a^{-6\lvert\Lambda_{k-1}\rvert}\gamma^{6\lvert\Lambda_k\rvert}(2-e^w)\le\mathbf f_k\le(j/a)^{6\lvert\Lambda_{k-1}\rvert}\lVert\mathbf M_k\rVert^{6\lvert\Lambda_k\rvert}e^w$$
($\mathcal A_{j,\rm col}$ of dimension $3\lvert\Lambda_{k-1}\rvert$, spectrum in $[1/j,1]$, C.2). Repair: replace "1–4 with $M_k\to\mathbf M_k$" by "1, 3, 4 with $M_k\to\mathbf M_k$; item 2 as displayed above".

m2 (minor). §7 OPEN-1, "Weakest extra hypothesis that repairs P: $(S')$". False as worded. Counterexample (colour 1, $V=2$, $M=\mathbf 1$, $W=-2\sum_x\psi_{x,1234}\in\mathcal J$):
$$g(t)=\langle e^{-tW}\rangle_M=(1-2t)^2,\qquad g(\tfrac12)=0,\qquad g(1)=1>0$$
(NUM: $g(0,\tfrac14,\tfrac12,\tfrac34,1)=(1,0.25,0,0.25,1)$). $(S')$ fails, positivity holds. Repair: "the condition P uses is $\langle e^{-W_k}\rangle_{M_k}>0$ (real by $(R)$); $(S')$ is a sufficient condition".

m3 (minor). R.4, definition of $\mathcal J$ (R.5). $F=F_e+F_o$, $J$ parity-preserving, $J^2F_o=-F_o$ (R.1(b)): $J(F)=F\Rightarrow F_o=0$. Hence $\lbrace F:J(F)=F\rbrace=\mathcal J$ and "$F$ even" in R.4 is implied; R.3(a) needs no parity. Repair: optional remark; no change of content.

m4 (minor). S.6 is stated in the colour-reduced algebra. Embedding into the 3-colour algebra: $W=w\sum_x\psi_{x,a=1,1234}$, $M=\mu\mathbf 1$; $\langle e^{-W}\rangle_M=(1+w\mu^{-2})^V$, $\lVert W\rVert_{\Gamma,\alpha}=w\mu^{-2}$, $\lvert W\rvert_\Gamma=Vw\mu^{-2}$ unchanged (factorization over (site, colour) blocks of $(\mu C_\Lambda)^{-1}=-C_\Lambda/\mu$). Repair: one line in S.6.

m5 (minor). R.6, "it is not a hypothesis". Valid for the exact recursion $\mathcal Z_N\to\mathcal Z_{N-1}\to\cdots$. Any operation inserted later (localization or truncation into the October `Rep`, W3; soul truncation, W5) preserves $\mathcal J$ iff it commutes with $J$. Repair: add "for the exact step; a truncation map $T$ must satisfy $TJ=JT$".

m6 (minor). Pointers line: "Each is re-derived below or in Appendix A". (P1), (P2), (P4), (B1) are cited from N15 §1.5, not re-derived. Their N15 proofs are correct (checked; (P3) sign $(-1)^{N(N-1)/2}$, (P4) as in §1). Repair: wording.

## 3. Re-derived independently

1. Spin: $C=\sigma_1\otimes\varepsilon$, $\operatorname{Pf}C=-1$, $\operatorname{Pf}(\mathbf 1_{3\lvert\Lambda\rvert}\otimes C)=(-1)^{\lvert\Lambda\rvert}$, $B=-\mathbf 1\otimes\varepsilon$, $\det B=1$, $B^TCB=C$, $B\gamma_\mu B^{-1}=\overline{\gamma_\mu}$; intertwiners $=\mathbb CB$.
2. $J$: multiplicativity, $J^2=\sigma_{B^2}=P$, $J(\Omega_A)=\Omega_{B^T\bar AB}$, $J(\Omega_{CM})=\Omega_{CM}\iff\overline M=BMB^{-1}$, $\int d\psi\,J(F)=\det B_\Lambda\overline{\int d\psi\,F}$.
3. S.1: $-\Omega_A(\psi'+v)+(\psi'+v)^T\xi=-\Omega_A(\psi')-\tfrac12v^TAv+v^T\xi$ for $v=A^{-1}\xi$; $\tfrac12v^T\xi=-\tfrac12\xi^TA^{-1}\xi$ ($v^T\xi=\xi^T(A^{-1})^T\xi=-\xi^TA^{-1}\xi$).
4. S.2: $\prod_k\psi_{i_k}\eta_{i_k}=(-1)^{p(p-1)/2}\psi_I\eta_I$; $\eta_I$-component of $e^{-\Omega_S(\eta)}$ is $(-1)^{p/2}\operatorname{Pf}(S_{II})\eta_I$; $p=2q$: $q(2q-1)\equiv q$. Check $n=2$: $\langle\psi_1\psi_2\rangle=-1/a=\operatorname{Pf}(A^{-1})$.
5. S.3–S.4: $\lvert\det(U^\ast V)\rvert=\lvert\det R\rvert\lvert\det F^\ast V\rvert\le\prod\lVert u_k\rVert\prod\lVert v_l\rVert$; $\lvert\operatorname{Pf}S_{II}\rvert=\lvert\det S_{II}\rvert^{1/2}\le\prod_{i\in I}\lVert M^{-1}C^{-1}e_i\rVert^{1/2}\le\lVert M^{-1}\rVert^{\lvert I\rvert/2}\le\gamma^{-\lvert I\rvert/2}$.
6. S.6: $\Omega_{\mu C}=\mu(\psi_1\psi_4-\psi_2\psi_3)$, $\tfrac12\Omega^2=-\mu^2\psi_{1234}$, $Z=-\mu^2$, $\langle\psi_{1234}\rangle=-\mu^{-2}$, $\langle e^{-W}\rangle=(1+w\mu^{-2})^V$.
7. S.9: $C\overline{M_t}=(B^{-1})^T(CM_t)B^{-1}$, $\overline{p(t)}=p(t)$, $p(t)^2=\det M_t\ne0$, $p(0)=1$.
8. C.1: exponent $-\tfrac12\eta'^T\mathcal M\eta'+\eta'^T\xi-\tfrac a2\chi'^TC_2\chi'$, $\mathcal M=aC_1(\mathcal A+Q^TQ)$, $\xi=aQ^TC_2\chi'$; $\xi^T\mathcal M^{-1}\xi=-a\chi'^TC_2Q(\mathcal A+Q^TQ)^{-1}Q^T\chi'$; $1-Q(\mathcal A+Q^TQ)^{-1}Q^T=(1+Q\mathcal A^{-1}Q^T)^{-1}$.
9. C.2: $\mathcal A_i^{-1}=1+Q_i\mathcal A_{i-1}^{-1}Q_i^T$, $\mathcal A_j^{-1}=\sum_{i=1}^j\mathcal Q_{j,i}\mathcal Q_{j,i}^T\in[1,j]$; $\operatorname{Pf}(aC\mathcal A)=a^{n/2}\det(\mathcal A_{\rm col})^2\operatorname{Pf}C$ from $C\mathcal A=(\mathcal A^{1/2})^TC\mathcal A^{1/2}$.
10. C.4: $\operatorname{Pf}(C^{(i-1)})/\operatorname{Pf}(aC^{(i)})=a^{-6\lvert\Lambda^{(i)}\rvert}(-1)^{80\lvert\Lambda^{(i)}\rvert}$. Toy with $\lvert\Lambda_f\rvert-\lvert\Lambda_c\rvert=1$ (colour 1): ratio $=-a^{-2}$, so the parity condition is necessary for the sign.
11. One-shot $W=0$: $\xi=a\mathcal Q^TC\mathcal A\chi$, $-\tfrac12\xi^T(C\mathbf M)^{-1}\xi=\tfrac{a^2}2\chi^TC\mathcal A\mathcal Q\mathbf M^{-1}\mathcal Q^T\mathcal A\chi$, $D'=a\mathcal A-a^2\mathcal A\mathcal Q\mathbf M^{-1}\mathcal Q^T\mathcal A$.
12. C.5 as an identity. $\phi_N=-N_{11}^{-1}N_{12}\chi$, $\phi_H=-H_{11}^{-1}H_{12}\chi$:
$$\operatorname{Re}\Sigma-(H_{22}-H_{21}H_{11}^{-1}H_{12})=K^\dagger H_{11}K,\qquad K=H_{11}^{-1}H_{12}-N_{11}^{-1}N_{12}$$
(NUM residual $4.5\times10^{-13}$). Applied ($N_{11}=M$, $N_{12}=H_{12}=-aQ^T$):
$$\operatorname{Re}D'-\mathsf s_a(\operatorname{Re}D)=a^2Q\big(M^{-1}-(\operatorname{Re}M)^{-1}\big)^\dagger(\operatorname{Re}M)\big(M^{-1}-(\operatorname{Re}M)^{-1}\big)Q^T\ge0,$$
equivalently $\operatorname{Re}(M^{-1})\le(\operatorname{Re}M)^{-1}$ for accretive $M$ (NUM holds; reverse violated by 9.97). Only $H_{11}>0$ is used; $H$ need not be $\ge0$.
13. C.6: $a-a^2(\delta+aQQ^T)^{-1}QQ^T=a\delta(\delta+aQQ^T)^{-1}\ge\frac{a\delta}{a+\delta}$.
14. A.2: $P_x(\ell)\le\lvert r_\mu\rvert/\lvert r\rvert_1$ (marginal of a uniform arrangement), $\kappa_X(\ell)\le L^3\sum_{s=1}^hs$, $h=(L-1)/2$, $B_3=27$, $\gamma_{3,a}=\min(a,1/54)$; A.3: $\tfrac12\ge\gamma B_L$, $a\ge\gamma$.

## 4. Author replay

`author_rerun.txt`: byte-identical copy of `verify_body_soul.py` run in a scratch directory (the script writes its JSON next to itself; the committed JSON was not touched). 274/274 assertions, 38.2 s; regenerated JSON differs from the committed one only in `runtime_seconds` (39.6 → 38.2).

## 5. Main statements

$(R)$ at every level and sub-step (R.6): true (exact recursion). $(S')$-version and $(\mathrm W)$-version of positivity (S.7, S.7′, P′.5): true. Composition C.1–C.6 including the accretive Schur complement inequality: true. P′: true, with the item 6(i) normalization corrected (m1). No main statement is false.
