Work package W1, Issue #115, route W-Oct (ROUTE.md at cfdabc5d342474f46eaf425c24367afaa7c2d2e3). Author: Claude Code (Anthropic) subagent; not reviewed.

# W1 — Proposition P: reality, Gram bound, sub-step composition

Replay: `python3 -I -B verify_body_soul.py` (this directory) → `body_soul_verification.json`.

Pointers. `R` = `ROUTE.md` §1 (Proposition P; hypotheses $(\Gamma)$, $(R)$, $(S)$). `N15` = `15_majorana_block.md` (unreviewed); used: Lemma 1.1, Lemma 1.2, (Q1.a), (Q2), (Q3), (Q4), §1.5 (P1)–(P5), (B1). (Q3), (Q4) are re-derived in Appendix A; (P1), (P2), (P4), (B1) are cited from N15 §1.5 (their proofs there were checked by the reviewer of this note). `JDN` = `n1/research/stage30_20261124/wilson/joint_density_norm.md`, `DLN` = `n1/research/stage30_20261124/wilson/fine/determinant_local_norm.md`, both at `origin/codex/n1-milestone-map-20261124`. `NUM` = number in `body_soul_verification.json`.

## 0. Conventions

- $\mathcal I_\Lambda=\Lambda\times\lbrace1,2,3\rbrace\times\lbrace1,\dots,4\rbrace$ (site, colour, spin), totally ordered ((site, colour), spin); $n=\lvert\mathcal I_\Lambda\rvert=12\lvert\Lambda\rvert$.
- $\mathcal G(\psi)$: complex Grassmann algebra on $\psi_i$, $i\in\mathcal I_\Lambda$. $\psi_I:=\psi_{i_1}\cdots\psi_{i_p}$ for $I=\lbrace i_1<\dots<i_p\rbrace$; every $F$ has a unique expansion $F=\sum_IF_I\psi_I$. $\mathcal G^{(p)}$: degree $p$. $\flat F:=F_\emptyset$ (body). $P\psi_I:=(-1)^{\lvert I\rvert}\psi_I$ (parity).
- Joint algebra $\mathcal G(\chi,\psi)$: generators of $\chi$ ordered before those of $\psi$. $\int d\psi\,F$ is the $G\in\mathcal G(\chi)$ with $F=G\,\psi_{\mathcal I}+(\text{terms of }\psi\text{-degree}<n)$, coefficient written on the left.
- $\Omega_A(\eta):=\tfrac12\eta^TA\eta=\tfrac12\sum_{ij}A_{ij}\eta_i\eta_j$ for a column $\eta$ of odd elements; $\Omega_A=\Omega_{(A-A^T)/2}$; for $A$ antisymmetric, $\Omega_A(\psi)=\sum_{i<j}A_{ij}\psi_i\psi_j$, so $\Omega_A=\Omega_{A'}\Leftrightarrow A=A'$.
- $\operatorname{Pf}A$ ($A$ antisymmetric, $n$ even): $\Omega_A(\psi)^{n/2}/(n/2)!=\operatorname{Pf}(A)\,\psi_{\mathcal I}$. $Z_A:=\int d\psi\,e^{-\Omega_A(\psi)}=(-1)^{n/2}\operatorname{Pf}A$; for $n=12\lvert\Lambda\rvert$, $Z_A=\operatorname{Pf}A$.
- $C_\Lambda=\mathbf 1_{3\lvert\Lambda\rvert}\otimes C$, $B_\Lambda=\mathbf 1_{3\lvert\Lambda\rvert}\otimes B$, $\gamma_{5,\Lambda}=\mathbf 1_{3\lvert\Lambda\rvert}\otimes\gamma_5$ (index $\Lambda$ dropped when clear; $C_f,C_c$ for fine, coarse).
- For $CM$ antisymmetric with $\det M\ne0$: $\langle F\rangle_M:=Z_{CM}^{-1}\int d\psi\,e^{-\Omega_{CM}(\psi)}F$.
- Standard facts (N15 §1.5, two-line proofs there): (P1) $\operatorname{Pf}(X^TAX)=\det X\operatorname{Pf}A$; (P2) $\operatorname{Pf}(A_1\oplus A_2)=\operatorname{Pf}A_1\operatorname{Pf}A_2$; (P4) $(\operatorname{Pf}A)^2=\det A$; (B1) $\int d\psi\,F(\psi+v)=\int d\psi\,F(\psi)$ for $v$ a column of odd elements of $\mathcal G(\chi)$.
- (B2) For disjoint generator sets $\chi,\psi$ of even cardinality: $\int d\chi\int d\psi\,F=\int d\psi\int d\chi\,F$. (B3) $\int d\psi\,(GH)=(\int d\psi\,G)H$ for $H\in\mathcal G(\chi)$ even. *Proof.* (B3): $G=\sum_IG_I\psi_I$, $\psi_IH=H\psi_I$. (B2): $\chi_{\rm top}\psi_{\rm top}=(-1)^{n_\chi n_\psi}\psi_{\rm top}\chi_{\rm top}=\psi_{\rm top}\chi_{\rm top}$. $\square$

## 1. (W1.R) Reality

**Lemma R.0.** (a) $C=\sigma_1\otimes\varepsilon$ is real, $C^T=-C$, $C^2=-1$, $C^TC=1$, $\operatorname{Pf}C=-1$; $C\gamma_\mu C^{-1}=-\gamma_\mu^T$ ($\mu=0,\dots,3$); $\gamma_5=-\sigma_1\otimes\mathbf 1_2=\gamma_5^T$, $C\gamma_5=\gamma_5C$;
$$B:=C\gamma_5=-\mathbf 1_2\otimes\varepsilon:\qquad B\ \text{real},\quad B^TB=1,\quad B^2=-1,\quad\det B=1,\quad B\gamma_\mu B^{-1}=\overline{\gamma_\mu},\quad B^TCB=C .$$
(b) For every real link field $W$ (in particular $W=s\,\mathrm{Ad}\,U$, every $U\in SU(2)^{\rm links}$, every seam) and $m\in\mathbb R$:
$$(C D_W)^T=-CD_W,\qquad\overline{D_W}=BD_WB^{-1},\qquad D_W^\dagger=\gamma_5D_W\gamma_5 .$$
(c) If $CM$ is antisymmetric: $\overline M=BMB^{-1}\iff M^\dagger=\gamma_5M\gamma_5$.

(d) If $Q=Q_{\rm col}\otimes\mathbf 1_4$ with $Q_{\rm col}$ real: $QB_f=B_cQ$, $QC_f=C_cQ$, $Q^TC_c=C_fQ^T$, $(C_fQ^TQ)^T=-C_fQ^TQ$, $\overline{Q^TQ}=B_fQ^TQB_f^{-1}$. The map $Q$ of N15 §1.4 is of this form for every $O(3)$ link field and $\lVert Q\rVert\le1$.

*Proof.* (a) $C\gamma_0C^{-1}=\sigma_1\sigma_3\sigma_1\otimes\mathbf 1=-\gamma_0^T$; $\varepsilon\sigma_i\varepsilon^{-1}=-\sigma_i^T$ gives $C\gamma_iC^{-1}=-\sigma_1\sigma_2\sigma_1\otimes\varepsilon\sigma_i\varepsilon^{-1}=-\sigma_2\otimes\sigma_i^T=-\gamma_i^T$. $C\gamma_5C^{-1}=\prod_\mu(-\gamma_\mu^T)=(\gamma_3\gamma_2\gamma_1\gamma_0)^T=\gamma_5^T=\gamma_5$. $B\gamma_\mu B^{-1}=-C\gamma_\mu C^{-1}=\gamma_\mu^T=\overline{\gamma_\mu}$ ($\gamma_\mu$ hermitian). $B^TCB=\gamma_5C^TCC\gamma_5=\gamma_5C\gamma_5=C$. The rest is explicit. (b) $T_\mu$ real on (site, colour), $T_\mu^T=T_\mu^\dagger$, commutes with spin matrices. $D_W^T=m+4-\tfrac12\sum_\mu[(1-\gamma_\mu^T)T_\mu^\dagger+(1+\gamma_\mu^T)T_\mu]$ and $(1\mp\gamma_\mu^T)C=C(1\pm\gamma_\mu)$ give $D_W^TC=CD_W$, i.e. $(CD_W)^T=-CD_W$. $\overline{D_W}$ is $D_W$ with $\gamma_\mu\to\overline{\gamma_\mu}=B\gamma_\mu B^{-1}$, and $B$ commutes with $T_\mu$. Third identity: (c). (c) Antisymmetry $\iff M^T=CMC^{-1}$. $\overline M=(M^\dagger)^T$. If $M^\dagger=\gamma_5M\gamma_5$: $\overline M=\gamma_5M^T\gamma_5=\gamma_5CMC^{-1}\gamma_5=BMB^{-1}$ ($\gamma_5C=B$, $C^{-1}\gamma_5=B^{-1}$); the converse by the same chain read backwards. (d) $B$, $C$ act on spin only; $Q^TC_c=-(C_cQ)^T=-(QC_f)^T=C_fQ^T$; $\overline{Q^TQ}=Q^TQ$ commutes with $B_f$. N15 §1.4: $\Pi(X\leftarrow x)$ is an average of products of real $O(3)$ matrices acting on colour, so $\lVert\Pi\rVert\le1$ and $\lVert(Q\psi)(X)\rVert\le L^{-2}\sum_{x\in B(X)}\lVert\psi(x)\rVert\le(\sum_{x\in B(X)}\lVert\psi(x)\rVert^2)^{1/2}$. $\square$

NUM (R1): every identity in (a) holds exactly in integer arithmetic; the commutant of $\lbrace\gamma_\mu\rbrace$ has dimension 1; $\operatorname{Pf}(\mathbf 1_3\otimes C)=-1$.

**Definition (J).** $\sigma_B$: the unital algebra endomorphism of $\mathcal G(\psi)$ with $\sigma_B(\psi_i)=(B_\Lambda\psi)_i=\sum_j(B_\Lambda)_{ij}\psi_j$ (exists and is unique: $\mathcal G(\psi)$ is the exterior algebra of $\mathbb C^n$ and the $(B\psi)_i$ are odd). $\mathfrak c(\sum_IF_I\psi_I):=\sum_I\overline{F_I}\psi_I$ (an antilinear automorphism: $\psi_I\psi_J\in\lbrace0,\pm\psi_{I\cup J}\rbrace$). $B$ real $\Rightarrow\mathfrak c\sigma_B=\sigma_B\mathfrak c$.
$$J:=\mathfrak c\circ\sigma_B,\qquad J(c\,\psi_{i_1}\cdots\psi_{i_p})=\bar c\,(B\psi)_{i_1}\cdots(B\psi)_{i_p}.$$
On $\mathcal G(\chi,\psi)$, $J$ uses $B_c$ on $\chi$ and $B_f$ on $\psi$. Explicitly, per spin quadruple: $(B\psi)_1=-\psi_2$, $(B\psi)_2=\psi_1$, $(B\psi)_3=-\psi_4$, $(B\psi)_4=\psi_3$, so $J(\psi_I)=\pm\psi_{\pi(I)}$ with $\pi(I)$ on the same sites and colours as $I$.

**Lemma R.1.** (a) $J$ is an antilinear unital algebra automorphism: $J(FG)=J(F)J(G)$, $J(cF)=\bar cJ(F)$; $J\mathcal G^{(p)}=\mathcal G^{(p)}$; $\flat J(F)=\overline{\flat F}$.
(b) $J^2=\sigma_{B^2}=\sigma_{-1}=P$; $J^2=\mathrm{id}$ on $\mathcal G^{\rm even}$, $J^2=-\mathrm{id}$ on $\mathcal G^{\rm odd}$.
(c) If $S\in GL(4,\mathbb C)$, $\overline{\gamma_\mu}=S\gamma_\mu S^{-1}$ for all $\mu$, then $S=cB$ and $(\mathfrak c\sigma_{1\otimes S})^2=\sigma_{-\lvert c\rvert^2}$: no map of this form is an involution of $\mathcal G$.
(d) The order-reversing variant $\tilde J(c\,\psi_{i_1}\cdots\psi_{i_p}):=\bar c\,(B\psi)_{i_p}\cdots(B\psi)_{i_1}=(-1)^{p(p-1)/2}J(c\,\psi_{i_1}\cdots\psi_{i_p})$ is an antilinear anti-automorphism with $\tilde J(\Omega_A)=-J(\Omega_A)$.

*Proof.* (a) composition of (anti)linear automorphisms that preserve degree. (b) $\sigma_B\sigma_B(\psi_i)=\sum_jB_{ij}(B\psi)_j=(B^2\psi)_i=-\psi_i$. (c) $B^{-1}S$ commutes with all $\gamma_\mu$, which generate $M_4(\mathbb C)$ (NUM: commutant of dimension 1), so $S=cB$; $\mathfrak c\sigma_S\mathfrak c\sigma_S=\sigma_{\bar S}\sigma_S=\sigma_{S\bar S}$ ($\sigma_X\sigma_Y=\sigma_{YX}$), $S\bar S=\lvert c\rvert^2B^2=-\lvert c\rvert^2$. (d) Reversal $\tau(\psi_I)=(-1)^{\lvert I\rvert(\lvert I\rvert-1)/2}\psi_I$ is an anti-automorphism; $\tilde J=J\tau$; $\tau=-1$ on $\mathcal G^{(2)}$. $\square$

Hence the proposed map needs no ordering reversal and no sign; the reversed variant changes the sign of every bilinear and is excluded.

**Lemma R.2 (bilinears).** For every matrix $A$: $J(\Omega_A(\psi))=\Omega_{B^T\bar AB}(\psi)$. If $CM$ is antisymmetric:
$$J(\Omega_{CM})=\Omega_{CM}\iff\overline M=BMB^{-1}\iff M^\dagger=\gamma_5M\gamma_5 .$$
In particular $J(\Omega_{CD_W(m;U)})=\Omega_{CD_W(m;U)}$ for every $U$, every seam, every $m\in\mathbb R$, and $J(\Omega_{CQ^TQ})=\Omega_{CQ^TQ}$ for $Q$ as in R.0(d).

*Proof.* $J(\tfrac12\sum_{ij}A_{ij}\psi_i\psi_j)=\tfrac12\sum_{ij}\bar A_{ij}\sum_{kl}B_{ik}B_{jl}\psi_k\psi_l=\Omega_{B^T\bar AB}$. For $A=CM$: $B^T\overline{CM}B=B^TC\bar MB=CB^{-1}\bar MB$ ($B^TC=CB^{-1}$ from $B^TCB=C$); $B^T\bar AB$ is antisymmetric, so equality with $CM$ is $B^{-1}\bar MB=M$. Second equivalence: R.0(c). Applications: R.0(b), R.0(d). $\square$

**Lemma R.3 (Berezin).** (a) $F\in\mathcal G(\psi)$: $\int d\psi\,J(F)=\det(B_\Lambda)\,\overline{\int d\psi\,F}=\overline{\int d\psi\,F}$. (b) $F\in\mathcal G(\chi,\psi)$: $\int d\psi\,J(F)=J\big(\int d\psi\,F\big)$.

*Proof.* $\sigma_B(\psi_I)\in\mathcal G^{(\lvert I\rvert)}$ and $\sigma_B(\psi_{\mathcal I})=\prod_i(B\psi)_i=\det(B_\Lambda)\psi_{\mathcal I}$ (proof of (P1)); $\det B_\Lambda=(\det B)^{3\lvert\Lambda\rvert}=1$. (a) The top coefficient of $J(F)$ is $\overline{F_{\mathcal I}}$. (b) $F=\sum_{A,I}F_{A,I}\chi_A\psi_I$, $J(F)=\sum\overline{F_{A,I}}J(\chi_A)\sigma_{B_f}(\psi_I)$, whose $\psi$-top part is $\sum_A\overline{F_{A,\mathcal I}}J(\chi_A)\psi_{\mathcal I}=J(\sum_AF_{A,\mathcal I}\chi_A)\psi_{\mathcal I}$. $\square$

**Proposition R.4 (W1.R (ii)).** $F\in\mathcal G^{\rm even}(\psi)$, $J(F)=F$; $A=CM$ antisymmetric with $\overline M=BMB^{-1}$. Then
$$\int d\psi\,e^{-\Omega_A(\psi)}F\in\mathbb R,\qquad Z_A=\operatorname{Pf}(A)\in\mathbb R,\qquad\operatorname{Pf}(C)=(-1)^{\lvert\Lambda\rvert},\qquad\langle F\rangle_M\in\mathbb R\ \ (\text{if }\det M\ne0).$$
*Proof.* $e^{-\Omega_A}=\sum_{k\le n/2}(-1)^k\Omega_A^k/k!$ has rational coefficients, so $J(e^{-\Omega_A})=e^{-J(\Omega_A)}=e^{-\Omega_A}$ (R.1(a), R.2). $J(e^{-\Omega_A}F)=e^{-\Omega_A}F$; R.3(a). $\operatorname{Pf}C_\Lambda=(\operatorname{Pf}C)^{3\lvert\Lambda\rvert}$ (P2). $\square$

**Proposition R.5 (W1.R (iii)).** Let $\mathcal J:=\lbrace F\in\mathcal G^{\rm even}:J(F)=F\rbrace$ (a real subalgebra).
(a) $K^{\rm f}(\chi,\psi;U)=\operatorname{Pf}(aC_c)^{-1}\exp[-\Omega_{aC_c}(\chi-Q\psi)]\in\mathcal J(\chi,\psi)$ for $a>0$, $Q$ as in R.0(d).
(b) $\mathcal Z\in\mathcal J(\psi)\Rightarrow\int d\psi\,K^{\rm f}(\chi,\psi;U)\,\mathcal Z\in\mathcal J(\chi)$.
(c) $\nu$ a finite positive (or real signed) Borel measure, $U\mapsto F(U)\in\mathcal J$ with bounded Borel coefficients $\Rightarrow\int\nu(dU)\,F(U)\in\mathcal J$.
(d) $E\in\mathcal J$, $\flat E\ne0$: $\flat E\in\mathbb R$, $E^{-1}\in\mathcal J$; if $\flat E=1$: $\log E:=\sum_{k=1}^{n/2}\tfrac{(-1)^{k+1}}k(E-1)^k\in\mathcal J$. $X\in\mathcal J$, $\flat X=0$: $e^X\in\mathcal J$.
(e) $\mathcal Z\in\mathcal J$, $\rho:=\flat\mathcal Z\ne0$, $L:=-\log(\mathcal Z/\rho)$, $L=L^{(2)}+L^{(\ge4)}$. Then $\rho\in\mathbb R$, $L^{(2)}=\Omega_{CD}$ with $CD$ antisymmetric and $\overline D=BDB^{-1}$, $L^{(\ge4)}\in\mathcal J$, and $M=D+aQ^TQ$ satisfies $\overline M=BMB^{-1}$. More generally, for any split $L=\Omega_{CD'}+W'$ with $\overline{D'}=BD'B^{-1}$: $W'\in\mathcal J$.

*Proof.* (a) $J(\chi-Q\psi)=B_c\chi-QB_f\psi=B_c(\chi-Q\psi)$ (R.0(d)); $J(\Omega_{aC_c}(\eta))=\Omega_{aC_c}(B_c\eta)=\Omega_{aB_c^TC_cB_c}(\eta)=\Omega_{aC_c}(\eta)$; $\operatorname{Pf}(aC_c)\in\mathbb R$. (b) R.3(b), R.1(a). (c) $J(\sum_Ic_I\psi_I)=\sum_I\overline{c_I}J(\psi_I)$ and $\int\nu(dU)\overline{c_I(U)}=\overline{\int\nu(dU)c_I(U)}$ for real $\nu$. (d) $E^{-1}=e_0^{-1}\sum_{k=0}^{n/2}(1-E/e_0)^k$, $e_0=\flat E$; all series are finite with real coefficients; R.1(a). (e) $\flat\mathcal Z=\flat J\mathcal Z=\overline{\flat\mathcal Z}$; $L\in\mathcal J$ by (d); $J$ preserves degree, so $L^{(2)},L^{(\ge4)}\in\mathcal J$; R.2; R.0(d). $\square$

**Corollary R.6 ((R) at every level).** $\mathcal Z_N(U,\psi)=e^{-\beta S_W(U)}e^{-\Omega_{CD_W(m;U)}}\in\mathcal J$ for real $\beta,m$ (R.2, $S_W$ real). If $\mathcal Z_k\in\mathcal J$ for every $U$ and the step of R is defined (assumptions (K), (M) of §4), then $\mathcal Z_{k-1}(V,\cdot)\in\mathcal J$ for every $V$ (R.5(a)–(c)), and the same holds for each sub-step of §3. Whenever $\rho_k\ne0$, the canonical split R.5(e) gives $\overline{M_k}=BM_kB^{-1}$ and, if $\det M_k\ne0$, $\langle e^{-W_k}\rangle_{M_k}\in\mathbb R$ (R.4 with $F=e^{-W_k}\in\mathcal J$). Hence $(R)$ holds at every level and every sub-step of the exact recursion; it is not a hypothesis. A truncation or localization introduced later (W3, W5) preserves $\mathcal J$ only if it commutes with $J$.

NUM (R2, R3, R4), 12 generators (one site of a 4D torus, adjoint Haar links, antiperiodic time link):

| check | value |
|---|---|
| $J(FG)-J(F)J(G)$, random $F,G$ (relative max) | $1.8\times10^{-15}$ |
| $\tilde J(FG)-\tilde J(G)\tilde J(F)$ / $\tilde J(FG)-\tilde J(F)\tilde J(G)$ | $3.1\times10^{-15}$ / $1.51$ |
| $J(\Omega_A)-\Omega_{B^T\bar AB}$, random complex $A$ | $0$ |
| $J^2F-PF$ / $J^2F-F$ | $0$ / $7.8$ |
| $\int J(F)-\overline{\int F}$ / $\int d\psi\,J(F)-J(\int d\psi\,F)$ | $0$ / $0$ |
| $CD_W+(CD_W)^T$, $\overline{D_W}-BD_WB^{-1}$, $D_W^\dagger-\gamma_5D_W\gamma_5$ | $0$, $0$, $0$ |
| $J(\Omega_{CD_W})-\Omega_{CD_W}$, $J(\Omega_{CQ^TQ})-\Omega_{CQ^TQ}$, $\tilde J(\Omega_{CD_W})+\Omega_{CD_W}$ | $0$, $0$, $0$ |
| control $m=0.1+0.05i$: $J(\Omega_{CD_W})-\Omega_{CD_W}$ | $0.1$ |

| $\lvert W\rvert_\Gamma$ | $\langle e^{-W}\rangle_M$ | $\lvert\operatorname{Im}\rvert/\lvert\cdot\rvert$ | control $W_0\notin\mathcal J$: $\lvert\operatorname{Im}\rvert/\lvert\cdot\rvert$ | $\lvert\langle e^{-W}\rangle-1\rvert$ | $e^{\lvert W\rvert_\Gamma}-1$ |
|---|---|---|---|---|---|
| 0.2 | 1.000567 | $9.7\times10^{-21}$ | $4.3\times10^{-5}$ | 0.000567 | 0.221 |
| 0.5 | 1.001426 | $1.4\times10^{-19}$ | $1.9\times10^{-3}$ | 0.001426 | 0.649 |
| 1 | 1.024326 | $2.0\times10^{-19}$ | $8.0\times10^{-3}$ | 0.024326 | 1.718 |
| 3 | 1.023016 | $1.5\times10^{-18}$ | $7.8\times10^{-2}$ | 0.023016 | 19.09 |

($M=D_W(0.1)+Q^TQ$, $Q$ a random real colour matrix; $W=\tfrac12(W_0+JW_0)$, $W_0$ random complex quartic with 40 monomials, rescaled to the stated $\lvert W\rvert_\Gamma$, $\Gamma=\lVert M^{-1}\rVert^{1/2}=0.7624$; $Z_{CM}-\operatorname{Pf}(CM)$: $9.6\times10^{-16}$ relative.)

## 2. (W1.S) Smallness

**Definition N.** For $F=\sum_IF_I\psi_I$, $h>0$, $\alpha\ge0$:
$$\lvert F\rvert_h:=\sum_Ih^{\lvert I\rvert}\lvert F_I\rvert,\qquad\lVert F\rVert_{h,\alpha}:=\lvert F_\emptyset\rvert+\sum_{p\ge1}h^p\max_{x\in\Lambda}\sum_{\lvert I\rvert=p,\ x\in X(I)}\lvert F_I\rvert\,e^{\alpha\tau(X(I))},$$
$X(I)\subseteq\Lambda$ the set of sites of the indices in $I$, $\tau(X)$ the least number of links of a connected subgraph of the nearest-neighbour graph containing $X$. Kernel form: with $F_p(i_1,\dots,i_p):=\operatorname{sgn}(\varpi)F_I/p!$ for $(i_1,\dots,i_p)=\varpi(I)$, $F=\sum_p\sum_{(i_1..i_p)\in\mathcal I^p}F_p(i_1..i_p)\psi_{i_1}\cdots\psi_{i_p}$ and $\sum_{(i_1..i_p)}\lvert F_p\rvert=\sum_{\lvert I\rvert=p}\lvert F_I\rvert$, so $\lvert F\rvert_h=\sum_ph^p\lVert F_p\rVert_{\ell^1(\mathcal I^p)}$ (sum over all $p$-tuples) and $\lVert\cdot\rVert_{h,\alpha}$ is the rooted (sup over a root site) version with locality weight $e^{\alpha\tau}$.

**Lemma N.1.** (i) $\lvert FG\rvert_h\le\lvert F\rvert_h\lvert G\rvert_h$. (ii) $h\le h'\Rightarrow\lvert F\rvert_h\le\lvert F\rvert_{h'}$. (iii) $X$ even, $\flat X=0$: $\lvert e^X-1\rvert_h\le e^{\lvert X\rvert_h}-1$. (iv) $\lvert F-\flat F\rvert_h\le\lvert\Lambda\rvert\,\lVert F-\flat F\rVert_{h,\alpha}$. (v) $\lvert J F\rvert_h=\lvert F\rvert_h$, $\lVert JF\rVert_{h,\alpha}=\lVert F\rVert_{h,\alpha}$.

*Proof.* (i) $\psi_I\psi_J\in\lbrace0,\pm\psi_{I\cup J}\rbrace$, $\lvert I\cup J\rvert=\lvert I\rvert+\lvert J\rvert$ if nonzero. (iii) (i) and $e^X-1=\sum_{k\ge1}X^k/k!$. (iv) For $p\ge1$: $\sum_{\lvert I\rvert=p}\lvert F_I\rvert\le\sum_{x\in\Lambda}\sum_{\lvert I\rvert=p,\,x\in X(I)}\lvert F_I\rvert e^{\alpha\tau(X(I))}$. (v) $J(\psi_I)=\pm\psi_{\pi(I)}$, $X(\pi(I))=X(I)$, $\pi$ bijective. $\square$

**Lemma S.1 (Gaussian with source).** $A$ antisymmetric invertible, $\xi$ a column of odd elements of $\mathcal G(\eta)$:
$$\int d\psi\,e^{-\Omega_A(\psi)+\psi^T\xi}=Z_A\,e^{-\frac12\xi^TA^{-1}\xi}.$$
*Proof.* For odd columns $x,y$ and any matrix $Y$: $x^TYy=-y^TY^Tx$; for $A$ antisymmetric, $x^TAy=y^TAx$. Shift $\psi=\psi'+v$, $v:=A^{-1}\xi$ (B1):
$$-\Omega_A(\psi'+v)+(\psi'+v)^T\xi=-\Omega_A(\psi')-v^TA\psi'+\psi'^T\xi-\tfrac12v^TAv+v^T\xi .$$
$v^TA\psi'=\psi'^TAv=\psi'^T\xi$: the linear terms cancel. $-\tfrac12v^TAv+v^T\xi=\tfrac12v^T\xi=-\tfrac12\xi^Tv=-\tfrac12\xi^TA^{-1}\xi$. All exponents are even, so $e^{X+Y}=e^Xe^Y$. $\square$

**Lemma S.2 (Wick–Pfaffian).** $A$ antisymmetric invertible, $S:=A^{-1}$. For every tuple $(i_1,\dots,i_p)$:
$$\langle\psi_{i_1}\cdots\psi_{i_p}\rangle_A:=Z_A^{-1}\int d\psi\,\psi_{i_1}\cdots\psi_{i_p}e^{-\Omega_A}=\begin{cases}\operatorname{Pf}\big[S_{i_ki_l}\big]_{k,l=1}^p,&p\ \text{even},\\0,&p\ \text{odd}.\end{cases}$$
*Proof.* Take $\xi=\eta$ (generators $\eta_1..\eta_n$). $e^{\psi^T\eta}=\prod_i(1+\psi_i\eta_i)$; its part with $\eta$-content $I=\lbrace i_1<\dots<i_p\rbrace$ is $\prod_k\psi_{i_k}\eta_{i_k}=(-1)^{p(p-1)/2}\psi_I\eta_I$. $\eta_I$ commutes with even elements and with $\psi_{\mathcal I}$ ($n$ even), so $\int d\psi\,\psi_I\eta_Ie^{-\Omega_A}=\eta_I\int d\psi\,\psi_Ie^{-\Omega_A}$. The $\eta_I$-coefficient of $Z_Ae^{-\Omega_S(\eta)}$ is $Z_A(-1)^{p/2}\operatorname{Pf}(S_{II})$ for $p$ even (definition of $\operatorname{Pf}$ on the subalgebra of $\eta_I$) and $0$ for $p$ odd. S.1 gives $(-1)^{p(p-1)/2}\langle\psi_I\rangle_A=(-1)^{p/2}\operatorname{Pf}(S_{II})$, and $p(p-1)/2\equiv p/2$ (mod 2) for $p$ even. Arbitrary tuples: both sides are alternating (P1 with a permutation matrix); a repeated index gives $0$ on the left and a matrix with two equal rows, $\det=0$, on the right. $\square$

**Lemma S.3 (Gram–Hadamard).** $u_1,\dots,u_p,v_1,\dots,v_p\in\mathbb C^N$, $G_{kl}=\langle u_k,v_l\rangle$ ($\langle\cdot,\cdot\rangle$ antilinear in the first slot):
$$\lvert\det G\rvert\le\prod_{k=1}^p\lVert u_k\rVert\lVert v_k\rVert;\qquad G\ \text{antisymmetric},\ p\ \text{even}:\ \ \lvert\operatorname{Pf}G\rvert\le\prod_{k=1}^p\big(\lVert u_k\rVert\lVert v_k\rVert\big)^{1/2}.$$
*Proof.* If the $u_k$ are linearly dependent, so are the rows of $G$, $\det G=0$. Otherwise Gram–Schmidt: $U=[u_1..u_p]=FR$, $F$ with orthonormal columns, $R$ upper triangular with $\lvert R_{kk}\rvert=\lVert u_k^\perp\rVert\le\lVert u_k\rVert$ ($u_k^\perp$ the component orthogonal to $u_1..u_{k-1}$). $G=U^\ast V=R^\ast(F^\ast V)$. The columns $w_l=F^\ast v_l\in\mathbb C^p$ satisfy $\lVert w_l\rVert\le\lVert v_l\rVert$, and the same factorization of $[w_1..w_p]$ with a unitary first factor gives $\lvert\det F^\ast V\rvert\le\prod\lVert w_l\rVert$. Pfaffian: (P4). $\square$

**Lemma S.4 (Gram bound for moments).** $A=CM$ antisymmetric, $M$ invertible. For every tuple:
$$\big\lvert\langle\psi_{i_1}\cdots\psi_{i_p}\rangle_M\big\rvert\le\prod_{k=1}^p\lVert M^{-1}C^{-1}e_{i_k}\rVert^{1/2}\le\Gamma(M)^p,\qquad\Gamma(M):=\lVert M^{-1}\rVert^{1/2}.$$
Under $(\Gamma)$, $\operatorname{Re}M\ge\gamma>0$: $\lVert M^{-1}\rVert\le\gamma^{-1}$, $\Gamma(M)\le\gamma^{-1/2}$.

*Proof.* $S=A^{-1}=M^{-1}C^{-1}$, $S_{ij}=\langle e_i,M^{-1}C^{-1}e_j\rangle$: Gram representation with $u_i=e_i$, $v_j=M^{-1}C^{-1}e_j$, $\lVert u_i\rVert\lVert v_i\rVert\le\lVert M^{-1}\rVert$ ($C$ orthogonal). S.2, S.3. $(\Gamma)$: $\lVert M\psi\rVert\lVert\psi\rVert\ge\operatorname{Re}\langle\psi,M\psi\rangle\ge\gamma\lVert\psi\rVert^2$. $\square$

No self-adjointness of $M^{-1}$ enters; the factorization $S=\langle e_\cdot,M^{-1}C^{-1}e_\cdot\rangle$ has $\lVert f\rVert\lVert g\rVert\le1/\gamma$, i.e. $\Gamma=\gamma^{-1/2}$ ($C$ is a signed permutation, so $\lVert M^{-1}C^{-1}e_i\rVert$ is a column norm of $M^{-1}$).

**Proposition S.5 (expectation bound).** $A=CM$ antisymmetric, $M$ invertible, $h\ge\Gamma(M)$. For $F\in\mathcal G$: $\lvert\langle F\rangle_M\rvert\le\lvert F\rvert_h$. For $W$ even with $\flat W=0$:
$$\big\lvert\langle e^{-W}\rangle_M-1\big\rvert\le e^{\lvert W\rvert_h}-1 .$$
*Proof.* $\lvert\langle F\rangle\rvert\le\sum_I\lvert F_I\rvert\lvert\langle\psi_I\rangle\rvert\le\lvert F\rvert_\Gamma\le\lvert F\rvert_h$ (S.4, N.1(ii)); $\langle1\rangle=1$; apply to $e^{-W}-1$ and N.1(iii). $\square$

**Correction S.6 (rooted norm).** The statement $\lvert\langle e^{-W}\rangle_M-1\rvert\le e^{\lVert W\rVert_{h,\alpha}}-1$ with the rooted norm is false. Counterexample (colour reduced to 1; in the 3-colour algebra put $W$ on colour 1 only with $M=\mu\mathbf 1$, which changes neither $\langle e^{-W}\rangle$ nor the two norms by factorization over (site, colour) blocks; $V$ sites, $M=\mu\mathbf 1$, $\mu>0$, $W=w\sum_x\psi_{x,1}\psi_{x,2}\psi_{x,3}\psi_{x,4}$, $w\in\mathbb R$; $W\in\mathcal J$, $\overline M=BMB^{-1}$, $\Gamma=\mu^{-1/2}$): $\langle\psi_{x,1234}\rangle=\operatorname{Pf}(-C/\mu)=-\mu^{-2}$, sites factorize, so
$$\langle e^{-W}\rangle_M=(1+w\mu^{-2})^V,\qquad\lVert W\rVert_{\Gamma,\alpha}=w\mu^{-2},\qquad\lvert W\rvert_\Gamma=Vw\mu^{-2}.$$
NUM (S3), $\mu=1$, $w=0.2$ (Grassmann algebra for $V\le3$, closed form beyond):

| $V$ | $\lvert\langle e^{-W}\rangle-1\rvert$ | rooted bound $e^{0.2}-1$ | global bound $e^{0.2V}-1$ |
|---|---|---|---|
| 1 | 0.2000 | 0.2214 | 0.2214 |
| 2 | 0.4400 | 0.2214 | 0.4918 |
| 3 | 0.7280 | 0.2214 | 0.8221 |
| 4 | 1.0736 | 0.2214 | 1.2255 |
| 64 | $1.17\times10^5$ | 0.2214 | $3.6\times10^5$ |

The correct statement is S.5 with the global norm; by N.1(iv), the rooted norm enters only through $\lvert W\rvert_h\le\lvert\Lambda\rvert\,\lVert W\rVert_{h,\alpha}$. For $V\ge4$ the example violates $(S)$ although $\lVert W\rVert_{\Gamma,\alpha}=0.2$, while $\langle e^{-W}\rangle>0$.

**Corollary S.7 ((S) from norm smallness).** Assume $(\Gamma)$ for $M_k$ and $\lvert W_k\rvert_{\gamma^{-1/2}}\le w<\log2$; sufficient: $\lvert\Lambda_k\rvert\,\lVert W_k\rVert_{\gamma^{-1/2},\alpha}\le w$. Then for all $t\in[0,1]$:
$$\big\lvert\langle e^{-tW_k}\rangle_{M_k}-1\big\rvert\le e^{tw}-1<1,$$
so $(S)$ holds and also
$$(S')\qquad\langle e^{-tW_k}\rangle_{M_k}\ne0\quad(0\le t\le1).$$
With $(R)$: $2-e^{w}\le\langle e^{-W_k}\rangle_{M_k}\le e^{w}$.

**Lemma S.7′ ($(S')$ suffices).** $(\Gamma)$, $(R)$ and $(S')$ imply $\langle e^{-W_k}\rangle_{M_k}>0$. *Proof.* $g(t)=\langle e^{-tW_k}\rangle_{M_k}$ is a polynomial in $t$, real for real $t$ (R.4, $tW_k\in\mathcal J$), $g(0)=1$, $g\ne0$ on $[0,1]$; intermediate value theorem. $\square$

**Lemma S.8 (explicit Gram constant at the bare level).** $M=D_W(m;U)+aQ(U)^TQ(U)$, $Q$ of N15 §1.4 with block side $L$, every compact $U$, every seam, $a>0$:
$$\operatorname{Re}M\ge m+\gamma_{L,a},\qquad\gamma_{L,a}=\min\Big(a,\frac4{L^3(L^2-1)}\Big),\qquad\gamma_{3,a}=\min\big(a,\tfrac1{54}\big),$$
$$m>-\gamma_{L,a}\ \Longrightarrow\ \Gamma(M)\le(m+\gamma_{L,a})^{-1/2},\qquad\big\lvert\langle\psi_{i_1}\cdots\psi_{i_p}\rangle_M\big\rvert\le(m+\gamma_{L,a})^{-p/2}.$$
*Proof.* N15 (Q4), re-derived in Appendix A; S.4. $\square$

**Lemma S.9 (Pfaffian ratio).** $(\Gamma)$ and $\overline M=BMB^{-1}$, $CM$ antisymmetric ($n=12\lvert\Lambda\rvert$). Then
$$\frac{\operatorname{Pf}(CM)}{\operatorname{Pf}(C)}=(\det M)^{1/2}>0,\qquad\det M>0,\qquad\gamma^{n/2}\le(\det M)^{1/2}\le\lVert M\rVert^{n/2}.$$
*Proof.* $M_t=(1-t)+tM$: $CM_t$ antisymmetric, $\overline{M_t}=BM_tB^{-1}$, $\operatorname{Re}M_t\ge\min(1,\gamma)$. $\overline{\operatorname{Pf}(CM_t)}=\operatorname{Pf}(C\overline{M_t})=\operatorname{Pf}((B^{-1})^T(CM_t)B^{-1})=\operatorname{Pf}(CM_t)$ (P1, $CB=B^{-T}C$, $\det B=1$). $p(t)=\operatorname{Pf}(CM_t)/\operatorname{Pf}(C)$ is a real polynomial, $p(t)^2=\det M_t\ne0$ (P4, $\det C=1$), $p(0)=1$; IVT: $p(1)>0$, $\det M=p(1)^2$. Eigenvalues: $\operatorname{Re}\lambda\ge\gamma$ (eigenvector), $\lvert\lambda\rvert\le\lVert M\rVert$. $\square$

NUM (S1), all $2^{12}=4096$ monomials, Grassmann algebra against $\operatorname{Pf}(S_{II})$:

| case | $\Gamma^2=\lVert M^{-1}\rVert$ | $\max_I\lvert\langle\psi_I\rangle-\operatorname{Pf}S_{II}\rvert$ | $\max_{\lvert I\rvert\ge2}\lvert\langle\psi_I\rangle\rvert/\Gamma^{\lvert I\rvert}$ | $\max_{\lvert I\rvert\ge2}\lvert\langle\psi_I\rangle\rvert/\prod_i\lVert M^{-1}C^{-1}e_i\rVert^{1/2}$ | odd moments |
|---|---|---|---|---|---|
| $D_W(0.1)+Q^TQ$, one site, Haar | 0.5813 | $1.4\times10^{-16}$ | 0.650 | 0.882 | 0 |
| random complex $CM$ (no reality) | 3.026 | $1.1\times10^{-15}$ | 0.352 | 0.690 | 0 |

NUM (S2), 4D lattices, $L=3$, $Q$ of N15 (path average), dimension 972 (sides $(3,3,3,3)$) and 1944 (sides $(6,3,3,3)$, seam at $x_0=5$, inside a block). Residuals of $CM+(CM)^T$, $\overline M-BMB^{-1}$, $M^\dagger-\gamma_5M\gamma_5$: $0$ in all 13 rows; $\lvert\operatorname{phase}\frac{\operatorname{Pf}(CM)}{\operatorname{Pf}C}-1\rvert\le9.4\times10^{-15}$; $\lvert\log\frac{\operatorname{Pf}(CM)}{\operatorname{Pf}C}-\tfrac12\log\det M\rvert\le1.9\times10^{-12}$. Gram column: $\max\lvert\operatorname{Pf}(S_{II})\rvert/\lVert M^{-1}\rVert^{\lvert I\rvert/2}$ over 280 random $I$, $\lvert I\rvert\le16$. Fields: Haar; near id. $=\exp(i\,0.2\,\xi\cdot\sigma/2)$, $\xi$ standard normal; $U=\mathbf 1$.

| sides, seam, field | $m$ | $a$ | $\lambda_{\min}\operatorname{Re}M$ | $m+\gamma_{3,a}$ | $\lVert M^{-1}\rVert$ | $(m+\gamma_{3,a})^{-1}$ | Gram |
|---|---|---|---|---|---|---|---|
| $3^4$, $\tau=1$, Haar | 0.05 | 1 | 1.42242 | 0.06852 | 0.6192 | 14.59 | 0.030 |
| $3^4$, $\tau=1$, Haar | −0.005 | 0.01 | 1.35825 | 0.00500 | 0.6430 | 200.0 | 0.016 |
| $3^4$, $\tau=1$, Haar | −0.01 | 1 | 1.36242 | 0.00852 | 0.6415 | 117.4 | 0.013 |
| $3^4$, $\tau=1$, Haar | 0.2 | 1 | 1.57242 | 0.21852 | 0.5695 | 4.576 | 0.029 |
| $3^4$, $\tau=1$, near id. | 0.05 | 1 | 0.65194 | 0.06852 | 1.0430 | 14.59 | 0.027 |
| $3^4$, $\tau=1$, near id. | −0.005 | 0.01 | 0.56474 | 0.00500 | 1.0366 | 200.0 | 0.014 |
| $3^4$, $\tau=1$, near id. | −0.01 | 1 | 0.59194 | 0.00852 | 1.0960 | 117.4 | 0.011 |
| $3^4$, $\tau=1$, near id. | 0.2 | 1 | 0.80194 | 0.21852 | 0.9269 | 4.576 | 0.034 |
| $3^4$, periodic, $U=\mathbf 1$ | 0.05 | 1 | 1.05000 | 0.06852 | 0.9524 | 14.59 | 0.040 |
| $3^4$, periodic, $U=\mathbf 1$ | −0.005 | 0.01 | 0.00500 | 0.00500 | 200.0000 | 200.0 | 0.012 |
| $3^4$, periodic, $U=\mathbf 1$ | −0.01 | 1 | 0.99000 | 0.00852 | 1.0101 | 117.4 | 0.021 |
| $3^4$, periodic, $U=\mathbf 1$ | 0.2 | 1 | 1.20000 | 0.21852 | 0.8333 | 4.576 | 0.292 |
| $6\cdot3^3$, $\tau=5$, Haar | 0.05 | 1 | 1.47851 | 0.06852 | 0.5942 | 14.59 | 0.082 |

Row 10 attains S.8: $\lambda_{\min}\operatorname{Re}M=m+\gamma_{3,a}$ and $\lVert M^{-1}\rVert=(m+\gamma_{3,a})^{-1}$.

## 3. (W1.C) Sub-step composition

**Setting.** October step of ratio $b=3^j$ from $\Lambda_k$ (sides $N_\mu$, $3^j\mid N_\mu$) to $\Lambda_{k-1}$. $\Lambda^{(i)}$: torus of sides $N_\mu/3^i$, $0\le i\le j$, $\Lambda^{(0)}=\Lambda_k$, $\Lambda^{(j)}=\Lambda_{k-1}$, $\lvert\Lambda^{(i-1)}\rvert=81\lvert\Lambda^{(i)}\rvert$. Blocks $3X+\lbrace-1,0,1\rbrace^4\subset\Lambda^{(i-1)}$, $X\in\Lambda^{(i)}$; the centre of $X\in\Lambda^{(i)}$ is the fine site $3^iX\in\Lambda_k$. Link fields: $W^{(0)}=s\,\mathrm{Ad}\,U$; for $i\ge1$ any Borel map $U\mapsto W^{(i)}(U)\in O(3)^{\Lambda^{(i)}\times\lbrace0,..,3\rbrace}$ (e.g. the ordered product of $W^{(0)}$ along the straight fine path from $3^iX$ to $3^i(X+e_\mu)$). $Q_i:=Q[W^{(i-1)}]$ (N15 §1.4, $L=3$, on $\Lambda^{(i-1)}$). Used: $Q_i$ real, spin-trivial, $\lVert Q_i\rVert\le1$ (R.0(d)). Generators $\chi^{(i)}$ on $\Lambda^{(i)}$, $\chi^{(0)}=\psi$, $\chi^{(j)}=\chi$; $C^{(i)}:=C_{\Lambda^{(i)}}$;
$$K_i(\chi^{(i)},\chi^{(i-1)}):=\operatorname{Pf}(aC^{(i)})^{-1}\exp\big[-\Omega_{aC^{(i)}}\big(\chi^{(i)}-Q_i\chi^{(i-1)}\big)\big].$$

**Lemma C.1 (convolution).** Generators $\chi$ ($n_2$), $\eta$ ($n_1$), $\psi$ ($n_0$), all multiples of 4. $P$: real spin-trivial $n_1\times n_0$; $Q$: real spin-trivial $n_2\times n_1$; $\mathcal A$: real symmetric positive definite spin-trivial on the $\eta$-space. For $K_1(\eta,\psi)=\operatorname{Pf}(aC_1\mathcal A)^{-1}e^{-\Omega_{aC_1\mathcal A}(\eta-P\psi)}$, $K_2(\chi,\eta)=\operatorname{Pf}(aC_2)^{-1}e^{-\Omega_{aC_2}(\chi-Q\eta)}$:
$$\int d\eta\,K_2(\chi,\eta)K_1(\eta,\psi)=\operatorname{Pf}(aC_2\mathcal A')^{-1}e^{-\Omega_{aC_2\mathcal A'}(\chi-QP\psi)},\qquad\mathcal A'=(1+Q\mathcal A^{-1}Q^T)^{-1}.$$
*Proof.* $C_1\mathcal A$ antisymmetric ($\mathcal A$ symmetric, commutes with $C_1$). (1) $\eta=\eta'+P\psi$ (B1); $\chi':=\chi-QP\psi$. (2) Exponent: $-\tfrac a2(\chi'-Q\eta')^TC_2(\chi'-Q\eta')-\tfrac a2\eta'^TC_1\mathcal A\eta'=-\tfrac12\eta'^T\mathcal M\eta'+\eta'^T\xi-\tfrac a2\chi'^TC_2\chi'$, with $\mathcal M=aC_1(\mathcal A+Q^TQ)$ ($Q^TC_2Q=C_1Q^TQ$), $\xi=aQ^TC_2\chi'$ (cross terms: $\chi'^TC_2Q\eta'=\eta'^TQ^TC_2\chi'$). $\mathcal A+Q^TQ\ge\mathcal A>0$, so $\mathcal M$ is invertible. (3) S.1: $\xi^T\mathcal M^{-1}\xi=a^2\chi'^T(-C_2Q)a^{-1}(\mathcal A+Q^TQ)^{-1}C_1^{-1}C_1Q^T\chi'=-a\chi'^TC_2Q(\mathcal A+Q^TQ)^{-1}Q^T\chi'$; exponent $-\tfrac a2\chi'^TC_2[1-Q(\mathcal A+Q^TQ)^{-1}Q^T]\chi'$; Woodbury: $(1+Q\mathcal A^{-1}Q^T)(1-Q(\mathcal A+Q^TQ)^{-1}Q^T)=1+Q\mathcal A^{-1}[(\mathcal A+Q^TQ)-\mathcal A-Q^TQ](\mathcal A+Q^TQ)^{-1}Q^T=1$. (4) The left side is $c\,e^{-\Omega_{aC_2\mathcal A'}(\chi')}$ with a constant $c$; $\int d\chi$ of the left side is $\int d\eta(\int d\chi K_2)K_1=\int d\eta\,K_1=1$ (B2, B3; $\int d\chi K_2=\int d\eta\,K_1=1$ by (B1) and $Z=\operatorname{Pf}$), of the right side $c\,Z_{aC_2\mathcal A'}$ (B1); $\mathcal A'$ invertible, so $Z_{aC_2\mathcal A'}=\operatorname{Pf}(aC_2\mathcal A')\ne0$ and $c=\operatorname{Pf}(aC_2\mathcal A')^{-1}$. $\square$

**Proposition C.2 (composed kernel).** For fixed $U$,
$$\mathbf K_j(\chi,\psi):=\int d\chi^{(j-1)}\cdots\int d\chi^{(1)}\,K_j\cdots K_1$$
is independent of the order of the integrations, and
$$\mathbf K_j=\operatorname{Pf}(aC_c\mathcal A_j)^{-1}\exp\big[-\Omega_{aC_c\mathcal A_j}(\chi-\mathcal Q_j\psi)\big],\qquad\mathcal Q_j=Q_j\cdots Q_1,\qquad\mathcal A_j^{-1}=\sum_{i=1}^j\mathcal Q_{j,i}\mathcal Q_{j,i}^T,\quad\mathcal Q_{j,i}=Q_j\cdots Q_{i+1}\ (\mathcal Q_{j,j}=1),$$
$$\tfrac1j\le\mathcal A_j\le1,\qquad\int d\chi\,\mathbf K_j=1,\qquad J(\mathbf K_j)=\mathbf K_j,\qquad\operatorname{Pf}(aC_c\mathcal A_j)=a^{6\lvert\Lambda_{k-1}\rvert}\det(\mathcal A_{j,\rm col})^2\operatorname{Pf}(C_c).$$
*Proof.* Order: (B2). Induction with C.1 ($K_1\to\mathbf K_{i-1}$, $P=\mathcal Q_{i-1}$, $\mathcal A=\mathcal A_{i-1}$; $K_2\to K_i$): $\mathcal A_i^{-1}=1+Q_i\mathcal A_{i-1}^{-1}Q_i^T$, $\mathcal A_1=1$; unrolled, the stated sum. Each term lies in $[0,1]$ ($\lVert Q_i\rVert\le1$) and the term $i=j$ is $1$. Normalization: (B1) and $Z_{aC\mathcal A}=\operatorname{Pf}(aC\mathcal A)$. $J$: R.5(a), R.3(b), R.1(a) at each stage. $\mathcal A_j=\mathcal A_{j,\rm col}\otimes\mathbf 1_4$, $C\mathcal A_j=(\mathcal A_j^{1/2})^TC\mathcal A_j^{1/2}$, (P1). $\square$

**Proposition C.3 (sequential = one-shot).** $\mathcal Z^{(0)}\in\mathcal G^{\rm even}(\psi)$, $\mathcal Z^{(i)}:=\int d\chi^{(i-1)}K_i\,\mathcal Z^{(i-1)}$. Then
$$\mathcal Z^{(j)}=\int d\psi\,\mathbf K_j(\chi,\psi)\,\mathcal Z^{(0)}(\psi),\qquad\int d\chi\,\mathcal Z^{(j)}=\int d\psi\,\mathcal Z^{(0)},\qquad\mathcal Z_{k-1}(V,\chi)=\int dU\,K^{\rm g}(U,V)\,\mathcal Z^{(j)}(U,\chi).$$
*Proof.* Induction: $\mathcal Z^{(i)}=\int d\chi^{(i-1)}K_i\int d\psi\,\mathbf K_{i-1}\mathcal Z^{(0)}=\int d\psi\big[\int d\chi^{(i-1)}K_i\mathbf K_{i-1}\big]\mathcal Z^{(0)}$ (B2, B3; all factors even). Second identity: $\int d\chi\,\mathbf K_j=1$, (B2), (B3). $\square$

**Proposition C.4 (body after each sub-step).** Fix $U$; $\mathcal Z^{(0)}=\mathcal Z_k(U,\cdot)\in\mathcal J$, $\rho^{(0)}=\flat\mathcal Z^{(0)}>0$. For $i=1,\dots,j$, if $\rho^{(i-1)}>0$, write $\mathcal Z^{(i-1)}=\rho^{(i-1)}e^{-\Omega_{CD^{(i-1)}}-W^{(i-1)}}$ (canonical split R.5(e)), $M^{(i)}:=D^{(i-1)}+aQ_i^TQ_i$, and assume
$$(\Gamma_i)\ \ \operatorname{Re}M^{(i)}\ge\gamma_i>0,\qquad(S_i)\ \ \lvert W^{(i-1)}\rvert_{\gamma_i^{-1/2}}\le w_i<\log2\quad(\text{or }(S_i')\text{ of S.7}).$$
Then $(R_i)$ holds, and
$$\rho^{(i)}=\rho^{(i-1)}f^{(i)},\qquad f^{(i)}=a^{-6\lvert\Lambda^{(i)}\rvert}\big(\det M^{(i)}\big)^{1/2}\langle e^{-W^{(i-1)}}\rangle_{M^{(i)}}\in\Big[a^{-6\lvert\Lambda^{(i)}\rvert}\gamma_i^{6\lvert\Lambda^{(i-1)}\rvert}(2-e^{w_i}),\ a^{-6\lvert\Lambda^{(i)}\rvert}\lVert M^{(i)}\rVert^{6\lvert\Lambda^{(i-1)}\rvert}e^{w_i}\Big],$$
so $\rho^{(i)}>0$ for $i=1,\dots,j$ and $\flat\int d\psi\,\mathbf K_j\mathcal Z_k=\rho_k\prod_{i=1}^jf^{(i)}$.

*Proof.* $\int d\chi^{(i-1)}K_i(0,\chi^{(i-1)})\mathcal Z^{(i-1)}$ with $(Q_i\chi^{(i-1)})^TC^{(i)}(Q_i\chi^{(i-1)})=\chi^{(i-1)T}C^{(i-1)}Q_i^TQ_i\chi^{(i-1)}$ equals $\rho^{(i-1)}Z_{CM^{(i)}}\langle e^{-W^{(i-1)}}\rangle_{M^{(i)}}/\operatorname{Pf}(aC^{(i)})$; $\flat$ in $\chi^{(i)}$ commutes with $\int d\chi^{(i-1)}$. $Z_{CM}=\operatorname{Pf}(CM)$; S.9; $\operatorname{Pf}(C^{(i-1)})/\operatorname{Pf}(aC^{(i)})=a^{-6\lvert\Lambda^{(i)}\rvert}(-1)^{\lvert\Lambda^{(i-1)}\rvert-\lvert\Lambda^{(i)}\rvert}=a^{-6\lvert\Lambda^{(i)}\rvert}$ (R.4, $80\lvert\Lambda^{(i)}\rvert$ even); $(R_i)$ from R.6; S.7 or S.7′. Last identity: C.3. $\square$

**One-shot alternative.** With $\mathbf M_k:=D_k+a\mathcal Q_j^T\mathcal A_j\mathcal Q_j$ (real spin-trivial addition, so $\overline{\mathbf M_k}=B\mathbf M_kB^{-1}$), under $\operatorname{Re}\mathbf M_k\ge\gamma$ and $\lvert W_k\rvert_{\gamma^{-1/2}}\le w<\log2$:
$$\rho_k^{-1}\flat\!\int d\psi\,\mathbf K_j\mathcal Z_k=\mathbf f_k=\frac{\operatorname{Pf}(C\mathbf M_k)}{\operatorname{Pf}(aC_c\mathcal A_j)}\langle e^{-W_k}\rangle_{\mathbf M_k}=a^{-6\lvert\Lambda_{k-1}\rvert}\det(\mathcal A_{j,\rm col})^{-2}(\det\mathbf M_k)^{1/2}\langle e^{-W_k}\rangle_{\mathbf M_k}>0,$$
and for $W_k=0$: $R_k=e^{-\Omega_{CD'_k}}$, $D'_k=a\mathcal A_j-a^2\mathcal A_j\mathcal Q_j\mathbf M_k^{-1}\mathcal Q_j^T\mathcal A_j$. (Same computation as C.4 with $aC_c\to aC_c\mathcal A_j$, $Q\to\mathcal Q_j$; the $W=0$ formula by S.1 with $\xi=a\mathcal Q_j^TC\mathcal A_j\chi$.) When both versions apply, $\mathbf f_k=\prod_if^{(i)}$ (C.3).

**Lemma C.5 (accretive Schur complement).** $\mathcal N=\begin{pmatrix}N_{11}&N_{12}\\N_{21}&N_{22}\end{pmatrix}$, $H=\tfrac12(\mathcal N+\mathcal N^\dagger)$ with $H_{11}>0$. Then $N_{11}$ is invertible and
$$\operatorname{Re}\big(N_{22}-N_{21}N_{11}^{-1}N_{12}\big)\ge H_{22}-H_{21}H_{11}^{-1}H_{12}.$$
*Proof.* $\operatorname{Re}N_{11}=H_{11}>0$ gives invertibility (as in S.4). $\Sigma:=N_{22}-N_{21}N_{11}^{-1}N_{12}$; for $\chi$ put $\phi=-N_{11}^{-1}N_{12}\chi$; $\mathcal N(\phi,\chi)=(0,\Sigma\chi)$, so $\operatorname{Re}\langle\chi,\Sigma\chi\rangle=\langle(\phi,\chi),H(\phi,\chi)\rangle\ge\min_{\phi'}\langle(\phi',\chi),H(\phi',\chi)\rangle=\langle\chi,(H_{22}-H_{21}H_{11}^{-1}H_{12})\chi\rangle$ (completing the square, $H_{21}=H_{12}^\ast$). $\square$

Applied to $\mathcal N=\begin{pmatrix}D+aQ^TQ&-aQ^T\\-aQ&a\end{pmatrix}$ ($Q$ real): Schur complement $D'=a-a^2Q(D+aQ^TQ)^{-1}Q^T$, $H_{11}=\operatorname{Re}M$. Under $(\Gamma)$:
$$\operatorname{Re}D'\ge\mathsf s_a(\operatorname{Re}D):=a-a^2Q(\operatorname{Re}D+aQ^TQ)^{-1}Q^T,\qquad\langle\chi,\mathsf s_a(H)\chi\rangle=\min_\phi\big[\langle\phi,H\phi\rangle+a\lVert\chi-Q\phi\rVert^2\big].$$

**Corollary C.6 (free massive case).** $\lVert Q\rVert\le1$, $\operatorname{Re}D\ge\delta>0$ $\Rightarrow$ $\operatorname{Re}D'\ge\frac{a\delta}{a+\delta}$. Hence for $W_k=0$, $D_k=D_W(m)$, $m>0$: $W^{(i)}=0$ and $\operatorname{Re}D^{(i)}\ge\delta_i:=(m^{-1}+i/a)^{-1}$ for all $i$, so $(\Gamma_{i+1})$ holds with $\gamma_{i+1}=\delta_i$, $(S_{i+1})$ trivially, and C.4 applies to all $j$ sub-steps ($\gamma_1=m+\gamma_{3,a}$ by S.8).

*Proof.* $\operatorname{Re}D\ge\delta\Rightarrow(\operatorname{Re}D+aQ^TQ)^{-1}\le(\delta+aQ^TQ)^{-1}$ ($0<X\le Y\Rightarrow Y^{-1}\le X^{-1}$: $\lVert X^{1/2}Y^{-1/2}\rVert\le1\Rightarrow X^{1/2}Y^{-1}X^{1/2}\le1$). $Q(\delta+aQ^TQ)^{-1}Q^T=(\delta+aQQ^T)^{-1}QQ^T$, so $\mathsf s_a(\operatorname{Re}D)\ge a\delta(\delta+aQQ^T)^{-1}\ge\frac{a\delta}{a+\delta}$ ($QQ^T\le1$). C.5. $W=0$ is preserved: S.1 (as in N15 (Q5b)) gives $\int d\psi\,K(\chi,\psi)e^{-\Omega_{CD}}=\mathrm{const}\cdot e^{-\Omega_{CD'}}$. $\operatorname{Re}D_W(m)\ge m$: Appendix A (A.1). $\square$

For $m\le0$ C.6 gives nothing; NUM (S2), $U=\mathbf 1$, periodic, $m<0$: $\lambda_{\min}\operatorname{Re}D'=am/(a+m)<0$ ($-0.01000$ at $(m,a)=(-0.005,0.01)$; $-0.01010$ at $(-0.01,1)$), so $(\Gamma_2)$ must come from $aQ_2^TQ_2$ (OPEN-2).

NUM (S2), C.5 and C.6 on the 13 rows of §2: $\lambda_{\min}(\operatorname{Re}D'-\mathsf s_a(\operatorname{Re}D))\ge-1.1\times10^{-15}$ (equality to $10^{-15}$ at $U=\mathbf 1$; between $3.1\times10^{-6}$ and $0.22$ otherwise); for $m>0$: $\lambda_{\min}\operatorname{Re}D'\ge\frac{am}{a+m}$, with equality at $U=\mathbf 1$ ($0.047619$, $0.166667$).

## 4. (W1.P) Proposition P with $(R)$, $(S)$ discharged

Standing assumptions. (K) $K^{\rm g}\ge0$ Borel, $\int K^{\rm g}(U,V)\,dV=1$ for all $U$ (R, from `S/YM/RG/Block.lean:158-163`), $\bar K(V):=\int K^{\rm g}(U,V)\,dU\in(0,\infty)$ for all $V$ and $\sup_V\bar K(V)<\infty$ (not checked here: OPEN-3). (M) The coefficients of $\mathcal Z_k(U,\cdot)$ are bounded Borel functions of $U$. (J) $\mathcal Z_k(U,\cdot)\in\mathcal J$ and $\rho_k(U)>0$ for all $U$ (true at $k=N$: R.6, $\rho_N=e^{-\beta S_W}$).

**Proposition P′.** Let $a,\gamma>0$, $0\le w<\log2$, and for all $U$ (canonical split R.5(e)):
$$(\Gamma)\ \ \operatorname{Re}\big(D_k(U)+aQ(U)^TQ(U)\big)\ge\gamma,\qquad(\mathrm W)\ \ \lvert W_k(U)\rvert_{\gamma^{-1/2}}\le w\quad\big(\text{sufficient: }\lvert\Lambda_k\rvert\,\lVert W_k(U)\rVert_{\gamma^{-1/2},\alpha}\le w\big).$$
Then:
1. $(R)$ holds (R.6) and $(S)$ holds: $\lvert\langle e^{-W_k}\rangle_{M_k}-1\rvert\le e^w-1<1$ (S.7).
2. $f_k(U)=a^{-6\lvert\Lambda_{k-1}\rvert}\big(\det M_k(U)\big)^{1/2}\langle e^{-W_k}\rangle_{M_k(U)}$, $\det M_k>0$, and
$$0<a^{-6\lvert\Lambda_{k-1}\rvert}\gamma^{6\lvert\Lambda_k\rvert}(2-e^{w})\le f_k(U)\le a^{-6\lvert\Lambda_{k-1}\rvert}\lVert M_k(U)\rVert^{6\lvert\Lambda_k\rvert}e^{w}.$$
3. $\rho_{k-1}(V)=\int dU\,K^{\rm g}(U,V)\rho_k(U)f_k(U)>0$ for every $V$; $\int dV\int d\chi\,\mathcal Z_{k-1}=\int dU\int d\psi\,\mathcal Z_k$.
4. $\mathcal Z_{k-1}(V,\cdot)\in\mathcal J$; $\mathcal Z_{k-1}=\rho_{k-1}E_{k-1}$, $E_{k-1}=\int\nu_V(dU)R_k(U,\cdot)$, $\nu_V$ a probability measure, $\flat E_{k-1}=\flat R_k=1$, $R_k,E_{k-1},\Phi_{k-1}=-\log E_{k-1}\in\mathcal J$; the quadratic part $\Omega_{CD_{k-1}}$ of $\Phi_{k-1}$ has $\overline{D_{k-1}}=BD_{k-1}B^{-1}$; (M), (J) hold at level $k-1$.
5. $(\Gamma)$, $(\mathrm W)$ may be replaced by $(\Gamma)$, $(S')$; then 1–4 hold except the bounds involving $w$, and $f_k>0$ (S.7′).
6. $b_k=3^j$: either (i) one-shot with $\mathbf K_j$: 1, 3, 4 with $M_k\to\mathbf M_k=D_k+a\mathcal Q_j^T\mathcal A_j\mathcal Q_j$, and in place of 2: $f_k=\mathbf f_k=a^{-6\lvert\Lambda_{k-1}\rvert}\det(\mathcal A_{j,\rm col})^{-2}(\det\mathbf M_k)^{1/2}\langle e^{-W_k}\rangle_{\mathbf M_k}$, $1\le\det(\mathcal A_{j,\rm col})^{-2}\le j^{6\lvert\Lambda_{k-1}\rvert}$, $a^{-6\lvert\Lambda_{k-1}\rvert}\gamma^{6\lvert\Lambda_k\rvert}(2-e^w)\le\mathbf f_k\le(j/a)^{6\lvert\Lambda_{k-1}\rvert}\lVert\mathbf M_k\rVert^{6\lvert\Lambda_k\rvert}e^w$ (§3); or (ii) $j$ sub-steps under $(\Gamma_i)$, $(S_i)$, $i=1..j$ (C.4): $f_k=\prod_if^{(i)}$, the body is positive after each sub-step, and the last sub-step carries $K^{\rm g}$.
7. Level $N$: $W_N=0$, $D_N=D_W(m)$; for $m>-\gamma_{3,a}$, $(\Gamma)$ holds for the first ratio-3 sub-step with $\gamma=m+\gamma_{3,a}$ (S.8), $(\mathrm W)$ with $w=0$, $f^{(1)}=a^{-6\lvert\Lambda^{(1)}\rvert}\det(D_W(m)+aQ_1^TQ_1)^{1/2}$; for $m>0$ all $j$ sub-steps (C.6).

*Proof.* 1: R.6, S.7. 2: R proof of P ($\int d\psi\,K^{\rm f}(0,\psi)\mathcal Z_k=\rho_kZ_{CM_k}\langle e^{-W_k}\rangle/\operatorname{Pf}(aC_c)$), $Z=\operatorname{Pf}$, S.9, $\operatorname{Pf}(C_f)/\operatorname{Pf}(aC_c)=a^{-6\lvert\Lambda_{k-1}\rvert}$ (C.4 proof), S.7. 3: $U\mapsto\rho_kf_k=\flat\int d\psi\,K^{\rm f}(0,\psi;U)\mathcal Z_k$ is a finite combination of coefficients of $\mathcal Z_k$ with coefficients continuous in $U$, hence bounded Borel and $>0$; $\bar K(V)>0$ means $K^{\rm g}(\cdot,V)$ is not a.e. zero; Fubini–Tonelli with (K). 4: R.5(b)–(e); $\nu_V$ as in R; boundedness of the coefficients of $\mathcal Z_{k-1}$ by $\sup\bar K\cdot\sup_U\lvert\cdot\rvert$. 5: S.7′. 6: §3. 7: S.8, C.6. $\square$

## 5. Comparison with JDN and DLN

| item | JDN / DLN | here |
|---|---|---|
| Gram inequality | JDN §1: Pfaffian of $2r$ selected rows $\le M^r\prod$ (row Hilbert norms), from the determinant Gram inequality | S.3–S.4: same inequality, proved via $\lvert\operatorname{Pf}\rvert^2=\lvert\det\rvert$ and Gram–Schmidt; covariance norm $\lVert S\rVert=\lVert M^{-1}\rVert$, $\Gamma=\lVert M^{-1}\rVert^{1/2}$ |
| norm | JDN (1)–(3): exterior norm with $\ell^2$ row sizes, infimum over wedge decompositions; $\lVert\mathbb EF\rVert\le\lVert F\rVert_{\sqrt M}$ | $\lvert\cdot\rvert_h$: monomial $\ell^1$ norm, dominates the JDN norm (one decomposition among all); S.5 is implied by JDN (3) at $T=0$ and is proved here independently |
| extensivity | JDN (10), §4: explicit $e^{cV}$ envelope; local polymer theorem only on a small-activity domain | N.1(iv), S.6: rooted norm enters with the factor $\lvert\Lambda\rvert$; volume-uniform $(S')$ OPEN-1 |
| block map | JDN §2: forest average, $QQ^\dagger=1$, contact reference Gaussian $C^{-1}/2$ | N15 path average, $QQ^T\ne1$ off flat fields; only $Q$ real, spin-trivial, $\lVert Q\rVert\le1$ used |
| positivity of the lifted Pfaffian | DLN §1: $\gamma_5$-hermiticity, conjugate pairing of eigenvalues, homotopy to $1$, $\operatorname{Pf}(CL)/\operatorname{Pf}C=\exp[\tfrac12\operatorname{Tr}\operatorname{Log}L]>0$ | S.9 with $B$-reality; equivalent hypotheses by R.0(c); same value $(\det M)^{1/2}$ (principal branch, spectrum in $\operatorname{Re}\lambda\ge\gamma$) |
| reality class | not formulated as a Grassmann automorphism | $\mathcal J$, preserved by integration, averaging, $\log$, $\exp$ (R.5); covers non-Gaussian $W_k$ |

## 6. Replay

Command: `python3 -I -B verify_body_soul.py` (numpy 2.2.6, Python 3.13.2, seed 20261125). Runtime 37.6–39.9 s (three runs). 274 assertions, all passed; repeated runs give identical JSON apart from the runtime field. Grassmann algebra: dense complex arrays over bitmasks, $n\le16$; products by sign tables $\psi_I\psi_J=\epsilon(I,J)\psi_{I\cup J}$; $\exp$ of even nilpotent elements by the finite series; Berezin integral = left coefficient of the ordered top monomial; $J$ from the signed permutation $B_\Lambda$. Pfaffians: pivoted Parlett–Reid. Sections R1–R4, S1–S3 are quoted in §§1–3. Remaining sections:

**P1: exact step, toy pair.** Colour reduced to 1 (all statements of §§1–3 use only: $B$, $C$ on spin; real colour transports; $Q$ real spin-trivial; the generator count per site, here 4, enters only through $Z_A=(-1)^{n/2}\operatorname{Pf}A$ and $\operatorname{Pf}(C_{\rm site})^{\lvert\Lambda_f\rvert-\lvert\Lambda_c\rvert}$, and $n/2$ is even and $\lvert\Lambda_f\rvert-\lvert\Lambda_c\rvert=2$ here). Fine: torus $(3,1,1,1)$, $O(1)$ links, antiperiodic time, 12 generators; coarse: one site, 4 generators; $Q=3^{-1/2}(1,\Pi_{+1},\Pi_{-1})\otimes\mathbf 1_4$ (centred block along time, $QQ^T=1$); $a=1$; $W\in\mathcal J$ random local quartic with $\lvert W\rvert_\Gamma=0.3$; $\rho$ random positive.

| sample | $m$ | $\lambda_{\min}\operatorname{Re}M$ | $\Gamma$ | $\langle e^{-W}\rangle_M$ | $\frac{\operatorname{Pf}(C_fM)}{\operatorname{Pf}C_f}$ | $f$ | $\frac{\operatorname{Pf}C_f}{\operatorname{Pf}(aC_c)}$ |
|---|---|---|---|---|---|---|---|
| 0 | 0.1 | 5.241 | 0.4361 | 0.99192 | $4.984\times10^4$ | $4.944\times10^4$ | 1 |
| 1 | 0.05 | 0.550 | 1.067 | 0.99462 | 10.737 | 10.680 | 1 |
| 2 | −0.05 | 0.950 | 1.026 | 1.00344 | 7.3434 | 7.3687 | 1 |
| 3 | 0 | 1.000 | 1.000 | 1.00714 | 9.0000 | 9.0643 | 1 |

Maxima over the 4 samples: $\int d\chi\,K^{\rm f}-1$: $0$; $\int d\chi\,Y-\int d\psi\,\mathcal Z$ (relative): $1.7\times10^{-14}$; $\flat Y-\rho f$ (relative): $3.1\times10^{-35}$; $\lvert\operatorname{Im}f\rvert/\lvert f\rvert\le1.7\times10^{-19}$; $J_cY-Y$ (relative): $6.3\times10^{-17}$; $J_c\log E-\log E$: $6.2\times10^{-17}$; $\overline{D_1}-BD_1B^{-1}$ (output quadratic part): $6.2\times10^{-17}$; $W=0$: $Y/\flat Y-e^{-\Omega_{CD'}}$, $D'=a-a^2QM^{-1}Q^T$: $1.7\times10^{-16}$; $e^{\log E}-E$: $1.1\times10^{-35}$. Average over the 4 samples with weights $(0.285,0.294,0.286,0.135)$: body $5117.8$, $\lvert\operatorname{Im}\rvert=1.4\times10^{-16}$, $J_cZ'-Z'$ (relative) $2.6\times10^{-19}$, body $-\sum p\rho f$ (relative) $2.8\times10^{-20}$; $\nu=(0.99965,1.8\times10^{-4},8.6\times10^{-5},8.4\times10^{-5})$.

**C1: composition.** (i) $\chi$ (4) $+\eta$ (4) $+\psi$ (8 = fine torus $(2,1,1,1)$), $Q_1=2^{-1/2}(1,-1)\otimes\mathbf 1_4$, $Q_2=-0.9\cdot\mathbf 1_4$, $\mathcal A_2=(1+0.81)^{-1}=0.55249$: $\int d\eta\,K_2K_1-\mathbf K_2$ (relative) $1.4\times10^{-16}$; $\int d\chi\,\mathbf K_2-1$: $3.0\times10^{-17}$. (ii) The 4 samples of P1 followed by a second sub-step $\eta\to\chi$ with $Q_2=-0.9\cdot\mathbf 1_4$:

| sample | $f^{(1)}$ | $\lambda_{\min}\operatorname{Re}M^{(2)}$ | $f^{(2)}$ | $\rho^{(2)}$ | $\lambda_{\min}\operatorname{Re}\mathbf M$ | $\mathbf f$ |
|---|---|---|---|---|---|---|
| 0 | $4.944\times10^4$ | 1.632 | 2.6627 | $4.773\times10^4$ | 4.798 | $1.316\times10^5$ |
| 1 | 10.680 | 1.469 | 2.1577 | 6.5867 | 0.550 | 23.043 |
| 2 | 7.3687 | 0.757 | 0.57254 | 0.88460 | 0.398 | 4.2189 |
| 3 | 9.0643 | 0.814 | 0.66919 | 2.1216 | 0.448 | 6.0657 |

Maxima: $\rho^{(2)}-\rho^{(1)}f^{(2)}$ (relative) $1.1\times10^{-34}$; sequential $-$ one-shot (relative) $6.1\times10^{-16}$; $\rho^{(2)}-\rho\,\mathbf f$ (relative) $6.1\times10^{-16}$; $f^{(1)}f^{(2)}-\mathbf f$ (relative) $6.6\times10^{-16}$; $W=0$ one-shot $Y/\flat Y-e^{-\Omega_{CD'}}$, $D'=a\mathcal A-a^2\mathcal A\mathcal Q\mathbf M^{-1}\mathcal Q^T\mathcal A$: $3.3\times10^{-16}$; $J_cY^{(2)}-Y^{(2)}$ (relative) $4.7\times10^{-17}$; $\lvert\operatorname{Im}f^{(2)}\rvert/\lvert f^{(2)}\rvert\le3.1\times10^{-19}$.

## 7. Status

| id | statement | status |
|---|---|---|
| R.0 | spin identities; $CD_W$ antisymmetric, $B$-real, $\gamma_5$-hermitian for every compact $U$, seam, real $m$; $B$-reality $\iff\gamma_5$-hermiticity for $C$-antisymmetric operators | proved |
| R.1 | $J=\mathfrak c\sigma_B$ antilinear automorphism, degree-preserving, $J^2=P$; no involutive variant exists; the order-reversing variant is an anti-automorphism flipping bilinears | proved |
| R.2 | W1.R (i): $J(\Omega_{CM})=\Omega_{CM}\iff\overline M=BMB^{-1}$; holds for $D_W(m;U)$ and $Q^TQ$ | proved |
| R.3–R.4 | W1.R (ii): $\int d\psi\,J(F)=\overline{\int d\psi\,F}$; Gaussian integrals of $J$-invariant even elements are real; $\langle F\rangle_M\in\mathbb R$ | proved |
| R.5–R.6 | W1.R (iii): $\mathcal J$ preserved by $\int d\psi\,K^{\rm f}$, real averaging in $U$, inverse, $\log$, $\exp$; $(R)$ at every level and sub-step | proved |
| S.2 | Wick–Pfaffian formula | proved |
| S.3–S.4 | Gram–Hadamard for $\det$ and $\operatorname{Pf}$; $\lvert\langle\psi_{i_1}\cdots\psi_{i_p}\rangle_M\rvert\le\lVert M^{-1}\rVert^{p/2}\le\gamma^{-p/2}$ | proved |
| S.5 | $\lvert\langle e^{-W}\rangle_M-1\rvert\le e^{\lvert W\rvert_h}-1$, $h\ge\lVert M^{-1}\rVert^{1/2}$, global norm | proved-with-changed-statement (rooted-norm version false, S.6; rooted norm enters as $\lvert\Lambda\rvert\lVert W\rVert_{h,\alpha}$) |
| S.7, S.7′ | $(S)$ and $(S')$ from $\lvert W\rvert_{\gamma^{-1/2}}<\log2$; $(S')$ suffices for positivity | proved |
| S.8 | $\Gamma(D_W(m)+aQ^TQ)\le(m+\min(a,1/54))^{-1/2}$, $L=3$ | proved (N15 (Q3), (Q4) re-derived, App. A) |
| S.9 | $\operatorname{Pf}(CM)/\operatorname{Pf}C=(\det M)^{1/2}>0$ with explicit bounds | proved |
| C.1–C.3 | composed kernel: explicit Gaussian form ($\mathcal Q_j$, $\mathcal A_j$), normalized, $J$-invariant; sequential = one-shot | proved |
| C.4 | body positive after each sub-step | proved-with-changed-statement, conditional: needs $(\Gamma_i)$ and $(S_i)$ (or $(S_i')$) for each intermediate operator; $(\Gamma_i)$ alone suffices only when $W^{(i-1)}=0$ |
| C.5–C.6 | accretive Schur complement; $(\Gamma_i)$ for all sub-steps in the free massive case $W=0$, $m>0$ | proved |
| P′ | Proposition P with $(R)$ discharged and $(S)$ replaced by $(\mathrm W)$ (or $(S')$) | conditional on $(\Gamma)$, $(\mathrm W)$ or $(S')$, (K) |
| OPEN-1 | volume-uniform $(S')$ | open |
| OPEN-2 | $(\Gamma)$ at levels $k<N$ and at sub-steps $i\ge2$ for $m\le0$ or $W\ne0$ | open |
| OPEN-3 | (K) for the October kernel beyond $K^{\rm g}\ge0$, $\int dV=1$ | open |

Not proved here:
1. OPEN-1. A volume-uniform form of $(S)$: by S.6, $\lvert W_k\rvert_h<\log2$ is a condition of size $\lvert\Lambda_k\rvert\lVert W_k\rVert_{h,\alpha}$. Proposition P needs $\langle e^{-W_k}\rangle_{M_k}>0$; a sufficient condition is $(S')$, $\langle e^{-tW_k}\rangle_{M_k}\ne0$ for $t\in[0,1]$ (e.g. from a convergent polymer expansion of $\log\langle e^{-tW_k}\rangle$; W5). $(S')$ is not necessary: colour 1, $V=2$, $M=\mathbf 1$, $W=-2\sum_x\psi_{x,1234}\in\mathcal J$ gives $\langle e^{-tW}\rangle=(1-2t)^2$, zero at $t=\tfrac12$, value 1 at $t=1$ (review m2).
2. OPEN-2. $(\Gamma)$ along the trajectory: at $k<N$, at sub-steps $i\ge2$, and for the one-shot operator $\mathbf M_k$, when $m\le0$ or $W\ne0$. Weakest extra hypothesis: $(\Gamma_i)$ itself; for the Gaussian part, by C.5 it suffices that $\min_\phi[\langle\phi,H\phi\rangle+a\lVert\chi-Q_i\phi\rVert^2]+a\lVert Q_{i+1}\chi\rVert^2\ge(\gamma+\epsilon)\lVert\chi\rVert^2$ with $\epsilon$ a bound on the $W$-induced quadratic part (W2, W4, W5).
3. OPEN-3. For the October kernel: $\int K^{\rm g}(U,V)\,dU\in(0,\infty)$ for every $V$ and $\sup_V\int K^{\rm g}(U,V)\,dU<\infty$.
4. Choice of the intermediate link fields $W^{(i)}$ and covariance of $\mathcal Q_j$, $\mathcal A_j$ (W2).
5. Representation of $\log f_k$ in the October `Rep` (W3); the soul step $\Phi_{k-1}$ beyond $J$-invariance (W5); sign of the level-0 integral (W7).
6. No statement of N15 other than those listed in the pointers is used or checked. No milestone status is asserted.

## Appendix A. N15 (Q3), (Q4), re-derived

$W$ an $O(3)$ link field on $\Lambda$ (sides $N_\mu=n_\mu L$, $L=2h+1\ge3$), $(T_\mu\psi)(x)=W_{x,\mu}\psi(x+e_\mu)$, $D_W(m)$ as in N15 §1.3, $Q$ as in N15 §1.4.

**A.1.** $\tfrac12(D_W+D_W^\dagger)=m+\tfrac12\sum_\mu(T_\mu-1)^\dagger(T_\mu-1)$. *Proof.* $D_W^\dagger=m+4-\tfrac12\sum[(1-\gamma_\mu)T_\mu^\dagger+(1+\gamma_\mu)T_\mu]$; sum: $m+4-\tfrac12\sum(T_\mu+T_\mu^\dagger)$; $T_\mu$ unitary: $(T_\mu-1)^\dagger(T_\mu-1)=2-T_\mu-T_\mu^\dagger$. $\square$

**A.2 (Q3).** $\lVert\psi\rVert^2\le\lVert Q\psi\rVert^2+B_L\sum_\mu\lVert(T_\mu-1)\psi\rVert^2$, $B_L=L^3(L^2-1)/8$.

*Proof.* Fix $X$, $c=LX$. For $x=c+r\in B(X)$ and $\wp\in\mathcal P(X,x)$ (the $M(r)$ shortest paths, all inside $B(X)$, N15 §1.4) put $v_{x,\wp}=W(\wp)\psi(x)$ with weight $1/M(r)$: total weight $L^4$, weighted mean $\bar v=L^{-4}\sum_x\Pi(X\leftarrow x)\psi(x)=L^{-2}(Q\psi)(X)$, $\lVert v_{x,\wp}\rVert=\lVert\psi(x)\rVert$. Then
$$\sum_{x\in B(X)}\lVert\psi(x)\rVert^2=\sum w\lVert v-\bar v\rVert^2+L^4\lVert\bar v\rVert^2\le\sum_x\frac1{M(r)}\sum_\wp\lVert v_{x,\wp}-\psi(c)\rVert^2+\lVert(Q\psi)(X)\rVert^2 .$$
For $\wp=(z_0=c,\dots,z_k=x)$, $k=\lvert r\rvert_1$: $v_{x,\wp}-\psi(c)=\sum_{i<k}W(z_0..z_i)[W_{z_i\to z_{i+1}}\psi(z_{i+1})-\psi(z_i)]$, each bracket of norm $d_\ell$ ($\ell=\lbrace z_i,z_{i+1}\rbrace$, $d_\ell=\lVert((T_\mu-1)\psi)(z)\rVert$ for $\ell=\lbrace z,z+e_\mu\rbrace$, $W$ orthogonal); Cauchy–Schwarz: $\lVert v_{x,\wp}-\psi(c)\rVert^2\le\lvert r\rvert_1\sum_{\ell\in\wp}d_\ell^2$. So the first sum is $\le\sum_\ell\kappa_X(\ell)d_\ell^2$, $\kappa_X(\ell)=\sum_x\lvert r\rvert_1P_x(\ell)$, $P_x(\ell)$ the fraction of paths in $\mathcal P(X,x)$ through $\ell$. Paths in $\mathcal P(r)$ are monotone; $\ell$ can only be step number $\lvert z-c\rvert_1+1$ ($z$ the end of $\ell$ nearer $c$), in direction $\mu$ with sign $o_\ell$; the uniform law on $\mathcal P(r)$ is the uniform arrangement of the step multiset, so each step has direction $\mu$ with probability $\lvert r_\mu\rvert/\lvert r\rvert_1$, and $\lvert r\rvert_1P_x(\ell)\le\lvert r_\mu\rvert\mathbf 1[\operatorname{sgn}r_\mu=o_\ell]$. Hence $\kappa_X(\ell)\le L^3\sum_{s=1}^hs=L^3h(h+1)/2=B_L$. Links with $\kappa_X(\ell)\ne0$ lie in $B(X)$; $\Lambda=\bigsqcup_XB(X)$; $\sum_\ell d_\ell^2=\sum_\mu\lVert(T_\mu-1)\psi\rVert^2$. $\square$

**A.3 (Q4).** $\operatorname{Re}\langle\psi,(D_W(m)+aQ^TQ)\psi\rangle=m\lVert\psi\rVert^2+\tfrac12\sum_\mu\lVert(T_\mu-1)\psi\rVert^2+a\lVert Q\psi\rVert^2\ge m\lVert\psi\rVert^2+\gamma_{L,a}\big[\lVert Q\psi\rVert^2+B_L\sum_\mu\lVert(T_\mu-1)\psi\rVert^2\big]\ge(m+\gamma_{L,a})\lVert\psi\rVert^2$, $\gamma_{L,a}=\min(a,1/(2B_L))$, by A.1, $Q^\dagger=Q^T$, A.2. $\square$

## Review record

Independent AI review (Claude Code subagent distinct from the author): [review/REVIEW.md](review/REVIEW.md), own checks `review/review_checks.py` (98/98), rerun of the author's script (274/274). No main statement false; no fatal objection, no gap. Six minor objections, all applied above: m1 normalization of $\mathbf f_k$ in P′ item 6(i); m2 OPEN-1 wording ($(S')$ sufficient, not necessary); m3 "$F$ even" in R.4 is implied by $J(F)=F$ (kept, redundant); m4 3-colour embedding of S.6; m5 scope of R.6 under later truncations; m6 pointers line. The reviewer also gives C.5 as an exact identity: $\operatorname{Re}D'-\big(a-a^2Q(\operatorname{Re}D+aQ^TQ)^{-1}Q^T\big)=a^2Q\,(M^{-1}-(\operatorname{Re}M)^{-1})^\dagger(\operatorname{Re}M)(M^{-1}-(\operatorname{Re}M)^{-1})\,Q^T\ge0$.
