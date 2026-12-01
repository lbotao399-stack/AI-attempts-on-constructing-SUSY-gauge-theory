# Route W-Oct: the October ultraviolet induction with a retained Majorana field

Task `october-recovery`, Issue #85, route Wilson–Majorana. Operator lbotao399-stack; route analysis by Claude Code (Anthropic). Inputs: digests 01–13 of this directory (October source `yang-mills-group/YM@b379615`, read only), notes 14–16, the canonical Wilson packets on `codex/n1-milestone-map-20261124` at `8316bf4`, the audits of Issues #110 (PR #111) and #112. No milestone change is requested; Proposition P below is proved here at its stated scope, everything else is a target.

Pointers: `S/…` October submission (`submissions/openai-20261028/submission/`); `D0n` digest $n$ of this directory; `N14`–`N16` notes 14–16.

## 0. Decision

| item | choice |
|---|---|
| regulator | unchanged: compact $SU(2)$ Wilson action, one adjoint Wilson–Majorana field $\tfrac12\lambda^TCD_W(m)\lambda$, thermal boundary conditions |
| lattice family | October family $\ell_{N,p}=L_p\,D_N$, $D_N=\prod_{k<N}b_k$, with $b_k=3^{j_k}$, $j_k\ge1$ nondecreasing (odd, $\ge3$; compatible with $3\mid\ell$) |
| gauge blocking | October kernel $K^{\rm g}_\beta(U,V)\ge0$, $\int K^{\rm g}_\beta(U,V)\,dV=1$ (`S/YM/RG/Block.lean:158-163`), one October step of ratio $b_k$ |
| fermion blocking | covariant centred map $Q$ of ratio 3 (N15), $j_k$ sub-steps at fixed fine gauge field per October step; coarse fermions retained as Grassmann variables at every level |
| relevant/marginal coordinates | $(v,\beta)$ of the October `Rep` for the body; mass $\mu$ and normalization $z$ for the soul |
| bare parameters | $(\beta_{N,p},m_{N,p})$ by two-parameter shooting (N14), conditions $\beta(0)=\bar\beta$, $\mu(0)=0$ |

Reasons. (i) The October law is the gauge part of the Wilson–Majorana law and its induction is complete (D02–D05). (ii) Proposition P: with retained Grassmann variables, every positivity use of the October step (D02 §9, D05 §9, N16 R5: U1–U5) concerns the body, which stays positive under a fermion gap; the sign of the Pfaffian enters only through the level-0 Berezin integral. (iii) B08, B09, C14–C18 (11 points) are consequences of one theorem (Theorem T, §2).

Not chosen. Native routes (scores 25, 26): no overlap with the October law. Exactly chiral fermions: a fourth regulator (map revision); overlap locality holds only on admissible fields. Integrating the full Pfaffian into a signed gauge density (PR #111 `work_packet.md`, "signed coefficient push"): requires `Income.pos` for a sign-indefinite density, which Proposition P avoids.

## 1. Proposition P (exact step; positivity of the body)

Level $k$: gauge field $U$ on $\Lambda_k$, Grassmann generators $\psi=(\psi_x^{\alpha a})$, $\alpha\le4$, $a\le3$. $\mathcal G(\psi)$ the Grassmann algebra, $\flat:\mathcal G\to\mathbb C$ the body (all generators $\to0$), an algebra homomorphism. Effective density $\mathcal Z_k(U,\psi)\in\mathcal G^{\rm even}(\psi)$, $\mathcal Z_N(U,\psi)=e^{-\beta S_W(U)}e^{-\frac12\psi^TCD_W(m;U)\psi}$.

Fermion kernel ($a>0$, $Q=Q(U)$ real, spin-trivial, N15 §1):
$$K^{\rm f}(\chi,\psi;U)=\operatorname{Pf}(aC_{k-1})^{-1}\exp\!\big[-\tfrac a2(\chi-Q\psi)^TC(\chi-Q\psi)\big],\qquad\int d\chi\,K^{\rm f}(\chi,\psi;U)=1 .$$
Step:
$$\mathcal Z_{k-1}(V,\chi)=\int dU\,K^{\rm g}(U,V)\int d\psi\,K^{\rm f}(\chi,\psi;U)\,\mathcal Z_k(U,\psi),\qquad \int dV\!\int d\chi\,\mathcal Z_{k-1}=\int dU\!\int d\psi\,\mathcal Z_k .$$

Write $\mathcal Z_k=\rho_k(U)\,e^{-\frac12\psi^TCD_k(U)\psi-W_k(U,\psi)}$, $\rho_k=\flat\mathcal Z_k$, $\flat W_k=0$, $M_k:=D_k+aQ^TQ$, $\langle F\rangle_{M}:=\operatorname{Pf}(CM)^{-1}\int d\psi\,e^{-\frac12\psi^TCM\psi}F$.

Hypotheses at level $k$, for all $U$:
- $(\Gamma)$ $\operatorname{Re}M_k(U)\ge\gamma>0$;
- $(R)$ $\overline{M_k}=BM_kB^{-1}$ with $B$ of N15 Lemma 1.2(c), and $\langle e^{-W_k}\rangle_{M_k}\in\mathbb R$;
- $(S)$ $|\langle e^{-W_k}\rangle_{M_k}-1|<1$.

**Proposition P.** Under $(\Gamma)$, $(R)$, $(S)$:
$$\rho_{k-1}(V)=\int dU\,K^{\rm g}(U,V)\,\rho_k(U)\,f_k(U)>0,\qquad f_k:=\frac{\operatorname{Pf}(CM_k)}{\operatorname{Pf}(aC_{k-1})}\,\langle e^{-W_k}\rangle_{M_k}>0,$$
$$\mathcal Z_{k-1}=\rho_{k-1}\,E_{k-1},\qquad E_{k-1}(V,\chi)=\int\nu_V(dU)\,R_k(U,\chi),\qquad \flat E_{k-1}=1,$$
$$\nu_V(dU)=\frac{K^{\rm g}(U,V)\rho_k(U)f_k(U)\,dU}{\rho_{k-1}(V)}\ \text{(probability)},\qquad R_k(U,\chi)=\frac{\int d\psi\,K^{\rm f}(\chi,\psi;U)\mathcal Z_k(U,\psi)}{\int d\psi\,K^{\rm f}(0,\psi;U)\mathcal Z_k(U,\psi)},\qquad\flat R_k=1 .$$
For $W_k=0$: $R_k=e^{-\frac12\chi^TCD'_k\chi}$, $D'_k=a-a^2QM_k^{-1}Q^T$.

For $b_k=3^{j}$ the fermion kernel is the composition of $j$ ratio-3 kernels at fixed fine $U$ (block centres are fine sites; $Q$ at each sub-step uses transports of the fine links). Proposition P applies to each sub-step with $K^{\rm g}$ replaced by the identity ($\rho\mapsto\rho f$, $\nu_V=\delta_U$), and to the last one with the October kernel.

*Proof.* $\int d\chi\,K^{\rm f}=1$: shift $\chi\to\chi+Q\psi$ ($Q\psi$ odd), $\int d\chi\,e^{-\frac a2\chi^TC\chi}=\operatorname{Pf}(aC)$. Integral identity: Fubini in $U,V$, $\int dV\,K^{\rm g}=1$, then $\int d\chi\,K^{\rm f}=1$. $\flat$ in $\chi$ commutes with $\int d\psi$ and with $\int dU$, so $\rho_{k-1}(V)=\int dU\,K^{\rm g}\int d\psi\,K^{\rm f}(0,\psi;U)\mathcal Z_k$. $(Q\psi)^TC(Q\psi)=\psi^TC\,Q^TQ\,\psi$ ($Q$ real, spin-trivial), hence $\int d\psi\,K^{\rm f}(0,\psi;U)\mathcal Z_k=\rho_k\operatorname{Pf}(aC_{k-1})^{-1}\int d\psi\,e^{-\frac12\psi^TCM_k\psi-W_k}=\rho_kf_k$. Positivity of $\operatorname{Pf}(CM_k)/\operatorname{Pf}(C)$: $M_t=(1-t)+tM_k$ satisfies $(\Gamma)$ with $\min(1,\gamma)$ and $(R)$; $t\mapsto\operatorname{Pf}(CM_t)/\operatorname{Pf}(C)$ is continuous, real (N15 Lemma 1.2(c), §6(e)), its square is $\det M_t\ne0$, its value at $t=0$ is $1$. $\operatorname{Pf}(C_k)/\operatorname{Pf}(aC_{k-1})=a^{-6|\Lambda_{k-1}|}\operatorname{Pf}(C_{\rm site})^{|\Lambda_k|-|\Lambda_{k-1}|}>0$, since $|\Lambda_k|-|\Lambda_{k-1}|=(3^{4j}-1)|\Lambda_{k-1}|$ is even. $(R)$, $(S)$: $\langle e^{-W_k}\rangle>0$. $K^{\rm g}\ge0$, $\rho_k>0$: $\rho_{k-1}>0$ wherever $\int K^{\rm g}(U,V)dU>0$. The formulas for $E_{k-1}$, $\nu_V$, $R_k$ are the division by $\rho_{k-1}$ and $\rho_kf_k$. $W_k=0$: N15 (Q5). $\square$

Consequences.
1. The body obeys October's step exactly: $\rho_{k-1}=\mathrm{push}_\beta(\rho_kf_k)$ with $\rho_kf_k>0$. The uses U1–U4 of N16 R5 (kernel, push, `eval > 0`, `Income.pos` at the flat configuration and at a probe) hold for the body; U5 (the `exp(real)·gas` representation of $\rho_kf_k$) is W3. The question of PR #111 "establish the two coarse calibration values and the signed/absolute negative-part ratio, or a different direct proof of `Income.pos`" is answered for the body by $(\Gamma)$, $(R)$, $(S)$.
2. $\log f_k(U)=\log\frac{\operatorname{Pf}(CM_k(U))}{\operatorname{Pf}(aC_{k-1})}+\log\langle e^{-W_k}\rangle_{M_k(U)}$ is a real gauge-invariant functional of the fine field; it must be carried by the October `Rep` (W3).
3. $\Phi_{k-1}:=-\log E_{k-1}$ (finite series, $E_{k-1}-1$ nilpotent) is a cumulant expansion under the probability measures $\nu_V$ (W5).
4. Positivity at the next step requires $(\Gamma)$ for $D_{k-1}$, the quadratic part of $\Phi_{k-1}$: a bound $\operatorname{Re}(D_{k-1}+aQ^TQ)\ge\gamma$ on the critical trajectory (W4, W5). For the bare level: $\operatorname{Re}(D_W(m)+aQ^TQ)\ge m+\gamma_{3,a}$, $\gamma_{3,a}=\min(a,1/54)$ (N15 (Q4), unreviewed); one-loop critical mass $m_{\rm crit}=-0.65143\,g^2+O(g^4)$ (PR #64), so $(\Gamma)$ at level $N$ needs $0.65143\,g^2<\gamma_{3,a}$ up to higher orders.
5. The sign of $\operatorname{Pf}(CD_W(m))$ enters only through $Z=\int dV_0\,\rho_0(V_0)\int d\chi_0\,E_0(V_0,\chi_0)$ at level 0 (W7).

## 2. Theorem T (target of 40 → 51)

For fixed period $p$ and every $N$ there are $(\beta_{N,p},m_{N,p})$ and histories $\mathcal Z_{N,p,k}=\rho_{N,p,k}E_{N,p,k}$, $0\le k\le N$, with
- (T1) the step identity of §1 for every $k$, with $(\Gamma)$, $(R)$, $(S)$;
- (T2) $\rho_{N,p,k}$ carried by an October `Rep` satisfying `History.Conv` (`S/YM/RG/History.lean:213-218`) with the calendar of $\hat\beta^{\rm F}_k=\bar\beta+s_{\rm F}\sigma_k$, $s_{\rm F}=\tfrac9{11}s_{\mathfrak g}$ (one-loop value, N16 R3; lattice identification open);
- (T3) $-\log E_{N,p,k}=\tfrac12\chi^TC\,D_{\mu_k,z_k}(V)\chi+\Phi^{\rm irr}_k$, $D_{\mu,z}$ a fixed covariant reference operator (W4), $\|\Phi^{\rm irr}_k\|_{h,k}\le\delta^{\rm F}_k$ with level-only constants;
- (T4) $\beta_{N,p}(0)=\bar\beta$, $\mu_{N,p}(0)=0$, $z_{N,p}(0)=1$;
- (T5) $|\beta_{N,p}(k)-\hat\beta^{\rm F}_k|\le\varepsilon\sigma_k$ eventually, $|\mu_{N,p}(k)|\le\rho_k$, $\rho_k\to0$;
- (T6) $|Z^{(0)}_{N,p}|\ge c_p>0$ uniformly in $N$, and the normalized source functionals of C14 bounded uniformly in $N$.

Gate map (to be confirmed by W8): one step of (T1)–(T3) with all next-input conditions: C15; (T4)–(T5): C16, B08 (the condition $\mu(0)=0$ is the renormalization condition at the fixed physical scale); all $k$ with level-only constants: C17; (T6): C18, C14; one common trajectory for chirality, positivity and sources: B09.

## 3. Work packages

| id | statement | depends | gates | priority |
|---|---|---|---|---|
| W1 | Proposition P in full: proof of $(R)$ for the Grassmann class used, a norm in which $(S)$ follows from smallness of $W_k$ (Gram bound), finite replay of the step identity and of $\rho_{k-1}>0$ on small lattices | N15 | C15, B08 | 1 |
| W2 | covariant ratio-3 fermion block on centred blocks: review of N15; composition over $j$ sub-steps; decay of $M_k^{-1}$ uniform in $j$, $k$ on all compact fields; covariance group under thermal boundary conditions; compatibility with the October kernel's `BlockControl` | N15, D02 | C15 | 1 |
| W3 | $\log f_k$ in the October `Rep`: vacuum part, coupling shift (slope $s_{\rm F}$ on the lattice), regular activities within `allowance` $\hat g^{11/5}$ on the small-field set, large-field bound; review and continuation of N16 | W2, N16, D03, D04 | C15, C16 | 1 |
| W4 | free and covariant fermion renormalization map $D\mapsto D'$ at ratio $3^j$: invariant manifold $\lbrace D_{\mu,z}\rbrace$, contraction of irrelevant bilinears, mass map $\mu\mapsto3^jz\mu+O(\mu^2)$, $\operatorname{Re}(D_{\mu,z}+aQ^TQ)\ge\gamma-c|\mu|$; then slowly varying backgrounds | N15 | C16, B08 | 1 |
| W5 | soul step: $\Phi_{k-1}=-\log\int\nu_V(dU)R_k(U,\chi)$ in a Grassmann norm with October weights; extraction of $(\mu,z)$; closure with level-only constants; decay of $\nu_V$ from the October cluster expansion | W1–W4, D04 | C15, C17 | 2 |
| W6 | two-parameter one-step theorem on every nonempty compact parameter set (N14 §7 item 2) and shooting assembly with N14 Corollary S2; mass gate from W4/W5 | W4, W5, N14 | B08, C16 | 2 |
| W7 | level-0 Berezin integral: $|Z^{(0)}_{N,p}|\ge c_p$ uniformly in $N$ (antiperiodic gap of $D_{0,1}$ plus smallness), normalized source ratios | W5 | C18, C14 | 2 |
| W8 | scope decision on the frozen acceptance of B08, B09, C14–C18 for this route: October family with $b_k=3^{j_k}$, October kernel as blocking device, retained Grassmann representation | — | coordination | 1 |
| L1 | Lean statements over the October library: two-parameter `Curve` on compact sets, Theorem S of N14, the body/soul `Rep` interface | N14, W1 | C16 (interface) | 3 |

Phase 0 (understanding) is covered by Issue #85 (digests 01–13), Issue #112 (complete pure-gauge replay and supplier chain) and Issue #110 (inheritance audit).

## 4. Risks

| # | risk | where it is decided |
|---|---|---|
| K1 | $\gamma_{L,b}$ of N15 decays like $L^{-5}$; uniformity is obtained only through ratio-3 sub-steps | W2 |
| K2 | hyperoctahedral covariance of $Q$ under the antiperiodic seam (N15 Q1: only with a sign $z_\phi$) versus the covariance demanded by `Rep` (N16 S0: the project's forest $Q$ fails it) | W2, W3 |
| K3 | the October source contains no stated decay estimate for $\nu_V$ usable for Grassmann-valued integrands | W5 |
| K4 | the October one-step producer is proved on intervals only (N14 §7 item 1) | W6 |
| K5 | $(\Gamma)$ along the trajectory needs $\rho_k$ below the gap at every level, including $k=N$ | W4, W6 |
| K6 | constants: N16 R2.7 gives entry couplings with $\log\hat\beta\approx2\times10^3$; existence is unaffected | W3 |
| K7 | acceptance texts written for the project's own blocking | W8 |

## 5. After 51

| phase | milestones | points | October template |
|---|---|---:|---|
| II | D01–D12 | 20 | D06 (insertions, fixed-volume limit), D07 (reflection positivity, chessboard, Arzelà–Ascoli), D08 (reconstruction) |
| III | E07–E16 | 14 | D09 (stress tensor, translation Ward identity, trace law) for E14 and the Ward-identity architecture of E11 |
| IV | F01–F10 | 15 | none |

## 6. Working rules for this route

One Issue per work package; claim by assignment and comment; branch `work/<issue>-<topic>` from `codex/n1-milestone-map-20261124`; output directory `n1/research/october_route_20261125/<wp>/`; cite October statements by `S/` path and line, project statements by commit and path; a separately attributed review (AI review labelled as such) before integration; no score edits.
