# Single-Step Closure Dependency Table, Two-Cutoff Cauchy Comparison, and Numerical Budget Gate (`#180`)

- **Issue:** [#180](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/180) (interfacing `#149` single-step assembly, `#150` trajectory/Ward matching, `#151` two-cutoff Cauchy summability, and `#153` level-$0$ denominator).
- **Route:** `wilson_majorana` (`main` base `1393f147044ca7e3357b55e805cbdd4beca172c6`; no milestone criterion or score change requested).
- **Human operator:** Li Botao (`lbotao399-stack`).
- **AI author:** Google Antigravity (`Gemini`, main research agent).
- **Separate reviewer:** Distinct internal AI review subagent (`independent_review.md`), explicitly labelled as an internal AI review, not external human refereeing or formal Lean verification.

---

## 1. One-Page Single-Step Closure Dependency Table (`#149` / `C15`)

### Fixed Common Object (No Switching Across Rows)
- **Regulator & Geometry:** Compact $\mathrm{SU}(2)$ Wilson plaquette weight $\mathrm{e}^{-\beta_N S_W(U)}$ + one adjoint Wilson–Majorana fermion $\frac{1}{2}\psi^{\mathsf T} C D_W(m_N; U)\psi$ on the thermal torus $\Lambda_{N,p} = (\mathbb{Z}/\ell_{N,p}\mathbb{Z})^4$, $\ell_{N,p} = L_p 3^N$ ($3 \mid L_p$, $L_p \ge 12$ fixed in physical reference units $L_{\mathrm{phys}} = L_p a_{\mathrm{ref}}$, fine spacing $a_N = a_{\mathrm{ref}} 3^{-N}$), periodic in space, antiperiodic on one temporal seam slice $\tau_c$.
- **Blocking Device & Normalization:** Exact normalized gauge kernel $K^{\mathrm{g}}_{\beta_k}(U,V) \ge 0$ ($\int K^{\mathrm{g}}_{\beta_k}(U,V)\,\mathrm{d}V = 1$) + ratio-$3$ centred Majorana kernel $K^{\mathrm{f}}(\chi,\psi;U)$ ($\int\mathrm{d}\chi\,K^{\mathrm{f}} = 1$; under the canonical coarse rescaling $\chi = \sqrt{3}\,\chi'$ on $12|\Lambda_{k-1}|$ generators, the Berezin differential transforms as $\mathrm{d}\chi = (\det\sqrt{3}I)^{-1}\mathrm{d}\chi' = 3^{-6|\Lambda_{k-1}|}\,\mathrm{d}\chi'$ as in `W5` `odd_ratio_and_complex_tube.md:41–58`, compensating the $3^{+6|\Lambda_{k-1}|}$ top-monomial scaling of $F(\sqrt{3}\chi')$, and the single net step normalization scalar is recorded once in $\mathrm{e}^{\mathrm{vac}_{k-1}|\Lambda_{k-1}|}$), factoring $\mathcal{Z}_k(U,\psi; J) = \mathrm{e}^{\mathrm{vac}_k|\Lambda_k| + c_k(J)}\,\widetilde{\rho}_k(U)\,\mathrm{e}^{-\frac{1}{2}\psi^{\mathsf T} C D_{\mu_k,z_k}(U)\psi - \Phi_k^{\mathrm{irr}}(U,\psi) + \widetilde{\mathcal{J}}_k(U,\psi)}$ with unchanged fine partition $Z_{N,p} = \int\mathrm{d}U\int\mathrm{d}\psi\,\mathcal{Z}_N(U,\psi;0)$.
- **Candidate Inductive Domain $\mathcal{D}_k$ ($k \to k-1$):**
  \[
  \beta_k \ge \beta_{\min},\quad |\mu_k| \le \rho_k \le 2^{-18},\quad z_k \in [\tfrac{3}{4}, \tfrac{5}{4}],\quad
  \widetilde{\rho}_k \in \mathrm{Rep}(\beta_k, \hat{g}_k^{11/5}),\quad
  \|\Phi_k^{\mathrm{irr}}\|_{h_k,\alpha_k;\mathrm{jet}} \le \delta_k^{\mathrm{F}},\quad
  \|\widetilde{\mathcal{J}}_k\|_{h_k,\alpha_k;\mathrm{src}} \le \eta_k^{\mathrm{src}}.
  \]

| # | Single-Step Component ($k \to k-1$ on the Same Object Above) | Input Consumed | Output Required to Re-Enter $\mathcal{D}_{k-1}$ | Status (`已证` / `有限证书` / `未证`) | Primary Gap / Responsible Issue |
|---|---|---|---|---|---|
| **S1** | Exact body/soul factorization, $\mathcal{J}$-reality, & finite-volume kernel positivity | $\mathcal{Z}_k \in \mathcal{J}$, $\widetilde{\rho}_k > 0$, $(\Gamma_k), (S'_k)$ | $\mathcal{Z}_{k-1} \in \mathcal{J}$, $\widetilde{\rho}_{k-1} > 0$, $\flat E_{k-1} = 1$ | **已证 (Proved)** (`W1` `#129`, `W5` on `main`, Gemini cross-family confirmed) | Conditional on **S3** (localized $(\Gamma_k)$) & **S5** ($(S'_k)$). |
| **S2** | Covariant reference $D_{\mu,z}(V)$ & flat/admitted-curved irrelevant bilinear contraction | $\|\mu_k\| \le 2^{-18}$, $z_k \in [\frac{1}{2},2]$, gapped curved history | $\mu'_{k-1} = 3\mu_k + \Delta\mu_k$, $O(3^{-j/2})$ decay in $\|\cdot\|_{\mathrm{op},\alpha_{\mathrm{out}}}$ | **已证 on admitted histories** (`W4` `#128`, `Bridge` on `main`, `Cliff40 03` `#156`, `Cliff40 05` `#177`) | Does **not** integrate over $\nu_V(\mathrm{d}U)$ or supply gauge-jet derivatives (**S3**, **S4**). |
| **S3** | **Localized effective fermion gap $(\Gamma_k)$ under $\nu_V(\mathrm{d}U)$** | $\widetilde{\rho}_k \in \mathrm{Rep}$, $\|\mu_k\| \le \rho_k$ | Aligned blocks gapped ($\ge \gamma_*/2$); misaligned/large-field blocks absorbed as polymer activities without inversion blowup | **未证 (OPEN)** *(pointwise all-$U$ gap at $m<0$ refuted by 8 zero modes in `#167`; bare small-collar checks in `#160` are **有限证书**)* | **FIRST BLOCKING GAP:** `#142` (`Cliff40 08`) + `#138` (`Cliff40 04`) $\to$ `Frontier C1`. |
| **S4** | Small-field body $\log f_k$ in October `Rep` + thermal hypercubic covariance | **S3** + ordered gauge-jet bounds on $(C M_k)^{-1}$ | $\log f_k = \delta\mathrm{vac}_k|\Lambda_k| - \delta\beta_k S_W(V) + A_k^{\mathrm{reg}}(V)$ within `allowance` $\hat{g}_{k-1}^{11/5}$ | **未证 (OPEN)** *(step-1 canonical 81-path domain in `#173` uses a different kernel; `N16` perturbative guide only)* | `#138` (`Cliff40 04`), `#140` (`Cliff40 06`), `#141` (`Cliff40 07` / `W3`). |
| **S5** | Connected soul & conditional gauge cluster step $\Phi_{k-1} = -\log\int\nu_V(\mathrm{d}U) R_k(U,\chi)$ | `W5` BKAR fermion log (proved for fixed $U$) + $\nu_V(\mathrm{d}U)$ cluster decay | $\|\Phi_{k-1}^{\mathrm{irr}}\|_{h_{k-1},\alpha_{k-1};\mathrm{jet}} \le \theta_{\mathrm{irr}}\delta_k^{\mathrm{F}} + C_{\mathrm{drive}}\hat{g}_k^2 \le \delta_{k-1}^{\mathrm{F}}$ | **部分已证 / 耦合步未证 (OPEN)** *(fixed-$U$ Grassmann log proved on `main`; $\nu_V(\mathrm{d}U)$ integration & $g$-independent misaligned cost open)* | `#142`, `#144` (`Cliff40 10`), `#146` (`Cliff40 12`) $\to$ `Frontier C2`. |
| **S6** | Exact scalar-cumulant extraction & core source/contact pushforward $(c_k,\widetilde{\mathcal{J}}_k) \mapsto (c_{k-1},\widetilde{\mathcal{J}}_{k-1})$ | $\|\widetilde{\mathcal{J}}_k\|_{h_k,\alpha_k;\mathrm{src}} \le \eta_k^{\mathrm{src}}$ | $|c_{k-1,12} - c_{k,12}| + \|\widetilde{\mathcal{J}}_{k-1} - \widetilde{\mathcal{J}}_{k-1}^{\mathrm{main}}\|_{h_{k-1},\alpha_{k-1};\mathrm{src}} \le e_k^{\mathrm{src}}$ with $\sum_k e_k^{\mathrm{src}} < \infty$ | **未证 at multistep critical window (OPEN)** *(`B10` algebraic identity proved; step-1 cap domain in `#173`)* | `#143` (`Cliff40 09`), `#145` (`Cliff40 11`), `#151` (`Cliff40 17`). |
| **S7** | Coupled $(\beta_k, \mu_k)$ parameter evolution & two-sided topological shooting | **S2**, **S4**, **S5** | Nonempty compact box mapped strictly across both coupling and mass faces (`N14` Cor. S2) | **部分已证 / 单侧条件界** *(`#169` conditional assembly; `#173` one-sided body face; opposite face & nonvacuity open)* | `#120` (`W6`), `#149` (`Cliff40 15`), `#150` (`Cliff40 16`) $\to$ `Frontier D2–D3`. |
| **S8** | Physical separated Ward denominator & current normalization | $3 \mid \ell$, $t = \ell/3$, $\|m\| \le 1/2592$, $\beta \ge 4$ | $\delta_N(m) \ne 0$ uniformly on critical window; actual-current moments vanish as $\beta_N \to \infty$ | **部分已证 + 有限证书** *(`PR #166` `5adae318` proves $W>0$, `(2-A)\delta=W`, & actual-current moments at `40.44`; `N=36, 42` intervals are **有限证书**; $\|A\|\le J_N$ & actual endpoint signs **未证**)* | `#149` / `#150` (`Frontier C4, D1, B08.3.3–3.5`). |

### Why Separate Module Checks Cannot Close `#149` (`NC1-CrossFeedback`)
Even in linear perturbation around $(\nu_k, K_k) = (0, 0)$, decoupled backward/forward contractions fail under cross-feedback:
1. **Single-step Picard operator:** For backward mass inversion $\nu^{(r+1)} = \frac{1}{2}(\nu_{\mathrm{target}} - c_{12} K^{(r)})$ (contraction $\frac{1}{2} < 1$ at fixed $K$) coupled to forward remainder iteration $K^{(r+1)} = c_{21}\nu^{(r)} + \frac{3}{4}K^{(r)}$ (contraction $\frac{3}{4} < 1$ at $\nu = 0$), the homogeneous Picard matrix $T = \bigl(\begin{smallmatrix}0 & -\frac{1}{2}c_{12}\\ c_{21} & \frac{3}{4}\end{smallmatrix}\bigr)$ has characteristic polynomial $\lambda^2 - \frac{3}{4}\lambda + \frac{1}{2}c_{12}c_{21}$, whose spectral radius satisfies $\rho(T) \ge 1$ whenever $-c_{12}c_{21} \ge \frac{1}{2}$ or $c_{12}c_{21} \ge 2$ (for instance at $c_{12} = -1, c_{21} = 1$, matching $\nu' = 2\nu - K$ and $K' = \nu + \frac{3}{4}K$, $T = \bigl(\begin{smallmatrix}0 & 1/2\\ 1 & 3/4\end{smallmatrix}\bigr)$ has real dominant eigenvalue $\frac{3+\sqrt{41}}{8} \in (1, \frac{5}{4})$).
2. **Multistep positive-majorant boundary operator:** Bounding $|\nu_k| \le \frac{1}{2}|\nu_{k+1}| + \frac{1}{2}|c_{12}|\,|K_k|$ and $|K_{k+1}| \le |c_{21}|\,|\nu_k| + \frac{3}{4}|K_k|$ on the uniform mode gives the Perron–Frobenius majorant $\widehat{T}_+ = \bigl(\begin{smallmatrix}1/2 & \frac{1}{2}|c_{12}|\\ |c_{21}| & 3/4\end{smallmatrix}\bigr)$, which fails small-gain closure $\det(I - \widehat{T}_+) = (1-\frac{1}{2})(1-\frac{3}{4}) - \frac{1}{2}|c_{12}c_{21}| > 0$ whenever $|c_{12}c_{21}| \ge \frac{1}{4}$ (e.g. at $c_{12} = c_{21} = 1$, $\det(I - \widehat{T}_+) = -\frac{3}{8} < 0$; both `1` and `2` are verified in exact rationals in `verify_closure_and_budget_gate.py`).

Thus **S2**, **S4**, **S5**, and **S7** must close simultaneously in **one fixed weighted norm tuple** on $\mathcal{D}_k$.

---

## 2. Exact Two-Cutoff Comparison Formula for a Gauge-Invariant Smeared Two-Point Function (`#150` / `#151`)

Fix a smooth continuum test pair $f = (f_1, f_2) \in C^\infty(\mathbb{T}^4_{L_{\mathrm{phys}}}) \times C^\infty(\mathbb{T}^4_{L_{\mathrm{phys}}})$ supported at positive physical separation $\operatorname{dist}(\operatorname{supp} f_1, \operatorname{supp} f_2) \ge r_0 > 0$ on the fixed physical torus $L_{\mathrm{phys}} = L_p a_{\mathrm{ref}}$. At UV level $N \ge 1$ (fine lattice spacing $a_N = a_{\mathrm{ref}} 3^{-N}$, fine torus $\Lambda_{N,p} = (\mathbb{Z}/L_p 3^N\mathbb{Z})^4$), define the **continuum-normalized** gauge-invariant smeared plaquette-density insertion (`D01` Clause 1 / `D06-Observables` §3, `YM/Source/Insertion.lean:73–87`)
\[
\mathcal{O}_{N}(f_r; U) := a_N^4 \sum_{x \in \Lambda_{N,p}} f_r(a_N x)\,\beta_N Z_{F^2}(\beta_N)\,a_N^{-4}\!\sum_{0\le\mu<\nu\le 3}\!\Bigl(1 - \tfrac{1}{2}\operatorname{tr}_2 U_{x,\mu\nu}\Bigr)
= \beta_N Z_{F^2}(\beta_N)\sum_{x \in \Lambda_{N,p}} f_r(a_N x)\!\sum_{0\le\mu<\nu\le 3}\!\Bigl(1 - \tfrac{1}{2}\operatorname{tr}_2 U_{x,\mu\nu}\Bigr),
\]
where $\beta_N Z_{F^2}(\beta_N)$ ($Z_{F^2}(\beta_N) = 1 + O(\beta_N^{-1})$) compensates $1 - \frac{1}{2}\operatorname{tr}_2 U_{x,\mu\nu} \approx \frac{a_N^4}{4\beta_N}(F_{\mu\nu}^{\mathrm{can}})^2$ so the physical two-point scaling is $O(1)$ rather than collapsing as $O(\beta_N^{-2})$. Define its connected physical two-point expectation at tuned bare parameters $\theta_N := (\beta_N, m_N)$ satisfying the **same** terminal coupling $\beta_N(0) = \bar\beta$ and **same** zero soft-gluino-mass condition $\mathcal{C}_{\mathrm{mass}}(\theta_N) = 0$:
\[
S_N(f) := \bigl\langle \mathcal{O}_N(f_1)\,\mathcal{O}_N(f_2)\bigr\rangle_{\theta_N}^{\mathrm{conn}}
= \left.\frac{\partial^2}{\partial s_1\,\partial s_2}\right|_{s=0} \log Z_{N,p}(\theta_N; s_1 f_1 + s_2 f_2),
\tag{TC-1}
\]
where $Z_{N,p}(\theta_N; s\cdot f) := \int_{\mathrm{SU}(2)^{\mathrm{links}}}\mathrm{d}U\,\mathrm{e}^{-\beta_N S_W(U) + s_1\mathcal{O}_N(f_1;U) + s_2\mathcal{O}_N(f_2;U)}\operatorname{Pf}\bigl(C_N D_W(m_N; U)\bigr)$.

Because $\langle 1 - \frac{1}{2}\operatorname{tr}_2 U_{x,\mu\nu}\rangle_{\theta_N} = \frac{3}{4\beta_N} + O(\beta_N^{-2}) \ne 0$, an unsubtracted one-point sum over $|\Lambda_{N,p}| = L_p^4 3^{4N}$ fine sites would diverge as $O(3^{4N})$. At each RG step $k \to k-1$, we therefore extract the $(U,\psi)$-independent **scalar source cumulants** (`Reference.core` in `D06-Observables`) into the scalar prefactor $\exp\bigl(\mathrm{vac}_{N,0}|\Lambda_0| + s_1 c_{N,1}(f_1) + s_2 c_{N,2}(f_2) + s_1 s_2 c_{N,12}(f) + O(s^3)\bigr)$, leaving **scalar-free core** scale-$0$ source functionals $\widetilde{\mathcal{J}}_{N,0}^{(1)}(f_1; V_0,\chi_0)$, $\widetilde{\mathcal{J}}_{N,0}^{(2)}(f_2; V_0,\chi_0)$, and bilinear cumulant $\widetilde{\mathcal{J}}_{N,0}^{(1,2)}(f; V_0,\chi_0)$ on the fixed $N$-independent reference lattice $\Lambda_0 = (\mathbb{Z}/L_p\mathbb{Z})^4$. Under $\frac{\partial^2}{\partial s_1\partial s_2}\big|_{s=0}\log Z_{N,p}$, both $\mathrm{vac}_{N,0}|\Lambda_0|$ and the extensive linear scalars $s_1 c_{N,1}(f_1) + s_2 c_{N,2}(f_2)$ drop out identically, giving:
\[
S_N(f) = c_{N,12}(f) + \frac{\mathcal{N}_{N,2}(f)}{Z_{\mathrm{red},N}^{(0)}} - \frac{\mathcal{N}_{N,1}(f_1)}{Z_{\mathrm{red},N}^{(0)}}\frac{\mathcal{N}_{N,1}(f_2)}{Z_{\mathrm{red},N}^{(0)}},
\tag{TC-2}
\]
with explicit scale-$0$ core integrals (writing $\mathrm{d}\mu_{N,0}^{\mathrm{red}}(V_0,\chi_0) := \mathrm{d}V_0\,\widetilde{\rho}_{N,0}(V_0)\,\mathrm{d}\chi_0\,\mathrm{e}^{-\Omega_{C_0 D_{\mu_{N,0}, z_{N,0}}(V_0)}(\chi_0) - \Phi_{N,0}^{\mathrm{irr}}(V_0,\chi_0)}$):
\[
Z_{\mathrm{red},N}^{(0)} := \int \mathrm{d}\mu_{N,0}^{\mathrm{red}}(V_0,\chi_0),
\quad
\mathcal{N}_{N,1}(f_r) := \int \mathrm{d}\mu_{N,0}^{\mathrm{red}}(V_0,\chi_0)\,\widetilde{\mathcal{J}}_{N,0}^{(r)}(f_r; V_0,\chi_0),
\quad
\mathcal{N}_{N,2}(f) := \int \mathrm{d}\mu_{N,0}^{\mathrm{red}}(V_0,\chi_0)\Bigl(\widetilde{\mathcal{J}}_{N,0}^{(1,2)}(f) + \widetilde{\mathcal{J}}_{N,0}^{(1)}(f_1)\widetilde{\mathcal{J}}_{N,0}^{(2)}(f_2)\Bigr).
\]

### Exact Endpoint-Normalized Three-Part Adjacent-Cutoff Decomposition ($N+1$ vs $N$)
Let $\mathcal{W}_N := \bigl(\theta_{N,0};\, \mathcal{B}_{N,0};\, c_{N,12}(f), \widetilde{\mathcal{J}}_{N,0}\bigr)$ denote the pushed-down scale-$0$ state on $\Lambda_0$, with $\theta_{N,0} := (\beta_{N,0}, \mu_{N,0}, z_{N,0})$, $\mathcal{B}_{N,0} := (\widetilde{\rho}_{N,0}, \Phi_{N,0}^{\mathrm{irr}})$, and $\widetilde{\mathcal{J}}_{N,0} := (\widetilde{\mathcal{J}}_{N,0}^{(1)}, \widetilde{\mathcal{J}}_{N,0}^{(2)}, \widetilde{\mathcal{J}}_{N,0}^{(1,2)})$, and let $\mathcal{R}(\theta_0;\mathcal{B}_0;\widetilde{\mathcal{J}}_0) := (Z_{\mathrm{red}}^{(0)}, \mathcal{N}_1(f_1), \mathcal{N}_1(f_2), \mathcal{N}_2(f))$ be the **unnormalized raw scale-$0$ integral quadruple** on the compact finite-dimensional domain $\mathrm{SU}(2)^{\Lambda_0} \times \mathcal{G}(\chi_0)$, with physical endpoint tuples $\mathcal{R}_N := \mathcal{R}(\theta_{N,0};\mathcal{B}_{N,0};\widetilde{\mathcal{J}}_{N,0}) =: (z, n_1, n_2, n_{12})$ and $\mathcal{R}_{N+1} := \mathcal{R}(\theta_{N+1,0};\mathcal{B}_{N+1,0};\widetilde{\mathcal{J}}_{N+1,0}) =: (Z, N_1, N_2, N_{12})$.

> **Endpoint-only normalization discipline (avoiding hybrid-denominator division):** On signed measures, a lower bound $|Z_{\mathrm{red},N}^{(0)}|, |Z_{\mathrm{red},N+1}^{(0)}| \ge c_p > 0$ on the **physical endpoints** does **not** automatically bound an intermediate hybrid partition $Z_{\mathrm{red}}^{(0)}(\theta_{N,0}; \mathcal{B}_{N+1,0})$ away from zero (for example, signed weights $w_0 = (1,-1), w_1 = (2,-1)$ and density multipliers $r_0 = (2,1), r_1 = (1,1)$ satisfy $w_0\cdot r_0 = w_1\cdot r_1 = 1$ yet hybrid $w_0\cdot r_1 = 0$, as noted in `shaoyang-w2-collar-review` `c0b48817`). Instead of subtracting normalized hybrid expectations, observe that for fixed physical endpoints $\mathcal{R}_N = (z,n_1,n_2,n_{12})$ and $\mathcal{R}_{N+1} = (Z,N_1,N_2,N_{12})$ ($z \ne 0, Z \ne 0$), the core connected difference $S_{\mathrm{core}}(\mathcal{R}_{N+1}) - S_{\mathrm{core}}(\mathcal{R}_N) = \bigl(\frac{N_{12}}{Z} - \frac{N_1 N_2}{Z^2}\bigr) - \bigl(\frac{n_{12}}{z} - \frac{n_1 n_2}{z^2}\bigr)$ is an **exact linear functional** $\mathcal{L}_{\mathcal{R}_N,\mathcal{R}_{N+1}}(\Delta Z, \Delta N_1, \Delta N_2, \Delta N_{12})$ of the raw increment $\Delta\mathcal{R} = \mathcal{R}_{N+1} - \mathcal{R}_N$:
\[
\mathcal{L}_{\mathcal{R}_N,\mathcal{R}_{N+1}}(\Delta Z, \Delta N_1, \Delta N_2, \Delta N_{12})
:= \frac{\Delta N_{12}}{Z} - \frac{N_2}{Z^2}\Delta N_1 - \frac{n_1}{z Z}\Delta N_2
+ \left(-\frac{n_{12}}{z Z} + \frac{n_1 N_2}{z Z^2} + \frac{n_1 n_2}{z^2 Z}\right)\Delta Z,
\tag{TC-4}
\]
whose denominators depend **exclusively on the physical endpoints $z = Z_{\mathrm{red},N}^{(0)}$ and $Z = Z_{\mathrm{red},N+1}^{(0)}$**!

Now telescope the **raw unnormalized quadruple** $\mathcal{R}_{N+1} - \mathcal{R}_N = \Delta\mathcal{R}_N^{\mathrm{tune}} + \Delta\mathcal{R}_N^{\mathrm{bulk}} + \Delta\mathcal{R}_N^{\mathrm{src}}$ through the two always-finite raw scale-$0$ integrals $\mathcal{R}_N^{\sharp} := \mathcal{R}(\theta_{N,0}; \mathcal{B}_{N+1,0}; \widetilde{\mathcal{J}}_{N+1,0})$ and $\mathcal{R}_N^{\flat} := \mathcal{R}(\theta_{N,0}; \mathcal{B}_{N,0}; \widetilde{\mathcal{J}}_{N+1,0})$—with $\Delta\mathcal{R}_N^{\mathrm{tune}} := \mathcal{R}_{N+1} - \mathcal{R}_N^{\sharp}$, $\Delta\mathcal{R}_N^{\mathrm{bulk}} := \mathcal{R}_N^{\sharp} - \mathcal{R}_N^{\flat}$, and $\Delta\mathcal{R}_N^{\mathrm{src}} := \mathcal{R}_N^{\flat} - \mathcal{R}_N$—and apply the single endpoint-frozen linear functional $\mathcal{L}_{\mathcal{R}_N,\mathcal{R}_{N+1}}$ to each raw leg:
\[
\boxed{
S_{N+1}(f) - S_N(f) = \Delta_N^{\mathrm{tune}}(f) + \Delta_N^{\mathrm{bulk}}(f) + \Delta_N^{\mathrm{src/contact}}(f),
}
\tag{TC-3}
\]
where $\Delta_N^{\mathrm{tune}}(f) := \mathcal{L}_{\mathcal{R}_N,\mathcal{R}_{N+1}}(\Delta\mathcal{R}_N^{\mathrm{tune}})$, $\Delta_N^{\mathrm{bulk}}(f) := \mathcal{L}_{\mathcal{R}_N,\mathcal{R}_{N+1}}(\Delta\mathcal{R}_N^{\mathrm{bulk}})$, and $\Delta_N^{\mathrm{src/contact}}(f) := \bigl(c_{N+1,12}(f) - c_{N,12}(f)\bigr) + \mathcal{L}_{\mathcal{R}_N,\mathcal{R}_{N+1}}(\Delta\mathcal{R}_N^{\mathrm{src}})$. Even if an intermediate hybrid partition $Z(\mathcal{R}_N^{\sharp}) = 0$, `(TC-3)` holds identically without zero division (verified across 16 exact rational zero-hybrid controls in `verify_closure_and_budget_gate.py`), governed solely by the **physical-endpoint denominator floor**
\[
c_p := \min\!\Bigl(1,\, \inf_{N \ge N_0} \bigl|Z_{\mathrm{red},N}^{(0)}\bigr|\Bigr) \in (0, 1]
\qquad \bigl(\text{so } c_p^{-1} \le c_p^{-2} \le c_p^{-3}\bigr)
\]
together with uniform bounds on the physical endpoint numerators $(|n_1|, |n_2|, |n_{12}|, |N_2|)$:

1. **Terminal Mass/Coupling/Normalization Retuning Leg $\Delta_N^{\mathrm{tune}}(f)$ ($\Delta Z_N^{\mathrm{tune}} \ne 0$, $O(c_p^{-3})$ endpoint sensitivity):**
   - *Controlled in:* $\frac{C_{\mathrm{tune}}(L_p, \|f\|_{C^2})}{c_p^3}\bigl(|\beta_{N+1,0} - \beta_{N,0}| + |\mu_{N+1,0} - \mu_{N,0}| + |z_{N+1,0} - z_{N,0}|\bigr)$ via `(TC-4)` (varying $\theta_0$ varies the raw partition component $\Delta Z_N^{\mathrm{tune}}$, multiplying $z Z^2$ and $z^2 Z$ denominators).
   - *Status:* Under exact `W6` shooting $\beta_N(0) = \bar\beta, \mu_N(0) = 0$, the $(\beta_0,\mu_0)$ mismatch vanishes identically while $|z_{N+1,0} - z_{N,0}|$ must contract along the flow (`#150` / `#151`); under Ward tuning `RC'`, $|\mu_{N+1,0} - \mu_{N,0}|$ requires the two-cutoff Ward remainder comparison (`#150`).
2. **Unmarked Coarse Bulk Propagation Leg $\Delta_N^{\mathrm{bulk}}(f)$ ($\Delta Z_N^{\mathrm{bulk}} \ne 0$, $O(c_p^{-3})$ endpoint sensitivity):**
   - *Controlled in:* $\frac{C_{\mathrm{bulk}}(L_p, \|f\|_{C^2})}{c_p^3}\Bigl(\|\widetilde{\rho}_{N+1,0} - \widetilde{\rho}_{N,0}\|_{\mathrm{Rep}(\bar\beta)} + \|\Phi_{N+1,0}^{\mathrm{irr}} - \Phi_{N,0}^{\mathrm{irr}}\|_{h_0,\alpha_0}\Bigr)$ (varying $\mathcal{B}_0$ varies $\Delta Z_N^{\mathrm{bulk}}$, requiring **$c_p^{-3}$** on the physical endpoints).
   - *Status:* **OPEN** — requires iterating single-step contraction (**S3–S5**, `#142`, `#144`, `#149`) across $N$ vs $N+1$ steps (`#151`) **plus** $c_p > 0$ (`#121`/`#153`).
3. **Accumulated Source-Transport & Coincident-Contact Leg $\Delta_N^{\mathrm{src/contact}}(f)$ ($\Delta Z_N^{\mathrm{src}} = 0$, $O(c_p^{-2})$ endpoint sensitivity):**
   - *Controlled in:* $|c_{N+1,12}(f) - c_{N,12}(f)| + \frac{C_{\mathrm{src}}(L_p, \|f\|_{C^2})}{c_p^2}\Bigl(\|\widetilde{\mathcal{J}}_{N+1,0}^{(1)}(f_1) - \widetilde{\mathcal{J}}_{N,0}^{(1)}(f_1)\|_{h_0,\alpha_0;\mathrm{src}} + \|\widetilde{\mathcal{J}}_{N+1,0}^{(2)}(f_2) - \widetilde{\mathcal{J}}_{N,0}^{(2)}(f_2)\|_{h_0,\alpha_0;\mathrm{src}} + \|\widetilde{\mathcal{J}}_{N+1,0}^{(1,2)}(f) - \widetilde{\mathcal{J}}_{N,0}^{(1,2)}(f)\|_{h_0,\alpha_0;\mathrm{src}}\Bigr)$. Because $\mathcal{R}_N^{\flat}$ and $\mathcal{R}_N$ integrate over the identical unmarked measure $\mathrm{d}\mu_{N,0}^{\mathrm{red}}$, **$\Delta Z_N^{\mathrm{src}} = 0$ identically**, eliminating the cubic $\Delta Z$ term in `(TC-4)` and leaving only $Z^{-1}, Z^{-2}, (z Z)^{-1} = O(c_p^{-2})$. *(Note on $\Delta c_{N,12}$: because multiplying an unextracted partition by $\mathrm{e}^{a_N s_1 s_2}$ shifts $c_{N,12}(f)$ by $a_N$ while leaving $\widetilde{\mathcal{J}}_{N,0}$ unchanged, bounding $|c_{N+1,12}(f) - c_{N,12}(f)|$ requires fixing a canonical bounded linear scalar-extraction projection at every RG step and controlling the unextracted source pushforward before splitting scalar vs core parts.)*
   - *Status:* **OPEN** — requires all-depth source-radius transport (prior to fixed scalar projection) and contact summability (`#143`, `#145`, `#151`) **plus** $c_p > 0$ (`#153`).

### Exact Pinpoint of the First Missing Cutoff-Uniform Estimate
- **First Missing Estimate (`Gap G1`):** **Localized conditional-measure fermion gap & misaligned-polymer bound at step $k \to k-1$** (`#142` `Cliff40 08` + `#138` `Cliff40 04`, feeding `#149` `Cliff40 15` / `Frontier C1–C2`).
  - *Required Certificate:* A volume- and depth-uniform theorem proving that for $\widetilde{\rho}_k \in \mathrm{Rep}(\beta_k, \hat{g}_k^{11/5})$ and $|\mu_k| \le \rho_k$, decomposing $\Lambda_k$ into aligned small-field collars (where $\operatorname{Re}(D_k + Q_3^{\mathsf T} Q_3) \ge \gamma_*/2$ via `Cliff40 03` `#156` + `Cliff40 05` `#177`) and misaligned/large-field polymer defects yields $\widetilde{\rho}_{k-1} \in \mathrm{Rep}(\beta_{k-1}, \hat{g}_{k-1}^{11/5})$ and $\|\Phi_{k-1}^{\mathrm{irr}}\|_{h_{k-1},\alpha_{k-1};\mathrm{jet}} \le \delta_{k-1}^{\mathrm{F}}$ with $g_{k-1}$-independent polymer weights.
- **Immediate Companion Denominator Gate (`Gap G2`):** **Uniform signed level-$0$ denominator floor** $|Z_{\mathrm{red},N}^{(0)}| \ge c_p > 0$ (`#121` `W7` / `#153` `Cliff40 19` / `Frontier C3`). `NC2-NearZeroDenominator` in `verify_closure_and_budget_gate.py` proves that even if unnormalized numerators and denominators converge exponentially ($|\mathcal{N}_{N+1} - \mathcal{N}_N| \le 3^{-N}$, $|Z_{N+1} - Z_N| \le 3^{-N}$), a decaying signed denominator $Z_N = 4^{-N}$ makes $|S_{N+1} - S_N| \to \infty$ (and `(TC-4)` shows bulk/tuning sensitivity grows as $c_p^{-3}$).

---

## 3. Mandatory Numerical Budget Gate & Stopping Criterion

Every future numerical certificate packet must pass `verify_closure_and_budget_gate.py --check-budget <receipt.json>`, which enforces in exact `Fraction` arithmetic:
1. Explicit binding to `(issue_id, target_inequality_id, integration_domain, external_field_class)`;
2. Explicit `common_units` and strictly positive `denominator_lower_bound > 0` (unless `diagnostic_only = true`);
3. Separate non-negative rational bounds for all four error channels: `rounding_error`, `truncation_error`, `uncovered_domain_error`, and `scale_mismatch_error`, with `total_uncontrolled_error = sum of all four`;
4. Certified safety ratio `proved_margin / total_uncontrolled_error > 1` whenever `claims_threshold_closure = true`, and zero `uncovered_domain_error` / `scale_mismatch_error` (plus no `"fixed period"` domain restriction across `integration_domain`, `external_field_class`, or `common_units`) whenever `claims_cutoff_uniform_continuum_progress = true` (verified by `NC3-DiagnosticNotProof`);
5. Explicit `stopping_criterion` halting node/digit refinement once sign/threshold is decided or once `uncovered_domain_error + scale_mismatch_error` dominates `rounding_error + truncation_error`.
