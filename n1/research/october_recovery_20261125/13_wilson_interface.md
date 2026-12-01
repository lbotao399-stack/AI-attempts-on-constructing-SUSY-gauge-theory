# 13 — The project's Wilson–Majorana multiscale packets stated as a renormalization-group step; interface with the October step

Issue #85 (october-recovery). Read-only on every source; no build tool, script or verifier was run.

## 0. Sources, pointer conventions, tags

Project repository `lattice-susy-4d`, read with `git show <ref>:<path>`; line numbers are those of `git show <ref>:<path> | cat -n`.

| alias | ref (commit) |
|---|---|
| `M` | `origin/codex/n1-milestone-map-20261124` (`8316bf4`) |
| `F68` | `origin/work/68-c15-axis-quartic-reference` (`ff9f764`) |
| `F69` | `origin/work/69-critical-closure-20261125` (`666f5a0`) |

Path aliases (all under `n1/`): `cat` = `milestones/catalog.md`; `obs` = `milestones/obstructions.md`; `s30w/` = `research/stage30_20261124/wilson/`; `s35/` = `research/stage35_20261124/`; `s35f/` = `research/stage35_followup_20261124/`; `s40c/` = `research/stage40_connected_20261124/`; `s40f/` = `research/stage40_followup_20261124/`; `s40l/` = `research/stage40_locality_20261124/`; `c15/` = `research/c15_axis_quartic_20261125/` (on `F68`); `cc/` = `research/critical_closure_20261125/` (on `F69`). Unless a ref is named, the ref is `M`. The catalog pins each evidence file to a commit (`8dacbdc`, `724a2c5`, `060bbb8`, `fd2e772`, `de7fb31`, `87d0081`); for 25 evidence files quoted below (all files of §§1–7 and §10 under `s30w/`, `s35f/`, `s40c/`, `s40l/`, `s40f/` that carry a line pointer) the blob at the pinned commit equals the blob at `M` (checked with `git rev-parse`).

October submission: paths relative to `submissions/openai-20261028/submission/`.

Tags.
- **NOTE** = transcribed from a project proof note (natural-language proof with internal AI reviews, "not external human refereeing or formal proof-assistant certification": `F69:cc/README.md:134-135`; the catalog lists this evidence as "open pull request" evidence, e.g. `cat:1272-1275`).
- **CATALOG** = transcribed from `cat` / `obs`.
- **FRONTIER** = from `F68` / `F69` (zero ledger credit requested: `F68:c15/README.md:8-9`, `F69:cc/README.md:10-11`).
- **FORMAL** = October Lean statement, opened and read by this agent at the cited lines.
- **DIGEST** = taken from `02_rg_step.md` / `03_norms_induction.md` of this directory (items confirmed in their "Pointer check" tables), not reopened here.
- **DERIVED** = this agent's reading; files named.

Status (CATALOG `cat:3`, FRONTIER `F69:cc/README.md:7`): map 1.0.0, 75 milestones, 100 points; Wilson–Majorana route 40/100. C01–C13 complete on this route; C14 partial; C15–C18, B08, B09 open; D01, D02 partial; D03–D05 open (`cat:1081,1112,1212,…,2429,2585,2682,2745,2775,2803,2850,2912,2944,2972,2998`).

---

## 1. Model and blocking map

### 1.1 Regulated model (NOTE, `s30w/scope_and_packets.md:19-47`; `s30w/fine/gap_and_locality.md:10-50`)

- Links $U_e\in SU(2)$, product probability Haar. Gauge weight $\exp[-\beta\sum_p(1-\operatorname{Re}\operatorname{tr}_2U_p/2)]$, $\beta>0$; in later notes $e^{-S_W(U)/g^2}$, $S_W=2\sum_p(2-\operatorname{tr}_2U_p)$ (`s30w/ward/compact_one_loop.md:16-17`), so $\beta=4/g^2$ (DERIVED, same two files).
- One four-component adjoint Majorana field $\lambda$ ($12V$ Grassmann coordinates), Wilson parameter 1, action $\tfrac12\lambda^TCD_W\lambda$, measure $d_C\lambda=d\lambda/\operatorname{Pf}(C)$,
$$D_W=m+4-\sum_{\mu=1}^4\Big[\tfrac{1-\gamma_\mu}{2}T_\mu+\tfrac{1+\gamma_\mu}{2}T_\mu^\dagger\Big],\qquad |m|\le\tfrac1{2592},\qquad \operatorname{Re}D_W=m+\tfrac12\sum_\mu(T_\mu-1)^\dagger(T_\mu-1).$$
$T_\mu$ = covariant adjoint forward shift including the spin boundary sign. $\kappa=1/[2(m+4)]$; hopping partition $=(2\kappa)^{6V}\times$ partition in these variables; hopping source rows carry $(2\kappa)^{-1/2}$.
- Periodic gauge links, spatially periodic and temporally antiperiodic fermions, three equal spatial periods; all periods divisible by 3.

### 1.2 Fermion average $Q$ (NOTE, `s30w/exact_blocking.md:12-42`)

Cells $3X+\{0,1,2\}^4$, root $3X$. For the fixed increasing-coordinate forest (root paths of length $\le8$),
$$(Q\lambda)(X)=\frac19\sum_{x\in 3X+\{0,1,2\}^4}\operatorname{Ad}(U_{3X\leftarrow x})\,\lambda_x ,$$
$$QQ^\dagger=1,\qquad Q^T=Q^\dagger,\qquad QC^{-1}Q^T=C^{-1},\qquad Q\gamma_5=\gamma_5Q .$$
Physical coarse field at spacing $3a$: mean $Q\lambda/\sqrt3=\frac{3^{3/2}}{81}\sum_x\operatorname{Ad}(U_{\rm root\leftarrow x})\lambda_x$.

### 1.3 Gauge block A: three-to-one ordered edge products (NOTE, `s30w/exact_blocking.md:44-64`; CATALOG `cat:1589`)

$\bar U_{(X,\mu)}=U_{(3X,\mu)}U_{(3X+\hat\mu,\mu)}U_{(3X+2\hat\mu,\mu)}$. Solving the last link of each path: Jacobian 1; probability Haar on every coarse link, conditional probability Haar on the remaining fine links; 324 positive fine links per coarse cell $=4$ solved $+320$ free; every coarse $SU(2)$ configuration has a nonempty fiber; no coarse admissibility condition. The Wilson weight and the fermionic weight stay in the integrand (the conditional law is not asserted to factor).

### 1.4 Gauge block B: normalized 81-path kernel, the block used in C11–C13 (NOTE, `s35f/gauge/averaged_compact_block.md:17-62`; `s35f/kernel_normalization/exact_normalization.md:14-61,216-273`)

For $r\in\{0,1,2\}^4$: $P(X,\mu,r;U)$ = ordered transport along (root path $\tau(X,r)$) $\cdot$ (3 straight fine edges in direction $\mu$) $\cdot$ (reverse of $\tau(X+\hat\mu,r)$); length $\le19$. $M_{X,\mu}(U)=\frac1{81}\sum_rP(X,\mu,r;U)$ (real quaternion, $M^\dagger M=(\det M)\mathbf 1_2$, $0\le\det M\le1$). With $t=4\kappa/g^2$, $\kappa>0$, $g>0$:
$$K_{3,\kappa,g}(\bar U\mid U)=\frac{\exp\big[t\cdot\tfrac12\operatorname{Tr}(\bar U^{-1}M_{X,\mu}(U))\big]}{Z\big(t\sqrt{\det M_{X,\mu}(U)}\big)},\qquad Z(z)=\frac2\pi\int_{-1}^1e^{zv}\sqrt{1-v^2}\,dv=\sum_{n\ge0}\frac{(z^2/4)^n}{n!\,(n+1)!},$$
$$\int_{SU(2)}d\bar U\,K_{3,\kappa,g}(\bar U\mid U)=1\quad\text{for every }U\ (\text{including }\det M=0).$$
Product over coarse edges; covariant under fine gauge transformations (root rotations act on $\bar U$). The denominator "remains part of the exact local interaction" (`averaged_compact_block.md:57-58`).

Kernel precision (`exact_normalization.md` (15)–(17), lines 216-255): with Pauli coordinates $u$ (fine), $\bar u$ (coarse), $B_3u$ = first variation of the averaged path, $0<g$, $g^2\le\kappa/16$, coefficient radius $s\le1/480$,
$$\Big\|\log K_{3,\kappa,g}-\log\frac{e^{4\kappa/g^2}}{Z(4\kappa/g^2)}+\frac{\kappa}{2g^2}\lvert\bar u-B_3u\rvert^2\Big\|_s\le324000\,\kappa\,\frac{s^3}{g^2}+5400\,s^2 ,$$
i.e. Gaussian limit with mean $B_3u$ and covariance $g^2/\kappa$ per coarse edge and colour (`averaged_compact_block.md:135-140`); $\kappa=1$ in C11 (`s35f/gauge/curved_gauge_hessian.md:81`).
$$(B_bA)_\mu(X)=\frac1{b^4}\sum_r\sum_{t=0}^{b-1}A_\mu(bX+r+t\hat\mu)+s_bA(X)-s_bA(X+\hat\mu)\qquad(\texttt{averaged\_compact\_block.md}\ (6)).$$
Free repeated covariance on closed zero-period coarse currents, all depths $j$, $b=3^j$ (`averaged_compact_block.md` (11), (14)):
$$\frac{(2/\pi)^{12}}{\widehat\Delta(k)}\le c_{b,\mu}(k)\le\frac1{\widehat\Delta(k)},\qquad (2/\pi)^{12}\widehat\Delta(k)^{-1}\le\text{repeated covariance}\le(1+18/\kappa)\,\widehat\Delta(k)^{-1},\quad\widehat\Delta(q)=4\sum_\nu\sin^2(q_\nu/2).$$
Relation A/B (`averaged_compact_block.md:5-15`): B is an inserted normalized probability kernel; the original Wilson–Majorana integral and every source coefficient are unchanged; the C05–C06 proofs "remain valid for their old map". Reason for B (CATALOG `obs:265-269`, G21): for map A the free transverse covariance at fixed coarse momentum grows at least like $b/16$.

### 1.5 Majorana kernel, precision $3C$ (NOTE, `s30w/exact_blocking.md:66-127`, (3)–(6); CATALOG `cat:1589`)

$$K(\chi,\lambda;U)=3^{-6V_c}\exp\Big[-\tfrac32\big(\chi-\tfrac{Q\lambda}{\sqrt3}\big)^TC\big(\chi-\tfrac{Q\lambda}{\sqrt3}\big)\Big],\qquad\int d_C\chi\,K=1 .$$
$$L=D_W(m)+Q^\dagger Q,\qquad G=L^{-1},\qquad D'=3-3QGQ^\dagger ,$$
$$\int d_C\lambda\,K\,e^{-\lambda^TCD_W\lambda/2+\eta^TF\lambda}=3^{-6V_c}\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}(C)}\exp\Big[-\tfrac12\chi^TCD'\chi+\sqrt3\,\eta^TFGQ^\dagger\chi-\tfrac12\eta^TFGC^{-1}F^T\eta\Big],$$
$$\frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}(C)}=3^{-6V_c}\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}(C)}\,\frac{\operatorname{Pf}(CD')}{\operatorname{Pf}(C)}\qquad(\texttt{exact\_blocking.md}\ (8)).$$
No inverse of $D_W$ or $D'$ is used. Conditional fine mean $\sqrt3\,GQ^\dagger\chi$, covariance $GC^{-1}$ (`s30w/fine/gap_and_locality.md` (11)).

Composition at $b=3^j$ for arbitrary non-Gaussian input densities (NOTE, `exact_blocking.md:171-211`, (9)–(10); CATALOG `cat:1671`): mean $b^{-1/2}Q_b\lambda$, contact covariance $c_bC^{-1}$, $c_b=\tfrac{1-b^{-1}}{2}$ ($c_{3b}=\tfrac13+\tfrac{c_b}3$),
$$K_b(\chi_b,\lambda)=c_b^{6V_b}\exp\Big[-\tfrac1{2c_b}(\chi_b-b^{-1/2}Q_b\lambda)^TC(\chi_b-b^{-1/2}Q_b\lambda)\Big].$$
Axial-breaking law (`exact_blocking.md` (11)–(13)): $\partial_{z_i}[(\gamma_5z)^i\rho+c(\gamma_5C^{-1})^{ij}\partial_{z_j}\rho]$ with $c=c_b$ applied to the blocked density equals the block of $\tfrac12\lambda^TC\{\gamma_5,D_W(m)\}\lambda\,\rho$.

### 1.6 Exact one-step map on densities (NOTE, `s35f/kernel_normalization/exact_reference_transport.md:13-140`, (1)–(9))

$\pi_0=1$, $\pi_{j+1}(\bar U)=\int dU\,\pi_j(U)K_j(\bar U\mid U)$ ($\pi_j>0$, $\int\pi_j=1$; no uniform pointwise bound asserted), $d\nu_j(U\mid\bar U)=\pi_j(U)K_j(\bar U\mid U)\,dU/\pi_{j+1}(\bar U)$. Contact reference $d\gamma_0(\lambda)=2^{-6V}d_C\lambda\,e^{-\lambda^TC\lambda}$ (covariance $C^{-1}/2$); its image under the Majorana block is $\gamma_0$ on coarse sites; conditionally $\lambda=Q^\dagger\chi/\sqrt3+\zeta$, $\mathbb E\zeta\zeta^T=(\tfrac12-\tfrac16Q^\dagger Q)C^{-1}$. With
$$\rho_0(U,\lambda;\eta)=2^{6V}\exp\Big[-\tfrac{S_W(U)}{g^2}-\tfrac12\lambda^TC(D_W(m;U)-2)\lambda+\eta^TF(U)\lambda\Big],$$
$$\rho_{j+1}(\bar U,\chi;\eta)=\int d\nu_j(U\mid\bar U)\ \mathbb E_\zeta\,\rho_j\Big(U,\tfrac{Q^\dagger\chi}{\sqrt3}+\zeta;\eta\Big),\qquad\lVert\rho_{j+1}\rVert_{2,\rho_i}\le\lVert\rho_j\rVert_{2,\rho_i}$$
in the C10 norm of §4 (since $2/\sqrt3+1/\sqrt2<2$).

---

## 2. Fine fermion operator: gap and locality (C01, C02)

**Statement 2.1** (NOTE, `s30w/fine/gap_and_locality.md:64-132`, (4)–(8); CATALOG `cat:1259-1266`). For every compact $SU(2)$ link field, every finite box with periods divisible by 3, every full fine spinor $\psi$, and every $|m|\le1/2592$:
$$\lVert\psi\rVert^2\le648\sum_\mu\lVert(T_\mu-1)\psi\rVert^2+\lVert Q\psi\rVert^2,\qquad\operatorname{Re}\langle\psi,L\psi\rangle\ge\tfrac1{2592}\lVert\psi\rVert^2,\qquad\lVert L^{-1}\rVert,\ \lVert(L^\dagger)^{-1}\rVert\le2592 .$$
No exceptional gauge region; no inverse of $D_W$ or of $D'=3-3QGQ^\dagger$ is assumed.

**Statement 2.2** (NOTE, same file `:180-304`, (12)–(20); CATALOG `cat:1339`). $M=2592$, $R_0=1/(1024M)$, links $U_e(z)=\exp(z_e)U_e$ with complex Pauli norm $\le R_0$, $Q^\sharp$ = analytic continuation of $Q^\dagger$: $\lVert L(z)-L(0)\rVert\le96R_0$, $\lVert G(z)\rVert\le32M/29<2M$; with $\lambda=1/(512M)$, for sets of fine sites $A,B$:
$$\lVert\mathbf 1_AG(z)\mathbf 1_B\rVert\le4Me^{-\lambda\operatorname{dist}(A,B)},\qquad\lVert\mathbf 1_AG(z)\mathbf 1_B\rVert_{\rm HS}\le4M\sqrt{12\min(|A|,|B|)}\,e^{-\lambda\operatorname{dist}(A,B)},$$
$$\lVert\partial^nQ\rVert,\lVert\partial^nQ^\sharp\rVert\le2\cdot16^n,\qquad\lVert\partial^nL\rVert\le2(2^{n+1}+32^n)\quad(n\ge1).$$
A single link variation of $L$ has support $\le82$ sites, rank $\le984$.

**Statement 2.3** (FRONTIER, `F69:cc/gap/all_compact_cell_gap.md:15-36`; `F69:cc/README.md:13-48`). For every compact field, compatible periodic cell lattice, antiperiodic time seam:
$$\operatorname{Re}(D_W(m)+Q^\dagger Q)\ge(m+\tfrac1{108})\mathbf 1,\qquad |m|\le\tfrac1{216}\Rightarrow\lVert G\rVert,\lVert G^\dagger\rVert\le216 .$$
All-depth reference: $\lVert(D_b+Q_3^\dagger Q_3)^{-1}\rVert\le27\pi^2/4$ for the repeated massless free family; "keeping the same compact curvature stabilization" (`README.md:29-31`), $\operatorname{Re}(D_j^++Q_3^\dagger Q_3)\ge1/108$, $\lVert(D_j^++m+Q_3^\dagger Q_3)^{-1}\rVert\le216$ (real links), $\le432$ (old complex polydisc), $|m|\le1/216$, $m$ = "current auxiliary reference mass". The C12 component's own mass restriction "must be rechecked before extending that component's full input domain" (`README.md:46-48`).

---

## 3. Determinant control (C03; C04)

**Statement 3.1** (NOTE, `s30w/fine/determinant_local_norm.md:10-63`, (1)–(3); CATALOG `cat:1423-1430`). $D_W^TC=CD_W$, $L^TC=CL$, $L^\dagger=\gamma_5L\gamma_5$; for every compact field and $|m|\le1/2592$:
$$\mathcal W_f(U,m)=\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}C}=\exp\big[\tfrac12\operatorname{Tr}\operatorname{Log}L\big]>0,\qquad-6V\log M\le\log\mathcal W_f\le6V\log10 .$$
Fine-integration scalar multiplier $3^{-6V_c}\mathcal W_f$ (oriented measure). No heat subtraction. "It makes no positivity assertion for the unlifted physical Wilson Pfaffian" (`:31-32`).

**Statement 3.2** (NOTE, same file `:65-311`, (4)–(16)). Coefficient norm for kernels $A(z)$ with Taylor coefficients $A_\alpha(x,y)$ in the exponential link coordinates about an arbitrary real compact configuration, $\tau(x,y,\operatorname{supp}\alpha)$ = length of the shortest connected lattice network through the endpoints and the link midpoints:
$$\lVert A\rVert_{r,a}=\sup_x\sum_y\sum_\alpha\lVert A_\alpha(x,y)\rVert\,r^{|\alpha|}e^{a\tau(x,y,\operatorname{supp}\alpha)},\qquad\lVert AB\rVert_{r,a}\le\lVert A\rVert_{r,a}\lVert B\rVert_{r,a}.$$
$a=\lambda/8$, $K=4M\big(\tfrac{1+e^{-(\lambda-a)}}{1-e^{-(\lambda-a)}}\big)^4$, $\rho=e^{-16a}\min\{\tfrac{R_0}{16},\tfrac1{384},\tfrac1{4608e^{8a}K}\}$, $W=36e^{32a}$, $A=492\cdot\tfrac{8K}7\cdot W$. Then $\lVert G\rVert_{4\rho,a}\le8K/7$ and, for $F=\log\mathcal W_f$, every link $e$ and Lie direction $b$,
$$\partial_{e,b}F=\tfrac12\operatorname{Tr}[G\,\partial_{e,b}L],\qquad\sum_\alpha(4\rho)^{|\alpha|}e^{a\tau(e,\operatorname{supp}\alpha)}\big|[z^\alpha]\partial_{e,b}F\big|\le A ,$$
uniformly in volume, centre and $|m|\le1/2592$. Degrees 1–4 ($L_r$ = homogeneous degree-$r$ part of $L(z)$, $L_r=(D_W)_r+\sum_{s\le r}Q_s^\sharp Q_{r-s}$):
$$F_1=\tfrac12\operatorname{Tr}(GL_1),\quad F_2=\tfrac12\operatorname{Tr}[GL_2-\tfrac12GL_1GL_1],\quad F_3=\tfrac12\operatorname{Tr}[GL_3-GL_1GL_2+\tfrac13(GL_1)^3],$$
$$F_4=\tfrac12\operatorname{Tr}[GL_4-GL_1GL_3-\tfrac12GL_2GL_2+GL_1GL_1GL_2-\tfrac14(GL_1)^4].$$
Remainder above total degree four, all coordinates of modulus $\le h\le\rho$: rooted coefficient bound $3A\,h\,(h/4\rho)^4$.

C04 (CATALOG `cat:1507`): source-inclusive fine output, factorial-free Pfaffian Gram bounds for every source degree, on the same radius; not opened beyond the catalog text.

---

## 4. Joint norm (C10)

**Statement 4.1** (NOTE, `s30w/joint_density_norm.md:18-107`, (1)–(6); CATALOG `cat:2076`). Size of a linear form $f^T\lambda+\sum_jc_j\eta_j$: $h\lVert f\rVert_2+\sum_j\rho_j|c_j|$ ($h>0$, $\rho_j>0$). Norm of a gauge-dependent Grassmann polynomial: infimum over wedge decompositions of $\sum|\text{coeff}|\prod(\text{row sizes})$, summed over all degrees (scalar included), supremum over compact gauge arguments. Then $\lVert FG\rVert_{h,\rho}\le\lVert F\rVert_{h,\rho}\lVert G\rVert_{h,\rho}$ and, for a normalized Grassmann Gaussian of covariance norm $\le M$,
$$\lVert\mathbb E\,F(T\chi+\zeta,\eta)\rVert_{h',\rho}\le\lVert F\rVert_{\lVert T\rVert h'+\sqrt M,\ \rho}\ ;\qquad h=h'=2:\ \tfrac2{\sqrt3}+\tfrac1{\sqrt2}<2 .$$
Bare Wilson density (`:109-158`, (7)–(10)): $\lVert\rho\rVert_{2,\rho_j}\le\exp[\{240+24|m|+6|\log4\kappa|\}V+2\sum_j\rho_j\lVert F_j\rVert_2]$. Envelope coefficient: $k\mapsto81k$ per block (`:166-173`).

---

## 5. Small-field integration theorem (C11)

Sources: assembly NOTE `s35f/gauge/curved_operator_extension.md` (lines cited as `coe:n`); `s35f/gauge/curved_gauge_hessian.md` (`cgh`); `s35f/gauge/curved_fermion_reference.md` (`cfr`); `s35f/kernel_normalization/curved_stationary_mean.md` (`csm`). CATALOG `cat:2145-2161`.

**Setting.** Step $j\ge0$, block side 3, kernel $K_{3,1,g}$. Density relative to product Haar and $d_C\lambda$ (`coe:23-42`):
$$\exp\Big[-S_j(U)/g^2-\tfrac12\lambda^TCD_j^{\rm cov}(U)\lambda+V_j(U,\lambda)\Big].$$
- $S_j(U)=\tfrac12\langle f,K_j^{\,U}f\rangle+2\sum_p(1-\operatorname{Tr}U_p/2)^2$, $f_p=-i(U_p-U_p^{-1})$, $K_j$ = plaquette-pair kernel of the repeated free form $H_j=\operatorname{curl}^\dagger K_j\operatorname{curl}$, $|K_{j,\mu\nu}(z)|\le M_Ke^{-\sigma|z|_1}$, second curvature transported by a reversal-symmetric path family; $S_0=4\sum_p(1-\operatorname{Tr}U_p/2)$ (`cgh:14-61`).
- $D_j^{\rm cov}(U)(x,y)=\sum_{r\equiv x-y}(\text{temporal spin sign of }r)\,D_j(r)\otimes\overline{\operatorname{Ad}U}(x,y;r)$, average over the 24 coordinate-order shortest paths, $\lVert D_j(r)\rVert\le4e^{-\sigma|r|_1}$, $\sigma=(2^{21}\pi^2)^{-1}$; $D_0^{\rm cov}=D_W(0;U)$ (`cfr:14-45`).
- $V_j$: "Every scalar term, every even fermion degree, current mass coefficient and declared marked interaction" (`coe:32-33`); $V_0=0$ is the bare-zero Wilson input (`coe:35-37`). At later steps membership of the physical output is "a separate induction obligation" (`coe:39-42`).
- Coordinates: staircase $E(\bar U)$ (internal links of a cell $=1$; the 27 boundary links in a direction $=$ the coarse link; every one of the 81 averaging paths equals $\bar U$); 80 forest links per cell = Haar orbit variables; 244 nonforest links per cell, $U_e=E_e(\bar U)\exp(iu_e^a\sigma^a/2)$ (`cgh:63-79`).
- $\mathcal S_j(u;\bar U)=S_j(E(\bar U)e^{iu})-g^2\sum_{\text{coarse links}}\big[\log K_{3,1,g}(\bar U\mid E(\bar U)e^{iu})-\log\tfrac{e^{4/g^2}}{Z(4/g^2)}\big]$ (`cgh` (6)).

**Hypotheses.**
(H1) Coarse field: $\sup_{\bar p}\lVert\mathbf 1-\bar U_{\bar p}\rVert\le\delta\le\delta_*=\min\{\delta_c/4,\delta_f/8,r_*/(4BF)\}$, with $r_*=\min\{s_*/8,(8BB_3)^{-1},\rho_f/32,\delta_f/128,1/16\}$ (`csm` (3)); $\delta_c\le\min\{1,[96M_gR(A_3+1)]^{-1}\}$, $0<g\le1/4$, $g^2\le(691200M_g)^{-1}$, $M_g=2723675232$ (`cgh` (11)–(12)); fermion threshold $\sup_p\lVert\mathbf 1-\operatorname{Ad}U_p\rVert\le\delta_{\rm curv}=\{4M_fR[72S_1(e^{-\sigma})+288]\}^{-1}$, $M_f=4374\pi^2$ (`cfr` (6)–(7)). Holonomies arbitrary; every finite torus compatible with the cell partition (cover-to-quotient lemma, `cgh:230-234`, `cfr:89-94`).
(H2) Input norm $\epsilon$ of $V_j$: finite connected support representations on the fine lattice, weight $e^{1024a|Y|}$, exterior coefficient radius $h=1+2\sqrt\Lambda+\Lambda(2\sqrt3\,Q+1)$ ($Q=9e^{1152a}$), fine relative-coordinate radius $2r_*$, coarse analytic coefficient norm, supremum over compact forest variables and fixed root frames; $1024a<\min\{\text{support exponent},\sigma_f/8\}$ (`coe:44-63`, (8)).
(H3) $0\le\epsilon\le\epsilon_0$, $0<g\le g_0$ with $\epsilon_0,g_0$ of `coe` (18); source marks at radii `coe` (16c).

**Conclusions.**
1. Gauge Hessian (`cgh` (16), (18), (21)): $\mathcal S_j''(0;\bar U)\ge\tfrac1{2M_g}$, $\lVert\mathcal S_j''(0;\bar U)^{-1}(e,e')\rVert\le4M_ge^{-\tau\operatorname{dist}(e,e')}$, $\lVert\mathcal S_j'(0;\bar U)\rVert_\infty\le F\delta_c$.
2. Lifted fermion reference $L_j(U)=D_j^{\rm cov}(U)+Q_3(U)^\dagger Q_3(U)$ (`cfr` (15), (16), (18), (19)): $\operatorname{Re}L_j(U)\ge\tfrac1{4M_f}$, $\lVert L_j(U)^{-1}\rVert\le4M_f=17496\pi^2$; on the complex polydisc of radius $\rho$ (`cfr` (16)): $\lVert L_j^{-1}\rVert\le8M_f$, $\lVert L_j^{-1}(x,y)\rVert\le16M_fe^{-\vartheta\operatorname{dist}(x,y)}$; $\log\frac{\operatorname{Pf}(CL_j)}{\operatorname{Pf}C}=\tfrac12\int_0^1\operatorname{Tr}[L_{j,t}^{-1}(L_j-1)]dt$, $L_{j,t}=(1-t)+tL_j$.
3. Stationary mean (`csm` (4)–(6)): unique $u_*(\bar U)$ with $\nabla\mathcal S_j(u_*;\bar U)=0$ in $\lVert u\rVert_\infty\le r_*$, $\lVert u_*\rVert_\infty\le2BF\delta\le r_*/2$. The equation contains the kernel denominator and neither the Haar Jacobian nor any fermionic term (`csm:73-76`).
4. Whitening (`coe:65-141`, (2)–(4), (3a)): $H_*=\mathcal S_j''(u_*;\bar U)$, $T_*=H_*^{-1/2}$, $u=u_*+gT_*\phi$; $\text{GOOD}=\{|\phi_e|_{\mathbb R^3}\le R=g^{-1/8}\ \forall e\text{ nonforest}\}$; Jacobian $g^{3N_f}\det T_*$, $N_f=244V_c$; quadratic action $\phi^T\phi/2$;
$$\Big\{\sup_{e,a}|v_e^a|\le\tfrac{gR}{\sqrt3B_{\rm half}}\Big\}\subseteq\text{GOOD}\subseteq\Big\{\sup_{e,a}|v_e^a|\le B_{\rm sqrt}gR\Big\},\qquad v=u-u_* .$$
5. Majorana completion at $U_*=E(\bar U)e^{iu_*}$ (`coe:143-188`, (5)–(7)): $L_*=D_j^{\rm cov}(U_*)+Q_3^\dagger Q_3$, $G_*=L_*^{-1}$, $D_{{\rm out},*}=3-3Q_3G_*Q_3^\dagger$, factor
$$3^{-6V_c}\frac{\operatorname{Pf}(CL_*)}{\operatorname{Pf}C}\exp\Big[-\tfrac12\chi^TCD_{{\rm out},*}\chi+\sqrt3\,\eta_*^TG_*Q_3^\dagger\chi-\tfrac12\eta_*^TG_*C^{-1}\eta_*\Big],\qquad\lambda=\xi+\sqrt3G_*Q_3^\dagger\chi-G_*C^{-1}\eta_* ,$$
$\operatorname{cov}(\xi)=G_*C^{-1}$; the variation $-\tfrac12\lambda^TC[D_j^{\rm cov}(U_*e^{igT_*\phi})-D_j^{\rm cov}(U_*)]\lambda$ is put in the interaction, rooted norm $\le C_Dh^2s_g$, $s_g=2B_{\rm sqrt}g^{7/8}$ (`coe` (10)). "In general $D_{{\rm out},*}$ is not $D_{j+1}^{\rm cov}(\bar U)$" (`coe:166-168`).
6. After the fine Majorana integration (`coe` (11)–(16b)): with $\epsilon_F=C_{\rm sub}\epsilon+c_Dg^{7/8}$, $16B_f\epsilon_F\le1$, the even exterior-valued interaction $W=\sum_YW_Y$ satisfies
$$\sup_x\sum_{Y\ni x}e^{4a|Y|}\lVert W_Y\rVert\le c_Gg^{5/8}+c_Hg^{7/8}+2C_F\epsilon_F,\qquad\lVert W_{\rm source}\rVert_{{\rm root},4a}\le100C_{\rm sub}\Lambda(Q+1)(r+r^2),$$
$W_{\rm source}=\sqrt3\eta_*^TG_*Q_3^\dagger\chi-\tfrac12\eta_*^TG_*C^{-1}\eta_*$ kept inside the forest Haar integral; output fermion radius 2. Constants $C_{\rm sub},B_f$ (8), $C_D$ (9), $c_D$ (11), $C_F$ (12), $c_G=8C_{\rm sub}B_3B_{\rm sqrt}^3$ (14), $c_H=256C_{\rm sub}r_*B_{\rm sqrt}e^{2a}$ (15).
7. Product integration (`coe:418-461`, (17)–(18)): under the single product measure of the $N_f$ normalized Gaussian balls and the $80V_c$ nonroot forest Haar measures, if the two bounds of item 6 sum to $\le\epsilon_{\rm P}=\min\{a/16,1/16\}$, the logarithm of the normalized product integral of $e^{W+W_{\rm source}}$ has a connected support representation at weight $e^{a|Y|}$ of norm $\le2\times$(that sum), scalar term and every source coefficient included.
8. GOOD output $=$ (connected exponential of item 7) $\times$ (`coe` (19)–(20)), $p_R=\operatorname{erf}(R/\sqrt2)-\sqrt{2/\pi}\,Re^{-R^2/2}$, $J(u)=[\sin(|u|/2)/(|u|/2)]^2$:
$$\Big[\frac{e^{4/g^2}}{Z(4/g^2)}\Big]^{4V_c}\frac{g^{3N_f}}{(16\pi^2)^{N_f}}(2\pi)^{3N_f/2}\det T_*\,p_R^{N_f}\,e^{-\mathcal S_j(u_*;\bar U)/g^2}\prod_{e\ \rm nonforest}J(u_{*,e})\cdot3^{-6V_c}\frac{\operatorname{Pf}(CL_*)}{\operatorname{Pf}C}\exp\big[-\tfrac12\chi^TCD_{{\rm out},*}\chi\big].$$
Constants independent of volume and step label. Mass interval: none separate; the reference is massless and the mass coefficient is part of $V_j$ (`coe:32-37`).

**Not concluded** (`coe:509-514`): "The output is not claimed to lie in the same small input ball at the next step. Its comparison with $S_{j+1}$, $D_{j+1}^{\rm cov}$, its running coupling and relevant mass, and the iteration of analytic/fermion radii belong to the separate induction." Radius loss: "The input fermion radius is much larger than the output radius; its recurrence is not claimed" (`coe:222-223`); support exponent $1024a\to a$.

---

## 6. Complement theorem (C12)

Sources: NOTE `s40c/compact/uniform_interacting_compact_component.md` (`uic:n`); `s40c/quartic/exact_tagged_history_and_scale_norm.md` (`eth:n`); `s40c/extraction/global_stabilized_majorana_reference.md` (`gsmr:n`). CATALOG `cat:2266-2281`.

**References.** Positive gauge reference with simultaneous cut gap $h=c/13632$, $c=\alpha/722$, $s_0=\min\{1/15360,\sigma_+/96\}$ (`uic` (1)). Stabilized Majorana reference (NOTE, `s40c/extraction/global_stabilized_majorana_reference.md:40-102,128-192`, cited as `gsmr`): with $K=R[72S_1(e^{-\sigma})+288]$, $P=6(12R+3)^4$, $w_R=24R+9$,
$$V(x;U)=M_fK^2\sum_{|y-x|_\infty\le6R+1,\ \mu<\nu}\big[3-\operatorname{Tr}_{\mathbf 3}\operatorname{Ad}W_{y,\mu\nu}\big],\qquad0\le V\le4M_fK^2P,\qquad D_j^+(U)(x,y)=D_j^{\rm cov}(U)(x,y)+\delta_{xy}V(x;U)\ (j\ge1),\quad D_0^+=D_W(0;U),$$
$$\operatorname{Re}[D_j^+(U)+Q_3(U)^\dagger Q_3(U)]\ge\tfrac1{2M_f}\ \text{for every real compact }U;\qquad|m|\le\tfrac1{8M_f}:\ \operatorname{Re}L_j^+\ge\tfrac1{4M_f},\ \lVert(L_j^+)^{-1}\rVert\le4M_f,\ L_j^+=D_j^++m+Q_3^\dagger Q_3$$
on the complex polydisc of radius $\rho$ (`gsmr` (12)); "Every change of reference is retained with its opposite sign in the full interaction" (`gsmr:11-12`); "A running mass outside this stated interval has not been admitted by this theorem" (`gsmr:163-165`). Mass domain used by the component: $|m|\le1/(8M_f)$, $M_f=4374\pi^2$ (`uic:59`). Earlier variant of the same device: `s40l/review/all_compact_curvature_gap.md:60-99` (`accg`), bounds in `s40l/README.md:23-33`.

**Input class** (`uic:170-219`, §3; `uic:781-879`, §10). A sum of connected local functions, before any fine Berezin or gauge integration, even in the combined fine and external Grassmann algebra, such that
(a) at fine fermion radius $h_{\rm fine}=\sqrt{2\Lambda}+\Lambda(432\sqrt3+1)+1$, the chosen source radii, support exponent $1024a$, and fine gauge component radius $r$ in $U_e=U_{*,j,e}(z)e^{iv_e\cdot\sigma/2}$: GOOD joint analytic rooted norm $\le\epsilon_V$;
(b) on the full compact cycle and its guarded contour neighbourhood: the sum of the separate canonical coefficient envelopes has rooted norm $\le B_V$.
"These are two conditions on unintegrated local functions. The second is not inferred from the first" (`uic:213-214`). Members: $V_0=0$; at every depth the opposite stabilizing quadratic, with $B_V=1+4C_{\rm curv}e^{12\rho_f}$, $\epsilon_V=\epsilon_{\rm P}/27$, $C_{\rm curv}=9C_{\rm guard}h_{\rm fine}^2M_fK_f^2P_f(w_R+1)e^{4a_{\rm Maj}(w_R+1)}$ (`uic` (53)–(55)).

**Parameters fixed before $g$** (`uic` (9), (13), (14), (17), (26), (31)): support parameter $a$; $A_f=2^{24}(1+a^{-1})^3e^{32a}S_a^4$; $\epsilon_{\rm P}=\min\{1,8a,\tfrac1{32B_f},\tfrac a{16A_f},\tfrac{u_0}{8A_f}\}$; GOOD angle $r$ independent of $g,j$ (17), Gaussian cutoff $R=r/g$; source radius $r_\eta=N_\eta e^{-36a_{\rm Maj}}/2916$; length cutoff $L(g)=\lceil\max\{l,4N+8,8+\tfrac4{m_t}\log\tfrac{B_T}{g^8}\}\rceil$. Coupling interval (`uic` (45)):
$$0<g\le\min\Big\{\tfrac14,\ g_R,\ (\epsilon_{\rm P}/27)^{1/6},\ \Big[\frac{\delta_0r^2}{16p\log(27e^{20736a}2^{366/p}/\epsilon_{\rm P})}\Big]^{1/2}\Big\}.$$

**Conclusion** (`uic` (46), (50), (52)). Primitive charge at exponent $256a$:
$$\epsilon_{\rm prim}\le G(r)+H(r)+M(r)+S(N_\eta)+Q(\theta)+P_{\rm tail}(g)+I(\epsilon_V)+T_{\rm hard}(g)+R_{\rm bad}(g)\le\epsilon_{\rm P},\qquad R_{\rm bad}(g)\le\tfrac{\epsilon_{\rm P}}9e^{-b_R/(2g^2)},\ b_R=\tfrac{hr^2}{2\pi^2}.$$
For every admitted input, every depth $j$, every compatible finite volume, every allowed real coarse centre and holonomy, with $W_{\rm full}$, $W_{\rm GOOD}$ the normalized connected logarithms (same exact external reference) of the complete compact integration and of its GOOD part:
$$\lVert W_{\rm full}-W_{\rm GOOD}\rVert_{\sigma/2}\le\frac{32\sigma A_f}{u_0}R_{\rm bad}(g)\le\frac{32\sigma A_f\epsilon_{\rm P}}{9u_0}\exp\Big[-\frac{hr^2}{4\pi^2g^2}\Big]\le\frac{4\sigma}9\exp\Big[-\frac{hr^2}{4\pi^2g^2}\Big],$$
norm = complete joint coarse Taylor, retained Majorana (radius 2), original-source and support norm, scalar coefficient included.

**History and scale accounting** (`eth` (7)–(12), (15)–(20)). Marked operator $\mathcal T_j(t_j)\rho=\int d\nu_j(U\mid\bar U)\,P_j(U,\bar U;t_j)\,\mathbb E_\zeta\rho(U,3^{-1/2}Q_j^\dagger\chi+\zeta;\eta)$, $P_j=\prod_x(\mathbf 1_{{\rm GOOD},j,x}+t_{j,x}\mathbf 1_{{\rm BAD},j,x})$; $\lVert\mathcal T_j(t_j)\rho\rVert_{{\rm C10};w_j=e^{\delta_j}}\le e^{\delta_jV_{j+1}}\lVert\rho\rVert_{\rm C10}$; envelope recursion $k_{j+1}=81k_j+\delta_j$. For every admitted sequence of current inputs with $g_j^{-2}\ge G+\kappa j$ ($G\ge g_0^{-2}$, $\kappa>0$), $K_{\rm bad}=\tfrac{32\sigma A_f\epsilon_{\rm P}}{9u_0}$, $b_{\rm bad}=\tfrac{h_{\rm cut}r^2}{4\pi^2}$:
$$\sum_{j=0}^{J-1}\lVert W_j(1)-W_j(0)\rVert_{\rm C11}\le K_{\rm bad}e^{-b_{\rm bad}G}\frac{1-e^{-b_{\rm bad}\kappa J}}{1-e^{-b_{\rm bad}\kappa}} .$$
"The direction of the index in (17) is not a beta-function assertion" (`eth:394`).

**Not concluded** (`uic:772-779`; `cat:2281`): membership of physical outputs in the admitted sequence; a tuned trajectory; gluing of differently based marked partitions (`eth:66-70`).

---

## 7. Extraction theorem (C13)

Sources: NOTE `s40c/extraction/full_output_finite_cutoff_extraction.md` (`fofe:n`); `s40c/compact/complete_coarse_analytic_first_step.md` (`ccafs:n`); `s40c/extraction/complete_reference_budget.md` (`crb:n`). CATALOG `cat:2457-2472`.

**Input.** The complete normalized first-step output logarithm (first Wilson block, $|m|\le1/2592$, retained fermion radius 2: `ccafs:25-28`), with coefficient norm $\epsilon$ at coarse radius $\rho>0$, support exponent $4a$, positive source radii, including the scalar reference, Gaussian determinant, fine Pfaffian and retained reference quadratic (`fofe:13-19`). First-step analytic output: `ccafs` (12), (15)–(16) (seven primitive terms each $\le\epsilon_0/7$, $r=g^{7/8}$, $R=g^{-1/8}$, connected logarithm of norm $\le\sigma/2$ at exponent $\sigma/2$). Budget (`crb` (23), lines 449-466):
$$\epsilon_{{\rm full},E}(g)=e^{4a_{\rm ext}}|k(g)|+81\Big[\epsilon_{\rm guarded}(g)+\frac{C_{\rm comp}\,472716\,e^{26244a}}{g^2}+\tfrac12L_E+\tfrac12C_{\rm comp}L_f+C_\chi\Big].$$

**Channels** (`fofe:25-79`): $1+6+40+21=68$: vacuum density; masses $\tfrac12\sum_x\chi^TC\Gamma\chi$, $\Gamma\in\{I,\gamma_0\gamma_1\gamma_2,\gamma_0\gamma_1\gamma_3,\gamma_0\gamma_2\gamma_3,\gamma_1\gamma_2\gamma_3,\gamma_0\gamma_1\gamma_2\gamma_3\}$; kinetic $\tfrac12\sum_x\chi^TC\Gamma\nabla^U_\mu\chi$, $\Gamma\in\{\gamma_\mu\}\cup\{\gamma_\mu\gamma_\nu\}_{\mu<\nu}$, four directions, symmetric covariant nearest-neighbour difference with temporal spin sign; curvature pairs $\sum_x\operatorname{tr}_{\mathbf 2}[F_p^{\rm clover}(x)F_q^{\rm clover}(x)]$ over unordered plane pairs. No coordinate-group reduction is imposed on the asymmetric forest block.

**Prescription and bounds** (periods $\ge9$; `fofe` (4)–(13)). Vacuum coefficient = scalar output at identity links / number of coarse sites; mass coefficient $=\operatorname{Tr}_{\rm spin,colour}(\Gamma^\dagger M(0))/12$; kinetic $=\operatorname{Tr}(\Gamma^\dagger\partial_{p_\mu}M(0))/(12i)$ ($M(p)$ = seam-corrected trigonometric interpolant of the source-free retained quadratic at identity links); gauge coefficients = inverse of the exact $21\times21$ response matrix (determinant of the integer matrix $-10742059174401492185948648034777600$; twenty $[t^2]$ tests plus one $[t^4]$ test with response $-13/128$ on $(01,23)-(02,13)+(03,12)$) applied to Taylor tests $U_e(t)=\exp(tk_eT)$, $T=-i\sigma_3/2$:
$$|\text{each mass coefficient}|\le\frac\epsilon2,\qquad|\text{each kinetic coefficient}|\le\frac\epsilon{2a},\qquad\sum_{21}|\text{gauge coefficient}|\le81\epsilon\Big(\frac{462}{\rho^2}+\frac{30}{\rho^4}\Big),$$
$$\lVert\text{remainder}\rVert_{a,2,\rho,\text{all marks}}\le\epsilon\Big[2+72e^a+\frac{4320}ae^{3\rho+2a}+101250\,e^{12\rho+17a}\Big(\frac{462}{\rho^2}+\frac{30}{\rho^4}\Big)\Big],$$
$$\lVert\text{retained degrees}\ge n\rVert\le(h_\chi/2)^n\epsilon\ (n\ge3),\qquad\lVert\text{source-free degrees}\ge4\rVert\le(h_\chi/2)^4\epsilon\qquad(0<h_\chi\le2).$$
Small tori: separate dependent-basis prescription with constant $C_{\rm small}(\rho)$ (`fofe` (14)–(18)). Chern–Simons: four degree-three channels excluded only for bulk cover coefficients by the summed Ward argument (`fofe:412-428`; `s40c/extraction/summed_scalar_ward_and_chern_simons.md`, not opened).

**Not concluded** (`fofe:21-23`, `405-410`): "It proves a bounded exact remainder, not an improvement of its engineering dimension or a next-step contraction"; no mass tuning, no continuum limit, no next-input membership.

Related closed packets (CATALOG): C07 generated rooted four-gluino bound $48C_0S_\gamma^5g^2$ (`cat:1734`; `s40f/quartic/complete_compact_quartic.md:218`); C08 $Z_m\ge e^{-12\beta V}(m+1)^{6V}$, $m_N=N^{-N^5}$ (`cat:1895`; `s30w/axial_mass/thermal_mass_endpoint.md:129-130,246`); C09 one-loop coefficient (§9, item 14).

---

## 8. Open gates: catalog text and named obstructions

Fields quoted verbatim from `M:cat`. Where the Wilson block of an entry has no "Remaining condition:" line, the entry's "Current gap or scope boundary" and "Wilson–Majorana assessment" are the catalog's statement of what remains. Obstruction labels G*nn* are from `M:obs` ("Related milestones" lines); titles in §8.13.

### 8.1 B08 — Nonperturbative zero soft-gluino-mass trajectory (`cat:1073-1102`; Wilson: open)
Full credit requires (`:1085-1087`): "1. Specify a gauge-invariant renormalization condition defining the soft gluino mass and prove the required bare trajectory exists in the interacting theory. 2. Wilson: control additive tuning and show the critical hopping trajectory stays in a domain where the needed locality and physical-source estimates apply. 3. Native: …"
Current gap (`:1091`): "The fine native massless measure and strong same-cutoff mass-removal bounds exist; the critical renormalized trajectory and its common local continuum identification remain unproved."
Next concrete action (`:1093`): "Fix one nonperturbative soft-mass renormalization condition and derive its response under the actual joint blocking, retaining the four-gluino terms."
No Wilson assessment paragraph. Dependencies: B01, C13, A09. Obstructions: G24, G27, G32.
FRONTIER (`F69:cc/README.md:62-103`): flat reducing channel, $b=3^j$: $D_b(0;m)=\frac{2bm}{2+(b-1)m}$, $D_b(0;m)^{-1}-\frac{1-b^{-1}}2=\frac1{bm}$; pole at $m=-2/(b-1)$ (at $b=6561$: $m=-1/3280$, inside the old signed interval); $|D_b(0;m)|\le\tfrac1{2592}\iff-\tfrac2{5185b-1}\le m\le\tfrac2{5183b+1}$; "A fixed-order bound $|m|\le C(K/\log N)^p$ alone does not imply this when $b=RN/\ell$"; recentering price $(1+|m|h_{\rm fine}^2)^6$; singleton mass compensator norm $6|m|h_{\rm fine}^2e^{1024a}$, admitted if $|m|\le\epsilon_{\rm P}/[162h_{\rm fine}^2e^{1024a}]$.

### 8.2 B09 — A common admissible trajectory for chirality, positivity and source control (`cat:1104-1132`; open)
Full credit requires (`:1116-1118`): "1. Prove the massless/coupling trajectory simultaneously satisfies the actual locality, source, positivity or asymptotic positivity, and quantum chiral-identity hypotheses used downstream. 2. Track the chosen finite-volume, infinite-volume, antiperiodic thermal and periodic parity-trace prescriptions explicitly. … 3. …"
Current gap (`:1122`): "No common physical critical family with this conjunction is established on any route."
Next concrete action (`:1124`): "Intersect the explicit parameter ranges and compare source norms after the actual physical rescaling; estimate any mismatch rather than assuming the intervals overlap."
Dependencies: B02, B05, B08, C16. Obstructions: G23, G24.

### 8.3 C14 — Control the retained massless source sectors under the full gauge law (`cat:2577-2617`; partial)
Full credit requires (`:2589-2591`): "1. Prove the physical-resolution infrared/source integrability estimate actually needed for the chosen observables and blocking norm. 2. Retain near-zero quartets and topological saturation; use weighted source coefficients or a valid low-moment/resolvent criterion. 3. For the chiral-pair route, control the near-zero expectation ratio and separated profile factor, or replace that route by another proved normalization mechanism."
Current gap (`:2597`): "Prove the physical normalized source and composite estimates on a mass domain containing the interacting critical trajectory; control any absolute-to-signed partition ratio or replace that comparison by a valid same-measure mechanism."
Wilson–Majorana assessment (`:2615`): "Actual hierarchical physical mean-source rows have complete normalized bounds at nonnegative bare mass, using an explicit conditional gauge density and local inverse moments. Every fixed finite source degree, gauge spectator and saturation sector is retained, and all auxiliary gauge histories obey the exact contact dictionary. The stated bounded-row nonempty coefficients vanish along the specified nonnegative-mass sequence. Signed negative mass retains the absolute-Pfaffian density estimate, but the physical normalization comparison and the required critical conditional/composite bounds remain unproved."
Outside this credit (`:2617`): "Completion from an identity-background marginal tail, a positive auxiliary law, or a bounded-row mean-source theorem alone.; An interacting critical trajectory or complete continuum hierarchy."
Additional hypotheses to track (`:2595`): "PR79 at 41ca9f2… proves explicit polynomial-spectator duality for all original source coefficients, quantitative convergence, full history and cross-level contacts. The scalar supremum-only norm still equals the absolute-to-signed partition ratio; uniform critical physical-word membership remains unproved. … PR87 at ca4c1a2… gives an allowed flat-holonomy full-coordinate Hilbert mean witness and an abstract positive-transfer/full-fermion-algebra history-variation counterexample. The latter is not a Wilson realization. Full-source norm comparisons require the stated support costs and identical coefficient/background aggregation; physical critical normalization remains open."
Dependencies: C08, C10. Obstructions: G01, G04, G06, G07, G11, G15, G16, G22, G26, G27, G28, G31, G32, G33.
NOTE (`s35f/sources/signed_mass_transfer_boundary.md` (4), (6), (7), lines 48-113): for $m=-\delta$, $0\le\delta\le1/2592$: $(1-\delta)^{6V}Z_{\rm sector}(0)\le Z_{\rm sector}(-\delta)\le Z_{\rm sector}(0)$ and $Z_{\rm static}(-\delta)/Z_{\rm physical}(-\delta)\le d(1-\delta)^{-6V}$ (uniform only if $\delta V\le C$).
FRONTIER (`F69:cc/README.md:105-118`): at every fixed cutoff $\sup\{|\langle O\rangle_m|:O\text{ smooth, real, gauge invariant},\lVert O\rVert_\infty\le1\}=Z_{\rm abs}(m)/Z_m$; "The ratio is **not** proved to diverge."

### 8.4 C15 — Close one complete quantitative physical blocking step (`cat:2674-2712`; open)
Full credit requires (`:2686-2688`): "1. Combine small-field integration, its complement, massless source control, and operator extraction into one theorem for the same actual regulator. 2. Show that every output parameter and interaction satisfies the stated next-step input hypotheses with explicit constants. 3. Preserve the declared source normalization, gauge covariance, and axial/breaking law under the same step."
Current gap (`:2694`): "Combine the proved C11/C12/C13 components with C14 critical physical-source normalization in the same actual Wilson step, then verify every output parameter, full interaction envelope, source weight and next-input radius."
Wilson–Majorana assessment (`:2712`): "The complete C11 small-field operator, C12 interacting compact complement with exact history/scale accounting, and C13 full-output extraction are available at their explicit scopes. C14 critical physical-source normalization and every actual output-to-next-input condition remain unproved."
Additional hypotheses to track (`:2692`): "PR79 at 41ca9f2… proves exact all-21-channel positive completion, a coupling-scaled global input envelope with strict positive rare margin, the actual frozen-Gaussian next-input residual and sharp twelve-coordinate fermion-radius transfer. The GOOD norm, actual residual coefficient estimates, complete coarse composition, physical normalization and trajectory membership remain independent requirements. No C15 completion follows.; PR87 at ca4c1a2… certifies, in the original spinor basis on the full thermal 12^4 lattice, that the proposed canonical conditional-mean row norm is strictly above 7 sqrt(3)/12, with a stated nearby complex domain. This rules out that uniform contraction hypothesis; it does not rule out C15. An invariant norm would require its complete locality, analytic-background, source-shift and physical-normalization proof."
Dependencies: C11, C12, C13, C14. Obstructions: G03, G05, G09, G18, G29, G33, G34, G35.
FRONTIER (`F69:cc/README.md:137-148`): "The unresolved C15 estimate is still the complete **physical** output in its next input norm: actual running coefficients, the compensated scalar and higher-fermion remainder, the required fine source radius, and normalized sources on the interacting critical mass trajectory. … Neither supplies critical signed source normalization or nonlinear irrelevant contraction."
FRONTIER (`F68:c15/README.md`): classical action $A_j$ := minimum over original compact gauge histories of the Wilson action plus transition costs $4(a_e-q_e)$, $a_e=\sqrt{\det M_e}$, $q_e=\operatorname{Tr}(V_e^{-1}M_e)/2$ (`:43-53`). One-axis quartic coefficient at every depth (`:222-235`, eq. (6)); in particular $P_j(w,w)=-w^4/(96\cdot81^j)$. The references of `research/stage40_20261124/reference/positive_compact_reference.md` and `s35f/compact/loop_reference_realization.md` coincide on the Cartan test fields and have one-axis quartic jet $-\tfrac1{24}\sum_XF_X^3(K_jF)_X+\tfrac1{32}\sum_XF_X^4$ (`:255-268`); "an arbitrary g-dependent single-plaquette class-function completion and arbitrary common stiffness cannot give a uniform next-step scalar residual" (`:280-312`). Trial repair $\Delta S_j$ (`:314-370`, eq. (8)) with $S_j^++\Delta S_j\ge(c/2)S_W$, $c=(2/\pi)^{12}/722$; "(8) is a reference change only. In the physical density the opposite scalar compensator must be retained exactly … Its real bound does not make that compensator uniformly small as g decreases" (`:421-431`). Sixth order: "The same reference is proved to fail at sixth order, even after arbitrary single-plaquette class functions and common stiffness are added, for each fixed damping parameter" (`:30-33`; `F68:c15/sixth_order_response.md:189-215`).

### 8.5 C16 — Construct the ultraviolet running-parameter trajectory (`cat:2737-2761`; open)
Full credit requires (`:2749-2751`): "1. Solve the relevant/marginal recursion with an explicit renormalization condition at a fixed physical scale. 2. Prove bounds for its nonperturbative remainder and show the coupling remains in the domain required by the one-step theorem. 3. Relate each tuned bare parameter to the fixed physical data; an arbitrarily chosen logarithmic coupling path alone is insufficient."
Current gap (`:2755`): "The coefficient six supplies a perturbative guide. It does not establish the interacting renormalization trajectory."
Next concrete action (`:2757`): "Solve the coupled relevant and marginal parameter recursion with fixed physical renormalization conditions, explicit remainder bounds, and a nontrivial interacting scale."
Scope restriction (`:2761`): "Existence/control of the running mass recursion is here; proving that its selected trajectory realizes the required chiral critical surface belongs to the separate mass/chirality gate."
Dependencies: C09, C13, C15. Obstructions: G24, G25, G33.

### 8.6 C17 — Uniform analytic induction through arbitrarily many ultraviolet steps (`cat:2767-2787`; open)
Full credit requires (`:2779-2781`): "1. Establish the initial hypotheses and iterate the complete quantitative one-step theorem with constants independent of the initial cutoff and number of steps. 2. Control accumulated interactions, derivative losses, gauge-domain changes, and source rescalings. 3. Provide an explicit summable bound for all claimed remainder sequences in fixed physical units."
Current gap (`:2785`): "An identity at every scale has been proved; its coefficient estimates are not uniformly closed as the number of scales grows."
Next concrete action (`:2787`): "Prove an induction with constants independent of the ultraviolet cutoff and summable remainders for the physically normalized source functionals."
Dependencies: C15, C16. Obstructions: G14, G21, G25, G33, G35.

### 8.7 C18 — Vacuum normalization and normalized source ratios along the induction (`cat:2795-2827`; open)
Full credit requires (`:2807-2809`): "1. Extract the extensive vacuum contribution and bound the remaining normalization in the same scale induction. 2. Show that normalized retained source functionals inherit the stated uniform bounds after all gauge and fermion integrations. 3. Prevent an uncontrolled exponential-in-volume numerator/denominator loss from re-entering physical observables."
Wilson–Majorana assessment and Remaining condition (`:2825`, `:2827`): "Existing partition and local-sector estimates are valuable inputs but do not by themselves yield normalized continuum source control."
Next concrete action (`:2815`): "Prove the numerator/partition cancellation or ratio estimates that preserve normalized physical source bounds along the full scale induction."
Dependencies: C14, C17. Obstructions: G16, G18, G22, G27, G28, G32, G33.

### 8.8 D01 — Physical two-point convergence after the actual gauge integral (`cat:2842-2872`; partial)
Full credit requires (`:2854-2856`): "1. For the specified renormalized gauge-invariant two-point family at fixed physical separation and volume, prove convergence as the physical spacing tends to zero under the actual common mass/coupling trajectory. 2. Control the full low-energy contribution as the physical window shrinks; combine it with the existing high-energy tail only after both limits are justified. 3. Keep the exact contact prescription and all retained physical test rows. Convergence of free cell spectral traces or smooth sampled backgrounds is insufficient."
Wilson–Majorana assessment and Remaining condition (`:2870`, `:2872`): "The native finite-resolution tail and resolvent reduction leave the all-field low-energy expectation unresolved; Wilson fixed-spacing operator bounds do not remove the spacing cutoff."
Dependencies: B09, C14, C17, C18. Obstructions: G04, G06, G07, G14, G15, G16, G22, G26.

### 8.9 D02 — Higher joint source coefficients at physical resolution (`cat:2904-2924`; partial)
Full credit requires (`:2916-2918`): "1. Obtain uniform physical test-space estimates for every fixed higher-order joint gauge/gluino source coefficient, including zero-mode saturation, and prove the corresponding cutoff convergence or tightness needed by D04. 2. Use the full Pfaffian-minor polynomial. Do not replace it by an absolute high moment of an individual propagator: a sixth absolute moment is already known to diverge at finite cutoff. 3. State dependence on insertion number, test seminorms and separation without hiding cutoff or volume factors."
Current gap (`:2922`): "Mass endpoints and exact all-degree transport are not uniform physical-spacing convergence of the full source hierarchy."
Next concrete action (`:2924`): "Prove the first genuinely four-source normalized continuum estimate with all exchange/contact cancellations retained, then formulate the fixed-degree induction."
Dependencies: D01, C17, C18. Obstruction: G14.

### 8.10 D03 — Distributional regularity and coincident extension (`cat:2936-2956`; open)
Full credit requires (`:2948-2950`): "1. Give uniform bounds by explicitly specified smooth-test seminorms so the limiting coefficients define distributions in all spacetime arguments. 2. Construct the required coincident extensions in one fixed renormalization scheme for the generating physical local-field family; demonstrate compatibility with the separated limits. 3. This does not earn the separate supersymmetry-current contact identities in E; it provides the analytic distributional setting for them."
Current gap (`:2954`): "Selected bare current subtraction formulas are preparatory evidence, not the complete renormalized physical hierarchy."
Next concrete action (`:2956`): "Specify a dense generating local-observable family and prove uniform continuity estimates on a chosen test-function topology."
Dependencies: D01, D02, C13, C17. No obstruction entry lists D03.

### 8.11 D04 — One common continuum hierarchy with consistent source identities (`cat:2964-2984`; open)
Full credit requires (`:2976-2978`): "1. Choose a single regulator sequence/subsequence on which every coefficient in a countable dense test family and every fixed source degree converges. 2. Extend by the D03 bounds and prove normalization, multilinearity, graded permutation relations, adjoints, and compatibility of overlapping source lists. 3. If only subsequential existence is proved, say so explicitly; uniqueness of every possible regulator sequence is not silently assumed."
Current gap (`:2982`): "No common physical-spacing continuum hierarchy has been established."
Next concrete action (`:2984`): "Build the countable hierarchy and demonstrate that all algebraic source identities pass to the same limiting sequence."
Dependencies: D01, D02, D03. No obstruction entry lists D04.

### 8.12 D05 — A nonzero interacting continuum witness (`cat:2990-3021`; open)
Full credit requires (`:3002-3005`): "1. At fixed noncoincident physical tests, establish a declared renormalized interaction witness whose continuum value is incompatible with the full relevant Gaussian/Wick hierarchy, using independently fixed two-point data and composite renormalization prescriptions, or an independently justified physical interaction observable that vanishes in every relevant Gaussian theory. 2. A nonzero connected correlator of composite operators is insufficient by itself … 3. Fix the coupling/scale normalization used to interpret the witness and exclude a limit supported only on coincident contacts. 4. A positive finite-cutoff chiral pair, a topological index, or a deliberately faster weak-coupling trajectory giving a zero limit does not meet the gate."
Wilson–Majorana assessment and Remaining condition (`:3019`, `:3021`): "The interacting logarithmic trajectory lacks the required nonzero separated limiting witness; the chiral-pair ratio and source-profile concentration remain dynamical."
Dependencies: D04, C16. Obstructions: G06, G12, G26, G31.

### 8.13 Obstruction titles cited above (CATALOG, `M:obs`, line of the heading)

| G | line | title (verbatim) |
|---|---|---|
| G01 | 7 | Do not require a uniform sixth moment of the raw massless propagator. |
| G03 | 33 | Do not identify the exact pushforward with the independently generated coarse native measure. |
| G04 | 45 | Do not restrict the proof to smooth or static comparison backgrounds. |
| G05 | 58 | Do not impose the original admissibility domain anew on every coarse edge product without accounting for the omitted image. |
| G06 | 71 | Do not interpret normalized analytic cell spectral traces approaching free values as an interacting continuum theorem. |
| G07 | 84 | Do not transfer the stabilized fine-operator gap to the physical massless Dirac operator. |
| G09 | 113 | Do not identify a local quantum master-action germ with the normalized compact gauge measure. |
| G11 | 138 | Do not equate a relative collar estimate or a small rough-cell fraction with a vanishing physical current defect. |
| G12 | 150 | Do not certify interaction from a nonzero connected correlator of composite fields alone. |
| G14 | 172 | Do not sum an inverse-logarithmic cell-scale comparison as if it were a convergent physical-scale construction. |
| G15 | 184 | Do not assume a single prescribed local box opens the physical gap for every exterior field. |
| G16 | 196 | Do not replace the full physical gluino endpoint by the scalar inverse or by a fixed-cutoff weak-coupling limit. |
| G18 | 225 | Do not assume the native massless Gaussian lies in a small-polymer neighborhood of the contact reference. |
| G21 | 265 | Do not identify repeated thin-edge coarse variables with stationary cell averages. |
| G22 | 282 | A positive complete-source mass envelope still needs its physical partition-ratio bound. |
| G23 | 296 | Use the actual thermal coordinate group and keep the temporal source seam. |
| G24 | 310 | The Wilson temporary-mass endpoint is distinct from interacting critical-mass tuning. |
| G25 | 323 | Keep finite matching constants and the order of limits in a one-loop compact match. |
| G26 | 337 | A local charge bound or a calculated neutral trial probability does not exclude unrestricted paired modes. |
| G27 | 349 | The nonnegative-mass real-probe domination has no automatic negative-mass extension. |
| G28 | 363 | A direct time-first physical average is not the actual hierarchical source row. |
| G29 | 378 | A flat-chart gauge Hessian gap cannot be asserted on every exceptional compact coarse field in the same forest coordinates. |
| G31 | 406 | A vanishing bounded-row mean-source hierarchy is not an interacting gluino witness. |
| G32 | 420 | Signed-mass transfer positivity does not provide a volume-uniform absolute-to-physical partition comparison. |
| G33 | 434 | A uniform small-field integration operator does not prove the interacting induction. |
| G34 | 447 | The microscopic coordinate group does not automatically act pointwise on the asymmetric forest block. |
| G35 | 460 | A small complete chart norm and a coercive reference do not by themselves control the compact complement. |

Quantitative content of four of them (CATALOG): G27 (`obs:353`): thermal $3^4$ lattice with central temporal twist, $m=-1/2592$, $t=1/864$: positive full Pfaffian and zero real-probe Pfaffian. G30 (`obs:395`, related to C07/C12): six-staple exterior for the 81-path map, kernel logarithm cost $16/(27g^2)$, conditional good-event suppression exponent $\ge616/(27g^2)$. G32 (`obs:424`): extensive factor $(1-\delta)^{-6V}$. G34 (`obs:451`): squared forest-coisometry difference $429056/114075$ under a microscopic coordinate transformation.

---

## 9. Structural differences from the October step

P = project (pointers as above). O = October (FORMAL where a Lean line is cited and was opened here; DIGEST otherwise).

1. **Block factor and cell geometry.** P: fixed $b=3$, cells $3X+\{0,1,2\}^4$ rooted at the corner $3X$ (`s30w/exact_blocking.md:12-14`). O: `Schedule.block : ℕ → Side`, `block_odd`, `block_large : 3 ≤ block m` (`YM/Lattice/Scale.lean:28-31`), `Fits.sameFactor`, `monotoneL`, `deep : J → ∞` (`YM/RG/History.lean:99-103`); coarse site ↦ `wrap f (count • lift x)` with "the canonical block uses the centered lift, and it commutes with reflections for an odd ratio" (`YM/Lattice/Subdivision.lean:9-11,29`). FORMAL.

2. **Averaging geometry.** P: 81 paths (connector–3 straight links–reverse connector) inside the union of neighbouring cells, equal weights $1/81$ (`s35f/gauge/averaged_compact_block.md:19-24`). O: patch of radius $(J+3)L$ around the block centre, `weight` = $J$-fold convolution of the uniform weight on the centred $L$-block (`YM/RG/Patch.lean:29-34,51,87-88`); `connector` = frame · $L$ straight links from patch point $y$ · inverse frame (`YM/RG/Block.lean:39-42`). FORMAL.

3. **Frames.** P: one fixed forest per cell; forest links become 80 Haar orbit variables per cell, root frame fixed (`coe:359-362`); no minimization, no tags. O: patch frame = minimizer of `score` (average of `price` of all `via` transports) in the branch `usesMin`, otherwise axial frame of a tag; `frameMass`, `eligible` (`YM/RG/Patch.lean:102-155`). FORMAL.

4. **Predictor.** P: the kernel is centred at the matrix mean $M$, not at a group element: $K\propto\exp[t\,\tfrac12\operatorname{Tr}(\bar U^{-1}M)]$ (`exact_normalization.md` (1)–(2)); "No matrix is replaced by its polar part and no logarithm or chosen mean group element enters" (`averaged_compact_block.md:45-46`). O: `best Y` = a minimizer of `bondCost Y u = Σ_x weight x * price (Y x * u⁻¹)`; `predict = if usesBest then best Y else Y r` (`YM/RG/Patch.lean:159-173`). FORMAL. DERIVED (both files; $M^\dagger M=(\det M)\mathbf 1$): for $SU(2)$ and $\det M>0$, $\exp[t\tfrac12\operatorname{Tr}(\bar U^{-1}M)]=\exp[t\sqrt{\det M}\,\tfrac12\operatorname{Tr}(\bar U^{-1}\hat M)]$ with $\hat M=M/\sqrt{\det M}$ the unique minimizer of $u\mapsto\sum_r\tfrac1{81}(1-\tfrac12\operatorname{Tr}(P_ru^{-1}))$; so P's kernel is a penalty kernel around the equal-weight chordal mean with field-dependent strength $t\sqrt{\det M}$.

5. **Penalty normalization.** P: denominator $Z(t\sqrt{\det M(U)})$ depends on the fine field and is kept as an interaction (`averaged_compact_block.md:57-58`; `cgh` (6), (8)–(9): Hessian correction row sums $\le86400g^2$). O: `noise β Q V = ∏ b, (penaltyZ β G)⁻¹ * penaltyWeight β (V b * (Q b)⁻¹)`, `penaltyZ β G = ∫ exp(-β·penalty·price v) dHaar`, a constant (`YM/RG/Block.lean:53,58,68-69`). FORMAL. Both strengths equal (inverse coupling)$\times\kappa$: P $4\kappa/g^2$ on $\tfrac12\operatorname{Tr}$; O `β * penalty` on `price`, with β the scalar of the input `Rep` (`Transfer`, `YM/RG/History.lean:223-227`).

6. **Branches of the kernel.** P: one formula on the whole compact space (including $\det M=0$). O: `density β U V = ∑ t, likelihood U t * noise β (prediction U t) V`, sum over site tags (frame root, axis order) and bond tags (patch point) with branch-dependent probabilities (`YM/RG/Block.lean:49-51,71-72`; `YM/RG/Patch.lean:148-155,173-180`). FORMAL.

7. **Lattice-symmetry covariance.** P: the forest block is not covariant under the microscopic coordinate group pointwise (G34, `obs:447-451`); thermal boundary conditions leave the spatial cubic group with time reflection (G23, `obs:296-300`). O: `BlockControl.symmetric` : `density β (pull s (embed b) U) (pull s b V) = density β U V` for all signed permutations `s` (`YM/RG/History.lean:120-128`); effective action averaged over `Signed` (`inChannels`, DIGEST 02 §5.2). FORMAL.

8. **Blocked variables.** P: gauge links and a Grassmann field; Berezin kernel with mean $Q(U)\lambda/\sqrt3$, precision $3C$ (§1.5). O: `push β F V = ∫ U, density β U V • F U ∂(prior G f)` over link configurations only (`YM/RG/Block.lean:77-79`). FORMAL.

9. **Background.** Same construction (DERIVED from `cgh:63-67` and `YM/PCalc/Chart.lean:35-36`): P's staircase $E(\bar U)$ and O's `replica g V` both set links inside a block to 1 and block-crossing links to the coarse link. P then solves the nonlinear stationary equation $\nabla\mathcal S_j(u_*;\bar U)=0$ with an explicit radius (`csm` (3)–(6)). O: `Critical` (real-analytic germ `f` with vanishing derivative of `tested` at `f x`, `YM/PCalc/Chart.lean:88-91`); "Gives no uniform radius for `L`, period or prior history" (DIGEST 03 §4(d), `YM/Analytic/Implicit.lean:11-13`), and the affine fluctuation mean `meanLog` (`YM/SectorNext/GAUSSIAN_SECTOR_CHANGE/Chosen.lean:72`).

10. **Fluctuation covariance.** P: $u=u_*+gT_*\phi$ with $T_*=H_*^{-1/2}$ the exact inverse square root of the full conditional Hessian (not finite range), identity Gaussian on product balls $|\phi_e|\le g^{-1/8}$ (`coe` (2)–(3)); in C12/C13 a finite positive polynomial covariance core with "its entire constant remainder … retained" (`uic:143-146`). O: $a=m(Y)+\beta^{-1/2}z$, $z\sim$ `cloud C` = `multivariateGaussian 0 C` (`…/Change.lean:63-71`, `…/Gaussian.lean:31`), $C$ = `fog` = `clouded (panels) (gram)` = symmetrized windowed inverse `½(per + perᵀ)` (`…/Chosen.lean:69`, `…/Windows.lean:67-70`), with `fog − gram⁻¹` exponentially small and `fog.PosDef` (`opaqueCost`, `…/Chosen.lean:102-110`). FORMAL.

11. **Small-field region.** P: defined by the fine fluctuation in whitened coordinates (C11: $R=g^{-1/8}$; C12: fixed angle $r$, $R=r/g$) and by an intrinsic coarse curvature bound with constants independent of $g$ ($\delta_*$, `csm` (3)); frozen real coarse base per chart, marked partitions of different bases are not glued (`eth:64-70`). O: `flags t U` = sites on a plaquette with `chord > t`, $t_m=\hat g_me^{(\log\log\hat\beta_m)^2}$ (`YM/RG/History.lean:79-83`; DIGEST 03 §1), applied to the argument of the effective density at every level.

12. **Representation of the effective density.** P: $\exp[-S_j(U)/g^2-\tfrac12\lambda^TCD_j^{\rm cov}(U)\lambda+V_j(U,\lambda)]$ with $S_j$, $D_j^{\rm cov}$ prescribed references (repeated free forms, covariantized) and $V_j$ everything else (`coe:23-42`); admitted class = (GOOD analytic norm $\le\epsilon_V$) ∧ (global envelope $\le B_V$) (`uic:191-219`). O: `Rep` = (`path`, `clip`, `activities`, `p`, `beta`, `v`), `eval U = exp (v·|Λ| − path.inChannels clip p beta U − activities.additive p U) * activities.gas p U` (`YM/RG/History.lean:165-179`), with `PathData` = rows + `loop`, `cubic`, `quartic` atoms (`YM/RG/PathActions.lean:150-154`), `metric_zero`, `loop_jets` (`:161-169`), $E_i(\mathbf 1)=0$ and vanishing affine log-Hessian for non-wrapping supports (`YM/RG/Activities.lean:70-75`), `KBound`/`EBound` (`:98-104`). FORMAL.

13. **Leading action matched or prescribed.** P: reference $S_j$ fixed in advance; the mismatch with the actual classical action stays in $V_j$ divided by $g^2$: the one-axis quartic jets differ (`F68:c15/README.md:253-312`), and after a reference change $\Delta S_j$ the compensator $+\Delta S_j/g^2$ is not "uniformly small as g decreases" (`:421-431`); budget $\epsilon_{{\rm full},E}(g)\ni C_{\rm comp}472716e^{26244a}/g^2$ (`crb` (23)). O: `ClassicalMatch` : for $j\le4$ the $j$-jets of `tested … (ρ x)` at level $m+1$ and of `mainTerm` at level $m$ agree (`YM/PCalc/Chart.lean:108-109`); `Kin.Planned.classicalPart`, `kinetic` (`YM/PCalc/Loop.lean:108-110`); the path data change with the level (`Recipe.path N m`, `YM/Shoot/Criteria.lean:67-68`). FORMAL.

14. **Coupling flow.** P: one-loop only, $[g_{3a}^{-2}-g_a^{-2}]_{\rm one\ loop}=-\tfrac6{(4\pi)^2}\log9+c_W-c_{\rm coarse}$, $-\tfrac{22}3+\tfrac43=-6$ (`s30w/ward/compact_one_loop.md` (9), (16), lines 216-220, 409-412); the scale theorem assumes $g_j^{-2}\ge G+\kappa j$ (`eth` (17)); C16 open. O: `slopeConstant = 11 * casimir / (24 π²)` (`YM/Gauge/Colors.lean:184`), `hatBeta m = bar + slopeConstant * scale m` (`YM/RG/History.lean:79`), `Transfer` : `|β(m+1) − β(m) − slopeConstant * log (block m)| ≤ drift` (`:223-227`), `Running`, `reaches : β N p 0 = bar` (`:229-240`). FORMAL.

15. **Number of tuned parameters.** P: symmetry-allowed terms include "a vacuum term, a scalar gluino mass, separate temporal/spatial gluino kinetic coefficients, and separate electric/magnetic gauge kinetic coefficients … The Wilson mass is allowed and receives additive relevant renormalization. No axial Ward identity removes it" (`compact_one_loop.md:423-433`); 68 extracted channels (§7). O: scalars of a `Rep` are `beta`, `v`; `Curve P T X` over $X\subset\mathbb R$; `Issues.initial` parametrized by $\beta\in$ `band a N`; `steps` selects by `floorBeta`, `ceilBeta` (`YM/Shoot/Criteria.lean:51-57,99-106`; `YM/Shoot/Reach.lean:57-58,112-116`); reset `residual … = (base x + d) * leg V + background V + add V x d − contrast H V x`, one scalar unknown $d$ (`YM/UVNext/COUPLING_RESET/Reset.lean:64-65`). FORMAL.

16. **Norms.** P: complex-analytic Taylor-coefficient norms in exponential link coordinates (radius $4\rho$, $2r_*$, $s$), exterior-coefficient radius for Grassmann variables, support weights $e^{a|Y|}$ in fine sites or connected-network length, supremum over compact forest variables (§3, §4, `coe:44-57`). O: `supBounds` : for healthy `U`, lists `l` of length ≤ `p.order` of left-increment directions with `dirBound`, `‖leftDerivs F l U‖ ≤ c` (`YM/RG/Masks.lean:164-166`), real, finite order $\ge6$; support weight $e^{\kappa\operatorname{cov}_B(X)}$ (DIGEST 03 §1–§2); "We don't use contour or perturbative semantics in the target" (`YM/RG/History.lean:22-23`). FORMAL.

17. **Loss per step.** P: support exponent $1024a\to a$ and fermion radius $h\to2$ in one C11 step; C13 "not … a next-step contraction" (`fofe:21-23`); envelope $k\mapsto81k$ (§4). O: constants of the conclusion at level $m$ are those of the calendar at level $m$; within a stage the derivative order, power, support exponent, width are identical in hypothesis and conclusion (DIGEST 03 §8.5, items 1–2, `Payment.lean:25-26`, `Criteria.lean:23-24`); margins $\delta_m/32$ against $\delta_m=\hat g_m^{11/5}$ (`allowance`, `YM/RG/History.lean:84`).

18. **Irrelevant-part smallness.** P: $\lVert V_j\rVert\le\epsilon_0$ with $\epsilon_0$ a fixed constant; the output bound $2[c_Gg^{5/8}+c_Hg^{7/8}+2C_F(C_{\rm sub}\epsilon+c_Dg^{7/8})+\lVert W_{\rm source}\rVert]$ is in a different norm (weight $e^{a|Y|}$, fermion radius 2) and the output "is not claimed to lie in the same small input ball at the next step" (`coe` (16), `:434-437`, `:509-514`). O: `allowance m = hatCoupling m ^ (11/5)`, `forcedAllowance m = exp(−monitor m ^ (1/5))` are both hypothesis and conclusion (`Conv`, `Lives`; `YM/RG/History.lean:84-85`; `YM/Shoot/Criteria.lean:74-79`). FORMAL.

19. **Large-field part.** P: one-step statement only, as a bound on $W_{\rm full}-W_{\rm GOOD}$ for inputs with a global coefficient envelope $B_V$ (§6); outside the proved coarse chart only the extensive C10 bound (`eth:339-343`). O: polymer gas `gas U = Σ_{b admissible} ∏_{i∈b} K_i U` carried in the representation at every level, `KBound` with budget $w_m$ (`YM/RG/Activities.lean:98-104`; DIGEST 02 §5.3).

20. **Positivity and normalization.** P: lifted Pfaffian $\mathcal W_f>0$, physical Pfaffian not sign-definite at $m<0$ (§3; G27); local logarithms on zero-free complex domains; C10 norm allows zero scalar coefficient; normalized observables require $Z_{\rm abs}/Z_m$ (§8.3). O: `gravity : Selected → m ≤ N → 0 < (rep N p m).eval U` (`YM/Next/WARD_BIN/Spin.lean:20`); `scalar H x = log (H x 1) / sites n`, `contrast` (`YM/UVNext/COUPLING_RESET/Reset.lean:50-51`); `flatRate = log (push Q.beta Q.eval 1) / |Site|` (`YM/Progress/DIRECTED_RECIPE/Recipe.lean:62-63`). FORMAL.

21. **Step statement and induction.** P: no theorem mapping an input class into itself (C15 open, §8.4); components C11, C12, C13 have different input classes (C11: $\epsilon\le\epsilon_0$ at weight $e^{1024a|Y|}$; C12: $(\epsilon_V,B_V)$ class with stabilized reference; C13: first step only). O: `Issues.advances` : every `Curve` at level $m+1$ with `Lives ∧ band` pointwise ↦ a `Curve` at level $m$ with `Lives ∧ Relays` (`YM/Shoot/Criteria.lean:102-106`); `races : G.Simple → (∀ N p, R.Issues N p) → Drifting a → ∃ T, R.Stays T ∧ (R.make T).Selected` (`YM/Shoot/Race.lean:67-68`); instances for `R : Factor A` (DIGEST 02 pointer-check row 25). FORMAL/DIGEST.

22. **Exact composition identity.** P: $\rho_{j+1}=\int d\nu_j\,\mathbb E_\zeta\rho_j$ with non-product reference marginal $\pi_j$ and non-factorizing conditional law (`exact_reference_transport.md` (1)–(3), (7)). O: `IsKernel` (density ≥ 0, total mass 1 in $V$), `push_integral`, `partition_eq` with product Haar `prior` at every level (DIGEST 02 §3, §7.2).

23. **Observables.** P: full source polynomial with Grassmann sources and gauge-dependent rows transported coefficientwise (`exact_blocking.md:148-155`). O: `Forest.pushing` requires `GaugeInvariant F` (`YM/Tree/Cut.lean:114-117`); `lawful_gi : Lawful → GaugeInvariant R.eval` (`YM/Push/SECTOR_MEASURE/Presented.lean:109`). FORMAL.

24. **Scale-dependent constants.** P: all constants "uniform in depth and volume", chosen before $g$ (`uic:72,166-168`). O: `Stage` constants indexed by $J(m)\to\infty$; `threshold`, `coverSize`, `monitor` functions of $\hat\beta_m$ (`YM/RG/History.lean:79-86,97-118`). FORMAL.

25. **Volumes.** P: every finite torus compatible with the cell partition for the gaps (cover-to-quotient); periods $\ge9$ or a separate prescription for extraction (`fofe:114,283-345`). O: `sizeT : 100 * (coverSize m + 1) ≤ side m p`, `fitsPatch : 100 * (patch.radius + 1) ≤ side (m+1) p`; `period_four` (`YM/RG/History.lean:109-110`; `YM/Lattice/Scale.lean:33`). FORMAL.

---

## 10. Where the fermion enters

Each item: a place in the project's packets where the Majorana field changes the gauge-sector argument.

1. $Q=Q(U)$: the Majorana block kernel depends on the fine links through 81 adjoint forest transports; all link derivatives of $Q$, $Q^\sharp$ enter every gauge vertex of the fine determinant ($L_r=(D_W)_r+\sum_sQ_s^\sharp Q_{r-s}$). `s30w/exact_blocking.md:12-22,66-76`; `s30w/fine/determinant_local_norm.md:265-286`; `s30w/fine/gap_and_locality.md:269-283`.
2. Gauge effective action receives $\log\mathcal W_f=\tfrac12\operatorname{Tr}\operatorname{Log}L$: vertices $F_1,\dots,F_4$, rooted bound $A$, extensive scalar in $[-6V\log M,6V\log10]$. `determinant_local_norm.md:10-63,176-311`.
3. Sign: only the lifted Pfaffian is positive; $\operatorname{Pf}(CD_W)/\operatorname{Pf}C=3^{-6V_c}\mathcal W_f\cdot\operatorname{Pf}(CD')/\operatorname{Pf}C$ with the last factor produced by the coarse integration and not sign-definite for $m<0$. `exact_blocking.md:157-169`; `determinant_local_norm.md:31-32`; `obs:349-353` (G27).
4. Zero modes: $D_W$, $D'$, $D_{{\rm out},*}$ are never inverted; the norm must admit vanishing scalar coefficient and saturated sources. `exact_blocking.md:129-155`; `s30w/joint_density_norm.md:38-39`; `coe:166-168`.
5. Norm: Grassmann exterior-decomposition norm with radius, Pfaffian Gram contraction $\lVert T\rVert h'+\sqrt M$, radius loss $h\to2$, extensive envelope $k\mapsto81k$. `joint_density_norm.md:18-107,166-173`; `coe:206-223`; `obs:225-229` (G18).
6. Reference measure: joint reference $\pi_j(U)dU\,d\gamma_0(\lambda)$ factorizes because the image of $\gamma_0$ is independent of $Q(U)$; conditional covariance $(\tfrac12-\tfrac16Q^\dagger Q)C^{-1}$. `s35f/kernel_normalization/exact_reference_transport.md:46-80`.
7. Stationary point: the gauge stationary equation excludes the fermionic terms; the Pfaffian $\operatorname{Pf}(CL_*)$ and the variation of $D_j^{\rm cov}$ under $u=u_*+gT_*\phi$ are evaluated around that mean, the latter as interaction with bound $C_Dh^2s_g$. `csm:73-76`; `coe:143-188,247-277`.
8. Curvature domain: the lifted fermion gap on curved backgrounds needs $\sup_p\lVert\mathbf 1-\operatorname{Ad}U_p\rVert\le\delta_{\rm curv}$; this enters $r_*$, $\delta_*$ of the gauge stationary-mean theorem ($\rho_f/32$, $\delta_f/128$, $\delta_f/8$). `cfr:54-87`; `csm:54-63`.
9. All-compact-field reference: on-site curvature potential $V(x;U)$ added to $D_j^{\rm cov}$ (a gauge-field functional that exists only because of the fermion gap requirement), opposite quadratic retained in the interaction; its norms $C_{\rm curv}[\delta_{\rm adj}+e^{12s}-1]^2$ (GOOD), $4C_{\rm curv}e^{12\rho_f}$ (global) fix $B_V$. `gsmr:50-102`; `uic:781-879`; earlier variant `s40l/review/all_compact_curvature_gap.md:60-99`.
10. Forest variables: the forest/orbit change is a simultaneous gauge and Berezin change; central source rows depend on the 80 forest variables per cell, so $W_{\rm source}$ stays inside the forest Haar integral. `coe:359-371,418-424`; `uic:375-398`.
11. Grassmann cluster step: residual Wick coefficients bounded by $(2\Lambda)^{n/2}$, constants $B_f$, $C_F$, condition $16B_f\epsilon_F\le1$. `coe:225-232,290-312`.
12. Complement: Majorana forest performed before the compact integration; guarded Pfaffian/source budgets $B_{\rm guard}=10C_{\rm guard}B_{\rm all}$, $M(r)=729C_{\rm guard}B_{\rm all}r$ enter $\epsilon_{\rm prim}$ and the bad-cell exponent $C_0=244\log(\pi^3/2\sqrt2)+81(B_{\rm guard}+B_V+1)$; mass domain $|m|\le1/(8M_f)$. `uic:56-80,286-301,498-519,675-695`.
13. Two collars under a common fermion Gaussian do not factor: $(3/8)^6-(5/8)^{12}=-53037649/68719476736$. `s40l/README.md:60-72`.
14. Generated four-gluino vertex from gauge fluctuations, bound $48C_0S_\gamma^5g^2$; blocking does not close on quadratic fermion actions. `s40f/quartic/complete_compact_quartic.md:169-218`; `obs:20-24` (G02); `cat:1734`.
15. Extraction: 6 mass and 40 kinetic channels besides 21 curvature and 1 vacuum; antiperiodic seam sign $(-1)^{n_0}$ in the torus lifts. `fofe:25-52,81-133`.
16. Coupling slope: $-\tfrac{22}3+\tfrac43=-6$. `s30w/ward/compact_one_loop.md:216-220`.
17. Relevant parameter: scalar gluino mass allowed, additive renormalization, no axial identity removes it; transported axial-breaking density law; exact reference mass map $D_b(0;m)=2bm/(2+(b-1)m)$ and its pole. `compact_one_loop.md:423-433`; `exact_blocking.md:213-263`; `F69:cc/README.md:62-103`; `obs:310-314` (G24).
18. Normalization of observables: $Z_{\rm abs}(m)/Z_m$; signed-mass comparison $(1-\delta)^{-6V}$; nonnegative-mass theorem only. `F69:cc/README.md:105-118`; `s35f/sources/signed_mass_transfer_boundary.md:48-113`; `s35f/sources/conditional_density_and_full_sources.md:1-45`; `obs:420-424` (G32).
19. Boundary conditions and symmetry: antiperiodic temporal fermions, thermal coordinate group, temporal seam in transports and in the cover-to-quotient gap lemmas. `s30w/scope_and_packets.md:23-29,70-73`; `exact_blocking.md:24-28`; `cfr:30-37,89-94`; `obs:296-300` (G23).
20. Sources: Grassmann source marks with radii $r_\eta$, source-map budgets $N_\eta$, $L_{\rm source}$, contact covariance $c_b=(1-b^{-1})/2$ accumulated over scales. `coe:279-288,373-416`; `uic:375-398`; `exact_blocking.md:180-186`.
21. Temporary mass: $Z_m\ge e^{-12\beta V}(m+1)^{6V}$ from the positive transfer operator, $m_N=N^{-N^5}$. `s30w/axial_mass/thermal_mass_endpoint.md:129-130,246`; `cat:1895`.

---

## Not read

Project.
- All JSON certificates and Python verifiers (none executed); all "independent review" / "scope review" files.
- `s35f/`: `compact/staircase_reconstruction.md`, `compact/loop_reference_realization.md`, `gauge/cover_quotient_gap.md`, `gauge/averaged_free_locality.md`, `gauge/composed_reference_atoms.md`, `gauge/analytic_majorana_gram.md`, `gauge/non_gaussian_majorana_interface.md`, `gauge/uniform_small_field_operator.md`, `kernel_normalization/product_measure_cluster.md`, `sources/finite_support_inverse_logarithm.md`, `sources/wilson_source_compatibility.md` (used only through the assembly note `coe` and the catalog); `cgh` after line 400; `cfr` after line 290; `csm` after line 110; `exact_reference_transport.md` after line 140; `sources/conditional_density_and_full_sources.md` after line 60; `sources/signed_mass_transfer_boundary.md` after line 170.
- `s40c/`: every file other than `uic`, `eth` (lines 1-470), `fofe`, `ccafs` (lines 1-374), `crb` (lines 1-40, 330-470), `gsmr` (lines 1-215); in particular `positive_reference_localization.md`, `all_depth_*`, `weak_energy_trace_and_fixed_angle.md`, `auxiliary_gaussian_extensions.md`, `finite_collar_gaussian_coefficients.md`, `compact_cycle_homotopy.md`, `majorana_forest_before_compact_integration.md`, `summed_scalar_ward_and_chern_simons.md`, `cover_templates_and_bulk_jets.md`. Constants $\alpha,\sigma_+,l,N,K_{\rm G},u_0,\sigma,B_{\rm all},C_{\rm guard},\Lambda_{\rm row},\Lambda_{\rm root},k(g),C_{\rm comp},L_f,C_\chi$ are quoted by name only.
- `s40l/`: only `README.md` and `review/all_compact_curvature_gap.md:1-110`. `s40f/`: only grep hits of `quartic/complete_compact_quartic.md`. `research/stage40_20261124/` (PR 30), `research/stage35_20261124/`, `research/stage45_*` (PR 79, PR 87): only through catalog and obstruction text. `s30w/`: `fine/source_module.md`, `haar_identity.md`, `ward/current_and_ward.md`, `ward/source_link_derivative.md`, `ward/thermal_channels.md`, `axial_mass/center_axial_law.md` not opened; `ward/compact_one_loop.md` lines 11-40, 170-232, 342-440 only; `axial_mass/thermal_mass_endpoint.md` grep only.
- `cat`: entries A01–A09, B01–B07, B10 (read but not used), D06–D12, E, F; native-route assessment paragraphs; `ledger.json`, `assessment.json`, `scope_audit.md`, `workflow.md`, `revisions.md`.
- `F68`: only `README.md` and `sixth_order_response.md:1-60,150-215`. `F69`: only `README.md`, `work_packet.md`, `gap/all_compact_cell_gap.md:1-120`. PR 53 material referenced by `F68` (`october_ym_majorana_20261124/`), and the branches `work/15-b08-wilson-condition`, `work/56-…`, `work/58-…`, `work/62-…`, `work/63-…`, `work/70-…`, `work/27-*`: not opened.

October.
- Only the Lean lines cited with tag FORMAL in §9 were opened (`YM/RG/{Block,Patch,History,Masks,Activities,PathActions}.lean`, `YM/Lattice/{Scale,Subdivision}.lean`, `YM/Gauge/{MatrixGroup,Colors}.lean`, `YM/Wilson/Law.lean`, `YM/Tree/Cut.lean`, `YM/Shoot/{Criteria,Reach,Race}.lean`, `YM/PCalc/{Chart,Loop}.lean`, `YM/SectorNext/GAUSSIAN_SECTOR_CHANGE/{Change,Gaussian,Chosen,Windows}.lean`, `YM/UVNext/COUPLING_RESET/Reset.lean`, `YM/Progress/DIRECTED_RECIPE/Recipe.lean`, `YM/Next/WARD_BIN/Spin.lean`, `YM/Push/SECTOR_MEASURE/Presented.lean`); no proof bodies. Items tagged DIGEST rest on `02_rg_step.md`, `03_norms_induction.md` and their pointer-check tables. The value of `casimir` for $SU(2)$ in the October normalization was not computed, so the numerical ratio of the two slopes in §9 item 14 is not stated. `assessment1.txt` was not used.
