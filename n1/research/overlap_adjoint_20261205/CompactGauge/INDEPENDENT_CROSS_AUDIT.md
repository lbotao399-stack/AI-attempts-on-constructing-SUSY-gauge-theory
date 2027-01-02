# Independent Cross-Model AI Scope & Mathematical Audit of `CompactGauge/`

- **Reviewer**: `Google Antigravity (Gemini, Google DeepMind)` under Li Botao's instruction
- **Review Type**: `AI` (independent cross-model-family mathematical & scope review, distinct from author `OpenAI Codex`; not external human refereeing or proof-assistant formalization)
- **Audited Commit**: `5e27b9a6c5aad6998e8f32693461883ed6fb8658` ([PR `#3076`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3076), `63 / 103` submitted obligations, author self-score `57.1 / 100`, all `103` rows marked `缺乏交叉检验` in [`SCORE.md`](SCORE.md) and [`reviews.tsv`](reviews.tsv))
- **Machine-Readable Gate Verdicts**: [`cross_reviews.tsv`](cross_reviews.tsv)
- **Executable Checks Replayed**: `python3 -IB score.py --check` (`PASS`) and all `20` scripts in [`checks/`](checks/) (`block.py`, `breakings.py`, `channels.py`, `depth.py`, `extract.py`, `fiber.py`, `finite.py`, `fit.py`, `forces.py`, `frame.py`, `matrix.py`, `means.py`, `ordered.py`, `products.py`, `reentry.py`, `roots.py`, `spectral.py`, `stress.py`, `ward.py` — all `PASS`)

---

## 1. Executive Summary

| Category | Submitted (`5e27b9a6c`) | Cross-Verified `ACCEPT` | Reopened `REOPEN` | Unsubmitted (`Open`) |
|---|---:|---:|---:|---:|
| **Atomic Leaves** | `63 / 103` | **`42 / 63`** | **`21 / 63`** | `40 / 103` |
| **Migration Weight** | `57.10 / 100` | **`35.70 / 100`** | **`21.40 / 100`** | `42.90 / 100` |

> **Comparison with dedicated $\mathrm{SU}(3)$ package (`n1/su3/`, [PR `#3081`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3081))**: Every pure-SYM obstacle below has already been completely resolved for $G = \mathrm{SU}(3)$ in [`n1/su3/`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3081) (`100.000 / 100.000 reviewed`, `103/103` leaves). The 6 findings below document the exact general-compact-group counterexamples and scope gaps that must be repaired in `CompactGauge/` before those `21` leaves can earn cross-family acceptance.

---

## 2. Six Substantive Reopen Findings & Actionable Mathematical Fixes

### Finding 1 (`B08.1`–`B08.4` [10 leaves] & `C16` — [`proofs/mass.md`](proofs/mass.md), [`proofs/tuning.md`](proofs/tuning.md), [`proofs/refit.md`](proofs/refit.md)): False Pointwise Lower Bound at $N_\mu = 2$, $0/0$ Breakdown on $O(2)$, and Coincident UV Trace Tautology

1. **Counterexample to [`proofs/mass.md`](proofs/mass.md) lines 89–111 and [`proofs/tuning.md`](proofs/tuning.md) line 20 on admitted $N_\mu = 2$ boxes**:
   - [`SCOPE.md`](SCOPE.md) line 13 explicitly admits all even extents $N_\mu \ge 2$ and disconnected compact groups $G$.
   - `mass.md:89–92` claims that in $X = W - 1 + K$, $\|K\|_{\mathrm{HS}}^2 = 2 n_o$ *"because each of the eight signed shifts has squared coefficient $1/4$ and different displacements are orthogonal in the trace at these extents"*, deducing $n_o^{-1}\operatorname{Tr} P(1-P) \ge 1/144$ pointwise (`tuning.md:20–21`: $Z/144 \le B_o \le Z$ *"pointwise before link integration"*).
   - **False at $N_\mu = 2$**: when $N_\mu = 2$, the forward shift $+1$ and backward shift $-1 \equiv +1 \pmod 2$ reach the **same** neighbor!
     - Take $G = O(2)$ on $N = (2,2,2,2)$ in the flat component sector where all four axis holonomies lie in $O(2)\setminus \mathrm{SO}(2)$ ($\det\mathrm{Ad}(g_\mu) = -1$). Because $(-1)$ cancels the AP spin sign along every axis of length $2$, $T_\mu = T_\mu^*$ is self-adjoint on the reflection-odd color slot, so $K = -\frac{1}{2}\sum_\mu \gamma_\mu(T_\mu - T_\mu^*) \equiv 0$, $\operatorname{Im} D_0 \equiv 0$, and across all $16$ lattice momenta $p \in \{0,\pi\}^4$ either $D_0(p) = 0$ (at $p=0$) or $1 - D_0(p) = 0$ (at $p \neq 0$). Hence **$D_0(1 - D_0) \equiv 0$ identically on the entire $2^4$ sector**, giving $\operatorname{Tr} P(1-P) = 0 < 1/144$ and denominator $\mathcal{R}(D_m - P) = 0$ (`0/0` breakdown)!
     - Even on **connected simply connected** $G = \mathrm{SU}(2)$ ($U_{(1,\mu)} = \mathrm{diag}(\mathrm{i},-\mathrm{i})$) or $G = \mathrm{SU}(3)$ ($U_{(1,\mu)} = \mathrm{diag}(-1,-1,1)$) on $N = (2,2,2,2)$, $\mathrm{Ad} = -1$ on $2/3$ of $\mathfrak{su}(2)$ ($4/8$ of $\mathfrak{su}(3)$) makes $T_\mu = T_\mu^*$ on those root subspaces, yielding $\|K\|_{\mathrm{HS}}^2 = \frac{4}{3}n_o < 2 n_o$ and falsifying `mass.md:90`.
2. **Coincident UV trace tautology vs. separated physical Ward mass ([`SCOPE.md`](SCOPE.md) lines 18–20 & Map 1.40 `B08.1`–`B08.2.2.1`)**:
   - $\widehat{m} = \mathcal{R}(P)/\mathcal{R}(D_m - P) \equiv m$ sums over all UV lattice momenta at coincidence and annihilates $\ker D_0$ identically ($D_0 = 0 \implies P = 0$). On central quotients with index-$\pm 2$ sectors ($\mathrm{PSU}(3), \mathrm{SO}(3)$), fractional instantons generate a nonzero two-fermion constant in separated supercurrent Ward equations at finite $\beta$, whereas $\widehat{m} = 0$ ignores $\ker D_0$ completely — violating `SCOPE.md:18–20` (*"Where a finite-volume index-two sector contributes a constant to a separated current equation, the physical mass calibration must retain or isolate it"*) and lacking the physical-equivalence proof required by `ledger.json` `B08.2.1` / `B08.2.2.1`.
3. **Unhandled $d = \dim G = 0$ in `mass.md` §4**: $n = 4dV = 0 \implies \mathcal{R}(D_m - P) = 0$.
- **Fix**: Replace `mass.md`'s coincident trace proxy by separated physical supercurrent Ward readings on boxes with physical side $d = 3^i$ ($N_\mu = d/a \ge 32$, as in `n1/su3/proofs/calibration.md` and `conditioning.md`), isolating or retaining $\nu = \pm 2$ contributions on central quotients per `SCOPE.md:18–20`, and state vacuity for purely abelian / $d = 0$ groups.

### Finding 2 (`C16` & provenance note on `D03.1`/`E03` — [`proofs/frame.md`](proofs/frame.md), [`proofs/step.md`](proofs/step.md), [`proofs/neutral.md`](proofs/neutral.md)): Direct Imports of Unreviewed Lemmas from Unmerged Draft Branch `a77ff3584` (`PR #1262`)

- `frame.md:45` (`flux_blocks.md`), `frame.md:114` (`simple_start.md`), `frame.md:115` (`component_blocks.md`), `step.md:97` (`simple_flow.md` §4 color estimates), and `neutral.md:11` (`component_torus.md`) cite commit `a77ff35846616ae7c7b52d796c7dac6aab4981ad` on the unmerged Draft branch `work/305-compact-bv-sqcd-20261228` (`PR #1262`, which itself carries `0/103` reviewed milestone status).
- **Fix**: Inline the required self-contained proofs directly inside `CompactGauge/proofs/` so `CompactGauge/` depends solely on pinned `main` (`bf467355...`) and its own audited files.

### Finding 3 (`C08` — [`proofs/finite.md`](proofs/finite.md) lines 290–316): Missing Quantitative $Z_0 / Z_1$ Lower Bound and $m$-Dependent Test Rows

- Map 1.40 `C08` Clause 2 requires a **quantitative** finite-volume lower bound on $Z_0 / Z_1$ with explicit $(V, N_\mu, \beta)$ dependence stated *before* choosing $m$, plus coverage of $m$-dependent rows (e.g. equation rows $F_i(U)D_m$). `finite.md:290–316` uses only qualitative positivity $z = Z_0/Z_1 > 0$ and $m$-independent $F_i(U)$.
- **Fix**: Bound $Z_0/Z_1$ below explicitly on a small collar ball around $U \equiv 1$ where $\sigma_{\min}(D_0(U)) \ge c/N_{\max}$ (as in `n1/su3/proofs/mass.md`) and include Lipschitz $m$-dependent test rows.

### Finding 4 (`C07`, `C11`, `C12`, `C15` — [`proofs/fiber.md`](proofs/fiber.md), [`proofs/integration.md`](proofs/integration.md), [`proofs/two_steps.md`](proofs/two_steps.md)): $d = 0$ Division by $g$, Retroactively Shrunk Bare Collar, and Fixed $b \in \{3, 9\}$ Scope

1. **$d = \dim G = 0$ (`SCOPE.md:25`)**: `fiber.md`, `integration.md`, and `two_steps.md` divide by $g = \max g_0$ (`R = \delta/(gA)`, `e^{-u/g^2}`) without a $d = 0$ branch ($d_f = 0$).
2. **Retroactive shrinking of `A01` bare collar & fixed two-width ($b = 3, 9$) domain**: `fiber.md:11` and `two_steps.md:119–124` shrink the bare physical collar to $10^{-6}/81$ *before* step 1 so coarse configurations outside $|\log B_P| \le b^2\epsilon$ vanish identically at $b \in \{3, 9\}$ (`two_steps.md:311`: *"The width-nine gap has not been used at any larger width"*), violating `C11` Clause 2 step-number uniformity on the fixed `A01` regulator and omitting `C12` Clause 2's non-empty `EXTERIOR` coarse-field polymer envelope.
- **Fix**: Keep `A01`'s fixed bare collar $r = 1/240$, decompose the coarse domain into `GOOD` + non-empty `EXTERIOR` with Peierls action suppression and rare-tag whitening (as in `n1/su3/proofs/compact.md` §§5–6), and add the 2-line $d = 0$ finite-group branch.

### Finding 5 (`E03`, `E05` — [`proofs/ward.md`](proofs/ward.md) lines 171–173, [`proofs/subtraction.md`](proofs/subtraction.md) lines 101–106): Faster-Than-Logarithmic Torus Coupling vs. Before-Gauge-Averaging Clause & Central Quotients

- Both files claim vanishing when a central torus coupling $g_{0,T} \to 0$ faster than logarithmic running ($g_{0,T} \ll a$).
  1. Map 1.40 `E05` Clause 1 requires vanishing **before gauge averaging** beside bounded gauge spectators; when $g_{0,T} \ll a$, the before-averaging bound $O(a^2 g_{0,T}^{-2}\log N)$ diverges near the collar boundary.
  2. After gauge averaging, `neutral.md:15` proves harmonic-sheet Brascamp–Lieb bounds only at **logarithmic** coupling $g_{0,T}^{-2} = K\log(1/a)$, and in non-split central quotients $G = (S\times T)/\Gamma$ (e.g. $U(2) = (\mathrm{SU}(2)\times U(1))/\mathbb{Z}_2$) the folded collar couples torus lifts to the $\Gamma$-flux on which $\mathrm{Pf}(M_m)$ depends.
- **Fix**: Scope torus couplings in `E03`/`E05` to fixed positive or logarithmic $g_{0,T}^{-2} = O(\log N)$ (which already yields continuum non-compact Maxwell and satisfies `E05` before averaging), or prove the after-averaging `E03` bound for general $g_{0,T} \to 0$ by conditioning `neutral.md`'s Brascamp–Lieb inequality on $(\bar{U} \in (G/T)^{4V}, C \in C^2_A(\Gamma))$ fibers where $\mathrm{Pf}(M_m)$ is constant.

### Finding 6 (`E01`, `E04` — [`proofs/channels.md`](proofs/channels.md) §3, [`proofs/ward.md`](proofs/ward.md) lines 229–243): Explicit $m_R = 2$ / $\mathfrak{z} \neq 0$ Quotient Verification and Abelian / $d = 0$ `E04` Witnesses

1. **`E01`**: Prove explicitly in `channels.md` §3 and assert in `checks/channels.py` that at $m_R = 2$ ($\mathrm{PSU}(3), \mathrm{SO}(3)$, etc.) total derivatives $\partial_j(F_{rs}\psi) = A_{j,p} + B_{j,p}$ of the newly allowed dimension-$7/2$ planes add **no** new linear relations in the dimension-$9/2$ quotient (since $A_{j,p} + B_{j,p}$ already has axial charge $0$ and is already quotiented in $B = -A$), and assert the degree-1 $\nabla^q\psi$ ($\mathfrak{z}$) and mixed $\mathfrak{z}^*\otimes\kappa_{\mathfrak{s}}$ ranks.
2. **`E04`**: Exhibit an explicit $(F_1(U), F_2)$ witness for purely abelian $G = T^r$ ($d \ge 1, \mathrm{ad} = 0$), e.g. on $2^4$ AP at $m = 1/2, U = 1$: $F_1(U) = \mathrm{Im}\,\chi_1(U_1(0))\,u^T M_*$, $F_2 = v^T M_*$ on color slot $1$ and spin slots $1, 3$ at $p = (\pi/2)^4$, giving $P_2(1) = 0$ and $\dot{P}_2(1)/\mathrm{Pf}(M_*) = \frac{1+\mathrm{i}}{4\sqrt{13}} \neq 0$; add the $d = 0$ vacuity clause; and test both nonabelian and abelian $\dot{P}_2$ witnesses in `checks/ward.py`.

---

## 3. Complete Gate-by-Gate Audit Ledger (`63 / 63` Submitted Leaves at `5e27b9a6c`)

| Gate | Weight | Author Receipt | Verdict | Cross-Model Verification / Reopen Basis |
|---|---:|---|---|---|
| `A01` | 1/2 | `f356b850236a...` | ACCEPT | Verified general compact G all-AP torus model, folded positive-type convolution collar over central kernel Gamma, and d=0 unit normalization in finite.md. |
| `A02` | 1 | `ff4a84f728b9...` | ACCEPT | Verified multi-representation collar coercivity H_W^2 >= 1/2 and exact site-gauge covariance including disconnected components in finite.md. |
| `A03` | 3/2 | `84d333de158b...` | ACCEPT | Verified real Majorana Pfaffian orientation across all components (including det Ad(g) = -1 parity compensation keeping Pf(C) = +1) in finite.md. |
| `A04` | 3/2 | `cecebe4c859e...` | ACCEPT | Verified ordered minor expansion, coincident skew-contact subtraction, and full zero-mode top-wedge saturation in finite.md. |
| `A05` | 1/2 | `c9a360710565...` | ACCEPT | Verified complete finite-cutoff UV normalization and folded Wilson action factors in finite.md. |
| `A06` | 1/2 | `bd7dfcffa8dd...` | ACCEPT | Verified exact finite-dimensional polar overlap sign without auxiliary regulator fields at fixed lattice spacing in finite.md. |
| `A07` | 3/2 | `7e632dd3f513...` | ACCEPT | Verified strict positivity Z_{beta,m} > 0 for all beta >= 0, m >= 0, even N_mu >= 2 via identity neighborhood and nonnegativity in finite.md. |
| `A08` | 1 | `53920ae82f91...` | ACCEPT | Verified smooth Lie differentiation through folded collar and gap neighborhood with unimodular Haar integration by parts in finite.md. |
| `A09` | 4 | `a3ac8f85521f...` | ACCEPT | Verified general compact group mod-2h^v / discriminant index law, outer-automorphism twists, 64 root-system pairings (checks/roots.py), and doubled Berezin axial source rotation in index.md. |
| `B01` | 1 | `483ea9766941...` | ACCEPT | Verified uniform exponential locality of D_m, doubler-free AP Brillouin pole, and faithful real adjoint field content in finite.md. |
| `B04` | 1/2 | `a1e68e6f6a7a...` | ACCEPT | Verified exact reflected time words and invertible coincident-contact transport operator at all degrees in block.md. |
| `B05` | 1 | `75685b914c44...` | ACCEPT | Verified volume-independent row-compression source bounds for m >= mu > 0 in block.md. |
| `B06` | 1 | `8d0616fc16b6...` | ACCEPT | Verified quasilocal range truncation and consistent box-to-box source embeddings in block.md. |
| `B07` | 1 | `3630cfabea57...` | ACCEPT | Verified fixed-spacing spatial volume extraction, contour spectral positivity sinh^2 E - J^2 >= 0, and far-cut component Haar projection in spatial.md. |
| `B08.1` | 3/5 | `c36c3d7eee26...` | **REOPEN** | REOPEN: mass.md §§1-2 uses unseparated UV coincident trace tautology m_hat = R(P)/R(D_m-P) = m that projects out ker D_0 (blind to index-+-2 soft breaking in PSU(3)/SO(3), conflicting with SCOPE.md:18-20), fails on admitted N_mu=2 boxes (||K||_HS^2 != 2 n_o on 2^4; D_0(1-D_0)=0 identically on O(2) 4-axis reflection sector giving 0/0), and omits d=dim G=0. |
| `B08.2.1` | 3/10 | `8b4280bac9aa...` | **REOPEN** | REOPEN: Inherits mass.md coincident UV trace proxy without proving physical equivalence to Map 1.40 separated supercurrent Ward calibration (required by ledger.json B08.2.1) and hits 0/0 denominator on admitted N=2^4 O(2) reflection sector and d=0. |
| `B08.2.2.1` | 3/50 | `3f968a314a61...` | **REOPEN** | REOPEN: mass.md:89-111 claim n_o^{-1} Tr P(1-P) >= 1/144 pointwise is false on admitted N_mu=2 boxes because forward +1 and backward -1 mod 2 coincide: on 2^4 with O(2) reflection holonomies T_mu = T_mu^* => K = 0 => Im D = 0 => Tr P(1-P) = 0 (and even on connected SU(2)/SU(3) flat torons ||K||_HS^2 < 2 n_o). |
| `B08.2.2.2` | 6/25 | `3776d09b46be...` | **REOPEN** | REOPEN: refit.md/tuning.md conditioning bound B_o >= Z/144 relies on mass.md:89-111 (falsified at N_mu=2 and blind to index-+-2 soft breaking) plus upstream C16 unmerged branch imports. |
| `B08.3.1` | 3/100 | `0ffb0ebfb63e...` | **REOPEN** | REOPEN: tuning.md direct B08.3 alternative relies on A_o = m_o B_o with B_o >= Z/144 from mass.md (unseparated UV trace proxy, falsified on N_mu=2 O(2) sector and blind to PSU(3)/SO(3) index-+-2 sectors per SCOPE.md:18-20) and upstream C16. |
| `B08.3.2` | 3/100 | `5b99e0bf0ca3...` | **REOPEN** | REOPEN: Same as B08.3.1 — tuning.md/refit.md replace separated electric/magnetic Ward responses by coincident trace proxy A_o = m_o B_o from mass.md. |
| `B08.3.3` | 3/25 | `50d8dafabe12...` | **REOPEN** | REOPEN: Same as B08.3.1 — negative-endpoint sign A_o(-m_*) <= -m_* Z_0(1/144 - 1/1000) in tuning.md:39 depends on mass.md's N_mu=2-invalid 1/144 bound and coincident trace proxy. |
| `B08.3.4` | 3/25 | `ffc954fc7c61...` | **REOPEN** | REOPEN: Same as B08.3.1 — positive-endpoint sign A_o(+m_*) >= m_* Z_0(1/144 - 1/1000) in tuning.md:39 depends on mass.md's N_mu=2-invalid 1/144 bound and coincident trace proxy. |
| `B08.3.5` | 6/25 | `b3fc8cc21f99...` | **REOPEN** | REOPEN: Same as B08.3.1 — tuning.md common root discharges B08.3 only for the tautological UV trace proxy m_hat = m rather than separated physical supercurrent Ward readings. |
| `B08.3.6` | 3/50 | `b54aa0417c1f...` | **REOPEN** | REOPEN: Same as B08.3.1 — relies on mass.md coincident trace denominator rather than complete separated current calibration. |
| `B08.4` | 3/5 | `9d355d7272f2...` | **REOPEN** | REOPEN: tuning.md additive tuning claim depends on B08.1-B08.3 coincident trace proxy and upstream C16. |
| `C01` | 1 | `d213890f7d96...` | ACCEPT | Verified fine fluctuation coercivity Re >= 1/95 at m >= 0 via centered strip comparison in lift.md and checks/block.py. |
| `C02` | 1 | `b6f50e296655...` | ACCEPT | Verified Combes-Thomas resolvent decay and separated trace-ideal / nonlinear path derivative bounds in lift.md. |
| `C03` | 1 | `8e235f43aa17...` | ACCEPT | Verified scalar-subtracted fine log-Pfaffian expansion through degree 4 and analytic remainder in lift.md. |
| `C04` | 1 | `3a3d5edf1d87...` | ACCEPT | Verified source-inclusive Schur complement polynomial and bijective kernel correspondence in lift.md. |
| `C05` | 1 | `bbf671fc8bb2...` | ACCEPT | Verified exact Haar triple disintegration and normalized Berezin blocking kernel on folded compact densities in block.md. |
| `C06` | 1 | `dabd84de90e5...` | ACCEPT | Verified multiscale noise covariance, axial tag rotation, and exact negative left-derivative terminal divergence (-2 in checks/block.py) in block.md. |
| `C07` | 1 | `827aecdb0fd8...` | **REOPEN** | REOPEN: fiber.md/integration.md divide by undefined coupling g when d = dim G = 0 (promised in SCOPE.md:25) and retroactively shrink A01's bare collar to 10^{-6}/81 for two fixed widths b in {3,9}. |
| `C08` | 1 | `2da60ec97823...` | **REOPEN** | REOPEN: finite.md:290-316 uses qualitative z = Z_0/Z_1 > 0 without proving a quantitative finite-volume lower bound with stated (V, N_mu, beta) dependence before choosing m (Map 1.40 C08 Clause 2) and omits m-dependent equation rows. |
| `C09` | 3 | `ad56a40f3592...` | ACCEPT | Verified general simple-ideal Casimir C_A = h^v/ell_L, Wilson-unit 2 l h^v/ell_L, one-loop coefficient 3 h^v across A_r-G_2, zero torus log, and compact Schur matching in running.md. |
| `C10` | 1 | `57c6c0b2978d...` | ACCEPT | Verified complete all-degree projective density norm, covariance-1/2 reference stationarity, and conditional Haar contractivity in block.md. |
| `C11` | 2 | `e2ff509d2843...` | **REOPEN** | REOPEN: fiber.md/integration.md leave d = dim G = 0 unhandled (division by g) and violate C11 Clause 2 step-number uniformity on the fixed A01 model by shrinking the bare collar before step 1 to cover only b in {3,9}. |
| `C12` | 3 | `bbc11e2a693c...` | **REOPEN** | REOPEN: Retroactive bare collar shrinkage 10^{-6}/81 forces coarse EXTERIOR outside |log B_P| <= b^2 eps to be empty at b in {3,9}, omitting the multi-step unsuppressed EXTERIOR polymer envelope required by C12 Clause 2. |
| `C13` | 3 | `b272e6660431...` | ACCEPT | Verified general-group weight-<=4 operator list (retaining full multi-dimensional torus bilinear forms), long-root SU(2) Chern-Simons exclusion, 18+3 link probes, and 2l Cauchy cubic-polarization bound on structured curvature pairings in extraction.md. |
| `C14.1` | 2/5 | `4cf82849282c...` | ACCEPT | Verified summed covering pressure comparison, depth-1800 heat transport, root color trace, and three-order mean series at vanishing bare physical mass in means.md, passages.md, pressure.md, heat.md. |
| `C15` | 3 | `fc24c46ede6a...` | **REOPEN** | REOPEN: two_steps.md inherits fiber.md/integration.md d=0 division by g and fixed two-width b in {3,9} shrunk bare collar ('The width-nine gap has not been used at any larger width', line 311). |
| `C16` | 3 | `304a4cbf6039...` | **REOPEN** | REOPEN: (1) frame.md:45,114,115 and step.md:97 import unreviewed lemmas (flux_blocks.md, simple_start.md, component_blocks.md, simple_flow.md §4) from unmerged Draft branch a77ff3584 (PR #1262) instead of self-contained proofs; (2) mass calibration in C16 imports refit.md/mass.md (reopened under B08). |
| `D01.1` | 3/10 | `cdd9bf6247a6...` | ACCEPT | Verified pre-integration two-point spectral list variation on local six-plane tensors and component-framed rays in spectral.md, planes.md, paths.md. |
| `D02.1` | 1/5 | `56bb593b91f5...` | ACCEPT | Verified joint intermediate-window estimates for unmodified rows, tree pairs, shared segments, and (2,2,2,2)-digit private center runs in spectral.md and paths.md. |
| `D03.1` | 1/5 | `4eada44ee513...` | ACCEPT | Verified simultaneous unused-slot local gluino composite extension, highest-root fundamental alcove |rho(X)| < 2*pi relative simple gauge gluing, and logarithmic torus Brascamp-Lieb Maxwell covariance in products.md, endpoints.md, gluing.md, neutral.md (note: inline neutral.md:11 unmerged link before final merge). |
| `D03.2.1` | 1/5 | `4223d85e92ac...` | ACCEPT | Verified covariant stencil-difference distributions, three-run Haar color moment (1 vs d_i^2), and component-framed central transports in products.md. |
| `D04.1` | 1/5 | `46c3b71586d7...` | ACCEPT | Verified entire common intermediate hierarchy with summable radii and Fourier joint-test bounds in spectral.md and paths.md. |
| `D06.1` | 1/5 | `6d0ea869e338...` | ACCEPT | Verified Spin(4) covariance and positive determinant of the two-type six-plane Gram matrix in positive Lie dimension in planes.md and spectral.md. |
| `D07.1` | 2/5 | `df779f1fb414...` | ACCEPT | Verified strict positive-time truncated representatives and rank-one reflected vacuum form in spectral.md and block.md. |
| `D10.1` | 3/10 | `95bf797b9399...` | ACCEPT | Verified compatibility of the three cutoff/volume limit orders on linear local columns down to m = a alpha^{-1/256} in spectral.md and planes.md. |
| `E01` | 3 | `3337181f81dc...` | **REOPEN** | REOPEN: channels.md §3 and checks/channels.py only compute/verify the explicit quotient table for a single simple metric at m_R in {4, >=6}, omitting explicit §3 proof and script checks for m_R = 2 quotients (PSU(3), SO(3)) and z(g) != 0 / mixed z + s sectors. |
| `E02` | 1 | `ffbb6bffb646...` | ACCEPT | Verified general-orbit separated bare supercurrent defect and exact index-+-2 zero-mode saturation consistency as m -> 0+ and at m = 0 in ward.md and index.md. |
| `E03` | 1 | `9ac88dc4eab7...` | **REOPEN** | REOPEN: ward.md:171-173 claims vanishing for central torus couplings faster than logarithmic running (g_{0,T} << a) by an unproved 'free-sector argument'; neutral.md only proves logarithmic g_{0,T}^{-2} = K log(1/a) (and cites unmerged a77ff3584 at line 11), while folded collars in U(2) = (SU(2)xU(1))/Z_2 couple torus lifts to Z_2 flux. |
| `E04` | 1 | `d7e62b3a9c42...` | **REOPEN** | REOPEN: ward.md:229-243 lacks an explicit (F_1(U), F_2) nonzero derivative witness for purely abelian G = T^r (d >= 1, ad = 0), omits the d = 0 vacuity clause, and checks/ward.py does not test dD12 or dot P_2. |
| `E05` | 1 | `f992c9f047d0...` | **REOPEN** | REOPEN: subtraction.md:101-106 claims faster-than-logarithmic torus coupling g_{0,T} << a satisfies E05, but Map 1.40 E05 Clause 1 requires vanishing BEFORE gauge averaging with bounded gauge spectators, where O(a^2 g_{0,T}^{-2} log N) diverges when g_{0,T} << a. |
| `E06` | 1 | `3b1d644b046b...` | ACCEPT | Verified divergence-free multi-orbit untwisted 4-spinor SUSY variation sum_O Q_{xi,O} paired with canonical supercurrent sum_O g_{0,O}^{-1} S_mu^{(O)} in ward.md. |
| `E07.1` | 1/5 | `ee4a8870a23c...` | ACCEPT | Verified elementary single-breaking vanishing without extra contacts and explicit simple vs central O(m) curvature-equation diagnostics in breakings.md, poles.md, first.md. |
| `E08.1` | 2/5 | `8bcbf8477227...` | ACCEPT | Verified labeled external-contraction subset inversion for repeated bare breakings and positive quaternionic double-hit diagnostic in breakings.md and poles.md. |
| `E10.1` | 1/5 | `7e0a6be2bcb4...` | ACCEPT | Verified ordered physical-edge force pairings 6 delta_{e_i e_j} sum_o (v_i^o, v_j^o)_o / (b g_o^2) across semisimple and central directions in forces.md. |
| `E12.1` | 1/5 | `724feb4379e9...` | ACCEPT | Verified physical-weight gluino slot shift and finite contact difference identity (including abelian central witness) in first.md and breakings.md. |
| `E13.1` | 1/5 | `df278f42f5e4...` | ACCEPT | Verified multiple ordered current lower bounds 8 d' kappa int f^* P f and nonzero simple & central two-current mixed tests in products.md and endpoints.md. |
| `E14.1` | 1/5 | `158df3f80fa6...` | ACCEPT | Verified general-block Haar link divergence K_L = -sum_i dL(T_i)^2 (identity bond value -3d/4), Berezin divergence, and displacement slot contacts in stress.md. |
| `E15.1` | 1/5 | `1f4c8aef7f34...` | ACCEPT | Verified opposite-chirality link bracket A = -4 delta_v + ..., frozen-profile subtraction, and 3*chir exponential lift test in stress.md. |
| `E16.1` | 1/5 | `b3f2318e692f...` | ACCEPT | Verified ordered action-block transfer W_n, simple A_mu in [9/4+3m/4, 3] vs central (a/m) -> +-int f^2 poles, and stress-mark passage in ordered.md. |
