Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head b343b00. Distinct (non-Anthropic) analytic review requested.

# Annealed reduction: (W2), (DL), local comparison of p_0, Peierls in mean, ζ_h

Keys. `P` = `b343b00adf9fc7288e9b4b90f24adc564170cedf` (PR #600 head, read-only clone). `OA` = `n1/research/overlap_adjoint_20261205/`, `CC` = `OA/claude_c14_20261216/`, `TB` = `n1/research/transport_bounds_20261216/`.
`FT` = `CC/fine_tags_one_variable.md`, `LB` = `CC/low_band_zero_sectors.md`, `OS` = `CC/one_scale_spectral_step.md`, `LMC` = `CC/low_mode_coercivity.md`, `PB` = `CC/perimeter_block_holonomy.md`, `KR` = `CC/kappa_regime.md`, `FR` = `CC/frontier.md`, `LIC` = `OA/local_index_change_probability.md`, `RWL` = `OA/rotated_wilson_locality_obstruction.md`, `SW` = `OA/overlap_spectral_windows_dec13.md`. All at `P`.
[H] = heuristic. [N] = numerical. Unmarked = proved here or imported with citation. Scripts: `c14/R/fiber_toy.py`, `consts.py`; outputs `fiber_toy.out`, `consts.out`.

## 0. Imported (read at `P`)

- (A1) `LB@P:23-24,38-44`: `v_l∈[0,1]` once per quartet, `3V` quartets, 4 complex dimensions each; `n_k(ε_1..ε_k)=V^{-k}E_0#{(l_1..l_k) distinct: 0<v_{l_i}≤ε_i}`; `(W_k)` ⇒ `E_0ε_k ≤ 2^kC_kβ^{-k}/k!`; same with `E_{*,h}`, `n_k^{(h)}`.
- (A2) `FT@P:36-44` (`ζ_h`, `E_{*,h}`, `Λ_j`), `FT@P:121` (`R_j−L_j=V^{-j}Z_0^{-1}∫p_0e_j(w_Hi)dμ_β`), `FT@P:147-158` (Theorem), `FT@P:164-187` ((8.1): `Λ_j/(j!8160^j) − C_jq ≤ E_{4j} ≤ E_{≤4j} ≤ C_j[q+√Λ_j+Λ_j]`), `FT@P:19` ([I5]: `R_1−L_1=α_N+O(q²)`), `FT@P:18` ([I3]: `0<c≤α_N≤C`).
- (A3) `LMC@P:12-14` (J1, J3, J5): `D=(1+chir·polarity(H))/2`, `polarity(H)` = real series in `H`, `H=chir·D_W(−1)`; admitted fields `‖1−U_p‖<1/120`.
- (A4) `RWL@P:27`: admitted fields `1/2≤H²≤49`, `H` range one; `sign H=(H/7)Σ_{k≥0}c_k(1−H²/49)^k`, `0≤c_k≤1`, `‖1−H²/49‖≤97/98`.
- (A5) `LIC@P:40`: `‖D(U')−D(U)‖_1 ≤ CM` for `M` changed links; `LIC@P:42-46`: `s_a(D'_m−D_m) ≤ Ce^{−ca/M}`, `|log p_m(U')−log p_m(U)| ≤ CM(1+|log m|)²`.
- (A6) `PB@P:157` (Step 6): `μ_0` invariant under lattice translations (time: seam moved by a site-diagonal sign unitary `Σ`, `ΣD_WΣ` = seam-shifted `D_W`).
- (A7) `LB@P:14` ([J4]): `S`, `|S|=M`, `B=B_S(U_0,β^{-1/2})`: `sup_{ν(U)≠ν(U_0)}W(U)/inf_BW ≤ exp[−β(9π²/5−2η)+C√(βMη)+CM]`, `|B|≥(cβ^{-3/2})^M`, shapes `≤4N⁴C_0^M`. `LB@P:106-122` (§2.6, Lemma F, (2.1)), `LB@P:87-88` (Lemma G), `LB@P:135` (Lemma D), `LB@P:150-152` (§3.2 count to `u_0`).
- (A8) `PB@P:164-173` (Prop 6.1, floor `t_floor ≳ ε^{−1/4}β^{−1/2−1/880}`); `OS@P:93` (`D^{-1}=1+iK`); `OS@P:140-149` (Prop 5, `h(y)`, `⟨h⟩≤Cd⁴(ℓ²/β)(1+ℓ/H)²` on `E_RM`); `OS@P:157-166` (Lemma S, (S-b)); `LMC@P:101-109` (Prop D).
- (A9) `SW@P:316-324` ((7): site-mean trace-norm local law of `Π_t` for `t≥u_0`, also in expectation).
- (A10) `KR@P:42-44`: `B_T`: `β_N=(3/π²)log N+(1/π²)log log N+β_*+o(1)`; `e^{−β}=e^{−β_*}N^{−3/π²}(log N)^{−1/π²}(1+o(1))`.
- (A11) `TB/refinement.md@P:14-18,51-58` (`A_2^sep ≥ 98304(log β−log log β)−C`, from `m=u_0`, factor `log(1/u_0)`); `TB/critical_power.md@P:18-24`; `TB/min_distance.md@P:22-35` (`R ≤ √β/(log β)²`); `TB/overlap/README.md@P:46-55`; `FR@P:66` (`P_{2l}/P_0 ≥ (cV/2)^l/(2l!)`, `#305/7662927466`, not re-read); `FR@P:87` (pure-contact degeneracy).

Notation. `Π_t=1_{D*D≤t²}`, `k_t=rank Π_t`, `g(x):=tr_{12}(D*D)^{-1}(x,x)`, `g_1(x):=tr_{12}|D|^{-1}(x,x)`; `Y,A,ε_k,ζ_h,Λ_j` as `FT@P:30-44`; `w=(1−v)/v`. `B_T` as (A10); "uniform" = uniform in `N` along `B_T`, constants depending on `β_*`.

---

## 1. Hypotheses (final form)

**(W2)** For each `k≥1` there is `C_k=C_k(β_*)` such that along `B_T`, for all `0<ε_i≤1/β`:
`n_k(ε_1..ε_k) ≤ C_k∏_iε_i²`, and `n_k^{(h)}(ε_1..ε_k) ≤ C_k∏_iε_i²` for every `h≥1` (law `P_{*,h}`, defined since `ζ_h>0`, `LB@P:92`).

**(DL)** There are `a≥0`, `C_DL=C_DL(β_*)` and, for each field, a decomposition `Π_t=Σ_lP_l` into rank-4 projections commuting with `D*D` (`P_l` ↔ quartet `l`), measurable, such that along `B_T`, for `0<t≤u_0`:
`E_0Σ_{l: 0<√v_l≤t}‖P_l‖_∞ ≤ C_DL(log N)^aV^{-1}E_0#{l: 0<√v_l≤t}`, `‖P_l‖_∞:=max_y trP_l(y,y)` (`≥4/V`).
Weakest form used (§5.3): **(DL_h)** `E_0[Σ_yh(y)trΠ_t(y,y)] ≤ C_DL(log N)^a·(sup_{E_RM}⟨h⟩)·E_0k_t + 48V e^{−cVσ}`.
(DL) ⇒ (DL_h): `trΠ_t(y,y) ≤ Σ_l‖P_l‖_∞`, `Σ_yh ≤ V sup_{E_RM}⟨h⟩` on `E_RM`, `h≤4`, `trΠ_t(y,y)≤12`, `μ_0(E_RM^c) ≤ e^{−cVσ}` (`OS@P:14`, (I4)), `k_t=4#{√v≤t}`.

---

## 2. Implication (1): (W2) ⇒ low-band fine tags (proved)

(A1) under (W2): `E_0ε_k ≤ 2^kC_kβ^{-k}/k!`, `E_{*,h}ε_k ≤ 2^kC_kβ^{-k}/k!`, `E_{*,h}ε_0=1`.
`C̄_j:=max_{k≤j}C_k`, `β≥1`: `Σ_{k=1}^{j}2^kC̄_jβ^{-k}/k! ≤ (e²−1)C̄_jβ^{-1}`.
`FT@P:43`:
`Λ_j ≤ (e²−1)C̄_jβ^{-1} + Σ_{h=1}^{j}ζ_h[1+(e²−1)C̄_jβ^{-1}] ≤ e²C̄_j[β^{-1}+Σ_{h≤j}ζ_h]`.  (2.1)
`Λ_j ≥ Σ_{h≤j}ζ_h` (`k=0` terms).
(8.1) of FT, `q=log β/√β ≥ β^{-1/2}`, `√(x+y)≤√x+√y`:
**`Σ_{h≤j}ζ_h/(j!8160^j) − C_jq ≤ E_{4j} ≤ E_{≤4j} ≤ C'_j[q+(Σ_{h≤j}ζ_h)^{1/2}+Σ_{h≤j}ζ_h]`**, `C'_j=C_j(1+e²C̄_j)`.  (2.2)
Hence, under (W2): `E_0ε_k = O_k(β^{-k}) → 0` ∀k; `ζ_hE_{*,h}ε_k ≤ 2^kC_kβ^{-k}ζ_h/k!`;
`(E_{≤4j}→0 ∀j) ⇔ (ζ_h→0 ∀h≥1)`, rate `q+(Σζ_h)^{1/2}`.
(W2) gives no information on `ζ_h` (`n_k` counts `0<v` only). Missing for (1): exactly `ζ_h→0` (§6).

---

## 3. Pointwise local comparison of p_0 (proved)

### 3.1 Locality decomposition
`U,U'` admitted, equal off `S`, `|S|=M`. `‖H−H'‖≤2M`: per link the Wilson hop blocks `½(1∓γ_μ)⊗U` change by `≤‖U−U'‖≤2` (adjoint orthogonal), two off-diagonal blocks per link. `H−H'=1_{∂S}(H−H')1_{∂S}`, `∂S` = endpoints of `S`.
`B:=1−H²/49`, `q:=97/98`, `‖B‖,‖B'‖≤q`, `‖H‖,‖H'‖≤7` (A4). `B−B'=−[H(H−H')+(H−H')H']/49`, `‖B−B'‖≤4M/7`.
`δ:=D(U)−D(U')=½chir(sign H−sign H')=Σ_{k≥0}δ_k`, `δ_k=(c_k/14)chir[(H−H')B^k+H'Σ_{j<k}B'^j(B−B')B^{k−1−j}]`:
`‖δ_k‖ ≤ (M/14)[2q^k+4kq^{k−1}] ≤ M a_k`, `a_k:=(1+2k)q^{k−1}/7`;
`δ_k=1_{B_k}δ_k1_{B_k}`, `B_k:={x: d(x,∂S)≤2k}` (`H` range 1, `B` range 2), `|B_k| ≤ 2M(4k+1)⁴`.
`A:=Σ_ka_k=(7q)^{-1}[(1−q)^{-1}+2q(1−q)^{-2}]=2758.14`; `ρ_S(x):=MΣ_{k: x∈B_k}a_k`, `‖ρ_S‖_1 ≤ M²·1.53·10^{16}` (`consts.out`).

### 3.2 Lemma 3.1
`D'=D(U')` invertible, `X:=D'^{-1}δ`, `𝒢_S(U'):=Σ_xρ_S(x)g_{U'}(x)`, `c_F(M):=½+MA/4` (`c_F(1)=690.04`):
(i) `p_0(U)/p_0(U') = |det(1+X)|^{1/2}`;
(ii) `log p_0(U)−log p_0(U') ≤ ½|trX|+¼‖X‖_2² ≤ c_F(M)𝒢_S(U')`;
(iii) `log p_m(U)−log p_m(U') ≤ c_F(M)𝒢_S(U')` for every `m∈[0,1]`, `p_m=Pf(CD_m)`, `D_m=D+m(1−D)`.
Proof. (i) Singular values of `D`: `√v_l`, multiplicity 4 (A1) ⇒ `|det D|=∏_lv_l²=p_0²`; `det D=det D'·det(1+X)`.
(ii) Carleman: `|det_2(1+X)| ≤ exp(½‖X‖_2²)` (B. Simon, Trace Ideals, 2nd ed., Thm 9.2), `det(1+X)=det_2(1+X)e^{trX}`.
`D'` normal, orthonormal eigenbasis `Dφ_i=d_iφ_i`, `|d_i|≤1`: `|trD'^{-1}δ_k| ≤ Σ_i|d_i|^{-1}|⟨φ_i,δ_kφ_i⟩| ≤ Ma_kΣ_{x∈B_k}g_1(x)`.
`‖D'^{-1}δ_k‖_2² = tr[(D'^*D')^{-1}δ_kδ_k^*] ≤ M²a_k²Σ_{x∈B_k}g(x)` (`δ_kδ_k^* ≤ M²a_k²1_{B_k}`); `(Σ_kMa_kγ_k^{1/2})² ≤ MA·Σ_kMa_kγ_k`.
`g_1≤g` (`|d|≤1`) ⇒ `½|trX|+¼‖X‖_2² ≤ ½Σρ_Sg + (MA/4)Σρ_Sg`.
(iii) `D_m−D'_m=(1−m)δ`; per quartet `|(1−m)d+m|² = v+m²(1−v) ≥ v` ⇒ `(D_m'^*D_m')^{-1} ≤ (D'^*D')^{-1}` (common eigenbasis); repeat (ii). ∎
Alternative (no locality of modes): Weyl majorant + Horn, `φ(s)=log(1+s)`, `φ(e^t)` convex increasing:
`log p_0(U)−log p_0(U') ≤ ½Σ_alog(1+s_a(δ)/s_{(a)}(D'))`, `s_{(a)}` = `a`-th smallest; with (A5) `s_a(δ)≤Ce^{−ca/M}`. For `s_{(a)}≍a^{1/4}/N` [H, free counting] this is `≍(M/2c)(log N)²` — the loss (c2)/(c3) of `LB@P:125-130`.

### 3.3 Lemma 3.2 (first moment of the local Green function; uses only translation invariance)
`E_0g(x) = V^{-1}E_0 tr(D*D)^{-1} = 4V^{-1}E_0Σ_lv_l^{-1} = 4[3+(R_1−L_1)+E_0Y]`, every `x`.
Proof. `g(x)` gauge invariant; site-diagonal `Σ` preserves diagonal blocks; (A6) ⇒ `E_0g(x)` independent of `x`. `μ_0`-a.s. `h=0`: `Σ_lv_l^{-1}=3V+V(Y+A)`; `E_0A=R_1−L_1` (A2, `FT@P:121`, `j=1`). ∎
With [I5] and (W2): **`E_0𝒢_S ≤ 4‖ρ_S‖_1[3+α_N+Cq²+2C_1/β]`**, uniform. (DL) not used.
Consequence (log-mean comparison, proved under (W2)): for any measurable `T` changing only `S`, `TU` admitted,
`E_0[log p_0(TU)−log p_0(U)] ≤ c_F(M)E_0𝒢_S(U) ≤ 4c_F(M)‖ρ_S‖_1[3+α_N+Cq²+2C_1/β]`  (Lemma 3.1(ii), roles exchanged).

---

## 4. Implication (2): Lemma F_mean

### 4.1 Exact reduction (proved)
Link `e`, `env` = all other links, `π_env(dU_e) ∝ W_env(U_e)dU_e` (pure-gauge heat bath; support = admitted fibre `∩_iB(S_i^{-1},1/120)`: intersection of small geodesic balls of `SU(2)`, convex, connected; `H²≥1/2` on it ⇒ `ν` constant on it). Heat-bath operator `(Tf)(U)=∫π_env(dU'_e)f(U'_e,env)`.
`E_β[(Tp_0)1_A]=E_β[p_0π_env(A)]` ⇒ Lemma F_mean `E_β[p_01_A] ≤ C_FE_β[(Tp_0)1_A]` ⇔ `μ_0(A) ≤ C_FE_0[π_env(A)]`.
Lemma 3.1(ii), `M=1`: `p_0(U) ≤ p_0(U')e^{c_F𝒢_e(U')}` on the fibre ⇒
`μ_0(A|env) ≤ π_env(A)·E_0[e^{c_F𝒢_e}|env]`,   (4.1)
`μ_0(A|env) ≤ π_env(A)·Φ_e(env)`, `Φ_e:=sup_{fibre}p_0/E_{π_env}p_0 ≤ exp(c_FE_{π_env}𝒢_e)` (Jensen: `E_πp_0 ≥ p_0(U)E_πe^{−c_F𝒢_e}`).  (4.2)
Hölder: **(EM_p)** `E_0e^{pc_F𝒢_e} ≤ K_p` ⇒ `μ_0(A) ≤ K_p^{1/p}(E_0π_env(A))^{1−1/p}`;
**(Φ_p)** `E_0Φ_e^p ≤ K_p` ⇒ same. `p=∞`: Lemma F_mean with `C_F=K_∞`.

### 4.2 Failure: (W2)+(DL) do not give F_mean
(f1) (W2), (DL) are first moments of spectral counts; §3.3 shows `E_0𝒢_e` is already bounded by (W2) alone. (EM_p) is an exponential moment; Markov from first moments gives `P_0(𝒢_e>s) ≤ E_0𝒢_e/s` only.
(f2) (EM_p) is expected false [H]: near a neutral field with a transversal kernel (codimension 4; such fields exist in the collar, [J5] `LB@P:15`), `v_min≍|x|²`, `𝒢_e ≳ a/|x|²`, `μ_0`-density `∝ p_0 ∝ |x|²`; on an `M`-link fibre (dim `3M ≥ 4`, `M≥2`) `∫|x|²e^{ca/|x|²}d^{3M}x=∞`; on one-link fibres the tail `P_0(𝒢_e>s)` is polynomial ⇒ `E_0e^{λ𝒢_e}=∞` ∀λ>0. Same for the trace-norm form `det(1+X)≤e^{‖X‖_1}`, `‖X‖_1 ≲ 𝒢^{1/2}` (polynomial tail).
(f3) Cause: the linearisations (Carleman, trace norm) replace `log(λ(U)/λ(U'))` of a near-zero mode by `|φ(e)|²/λ²` or `|φ(e)|/λ`.
Exact form required: (Φ_p) (or `p=∞`): a one-link fibre Remez/Wegner bound on `sup p_0/E_πp_0`. [H] One near mode, `λ(x)=|λ_0+Lx|`, `x∈ℝ³`: `sup_{|x|≤R}λ²/E_{|x|≲β^{-1/2}}λ² ≤ C(Rβ^{1/2})² ≤ Cβ/120²`: polynomial in β, harmless against `e^{−cβ}`; the multi-mode version is not proved. (Φ_p) is a statement on pure-gauge fibre averages (inverse `p_0` weights relative to `μ_0`), not a consequence of `μ_0`-marginal hypotheses.
[N] 2D U(1) overlap toy (`fiber_toy.out`, `N=12`, `β=8`, 16 fibre points, `p_0:=|det D|^{1/2}`; `B1=½|trX|+¼‖X‖_2²`, `B2=½‖X‖_1` exact, no constants):

| field, link | `λ_min` on fibre | `log Φ_e` | `max` pointwise log-ratio | `E_π max B1` | `E_π max B2` |
|---|---|---|---|---|---|
| free (0,0,0) | 0.124–0.131 | 0.129 | 0.130 | 0.71 | 1.32 |
| perim .2 (1,6,4) | 0.117–0.120 | 0.147 | 0.149 | 0.84 | 1.44 |
| area .6 (0,0,0) | 0.077–0.079 | 0.127 | 0.133 | 0.86 | 1.48 |
| area .6 (1,6,4) | `2.8·10^{−16}`–0.080 | 0.115 | 16.95 | `9.1·10^{22}` | `1.2·10^8` |

Last row: fibre crosses a 2D index jump (exact zero at one point; not admitted in 4D); `Φ_e` stays `O(1)` while pointwise ratio and linearised bounds diverge. Rows `perim .5`: `ν≠0` on the whole fibre (`p_0≡0`), excluded. Inequalities (ii) and trace form verified on all `16²` pairs. 24 s, 124 MB.

---

## 5. Implication (3): Peierls at one site, S(b), rank-count floor

### 5.1 Single link: fails (frustration)
`A_p^r={‖1−U_p‖≥r}`, `e∈p`. Lemma F_mean ⇒ `μ_0(A_p^r) ≤ C_FE_0π_env(A_p^r)`.
Staples `S_1..S_6`: `‖1−S_iS_j^{-1}‖ = ‖1−U_{p_i}U_{p_j}^{-1}‖ ≤ ‖1−U_{p_i}‖+‖1−U_{p_j}‖` for every `U_e`.
Frustration `F_e^{r'}={env: inf_{U_e}max_{p'∋e}‖1−U_{p'}‖ ≥ r'}` ⊂ `∪_{p'∋e}A_{p'}^{r'}` (pointwise).
Off `F_e^{r'}`, `r'<r` [H for constants, Gaussian conditional]: `π_env(A_p^r) ≤ C(β)e^{−cβ(r−r')²}`; on `F_e^{r'}`: `π_env(A_p^r)` up to 1 (Case 2 of `PB@P:170`).
`f(r):=max_pμ_0(A_p^r)` (translation invariance (A6), six orientations):
`f(r) ≤ C_FC(β)e^{−cβ(r−r')²} + 6C_Ff(r')`, `f(r')≥f(r)`, `6C_F>1` ⇒ no bound on `f`. The same recursion fails for `μ_β`: a one-link heat bath controls the fluctuation about the conditional optimum, not the frustration.
Proved part: for `Q_e:=dist(U_e, argmax W_env)`, `μ_0(Q_e≥s) ≤ C_FE_0π_env(Q_e≥s)` (conditional deviation in mean).
Needed in addition: (i) F_mean on an `M`-link box `B_L` (constant `C_F(M)`, via (Φ_p) on the `3M`-dim fibre); (ii) a deterministic pure-gauge rigidity gap: every admitted filling of `B_L` with centre plaquette `≥r` has energy `≥ E_min(∂B_L)+Δ(r,L)`, `Δ>0` uniformly in admitted boundary data. Then `μ_0(A_p^r) ≤ C_F(M)(Cβ^{3/2})^Me^{−βΔ(r,L)} =: C_Re^{−c_Rβ}`. (ii) not available in the repo (closest: `PB@P:189` route (iii), missing).

### 5.2 Rank-count floor in mean (conditional on `E_0ρ_r ≤ C_Re^{−c_Rβ}`)
`PB@P:171`: error `12ρ_rV` per configuration; in mean `12VE_0ρ_r ≤ εVt⁴` ⇔
`t ≥ t_floor^{mean} := (12C_R/ε)^{1/4}e^{−c_Rβ/4}`; on `B_T` (A10): `t_floor^{mean} ≍ (C_R/ε)^{1/4}e^{−c_Rβ_*/4}N^{−3c_R/(4π²)}(log N)^{−c_R/(4π²)}`.
Range: `[t_floor^{mean}, u_0]` replaces `[ε^{−1/4}β^{−1/2−1/880}, u_0]`.
Physical window `t≍1/N` ⇔ `c_R ≥ 4π²/3 = 13.16`. Upper bound on `c_R` under `μ_β`: the proof of `PB@P:166-170`(ii) gives `E_βR_c/V ≥ (1/16)c_*e^{−β/8533}` at threshold `1/480` ⇒ `c_R ≤ 1/8533` there; every admitted plaquette has `1−½TrU_p=½‖1−U_p‖²<1/28800`, so no threshold inside the collar carries a Boltzmann cost exponent near 13 [H for `μ_0`: same order]. Hence in-mean Peierls lowers the floor by a power of `N` (`N^{−3c_R/(4π²)}`) and does not reach `1/N`.

### 5.3 S(b) in mean (proved from (W2)+(DL_h))
`E_0k_t ≤ 4C_1Vt⁴` (`t≤β^{-1/2}`, (W2) `k=1`); `E_0k_t ≤ 4c_1Vu_0⁴+12Ve^{−Vσ} ≤ 5c_1(log β)²Vt⁴` (`β^{-1/2}<t≤u_0`, `LB@P:150-152`).
(DL_h), `sup_{E_RM}⟨h⟩ ≤ C_hℓ²/β` (`ℓ≤H`, A8):
`E_0Σ_yh(y)trΠ_t(y,y) ≤ C_DLC_h(log N)^aℓ²β^{-1}E_0k_t + 48Ve^{−cVσ}`, i.e. `δ_2 = C_DLC_h(log N)^aℓ²/β`.
On `B_T` (`β≍log N`): `δ_2→0` ⇔ `ℓ² = o((log N)^{1−a})`; requires `a<1`; `a=0`: `ℓ=o(β^{1/2})`, compatible with `ℓ_max≍ε^{1/2}(β/log β)^{1/4}` (`LMC@P:170`).
Remaining for Lemma S below `u_0` in mean: S(a) defect of Prop D (`LMC@P:101-108`, floor `σ/β` from `E_RM`) → in-mean plaquette tails, i.e. §5.1; Γ-term (`OS@P:167-169`, `LMC@P:180`) unchanged.

---

## 6. Implication (4): ζ_1, localized part

### 6.1 Lemma 6.1 (pointwise replacement of Lemma F of LB; proved)
`U` admitted, `h(U)=1`, `U'` admitted, `D(U')` invertible, `U=U'` off `S`, `|S|=M`:
**`p_red(U) ≤ e·V(Y+A)(U')·p_0(U')·exp[c_F(M)𝒢_S(U')]`**.
Proof. `p_m(U)=m²∏_{pos}[v_l+m²(1−v_l)] ≥ m²p_red(U)` (zero quartet: `v+m²(1−v)=m²`; positive: `≥v`). Lemma 3.1(iii): `p_m(U) ≤ p_m(U')e^{c_F𝒢_S(U')}`. `p_m(U')=p_0(U')∏_l(1+m²w_l) ≤ p_0(U')exp(m²V(Y+A)(U'))`. `inf_m m^{-2}e^{m²V(Y+A)} = eV(Y+A)` at `m²=[V(Y+A)]^{-1}`; `m≤1` since `V(Y+A) ≥ (3V/64)/255 ≥ 1` (hard band `⊂Hi`, `w≥1/255` there, `FT@P:84`). ∎
`h` general: `p_red(U) ≤ (eV(Y+A)/h)^h p_0(U')e^{c_F𝒢_S(U')}`.

### 6.2 Consequence (conditional)
Chain of `LB@P:114-117` with Lemma 6.1 averaged over `U'∈B`:
`ζ_1^{loc}(M) ≤ 4e·N⁴C_0^M(c^{-1}β^{3/2})^M exp[−β(9π²/5−2η)+C√(βMη)+CM]·K_M`,
`K_M := sup_{|S|≤M}E_0[(Y+A)e^{c_F(M)𝒢_S}]`.
Factor `V` from `m^{-2}` cancels `V^{-1}` in `ζ_1`; position entropy `N⁴` stays.
On `B_T`, `M`, `η` fixed: `N⁴e^{−(9π²/5)β} = e^{−(9π²/5)β_*}N^{4−27/5}(log N)^{−9/5}`, `27/5−4=7/5` ⇒ `ζ_1^{loc}(M) ≤ C_{M,β_*}K_MN^{−7/5+6η/π²+o(1)}` → 0 if `K_M<∞` (`β^{3M/2}`, `e^{C√(βMη)}` are `N^{o(1)}`). Linear `β=κlog N`, `η` small: → 0 iff `κ>20/(9π²)=0.2252`.
Status of `K_M`: exponential moment of type (EM_p); by 4.2(f2) expected infinite for `M≥2` [H]; with (Φ_p) on the `3M`-dim ball fibre in place of the linearisation the chain closes in the same way.
Comparison with LB Lemma F: LB needs `Λ_F ≤ C_FM log β` pointwise (gain `N^{−(9π²/5)κ}`); Lemma 6.1 is pointwise and proved, at the price `N⁴` and the moment `K_M`.
Still missing for `ζ_h → 0`: Lemma G (`ν=0`, `h≥1`: no action gain in (A7), Lemma 6.1 gives no smallness); Lemma D (`M≫log N`: `c_F(M)∝M`, `(Cβ^{3/2})^M` vs fixed gain); `h≥2` (disjoint sets, not written).

---

## 7. Implication (5): status and consistency

### 7.1 (DL) from (W2) + proved inputs: no
- Combes–Thomas: decay of `(D−z)^{-1}(x,y)` at rate `∝dist(z,σ(D))`; for low modes `z` lies in the low band, no eigenvector bound.
- (W2) is a functional of the law of `{v_l}` only; (DL) of eigenvectors. Random operators with Wegner bounds and localized eigenvectors (Anderson localization regime) exclude an abstract implication.
- Proved substitutes: §3.3 (`E_0trΠ_t(y,y)=V^{-1}E_0k_t` exactly, translation invariance); (A9) site-mean local law for `t≥u_0`. Below `u_0` the content of (DL) is the decorrelation of `trΠ_t(y,y)` from local roughness `h(y)` — (DL_h).
- (DL) is not needed for any first-moment statement here (§3.3); it enters only §5.3.

### 7.2 Consistency of (W2) with repo lower bounds
- `P_{2l}/P_0 ≥ (cV/2)^l/(2l!)` (A11): `R_1 ≥ R_1−L_1 = α_N+O(q²) ≥ c` (A2) from the band `v>1/β`; (W2) bounds only `L_1−ζ_1=E_0Y`. Consistent.
- `A_2^sep ≥ 98304(log β−log log β)−C` (A11): obtained at `m=u_0`, factor `log(1/u_0)` = modes `√v∈[u_0,1]` (`TB/refinement.md@P:51-58`); (W2) concerns `√v≤β^{-1/2}<u_0`. Disjoint bands. Consistent. Same for `liminf A_k^sep/log β>0`, `log Q(√y) ≥ y[(3/π²)(log β−log log β)−C_R]` (`(3/π²)·2log(1/u_0)`), `μ_N{d≥R/N}≥c_k(N/R)^k`, `R≤√β/(log β)²` (lattice distances `≤u_0^{-1}`-scale).
- Extensive price `O(Vs)`: (W2) involves no partition ratio. Consistent.
- Pointwise inverse bounds false (`FR@P:84`): nonzero-index/zero-mode sets; `μ_0`-null or in `h`-sectors, outside `n_k`. Consistent.
- Tube `P_0(T_ε,2Nσ_min<s)∝s⁶` (`LB@P:20`): `n ∝ N²ε³ ≤ ε²` for `ε≤N^{-2}`. Consistent.
- Prop 6.1, Prop 6.2 (`PB@P:164-182`): event-level floors at `e^{−Vσ'}`; in-mean statements unaffected. Consistent.
- Pure-contact degeneracy (`FR@P:87`): (W2) `k=1` ⇒ `x_b²E_0Σ_{v≤N^{-2}}w ≤ x_b²V·2C_1N^{-2} ≤ 8192C_1` (`x_bN≤64`): low-window part of `M_1` bounded; if all `M_j` bounded, pure contact of transported words follows (proved implication, `FR@P:87`), not a contradiction.
- κ-dependence: `C_1(ℓ)≳ℓ^{12}` and failure of `(W_1)` for `κ<3/π²` [H] (`LB@P:50-55`): (W2) stated only along `B_T`, constants `C_k(β_*)`. Uniformity in `β_*` must not be required.
No proved repo statement contradicts (W2) or (DL).

### 7.3 (DL) vs localized defects [H]
`ν=0` pairs of small instantons (action `≥2·9π²/5` per pair, [J3]) separated by `R`, splitting `≍R^{-3}`; `√v≤1/N` needs `R≳N^{1/3}`; expected number `≍VR⁴e^{−(18π²/5)β} = N^{16/3−54/5+o(1)}` on `B_T`; contribution to LHS of (DL) at `t≍1/N` `≍N^{−5.47}` vs RHS `≍(log N)^aN^{-4}`. Consistent.
