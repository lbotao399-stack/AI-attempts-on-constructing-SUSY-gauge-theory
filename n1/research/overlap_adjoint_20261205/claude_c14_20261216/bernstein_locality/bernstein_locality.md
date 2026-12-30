Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 05a3d11. Distinct (non-Anthropic) analytic review requested.

# Locality of the Bernstein index B_e; zero-quartet multiplicity at one fibre point

Keys. `P` = `05a3d110b47099207a7e50228c29b330fddd51de` (PR #600 head, read-only clone). `OA` = `n1/research/overlap_adjoint_20261205/`, `CC` = `OA/claude_c14_20261216/`. `SLF` = `CC/single_link_fibre/single_link_fibre.md`, `FM` = `CC/fibre_moment.md`, `AR` = `CC/annealed_reduction.md`, `GW` = `OA/gauge_weight.md`, `RWL` = `OA/rotated_wilson_locality_obstruction.md`, `TZ` = `OA/in_range_thermal_zero_modes.md`, `ML` = `OA/marked_locality.md`.
[N] numerical, [H] heuristic, unmarked = proved here or imported. Scripts/outputs in `c14/L/`: `loc.py` (§2), `flux.py` (§3), `run.sh`, `replay.sh`, `replay.list`, `replay_flux.list`; outputs `*.out`, peak memory `*.time`. Each run `≤ 86 s`, `≤ 0.89 GB`, one thread, one process; six runs replayed byte-identical apart from `[t=…]` (`replay/`).

## 0. Imported (read at P)

- (I1) `GW@P:74-76,88-92`: admitted `‖1−U_p‖ < 1/120`; adjoint cap `1/60`; `H² ≥ ½`, `‖H‖ ≤ 13` on the closed support. `RWL@P:27`: `H` range one; `sign H = (H/7)Σ_k c_k(1−H²/49)^k`, truncation before order `l`: propagation `≤ 2l−1`, norm tail `≤ 98(97/98)^l` (real links). `ML@P:43-48`: complex links, `‖H(z)−H(0)‖ ≤ 8/2047` for arbitrarily many links.
- (I2) `SLF@P:29-31` (Lemma 1.1: `g_θ(τ) = Pf(CD(Z_θ(τ)))`, `Z_θ(τ) = (1+iτθ̂·σ)U*`, holomorphic for `|τ| < g/(2+g)`, `‖Ad Z_θ(τ) − Ad U*‖ ≤ 2|τ|/(1−|τ|)`); `SLF@P:35` (`B_e := max_θ log[max_{|τ|=κ_0ρ_θ}|g_θ|/m]`, `m = f_e(U*) = max_{F̄_e}f_e`); `SLF@P:56-70` (Theorem A); `SLF@P:86-89` (Prop C: zero of order `q` at `U_0 ∈ F̄_e` ⇒ `B_e ≥ q log κ_0`; `dim ker D(U_0) = 4k` ⇒ `q ≥ 2k`); `SLF@P:96-104` (Prop E, `𝒢_2 ∝ V`); `SLF@P:80` (`‖Σ_{i∈S}ΔH_i‖ ≤ 8max_iε_i`, Schur); `SLF@P:135-149` (§7 table).
- (I3) `SLF@P:98-100`: `Δ := H(Z)−H(U*) = P_eΔ_eP_e`, `rank Δ ≤ 12`, `G_t := (H(U*)−it)^{−1}`, `‖P_eG_tP_e‖ ≤ 1/s_t`, `s_t := (g²+t²)^{1/2}`; `(H(Z)−it)^{−1}ΔG_t = G_tP_eM_tP_eG_t`, `M_t := Δ_e(1+g_tΔ_e)^{−1}`, `‖M_t‖ ≤ εs_t/(s_t−ε)`, `rank M_t ≤ 12`; `δ := D(Z)−D(U*) = −(1/2π)chir∫G_tP_eM_tP_eG_t dt`.
- (I4) `FM@P:62-63,69-70`: `γ(t) := ‖P_e(H+it)^{−1}|D|^{−1}(H−it)^{−1}P_e‖`, `𝒢_1 := (1/π)∫γ(t)dt`; `Q_e := (1/π)∫(H−it)^{−1}P_e(H+it)^{−1}dt ≥ 0`, `trQ_e = tr(P_e|H|^{−1})`, `𝒢_1 ≤ tr(|D|^{−1}Q_e)`; `D` normal, `chir|D|chir = |D|`. `FM@P:45` (Prop 2(a)): `‖D(U)−D(U')‖ ≤ ‖H(U)−H(U')‖/(2g)`. `FM@P:55`: `|det(1+X)| ≤ ∏_j(1+s_j(X))` (Weyl majorant). `FM@P:92-94` (Prop 5). `FM@P:138` (D2(i): flat mechanism `k ≤ 3` [H]; `k(N)→∞` open).
- (I5) `AR@P:69`: singular values of `D` = `√v_l`, multiplicity 4; `p_0 = ∏_l v_l = |det D|^{1/2}`. `AR@P:91-96` (§4.1), `AR@P:154` (`K_M`).
- (I6) `TZ@P:5,11,13`: J5 field (seam `iσ_1` on temporal links at `x_4 = T−1`, separate antiperiodic spin seam); at `α = 0` the only zero modes are the eight constant spinors in the two colour directions reversed by `iσ_1`.

Literature (exact forms used). Weyl/Ky Fan: `s_{i+j−1}(A+B) ≤ s_i(A) + s_j(B)` for compact `A,B`. Trace norm: `Σ_j log(1+s_j(X)) ≤ Σ_js_j(X) = ‖X‖_1`.

Notation. `D_0 := D(U*)`, `H_0 := H(U*)`, `g := min|spec H_0|` (`≥ 2^{−1/2}`, I1). `|D_0| = Σ_{σ>0}σE_σ` (spectral projections; `D_0` invertible since `m > 0`), `Ω := D_0|D_0|^{−1}` (unitary, commutes with `|D_0|`, `E_σ`). `W_σ := tr(E_σQ_e)` at `U*`. `x := κ_0 tan R_F`, `ε_* := 2x/(1−x)` (`κ_0 = 6`: `ε_* = 0.22225`), `c_g := ε_*g/(g−ε_*)`, `r_Δ := 12` (4D), `6` (2D: `rank ½(1∓γ_μ) = 1`). `Λ := log(1 + ½c_g𝒢_1(U*))`.

---

## 1. Lemma L (locality of B_e)

### 1.1 Statement
`f_e ≢ 0` on `F_e`, `1 < κ_0 ≤ 15`, `ε_* < g`. For every set `S` of eigenvalues of `|D_0|`:
**`B_e ≤ Λ·Σ_{σ∈S}dim E_σ + (r_Δ/4)c_g·Σ_{σ∉S}W_σ/σ`**;  (1.1)
with `S_* := {σ: (r_Δ/4)c_gW_σ/σ > dim E_σ·Λ}`:
**`B_e ≤ Σ_σ min{dim E_σ·Λ, (r_Δ/4)c_gW_σ/σ}`**.  (1.2)
`N_e := ¼Σ_{σ∈S_*}dim E_σ` (number of saturated quartets): `B_e ≤ 4N_eΛ + (r_Δ/4)c_gΣ_{σ∉S_*}W_σ/σ`.

### 1.2 Proof
(i) `Z` on a circle `|τ| = κ_0ρ_θ`: (I2) `‖Δ_e‖ ≤ ε_*`; `log|g_θ(τ)/m| = ½log|det D(Z)/det D_0| = ½log|det(1+D_0^{−1}δ)|`.
(ii) `D_0^{−1} = |D_0|^{−1}Ω^*`; similarity by `|D_0|^{1/2}`:
`det(1+D_0^{−1}δ) = det(1+Y)`, `Y := |D_0|^{−1/2}Ω^*δ|D_0|^{−1/2} = −(1/2π)∫(|D_0|^{−1/2}Ω^*chirG_tP_e)M_t(P_eG_t|D_0|^{−1/2})dt`.
(iii) (I4) `Ω|D_0|^{−1}Ω^* = |D_0|^{−1}`, `chir|D_0|^{−1}chir = |D_0|^{−1}`:
`‖|D_0|^{−1/2}Ω^*chirG_tP_e‖² = ‖P_eG_t^*|D_0|^{−1}G_tP_e‖ = γ(t)`, `‖P_eG_t|D_0|^{−1/2}‖² = γ(−t)`.
`‖M_t‖ ≤ ε_*s_t/(s_t−ε_*) ≤ c_g` (`s_t ≥ g`) ⇒
`‖Y‖ ≤ (c_g/2π)∫(γ(t)γ(−t))^{1/2}dt ≤ (c_g/2π)∫½(γ(t)+γ(−t))dt = ½c_g𝒢_1`.  (1.3)
(iv) `Π_S := Σ_{σ∈S}E_σ`, `r := rank Π_S = Σ_{σ∈S}dim E_σ`, `Q' := 1−Π_S` (function of `|D_0|`: commutes with `Ω`, `chir`). `Y = (Π_SY + Q'YΠ_S) + Q'YQ'`, `rank(Π_SY+Q'YΠ_S) ≤ 2r` ⇒ (Weyl, `i = 2r+1`) `s_{2r+j}(Y) ≤ s_{2r+1}(Π_SY+Q'YΠ_S) + s_j(Q'YQ') = s_j(Q'YQ')`, `s_j(Y) ≤ ‖Y‖` for `j ≤ 2r`.
(v) (I4) Weyl majorant:
`log|g_θ(τ)/m| ≤ ½Σ_jlog(1+s_j(Y)) ≤ ½·2r·log(1+‖Y‖) + ½Σ_jlog(1+s_j(Q'YQ')) ≤ r log(1+‖Y‖) + ½‖Q'YQ'‖_1`.
(vi) `γ'(t) := ‖P_eG_t^*|D_0|^{−1}Q'G_tP_e‖`, `𝒢_1^{Q'} := (1/π)∫γ'dt`; as (iii) with `|D_0|^{−1}Q'`, `‖M_t‖_1 ≤ r_Δ‖M_t‖`:
`½‖Q'YQ'‖_1 ≤ ½(r_Δc_g/2π)∫(γ'(t)γ'(−t))^{1/2}dt ≤ (r_Δ/4)c_g𝒢_1^{Q'}`;
`𝒢_1^{Q'} ≤ (1/π)∫tr(P_eG_t^*|D_0|^{−1}Q'G_tP_e)dt = tr(|D_0|^{−1}Q'Q_e) = Σ_{σ∉S}W_σ/σ`.
(vii) (1.3), (v), (vi), max over `τ`, `θ̂` ⇒ (1.1). (1.2): choose `S = S_*`. ∎

### 1.3 Locality of the weights
`φ_e(x) :=` graph distance (periodic `ℓ¹`) from `x` to the endpoints of `e`; `α > 0`, `b := d(e^α−1) < g`, `J(b) := ∫_ℝdt/(s_t−b)²`, `m_σ^{(α)} := tr(E_σe^{−2αφ_e})`:
**`W_σ ≤ (J(b)/π)·m_σ^{(α)}`**;  `Σ_σW_σ = tr(P_e|H_0|^{−1}) ≤ dim P_e/g`.  (1.4)
Proof. `X = (d−1) + Σ_μT_μ`, `T_μ = −[P_−^μ⊗A_μ + P_+^μ⊗A_μ^*]`, `A_μ` = covariant shift (unitary, commutes with spin), `P_∓^μ = ½(1∓γ_μ)` ⇒ `‖e^{αφ}T_μe^{−αφ}−T_μ‖ = max(‖e^{αφ}A_μe^{−αφ}−A_μ‖, ‖(…)^*‖) ≤ e^α−1` (`φ` 1-Lipschitz); `chir` site-diagonal ⇒ `‖e^{∓αφ}H_0e^{±αφ}−H_0‖ ≤ b` ⇒ `‖e^{−αφ}G_t^*e^{αφ}‖ ≤ (s_t−b)^{−1}`.
`P_ee^{αφ} = P_e` ⇒ `P_eG_t^*E_σ = P_e(e^{−αφ}G_t^*e^{αφ})e^{−αφ}E_σ`;
`W_σ = (1/π)∫‖P_eG_t^*E_σ‖_2²dt ≤ (1/π)∫(s_t−b)^{−2}dt·‖e^{−αφ}E_σ‖_2² = (J(b)/π)m_σ^{(α)}`. ∎
Hence `S_* ⊂ {σ: σ·dim E_σ·Λ < (r_Δ/4)c_g(J(b)/π)m_σ^{(α)}}`:
**`N_e ≤ 𝒩_e := ¼Σ_σdim E_σ·1{σ < (r_Δ/4)c_g(J(b)/π)m_σ^{(α)}/(dim E_σΛ)}`**,
a count of eigenspaces of `|D_0|` below a threshold proportional to their exponentially weighted mass near `e`.
Norms of `ΔD` used along complex `τ`: only `‖Δ_e‖ ≤ ε_*` on the circles (Lemma 1.1 region, `ε_* < g`), `rank Δ_e ≤ r_Δ`, and the real gap `g` at `U*`; the polynomial truncation of (I1) is not used.

### 1.4 Volume independence
Every term of (1.2) is a ratio `W_σ/σ` (first power of `σ`) or `log(1+c𝒢_1)`, `𝒢_1 ≤ Σ_σW_σ/σ`. Delocalised zero quartet of a J5-type field: `W_σ ∝ V^{−1}` (amplitude at `e`), `σ(U*) ∝ V^{−1}` (first-order lift, coupling `∝ V^{−1}`) ⇒ `W_σ/σ` `V`-independent. Prop E (I2) uses `W_σ/σ²`-type weights (`𝒢_2`), `∝ V`.
[N] (§2): `σ_min·V = 8.33·10^{−3}` and `W_{σ_min}·V = 8.0` (2D, `V = 36,64,144`), `16.0` (4D, `V = 32,108`); `W/σ = 960.06` (2D, all `V`), `1920.12` (4D, two degenerate quartets, both `V`).
Consistency with Prop C: an exact `4k`-fold kernel at `U_0 ∈ F̄_e` forces `B_e ≥ 2k log κ_0`; (1.2) caps the contribution of each eigenspace at `dim E_σΛ`; numerically `N_e = k`.

---

## 2. Numerics (`loc.py`; conventions of `SLF@P:133`: round fibre `|z| ≤ r_F = 0.008333`, `U*` = argmax on the `m = 2` grid, `κ_0 = 6`, rays = 6 axes (`2D`, `3³×4`) or 14 (`2³×4`) plus direction to `U_e^0`, `nc = 8` circle points; `ε_*` = theory value `0.22225` (measured `≤ 0.22224`); `g` = gap of `H(U*)`)

| lattice, env | `V` | `B_e` | `𝒢_1(U*)` | lowest `σ` (dim) | `W/σ` lowest | `Λ` | `N_e` | (1.2) bound | `½Σlog(1+s_j(Y))` | `r log(1+‖Y‖)+½‖Q'YQ'‖_1` | `max‖Y‖` / (1.3) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 2D `6²` j5 | 36 | 5.12034 | 241.05 | `2.315·10^{−4}` (4) | 960.06 | 3.5685 | 1 | 18.93 | 5.175 | 10.43 | 12.76 / 34.46 |
| 2D `8²` j5 | 64 | 5.12039 | 241.15 | `1.302·10^{−4}` (4) | 960.06 | 3.5687 | 1 | 19.12 | 5.175 | 10.44 | 12.76 / 34.47 |
| 2D `12²` j5 | 144 | 5.12040 | 241.25 | `5.787·10^{−5}` (4) | 960.06 | 3.5690 | 1 | 19.31 | 5.176 | 10.45 | 12.77 / 34.49 |
| 2D `12²` free+noise `10^{−3}` | 144 | `8·10^{−5}` | 1.379 | 0.1303 (4) | 0.426 | 0.1798 | 0 | 5.29 | 0.185 | 0.191 | 0.080 / 0.20 |
| `2³×4` J5(0) | 32 | 10.21320 | 240.60 | `2.604·10^{−4}` (8) | 1920.12 | 3.5665 | 2 | 38.42 | 10.333 | 20.62 | 12.36 / 34.39 |
| `2³×4` J5(0)+noise `10^{−4}` | 32 | 10.09728 | 233.34 | `2.685·10^{−4}` (4,4) | 930.99, 930.97 | 3.5368 | 2 | 38.19 | 10.219 | 20.39 | 11.99 / 33.36 |
| `2³×4` free+noise `3·10^{−4}` | 32 | 0.00426 | 0.791 | 0.3825 (4) | 0.654 | 0.1071 | 6 | 10.45 | 0.215 | 0.805 | 0.030 / 0.11 |
| `3³×4` J5(0) | 108 | 10.22101 | 240.48 | `7.715·10^{−5}` (8) | 1920.12 | 3.5658 | 2 | 36.68 | 10.316 | 20.61 | 12.32 / 34.37 |

Decomposition of (1.2) (J5 rows): saturated part `4N_eΛ` = 14.27 (2D), 28.53 (4D); linear rest 4.66 / 4.84 / 5.04 (2D `V = 36/64/144`), 9.89 (`2³×4`), 8.15 (`3³×4`).
Checks [N]: `log|g_θ/m| = ½log|det(1+Y)|` to `≤ 6·10^{−7}`; step (v) `½log|det(1+Y)| ≤ ½Σlog(1+s_j(Y))` on all circle points; (1.4) `max_σW_σ/((J/π)m_σ^{(α)}) ≤ 0.10` (`b = g/2`); `trQ_e = tr(P_e|H_0|^{−1})` to all digits.
(1.4)-form of (1.2) (`W_σ → (J/π)m_σ^{(α)}`, `b = g/2`, `α = 0.118` (4D), `0.223` (2D)): 122.6 / 156.3 / 197.4 (2D `V = 36/64/144`), 574.1 (`2³×4`), 1614.1 (`3³×4`): the weights `e^{−2αφ}` have range `1/(2α) ≈ 4` comparable to the box; the majorant is valid but not informative at these `V`.
Readings [N]: (1.2) is `V`-independent within 2% where `B_e` is; ratio bound/`B_e` = 3.7 (J5); the loss is (1.3) (`Λ = 3.57` vs `log(1+max‖Y‖) = 2.56`) and the factor `2r` of step (iv); `N_e` = number `k` of zero quartets of J5 (`k = 1` in the 2D analogue, `k = 2` in 4D). Free-type rows: `B_e ≤ 5·10^{−3}` while (1.2) `= 5.3`, `10.5`: the linear rest `(r_Δ/4)c_gΣW_σ/σ` is a trace-norm bound with no cancellation (`C_0`-type constant).

---

## 3. Zero-quartet multiplicity at one fibre point (`ν = 0`, thermal antiperiodic spin)

Conventions (I6, `sl.py`, `loc.py`, `flux.py`): Wilson `r = 1`, mass `−1`, `H = chir X`, spin antiperiodic in direction 4, colour adjoint, lattice `N_1×N_2×N_3×T`.

### 3.1 Proposition F (flat fields): `k ∈ {0, 2}`
`U_p = 1` for all `p`. Tree gauge: links `1` except one slice per direction carrying `h_μ`; flatness ⇒ `μ ↦ h_μ` homomorphism of `ℤ⁴` ⇒ `h_μ` commute in `SU(2)` ⇒ `h_μ = g e^{iθ_μσ_3}g^{−1}`. `Ad h_μ` = rotation by `2θ_μ` about `n̂ = Ad(g)e_3`; colour `ℂ³ = ℂn̂ ⊕ ℂe_+ ⊕ ℂe_−`, phases `1, e^{2iθ_μ}, e^{−2iθ_μ}`. Each component: free Wilson field, twisted momenta `p_μ ∈ (2πℤ + φ_μ)/L_μ`, `φ_μ` = colour phase `+ πδ_{μ4}`.
Free kernel: `X(p) = iΣγ_μ sin p_μ + Σ(1−cos p_μ) − 1`, `D(p) = ½(1 + X(p)/|X(p)|)` ⇒ `D(p) = 0 ⇔ X(p) = −|X(p)| ⇔ sin p_μ = 0 ∀μ, Σ(1−cos p_μ) < 1 ⇔ p = 0`; at `p = 0`: all 4 spinors.
`n̂`: `φ_4 = π` ⇒ no kernel. `e_±`: kernel iff `2θ_i ≡ 0` (`i = 1,2,3`), `2θ_4 ≡ π` (then both `e_+`, `e_−`).
**`dim ker D ∈ {0, 8}`, `k ∈ {0, 2}`; `k = 2` iff `Ad h_i = 1`, `Ad h_4` = rotation by `π`** (J5(0): `h_4 = iσ_1`, (I6)).
Periodic time: `n̂` always 4, `e_±` iff `2θ_μ ≡ 0` ∀μ ⇒ `k ∈ {1, 3}`. `FM@P:138` "`k ≤ 3`" is the periodic count; thermal: `k ≤ 2`.

### 3.2 Proposition R (abelian flux): `k = 2|n|`, `ν = 0`, admitted for `|n| < N²arcsin(1/240)/π`
Field (`N_1 = N_2 = N`, `n ∈ ℤ`): `U_1(x) = e^{ia_1σ_3}`, `U_2(x) = e^{ia_2σ_3}`, `a_1 = −2πnx_2/N²`, `a_2 = (2πnx_1/N)·1{x_2 = N−1}`; `U_3 = 1`; `U_4 = iσ_3` on `x_4 = T−1`, else `1`.
(R1) `U_p = e^{i(2πn/N²)σ_3}` on `(1,2)`-plaquettes (`a_1(x)+a_2(x+1̂)−a_1(x+2̂)−a_2(x) ≡ 2πn/N²` mod `2π`, both cases `x_2 < N−1`, `x_2 = N−1`), `U_p = 1` otherwise (abelian, `x_3,x_4`-independent; seam commutes). `‖1−U_p‖ = 2sin(π|n|/N²)` ⇒ admitted ⇔ `|n| < N²arcsin(1/240)/π = 1.3263·10^{−3}N²`; first admitted: `N = 28` (`|n| = 1`), `N = 40` (`|n| ≤ 2`). Wilson deficit `Σ_pβ(1−½TrU_p) = βN²N_3T(1−cos(2πn/N²)) ≈ 2π²βn²N_3T/N²` (`= 2π²βn²` on `N⁴`).
(R2) Colour: `Ad e^{iaσ_3}` acts on `e_±` by `e^{±2ia}` (charge `±2`), on `e_3` by 1. Direction 4: `e_±`: seam `−1` × spin `−1` = periodic; `e_3`: antiperiodic. `X` commutes with (twisted) translations in 3, 4 ⇒ blocks `p_{34}`; `e_±`, `p_{34} = 0`: 34-hops give `−½(1−γ_μ)−½(1+γ_μ) = −1` per direction ⇒ `X|_{p_{34}=0} = 1 + Σ_{μ=1,2}[2D Wilson hops, charge ±2, γ_1,γ_2]`. `σ_{34} := −iγ_3γ_4 = ±1` commutes with `γ_1,γ_2`; `γ_5 = −σ_{12}σ_{34}`, `σ_{12} := −iγ_1γ_2`; on `σ_{34} = ±1`: `(γ_1,γ_2) ≅ (σ_1,σ_2)`, `σ_{12} ≅ σ_3`, `H = ∓H_{2D}`, `γ_5sign H = σ_{12}sign H_{2D}` ⇒ **`D|_{p_{34}=0,e_±} = D_{2D}^{(±2)} ⊕ D_{2D}^{(±2)}`**, 4D chirality `∓σ_3` on the two copies.
⇒ `dim ker D ≥ 2(dim ker D_{2D}^{(+2)} + dim ker D_{2D}^{(−2)})`, chiralities balanced in this block.
(R3) `ν = 0` exactly: `𝒰ψ(x) := γ_3γ_5ψ(x_1,x_2,−x_3,x_4)`; `(γ_3γ_5)γ_3(γ_3γ_5)^{−1} = −γ_3`, `γ_{1,2,4}` fixed, `γ_5 ↦ −γ_5`; field `x_3`-independent, `U_3 = 1` ⇒ `𝒰X𝒰^{−1} = X`, `𝒰H𝒰^{−1} = −H`, `𝒰D𝒰^{−1} = D`, `𝒰` exchanges `ker D ∩ {γ_5 = ±1}` ⇒ `n_+ = n_−`.
(R4) 2D index `n_+−n_− = −½tr sign H_{2D}` (from `tr γ_5 = 0`, `tr(γ_5D) = ½tr sign H`, non-real eigenvalue pairs traceless): [N] `flux2d_*.out`:

| `N` | `n` | chord | `ind D_{2D}^{(+2)}` | `dim ker` | `ind D_{2D}^{(−2)}` | `dim ker` | admitted |
|---|---|---|---|---|---|---|---|
| 6 | 1 | 0.1743 | −2 | 2 | +2 | 2 | no |
| 6 | 2 | 0.3473 | −4 | 4 | +4 | 4 | no |
| 8 | 2 | 0.1960 | −4 | 4 | — | — | no |
| 28 | 1 | 0.008014 | −2 | 2 | +2 | 2 | yes |
| 40 | 2 | 0.007854 | −4 | 4 | +4 | 4 | yes |

Kernel chiral (one chirality), `min|H_{2D}| ≥ 0.99` (admitted rows).
⇒ **`dim ker D = 8|n|`, `k = 2|n|`**, `ν = 0`, at `U_e = U_e^0` for every link `e` ([N] for the listed `(N,n)`: (R2) lower bound with `ind_{2D} = ∓2n`; equality and full 4D count `8|n|` [N] on `6²×2²` (`n = 1`) and `8²×2²` (`n = 2`): kernel colour weights `(e_1,e_2,e_3) = (4n, 4n, 0)`, all in the `(x_3,x_4)`-constant sector, chirality `(4n, 4n)`, `−½tr sign H = 0`).
**`k_max^{admitted}(N) ≥ 2(⌈1.3263·10^{−3}N²⌉ − 1) ~ N²/377`** (given `ind_{2D} = ∓2n` for all admitted `(N,n)`: [N] at `N = 28, 40`; general `N` not proved here).

### 3.3 Single-link fibres of the flux family [N] (`flux4d_*.out`; non-admitted analogues, chords 0.174, 0.196; `U_e = e^{iz·σ}U_e^0`, `z = s·u`, `u = (0.6,0.48,0.64)/|·|`, and `z = s·e_3`, `s ∈ {0.004, 0.008}`)

| lattice, `n`, `k` | link `e` | `dim ker D` on the fibre points | lifted quartet: `v(s=0.004)`, `v(0.008)` |
|---|---|---|---|
| `6²×2²`, 1, 2 | direction 1 | 8 (all points) | — |
| `6²×2²`, 1, 2 | direction 3 | 4 | `3.06·10^{−9}`, `1.22·10^{−8}` (`∝ s²`) |
| `6²×2²`, 1, 2 | direction 4 | 4 | `3.06·10^{−9}`, `1.22·10^{−8}` |
| `6²×2²`, 1, 2, non-uniform flux (`a_μ += 0.1r_μ`) | direction 3 | 4 | `2.95·10^{−9}`, `1.18·10^{−8}` |
| `8²×2²`, 2, 4 | direction 1 | 16 | — |
| `8²×2²`, 2, 4 | direction 3 | 12 | `1.06·10^{−8}` (`s = 0.008`) |

Readings [N]: one link lifts at most one quartet (direction 3, 4), none (direction 1); the remaining `4k−4` (resp. `4k`) zero modes persist at every tested point, generic direction included. Count of lifted modes = rank of the evaluation of `ker D(U_e^0)` on the endpoints of a direction-3 link (`x_3`-constant modes, 2D evaluation rank 1, × 2 colours × 2 spinors = 4); direction 1 (`n = 1`): evaluation rank 8, lifted 0 (protection by a symmetry not identified here).
Consequence [N]: `f_e ≡ 0` on the tested fibre points of every link direction once `k ≥ 2`; the flux environments with `k ≥ 2` lie outside the env-support of `μ_0` (`p_0 = 0` on the fibre, as for `ν ≠ 0`, `SLF@P:36`); `B_e` is undefined there and Prop C (needs `f_e ≢ 0`) gives no lower bound.

### 3.4 Status of unbounded multiplicity
- Exact: admitted `ν = 0` fields with `k(N) = 2|n| → ∞` zero quartets at one fibre point exist given (R4) for all `N` (`k ~ N²/377`); flat fields give `k ≤ 2` (Prop F).
- Not obtained: `k(N) → ∞` together with `f_e ≢ 0`. [N] §3.3: a single link lifts `≤ 1` quartet of this family. `sup_{env: f_e≢0}B_e < ∞`: open.
- Neighbourhood (exact): `ε := max_{links}‖Ad U − Ad U^{flux}‖` ⇒ (`SLF@P:80`, `FM@P:45`) `‖D(U)−D(U^{flux})‖ ≤ 8ε/(2g) = 4√2ε` ⇒ Weyl: `4k` singular values `≤ 4√2ε` ⇒ **`p_0(U) ≤ (32ε²)^{k}`** on the whole `ε`-neighbourhood, every fibre point included; Wilson factor `e^{−2π²βn²N_3T/N²}` relative to the vacuum (R1).
- `B_e` near the family [H]: by (1.2) only eigenspaces with `(r_Δ/4)c_gW_σ/σ > dim E_σΛ` count at full weight; zero modes invisible at `e` (vanishing on the endpoints of `e`, the `4k−4` of §3.3) have, after a perturbation of size `ε` elsewhere, `W_σ = O(ε²)`, `σ = O(ε)` ⇒ `W_σ/σ → 0`: linear, not saturated; `N_e` stays bounded by the number of visible quartets (`≤ 1` per link, §3.3), `Λ ≤ log(1+½c_gΣW_σ/σ)`. No mechanism from this family for `B_e ~ k`.
- (B_p) via Lemma L: `E_0[exp(pa_1B_e)] ≤ E_0[exp(pa_1(4N_eΛ + (r_Δ/4)c_gΣ_{σ∉S_*}W_σ/σ))]`; required inputs: exponential `μ_0`-moments of `N_eΛ` (local count × log of `𝒢_1`) and of the truncated first-order Green function `Σ_{σ∉S_*}W_σ/σ` at `U*`; not proved.
