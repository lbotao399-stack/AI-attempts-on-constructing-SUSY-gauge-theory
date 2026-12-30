Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head ef31a12. Distinct (non-Anthropic) analytic review requested.

# (B_p) via Lemma L: base-point transfer, nested chain, first moment, two-sided local reduction, 2D toy

Keys. `P` = `ef31a124531d427f367e06f55bd95d3a4afd9670` (PR #600 head, read-only clone). `CC` = `n1/research/overlap_adjoint_20261205/claude_c14_20261216/`. `BL` = `CC/bernstein_locality/bernstein_locality.md`, `SLF` = `CC/single_link_fibre/single_link_fibre.md`, `FM` = `CC/fibre_moment.md`, `AR` = `CC/annealed_reduction.md`, `LB` = `CC/low_band_zero_sectors.md`, `FT` = `CC/fine_tags_one_variable.md`, `ER` = `CC/errata_review_604.md`. All read at `P`.
[N] numerical, [H] heuristic, unmarked = proved here or imported. Scripts/outputs in `c14/W/`: `lw2d.py`, `ustar.py`, `run.sh`; outputs `st_*.out`, `ck_L6.out`, `us_*.out`, `*.time`, `npy_sha256.txt`. Each run `≤ 107 s`, `≤ 86 MB`, one thread, one process; `st_L4`, `ck_L6`, `us_L6` replayed byte-identical apart from `[t=…]` (`replay/`, same `.npy` SHA-256).

## 0. Imported (read at P)

- (I1) `AR@P:69`: singular values of `D` are `√v_l`, multiplicity 4; `|det D| = ∏_l v_l² = p_0²`. `FT@P:18` ([I4]): every admitted field has `≥ 3V/64` quartets with `v_l ∈ [1/256, 255/256]`. `FT@P:46`: `μ_0 = p_0dμ_β/Z_0`, supported on `h(U) = 0`.
- (I2) `SLF@P:13`: `R_F = 2arcsin(1/120)` bounds geodesic distances in `F_e`. `SLF@P:28-31` (Lemma 1.1: `‖Ad Z_θ(τ) − Ad U*‖ ≤ 2|τ|/(1−|τ|)`, `|τ| < g/(2+g)`). `SLF@P:33-36` (`B_e`, `m = f_e(U*) = max_{F̄_e}f_e`). `SLF@P:56-70` (Theorem A), `SLF@P:72-78` (`a_1(1) = 7.786` at `κ_0 = 6`; (3.1) `log Φ_e ≤ β/4800 + log(8s^w_F) + a_1(s^w_F)B_e`). `SLF@P:84-89` (Prop C). `SLF@P:155-158` ((B_p), `K^B_p := E_0[(8s^w_F)^p exp(pa_1(s^w_F)B_e)]`; open inputs).
- (I3) `BL@P:19` (`ε_*`, `c_g := ε_*g/(g−ε_*)`, `r_Δ = 12` (4D), `6` (2D), `Λ`, `W_σ = tr(E_σQ_e)`); `BL@P:25-46` (Lemma L, (1.1), (1.2), proof steps (i)–(vii)); `BL@P:49-53` ((1.4), `Σ_σW_σ = tr(P_e|H_0|^{−1})`); `BL@P:59-62`, `:68-77` (J5: `W/σ = 960.06` (2D), `1920.12` (4D)); `BL@P:117-129` (§3.3: flux family, direction-1 links lift no quartet, `f_e ≡ 0` there); `BL@P:136` ((B_p) via Lemma L: inputs not proved).
- (I4) `FM@P:19` (`‖Ad(e^{iz·σ}) − 1‖ = 2 sin|z|`); `FM@P:45` (Prop 2(a)); `FM@P:47-50` (Prop 2(b): `‖H(Z) − H(U)‖ = ‖Ad Z − Ad U‖`, holomorphy for `ε_c < g`); `FM@P:59-72` (Theorem 3; `Q_e`, `𝒢_1 ≤ tr(|D|^{−1}Q_e)`, `‖Ḣ‖_1 = 16|y|`); `FM@P:91-94` (Prop 5).
- (I5) `AR@P:16` ((A6): `μ_0` invariant under lattice translations, time by a site-diagonal sign unitary); `AR@P:78-81` (Lemma 3.2: `E_0A = R_1 − L_1`); `AR@P:30` ((W2)); `AR@P:41` (`E_0Y ≤ 2C_1/β` under (W2)); `AR@P:89-96` (§4.1: `μ_0(A|env) ≤ π_env(A)Φ_e`); `FT@P:19` ([I5] `R_1 − L_1 = α_N + O(q²)`), `FT@P:17` ([I3] `α_N ≤ C`), `FT@P:77` (`L_1 = E_0Y + ζ_1`).
- (I6) `LB@P:20` ([J10] tube exponent 6), `LB@P:50-53` (chGSE `δ⁴` × Pfaffian weight `δ²`, [H]); `ER@P:7` (`E_0Y³ = ∞` at fixed `N`).

Notation. `g := 2^{−1/2}` (4D). `x := κ_0 tan R_F`, `ε_* := 2x/(1−x)`, `ε' := ε_* + 2 sin R_F`. `κ_0 = 6`: `x = 0.100010`, `ε_* = 0.222248`, `ε' = 0.255580`; `c_g = 0.32412`, `c' := ε'g/(g−ε') = 0.40025`. For a base point `U` (admitted, `D(U)` invertible): `E_σ(U)` spectral projections of `|D(U)|`, `m_σ := dim E_σ ∈ 4ℕ` (I1), `W_σ(U) := tr(E_σQ_e(U))`, `r_σ(U) := W_σ/σ`, `𝒢'(U) := Σ_σr_σ = tr(|D(U)|^{−1}Q_e(U))`, `w_tot := tr(P_e|H|^{−1}) ≤ 24√2`.

---

## 1. Weight per quartet; global and single-fibre comparisons

### 1.1 Exact power
(I1): quartet `l` ↔ singular value `σ_l = √v_l` with multiplicity 4;
`p_0 = |det D|^{1/2} = ∏_j s_j(D)^{1/2} = ∏_l σ_l^{4·½} = ∏_l σ_l²`.
**One quartet at singular value `σ` contributes the factor `σ²` to `p_0`.** [N] 2D toy (`st_*.out`): generic eigenspace dimension of `|D|` is 4 as well (`mult(mode)=4`), so the same `σ²` per eigen-quadruple.

### 1.2 Global comparison (proved; volume loss)
`𝒩(η) := #{l: σ_l ≤ η}`. On `{𝒩(η) ≥ k}`: `p_0 ≤ η^{2k}` (`v ≤ 1`) ⇒
`μ_0{𝒩(η) ≥ k} = Z_0^{−1}E_β[p_01_{𝒩(η)≥k}] ≤ η^{2k}μ_β{𝒩(η) ≥ k}/Z_0`.
(I1) `[I4]`: `p_0 ≤ (255/256)^{3V/64}` pointwise ⇒ `Z_0 ≤ (255/256)^{3V/64}` ⇒ `Z_0^{−1} ≥ e^{1.835·10^{−4}V}`.
The comparison carries the factor `Z_0^{−1}`, at least exponential in `V`; no `N`-uniform statement from it.

### 1.3 Single-link fibre (proved)
`π_e` = conditional law of `U_e` given `env` under `μ_β`; `μ_0(dU_e|env) = f_edπ_e/E_{π_e}f_e`, `E_{π_e}f_e = m/Φ_e`:
(a) `μ_0(A|env) = Φ_eE_{π_e}[(f_e/m)1_A] ≤ Φ_eπ_e(A)·sup_Af_e/m`; with `A_η^k := {U_e: 4k singular values of D ≤ η}`: `μ_0(A_η^k|env) ≤ Φ_eπ_e(A_η^k)η^{2k}/m`.
(b) `F` `env`-measurable, `F ≥ 0`: `E_0F = Z_0^{−1}E_β[F·m/Φ_e]`, `μ_0(F ∈ ·|env) = δ_F`.
`U*`, `m`, `B_e`, `N_e`, `W_σ(U*)`, `Λ` (all of Lemma L) are `env`-measurable ⇒ (b): conditioning on `env` gives no information on their `μ_0`-law; any Wegner bound for them needs a change of variables in `env` (links `≠ e`). (a) bounds the fibre law of `U_e`, at the price `Φ_e ≤ e^{β/4800}8s^w_Fe^{a_1B_e}` (I2): circular in `B_e`.

---

## 2. Lemma L' (base-point transfer to the field point)

### 2.1 Statement
`f_e ≢ 0` on `F_e`, `κ_0 = 6`. For every `U_e ∈ F_e` with `f_e(U_e) > 0`, `U := (U_e, env)`, every set `S` of eigenvalues of `|D(U)|`:
**`B_e ≤ Λ'(U)·Σ_{σ∈S}m_σ + (r_Δ/4)c'·Σ_{σ∉S}r_σ(U)`**, `Λ'(U) := log(1 + ½c'𝒢_1(U))`;  (2.1)
in particular **`B_e ≤ (r_Δ/4)c'𝒢'(U)`** (`S = ∅`) and `B_e ≤ inf_{U_e∈F_e, f_e>0}` (right side).

### 2.2 Proof
Circle points of `B_e`: `Z = (1+iτθ̂·σ)U*`, `|τ| = κ_0ρ_θ ≤ x`. (I2) Lemma 1.1: `‖Ad Z − Ad U*‖ ≤ 2x/(1−x) = ε_*`. `U = e^{iy·σ}U*`, `|y| ≤ R_F` (I2) ⇒ (I4) `‖Ad U − Ad U*‖ = 2 sin|y| ≤ 2 sin R_F`. Hence
`‖H(Z) − H(U)‖ = ‖Ad Z − Ad U‖ ≤ ε' = 0.25558 < g` ((I4) Prop 2(b)); `Δ' := H(Z) − H(U) = P_eΔ'P_e`, `rank Δ' ≤ r_Δ`; `H(U)² ≥ ½` (`U_e ∈ F_e`).
Steps (i)–(vii) of `BL@P:33-46` with `D_0 := D(U)`, `ε_* → ε'`, `c_g → c'` (they use only `‖Δ‖ ≤ ε < g`, `rank Δ ≤ r_Δ`, the gap at the base point, `D_0` invertible and normal):
`log|F(Z)/F(U)| ≤ Λ'(U)Σ_{σ∈S}m_σ + (r_Δ/4)c'Σ_{σ∉S}r_σ(U)`.
`m = f_e(U*) ≥ f_e(U) = |F(U)|` ⇒ `log(|g_θ(τ)|/m) ≤ log|F(Z)/F(U)|`; max over `τ`, `θ̂`. `S = ∅`: `𝒢_1^{Q'=1} ≤ tr(|D|^{−1}Q_e) = 𝒢'` (`BL@P:45`). ∎
[N] `ck_L6.out` (2D, base `U` = field point, not the maximiser, `‖Ad Z − Ad U‖ = 0.22225`, 24 circle points): `max log|F(Z)/F(U)|` = 4.808, 0.024, 0.009, 0.0005 vs (1.2)-bound 24.71, 7.12, 5.12, 5.06 (first row: 2D J5 holonomy + noise `10^{−3}`, `σ_min = 2.15·10^{−4}`, `r_max = 1034.8`).

### 2.3 Corollary (first moment of B_e; proved, uniform under (W2))
Translation `x`: (I5)(A6) ⇒ `E_0F_{e+x} = E_0F_e` for gauge-invariant `F`. `Σ_xP_{e_μ(x)} = 2·1` (each site is an endpoint of exactly two `μ`-links) ⇒ `Σ_xQ_{e_μ(x)} = (1/π)∫G_t^*·2·G_tdt = 2|H|^{−1}`.
`E_0𝒢'(U) = V^{−1}E_0Σ_xtr(|D|^{−1}Q_{e+x}) = 2V^{−1}E_0tr(|D|^{−1}|H|^{−1}) ≤ 2√2V^{−1}E_0tr|D|^{−1}`
(`tr(A^{1/2}BA^{1/2}) ≤ ‖B‖trA`, `‖|H|^{−1}‖ ≤ √2`);
`tr|D|^{−1} = 4Σ_lv_l^{−1/2} ≤ 4Σ_lv_l^{−1} = 4V(3 + Y + A)` (`v^{−1} = 1 + w`, `h = 0` `μ_0`-a.s.);
`E_0(Y + A) = E_0Y + (R_1 − L_1)` (I5). With (2.1), `r_Δ/4 = 3`:
**`E_0B_e ≤ 3c'E_0𝒢' ≤ 24√2c'[3 + (R_1 − L_1) + E_0Y] = 13.585[3 + (R_1−L_1) + E_0Y]`**;
under (W2) and [I5], [I3]: **`E_0B_e ≤ 13.585[3 + α_N + Cq² + 2C_1/β]`**, uniform along `B_T`. `ζ_1` does not enter (`3 + R_1 − ζ_1 = 3 + (R_1−L_1) + E_0Y`).
Jensen, `0 < s ≤ 1`: `E_0(1 + ½c'𝒢_1(U))^s ≤ (1 + ½c'E_0𝒢')^s` — (iv) at the field point (not at `U*`).

### 2.4 Corollary (log-moment form of Lemma F_mean; proved)
(I5) §4.1: `μ_0(A|env) ≤ π_env(A)Φ_e` ⇒ for `λ > 1`: `μ_0(A) ≤ λE_0π_env(A) + μ_0(Φ_e > λ)`.
(I2)(3.1), `a_1(s)` increasing in `s`: on `{s^w_F ≤ S̄}`, `log Φ_e ≤ β/4800 + log(8S̄) + a_1(S̄)B_e` ⇒ (Markov, 2.3)
**`μ_0(A) ≤ λE_0π_env(A) + μ_0(s^w_F > S̄) + a_1(S̄)E_0B_e/(log λ − β/4800 − log 8S̄)`**, `log λ > β/4800 + log 8S̄`.

### 2.5 Limitation of L' for exponential moments
(2.1) charges a near-zero eigenspace at the field point `U` by `m_σlog(1 + ½c'r_σ(U))`; `r_σ(U) ≍ 1/σ(U)` for a fixed visible mode. [H] `μ_0`-tail of `r_max(U)` ≍ `x^{−a}` ⇒ `μ_0(ℒ_e > b) ≍ e^{−ab/m_σ}` ⇒ `E_0e^{tℒ_e} = ∞` for `t > a/4`, while (B_p) needs `t = pa_1 ≥ 7.786p`.
[N] 2D toy, `§6`: `a ≈ 3.4–3.7` (`μ_0`) vs `1.5–1.8` (quenched) ⇒ `a/4 < 1`. `B_e` itself stays `≤ 4.8` on the same family (`us_*.out`) and `= 5.12` at exact 2D J5 (`BL@P:70`). The loss is the maximality of `U*`: (2.1) is not a route to (B_p); it gives (2.3), (2.4).

---

## 3. Lemma L* (nested chain; proved)

Base `D_0 = D(U*)` (or `D(U)` with `ε'`, `c'`). Chain `∅ = S_0 ⊂ S_1 ⊂ … ⊂ S_k` of sets of eigenvalues of `|D_0|`, `d_i := Σ_{σ∈S_i∖S_{i−1}}m_σ`, `𝒢^{(i)} := Σ_{σ∉S_i}r_σ`:
**`B_e ≤ Σ_{i=1}^kd_ilog(1 + ½c_g𝒢^{(i−1)}) + (r_Δ/4)c_g𝒢^{(k)}`**  (`𝒢^{(0)}` may be replaced by `𝒢_1`).  (3.1)
Proof. `R_i := rank Π_{S_i} = Σ_{j≤i}d_j`, `Q'_i := 1 − Π_{S_i}` (function of `|D_0|`). `BL@P:40` (Weyl, `rank(Π_SY + Q'YΠ_S) ≤ 2R`): `s_{2R_{i−1}+j}(Y) ≤ s_j(Q'_{i−1}YQ'_{i−1})` ⇒ for `2R_{i−1} < j ≤ 2R_i`: `s_j(Y) ≤ ‖Q'_{i−1}YQ'_{i−1}‖`.
`BL@P:37-39` with `|D_0|^{−1/2}Q'_{i−1}` (commutes with `Ω`, `chir`): `‖Q'_{i−1}YQ'_{i−1}‖ ≤ (c_g/2π)∫(γ'(t)γ'(−t))^{1/2}dt ≤ ½c_g𝒢_1^{Q'_{i−1}} ≤ ½c_g𝒢^{(i−1)}` (`BL@P:45`).
`½Σ_{j≤2R_k}log(1+s_j(Y)) ≤ ½Σ_i2d_ilog(1 + ½c_g𝒢^{(i−1)})`; `j > 2R_k`: `BL@P:42-45` ⇒ `≤ (r_Δ/4)c_g𝒢^{(k)}`. ∎
(1.1) of `BL` = (3.1) with `k = 1`. Ordered by decreasing `r_σ`, a chain of `k` equal ratios `r` gives `Σ_ilog(1 + ½c_g(k−i+1)r) ≥ log k!`: superlinear in `k`, against the linear lower bound of Prop C. [N] toy: (3.1) optimised over `k` equals (1.2) on every sample (`L* = L12`, `st_*.out`; at most one saturated eigenspace).

---

## 4. Hellmann–Feynman on one link

### 4.1 Velocity bound (proved)
Geodesic `U_τ = e^{iτy·σ}U_e`; `d(τ)` simple eigenvalue of the normal `D(U_τ)`, eigenvector `ψ`, `|d| = σ`, `ψ ∈ E_σ`, `chirψ ∈ E_σ` (`chir|D|chir = |D|`, (I4)):
`ḋ = ⟨ψ,Ḋψ⟩`, `Ḋ = ½chirṠ`, `Ṡ = −(1/π)∫(H−it)^{−1}Ḣ(H−it)^{−1}dt`, `Ḣ = P_eḢP_e`, `‖Ḣ‖ = ‖Ṙ‖ = 2|y|`;
`|ḋ| ≤ (‖Ḣ‖/2π)∫‖P_e(H+it)^{−1}chirψ‖‖P_e(H−it)^{−1}ψ‖dt ≤ (‖Ḣ‖/2)⟨chirψ,Q_echirψ⟩^{1/2}⟨ψ,Q_eψ⟩^{1/2}`
(`(1/π)∫‖P_e(H∓it)^{−1}φ‖²dt = ⟨φ,Q_eφ⟩`) ⇒ **`|dσ/dτ| ≤ |ḋ| ≤ |y|W_σ`**.
Consequence: on the fibre (`|y| ≤ R_F`) a tracked simple mode satisfies `σ(U*) ≤ σ(U) + R_F sup W_σ`; for `W_σ` constant along the fibre, `r_σ(U*) ≥ 1/(R_F + σ(U)/W_σ)` (a visible mode stays visible at `U*`).

### 4.2 No lower bound on the velocity
`BL@P:121,128` [N]: flux family `k ≥ 2`, direction-1 links: `ker D` of dimension `8|n|` persists on every tested fibre point although the kernel has evaluation rank 8 at the endpoints of `e` (`W_σ > 0`, `ḋ ≡ 0`). Spectral averaging over `U_e` alone (Wegner with velocity `≥ cW_σ`) fails there; these environments have `f_e ≡ 0` (outside the `env`-support of `μ_0`), their perturbations are inside it.
Self-selection [H]: a simple visible mode with `|ḋ| ≥ c_T|y|W_σ` along some fibre direction and the other factors of `f_e` slowly varying has `σ(U*) ≳ c_TR_FW_σ`, i.e. `r_σ(U*) ≲ 1/(c_TR_F)`. [N] `BL@P:61,70`: `r(U*) = 960.06` (2D), `V`-independent; `us_*.out` below: `r_max(U*)` saturates at `≈ 10³` while `r_max(U) ≍ 1/σ(U)`.

---

## 5. Necessary condition (proved)

`n_e := max_{θ̂: ρ_θ>0}#{zeros of g_θ in D̄(0,ρ_θ)}` (multiplicity). Jensen at `|τ| = κ_0ρ_θ`, `|g_θ(0)| = m` (I2):
`B_e ≥ (1/2π)∫log|g_θ(κ_0ρ_θe^{iφ})|dφ − log m = Σ_{|a|<κ_0ρ_θ}log(κ_0ρ_θ/|a|) ≥ n_e log κ_0`.
`s^w_F ≥ 1`, `a_1(s) ≥ a_1(1)` ⇒
**(B_p) ⇒ `E_0[κ_0^{pa_1(1)n_e}] ≤ 8^{−p}K^B_p`**, `κ_0 = 6`: `κ_0^{a_1(1)} = e^{13.95}` per zero; Prop C (I2), Prop 5 (I4): a `4k`-fold kernel on `F̄_e` gives `n_e ≥ 2k` ⇒ `e^{27.9pk}` per `k` quartets.
Markov: (B_p) ⇒ `μ_0(n_e ≥ n) ≤ 8^{−p}K^B_pe^{−13.95pn}`: exponential decay in the number of complex zeros of `F` within the real fibre radius of `U*`, with a rate fixed by `a_1`.

---

## 6. Sufficient condition: named local estimates at the maximiser (proved reduction)

At `U*` (4D, `r_Δ/4 = 3`, `c = c_g`), visibility level `ρ ≥ 1`:
`𝒮 := {σ: r_σ(U*) ≥ ρ}`, `N^* := ¼Σ_{σ∈𝒮}m_σ` (visible quartets), `r^* := max_σr_σ(U*)`, `R^* := Σ_{σ∉𝒮}r_σ(U*)` (invisible local Green function).

### 6.1 Pointwise bound
(1.1) with `S = 𝒮`: `B_e ≤ 4N^*Λ + 3cR^*`. `𝒢_1(U*) ≤ Σ_σr_σ ≤ N^*r^* + R^*`, `1 + ½c(N^*r^* + R^*) ≤ (1+N^*)(1+½cr^*)(1+½cR^*)`;
`a log(1+y) ≤ a log(1+a) + a log(1+y/a) ≤ a log(1+a) + y` (`a = 4N^*`, `y = ½cR^*`) ⇒
**`B_e ≤ 4N^*[log(1+N^*) + log(1+4N^*) + log(1+½c_gr^*)] + (7/2)c_gR^*`**.  (6.1)

### 6.2 Theorem (reduction)
`t := pa_1(S̄)`, `s^w_F ≤ S̄` `μ_0`-a.s. Hölder `(3,3,3)` on (6.1):
**`K^B_p ≤ (8S̄)^p[E_0(1+4N^*)^{24tN^*}]^{1/3}[E_0(1+½c_gr^*)^{12tN^*}]^{1/3}[E_0e^{(21/2)c_gtR^*}]^{1/3}`**.
Named local estimates (each at `U*`, under `μ_0`):
- **(LR_γ) local level repulsion**: `μ_0(N^* ≥ k) ≤ C_Re^{−γk log k}`, `γ > 24t` (Gaussian `e^{−ck²}` suffices for all `p`). Then `E_0(1+4N^*)^{24tN^*} ≤ Σ_kC_Re^{−γk log k}(5k)^{24tk} < ∞`.
- **(T_ρ̄) transversality at the maximiser**: `r^* ≤ ρ̄` on `{N^* ≥ 1}`; with (LR_γ): `E_0(1+½c_gρ̄)^{12tN^*} < ∞`.
- **(LW_λ) invisible local Wegner**: `E_0e^{λR^*} < ∞`, `λ = (21/2)c_gt = 3.403t`.
**(LR_γ) + (T_ρ̄) + (LW_λ) + `s^w_F ≤ S̄` ⇒ (B_p)**, `t = pa_1(S̄)` (`= 7.786p` at `S̄ = 1`: `γ > 186.9p`, `λ = 26.5p`).

### 6.3 Gap
Necessary (§5): exponential tail of the complex-zero count `n_e` (rate `13.95p`). Sufficient (6.2): superexponential tail `e^{−γk log k}` of the visible count `N^*`. Source of the gap: (6.1)/(3.1) charge each visible quartet with `log` of a sum over all visible quartets (`log k!`); Prop C charges `2 log κ_0` per quartet. Unbounded `k` with `f_e ≢ 0`: open (`BL@P:133`).
(T_ρ̄) fails near the §4.2 family (`ḋ ≡ 0` with `W_σ > 0` ⇒ `r(U*) → ∞` under small perturbations elsewhere, `BL@P:135` [H]); Lemma L charges such modes with `m_σΛ` although `e` does not move them: (6.2) inherits this loss.
(LW_λ): first moment of the field-point analogue proved (2.3); at `U*` no moment (§1.3(b)).

---

## 7. Numerics (2D SU(2) adjoint overlap toy)

Model (`lw2d.py`): `L×L`, Wilson `r=1`, mass `−1`, `γ = (σ_1,σ_2)`, `chir = σ_3`, spin antiperiodic in direction 2; `H = chir·X`, `D = ½(1 + chir sign H)`. Toy "quenched" ensemble: commuting flat holonomies `h_μ = exp(iθ_μn̂·σ)` on seams (`θ_μ` uniform, `n̂` uniform), iid link noise `exp(ia·σ)`, `a ∼ N(0,10^{−6}I_3)`, hard collar `max_p‖1−U_p‖ < 1/120` (rejection). Not `μ_β`: no bump law, uniform holonomy. `μ_0`-toy = reweighting by `p_0 = |det D|^{1/2}`. Zero-mode holonomies (2D J5 analogue): `θ_1 ∈ {0,π}`, `θ_2 ∈ {π/2, 3π/2}`. Window runs: `(θ_1,θ_2) ∈ (0,π/2) + [−0.05,0.05]²`. All quantities at the field point `U`, link `e = ((L/2,L/2), μ)`, constants `ε'`, `c' = ε'g/(g−ε')`, measured `g ≥ 0.9964`; `L12` = (1.2)-form of (2.1), `L*` = (3.1) optimised. Checks: `|Σ_σW_σ − tr(P_e|H|^{−1})| ≤ 9·10^{−15}`.

| run | `V` | ESS (`μ_0`) | `P(N_e≥1)` q / `μ_0` | `E𝒢'` q / `μ_0` | `EL12` q / `μ_0` | `P(r_max>10)` q / `μ_0` | `P(r_max>30)` q / `μ_0` | median `σ_minV` q / `μ_0` |
|---|---|---|---|---|---|---|---|---|
| `st_L4` (6000) | 16 | 4934 | `9.2·10^{−3}` / `1.3·10^{−4}` | 12.44 / 11.66 | 6.32 / 6.01 | `1.2·10^{−2}` / `2.4·10^{−4}` | `1.3·10^{−3}` / `3.0·10^{−6}` | 5.01 / 5.77 |
| `st_L6` (3000) | 36 | 2485 | `3.7·10^{−3}` / `2.2·10^{−5}` | 12.44 / 12.03 | 6.40 / 6.20 | `6.3·10^{−3}` / `6.2·10^{−5}` | 0 / 0 | 7.45 / 8.56 |
| `st_L8` (1300) | 64 | 1094 | `4.6·10^{−3}` / `1.2·10^{−5}` | 12.55 / 12.20 | 6.44 / 6.28 | `4.6·10^{−3}` / `1.2·10^{−5}` | `1.5·10^{−3}` / `1.0·10^{−6}` | 10.10 / 11.44 |

Holonomy window (all samples visible, `N_e = 1`, never `≥ 2`):

| run | `V` | ESS | `P(r_max>100)` q / `μ_0` | `P(r_max>300)` q / `μ_0` | `P(r_max>1000)` q / `μ_0` | `P(L*−med>8)` q / `μ_0` |
|---|---|---|---|---|---|---|
| `st_L6_w05` | 36 | 2129 | `5.8·10^{−2}` / `3.0·10^{−3}` | `8.3·10^{−3}` / `5.4·10^{−5}` | `1.3·10^{−3}` / `8.7·10^{−7}` | `5.7·10^{−3}` / `2.7·10^{−5}` |
| `st_L8_w05` | 64 | 929 | `3.0·10^{−2}` / `9.2·10^{−4}` | `4.6·10^{−3}` / `2.4·10^{−5}` | 0 / 0 | `4.6·10^{−3}` / `2.4·10^{−5}` |

Local exponents (`−dlog P/dlog x`, window): quenched `1.8, 1.5` (`V=36`), `1.7` (`V=64`); `μ_0` `3.7, 3.4` (`V=36`), `3.3` (`V=64`). Reading [H]: quenched ≈ codimension 2 of the zero-mode holonomy set; `μ_0` adds ≈ 2 = the `σ²` per quartet of §1.1. `E𝒢'` `V`-independent within 2% (2.3). `μ_0` suppresses `P(N_e≥1)` by factors 70–370.

Maximiser vs field point (`ustar.py`; holonomy `(δ, π/2+δ)`, `n̂ = e_3`, noise `10^{−3}`, `U*` = 4-level grid argmax on the collar fibre, `B_e` = max over 6 axis rays × 8 circle points, lower estimate):

| `V`, `δ` | `σ_min(U)` | `r_max(U)` | (2.1) at `U` | `σ_min(U*)` | `r_max(U*)` | (1.2) at `U*` | `B_e` | `log(m/f_e(U))` |
|---|---|---|---|---|---|---|---|---|
| 36, `10^{−1}` | `2.38·10^{−2}` | 9.3 | 10.41 | `2.40·10^{−2}` | 9.3 | 8.63 | 0.122 | 0.014 |
| 36, `10^{−2}` | `2.51·10^{−3}` | 88.6 | 17.18 | `2.65·10^{−3}` | 84.0 | 15.37 | 0.949 | 0.108 |
| 36, `10^{−3}` | `4.14·10^{−4}` | 537.2 | 23.82 | `5.29·10^{−4}` | 420.5 | 21.21 | 3.238 | 0.490 |
| 36, `10^{−4}` | `1.08·10^{−4}` | 2052.5 | 29.09 | `2.45·10^{−4}` | 907.5 | 24.20 | 4.582 | 1.632 |
| 36, `0` | `2.04·10^{−4}` | 1089.5 | 26.58 | `3.39·10^{−4}` | 655.1 | 22.92 | 4.077 | 1.017 |
| 64, `10^{−2}` | `1.82·10^{−3}` | 68.6 | 16.57 | `1.88·10^{−3}` | 66.4 | 14.82 | 0.969 | 0.065 |
| 64, `10^{−3}` | `7.03·10^{−5}` | 1777.9 | 28.74 | `1.84·10^{−4}` | 680.6 | 23.26 | 4.299 | 1.920 |
| 64, `10^{−4}` | `5.20·10^{−5}` | 2404.4 | 29.94 | `1.23·10^{−4}` | 1012.7 | 24.81 | 4.800 | 1.730 |
| 64, `0` | `5.22·10^{−5}` | 2394.0 | 29.92 | `1.56·10^{−4}` | 801.0 | 23.90 | 4.613 | 2.190 |

Readings [N]: `B_e ≤ 4.80` on the whole family (`≤ 5.12` = exact J5, `BL@P:70`); `r_max(U*)` bounded by `≈ 10³` (noise floor), `r_max(U)` up to `2.4·10^3`; the bounds exceed `B_e` by `≈ 19` (`4Λ ≈ 18–20`, linear rest `≈ 5`). One visible quartet per configuration at all `V`: the toy (near-flat 2D, collar flux `≤ L²/60 < π`) has no multi-quartet accumulation; (LR), (T) hold trivially there and say nothing about `k → ∞`.
