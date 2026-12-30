Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 2630a4d. Distinct (non-Anthropic) analytic review requested.

# Single-link fibre of p_0: Remez bound in the Bernstein index, zero sets, (I_p) → (B_p)

Keys. `P` = `2630a4db7851a153194054a5be837567caa0aa82` (PR #600 head, read-only clone). `OA` = `n1/research/overlap_adjoint_20261205/`, `CC` = `OA/claude_c14_20261216/`. `FM` = `CC/fibre_moment.md`, `AR` = `CC/annealed_reduction.md`, `GD` = `CC/gaussian_domination_gauge.md`, `ER` = `CC/errata_review_604.md`, `GW` = `OA/gauge_weight.md`, `RWL` = `OA/rotated_wilson_locality_obstruction.md`. `M` = `defa47682ef26c7391035db9457d9b323d3480b1` (main), `RV` = `OA/review_claude_c14_20261216/README.md`.
[N] numerical, [H] heuristic, unmarked = proved here or imported. Scripts/outputs in `c14/I/`: `sl.py`, `plane.py`, `consts_I.py`, `run.sh`; outputs `*.out`, peak memory `*.time`. Each run `≤ 101 s`, `≤ 0.31 GB`, one thread; five runs replayed byte-identical apart from `[t=…]` (`replay/`).

## 0. Imported (read at the stated commit)

- (I1) `GW@P:92`: on the closed gauge support `H² ≥ ½`, `‖H‖ ≤ 13`; `RWL@P:27`: admitted `½ ≤ H² ≤ 49`, sign series `(H/7)Σc_k(1−H²/49)^k`, `0 ≤ c_k ≤ 1`, tail after order `l` at most `98(97/98)^l`. `g := 2^{−1/2}`.
- (I2) `FM@P:12-13`: `D = (1+chir·sign H)/2`, `p_0 = ∏_l v_l = |det D|^{1/2}`, `π_e(dU_e) ∝ ∏_{p∋e}W_β(U_p)dU_e`, support `F_e = ∩_iB(S_i^{−1},1/120)` geodesically convex, `f_e(U_e) := p_0(U_e,env)`, `Φ_e := sup_{F_e}f_e/E_{π_e}f_e`, `(Φ_p) E_0Φ_e^p ≤ K_p ⇒ μ_0(A) ≤ K_p^{1/p}(E_0π_e(A))^{1−1/p}`. `AR@P:91-96` (same, §4.1). `AR@P:69`: singular values of `D` are `√v_l` (multiplicity 4).
- (I3) `FM@P:29` (1.1): `e^{−β/4800}Φ^w_e ≤ Φ_e ≤ e^{β/4800}Φ^w_e`, `π^w_e ∝ ∏w(U_p)dU_e`.
- (I4) `FM@P:47-51` (Prop 2(b)): `Z = exp(iζ·σ)U`, `ζ ∈ ℂ³`: `‖Ad Z − Ad U‖ ≤ e^{2|ζ|}−1`, `‖H(Z)−H(U)‖ = ‖Ad Z−Ad U‖`, `H(Z)` built with `Ad Z`, `(Ad Z)^T`; `‖(H(Z)−it)^{−1}‖ ≤ ((g²+t²)^{1/2}−ε_c)^{−1}`; `Pf(CD(Z))` holomorphic for `|ζ| < ζ_0 = ½log(1+g) = 0.2674`; `R_F := 2arcsin(1/120) = 0.016667` bounds geodesic distances in `F_e`.
- (I5) `FM@P:62-65`: `P_e` = projection on the 24 components at the endpoints of `e`; `𝒢_1(U) := (1/π)∫_ℝ‖P_e(H+it)^{−1}|D|^{−1}(H−it)^{−1}P_e‖dt`; Thm 3(b) `|d log f_e/dτ| ≤ 4|y|𝒢_1`; `FM@P:69-70`: `D^{−1}chir = |D|^{−1/2}Ωchir|D|^{−1/2}`, `‖P_eG_tD^{−1}chirG_tP_e‖ ≤ (γ(t)γ(−t))^{1/2}`.
- (I6) `FM@P:82` (3.1) `log Φ_e ≤ β/4800 + (4/3)σ^w_F∫_{Z_F}𝒢̃_1|u|^{−2}d³u`; `FM@P:84` round fibre `R³sup p^w = 54.0` [N]; `FM@P:136` (D2(iii): codimension-1 zero sets not excluded); `FM@P:139` (D4): `(Φ_p) ⇐ (I_p): E_0exp[(4p/3)σ^w_F∫_{Z_F}𝒢̃_1|u|^{−2}d³u] ≤ K'_p`.
- (I7) `FM@P:92-94` (Prop 5): `dim ker D(U_0) = 4k` ⇒ `f_e(exp(iz·σ)U_0) ≤ (√2 sin|z|)^{2k}`. `FM@P:96-100` (Prop 6): J5(α) env, `f_e(exp(itσ_3)U_e^0) = 0`; "α=0: same with σ_2 ⇒ f_e = 0 on two curves"; "codimension 2".
- (I8) `AR@P:146-157` (Lemma 6.1, §6.2, `K_M := sup_{|S|≤M}E_0[(Y+A)e^{c_F(M)𝒢_S}]`); `AR@P:99-102` ((EM_p) expected false). `GD@P:132-134` ((F_B,p): `sup_out‖ρ_B‖_{L^p(μ_β(·|out))} ≤ K_F`, `ρ_B = p_0/E_β[p_0|out]`; single link open).
- (I9) `ER@P:1`: `annealed_reduction.md`, `fibre_moment.md` not in review #604. `RV@M:9-13`: three reports (fine tags, spectral, perimeter); no fibre/annealed report on main.

Literature (exact forms used). Jensen: `g` holomorphic on a neighbourhood of `D̄(0,R)`, `g(0) ≠ 0`: `log|g(0)| + Σ_{|a|<R}log(R/|a|) = (1/2π)∫_0^{2π}log|g(Re^{iφ})|dφ`. Harnack: `v ≥ 0` harmonic on `D(0,r_0)` ⇒ `v(z) ≤ ((r_0+|z|)/(r_0−|z|))v(0)`. Pólya (1928): `P` monic of degree `n ≥ 1` ⇒ `|{x∈ℝ: |P(x)| ≤ y}| ≤ 4(y/2)^{1/n}` (complex roots: `|x−a| ≥ |x−Re a|`). Bernstein–Walsh: `deg P ≤ n`, `x ∈ ℂ` ⇒ `|P(x)| ≤ ‖P‖_{[−1,1]}|x+√(x²−1)|^n` (branch `|·| ≥ 1`). Carleman (B. Simon, Trace Ideals, Thm 9.2, as `AR@P:70`): `|det(1+X)| ≤ exp(Re trX + ½‖X‖_2²)`.

Notation. `𝔥` = Haar measure. `U* ∈ argmax_{F̄_e}f_e`, `m := f_e(U*)`. Gnomonic chart at `U*`: `y ↦ U(y) := (1+iy·σ)U*/√(1+|y|²)`, `d𝔥 ∝ (1+|y|²)^{−2}d³y`, geodesics ↦ lines; `K :=` chart image of `F̄_e`: convex, `0 ∈ K ⊂ {|y| ≤ tan R_F}`. `ρ_θ := max{τ ≥ 0: τθ̂ ∈ K}`, `θ̂ ∈ S²`. `j_0 := cos⁴R_F = 0.999445`.

---

## 1. Bernstein index

### 1.1 Lemma 1.1 (complex lines through U*)
`F(Z) := Pf(CD(Z))`, `Z_θ(τ) := (1+iτθ̂·σ)U*`, `g_θ(τ) := F(Z_θ(τ))`. For `|τ| < g/(2+g) = 0.26120`: `g_θ` holomorphic, `|g_θ(τ)| = f_e(U(τθ̂))` for real `τ`.
Proof. `1+iτθ̂·σ = exp(iwθ̂·σ)/cos w`, `w = arctan τ`; `F` depends on `Ad Z` only (scalar-invariant); `|w| ≤ Σ|τ|^{2k+1}/(2k+1) = artanh|τ|` ⇒ `‖Ad Z_θ(τ) − Ad U*‖ ≤ e^{2artanh|τ|}−1 = 2|τ|/(1−|τ|) < g`; `H(U*)² ≥ ½` (I1, `U* ∈ F̄_e`) ⇒ (I4) with base `U*`. `|Pf(CD)|² = |det D|`. ∎
`κ_0 tan R_F < 0.26120` ⇔ `κ_0 < 15.67`.

### 1.2 Definition
`1 < κ_0 ≤ 15`, `f_e ≢ 0` on `F_e`:
**`B_e := max_{θ̂: ρ_θ>0} log[ max_{|τ|=κ_0ρ_θ}|g_θ(τ)| / m ]`** `∈ [0,∞)`.
`f_e` real-analytic on the connected open `F_e` ⇒ `f_e ≡ 0` or `𝔥{f_e = 0} = 0`. `f_e ≡ 0` ⇔ `E_{π_e}f_e = 0` ⇔ `env` outside the env-support of `μ_0`; e.g. index `ν ≠ 0` (constant on `F_e`, `AR@P:90`). `μ_0`-a.s. `f_e(U_e) > 0` ⇒ `B_e < ∞` `μ_0`-a.s.

---

## 2. Lemma 2.1 (one variable)

`g` holomorphic on a neighbourhood of `D̄(0,R)`, `m := |g(0)| > 0`, `B_g := log(max_{|τ|=R}|g|/m)`, `κ ≥ 2`, `R' := R/κ`, `0 < ρ < R'`, `h := (R'+ρ)/(R'−ρ)`, `a_1..a_n` = zeros in `D̄(0,R')`. Then
(a) `n ≤ B_g/log κ`;
(b) `|g(x)| ≥ m e^{−hB_g}∏_{i≤n}|x−a_i|/(R−R')`, `x ∈ [−ρ,ρ]`;
(c) `|{x∈[0,ρ]: |g(x)| < m e^{−hB_g}t^n}| ≤ 4(R−R')t`, `t ∈ (0,1]`.
Proof. (a) Jensen, each `|a_i| ≤ R'` contributes `≥ log κ`.
(b) `G := g/∏(τ−a_i)`: `|τ−a_i| ≥ R−R'` on `|τ| = R` ⇒ `|G| ≤ M(R−R')^{−n}` on `D̄(0,R)` (maximum principle), `M := max_{|τ|=R}|g|`. `v := log[M(R−R')^{−n}] − log|G| ≥ 0`, harmonic near `D̄(0,R')`;
`v(0) = log(M/m) − n log(R−R') + Σlog|a_i| ≤ B_g − n log(κ−1) ≤ B_g`; Harnack: `v(x) ≤ hv(0) ≤ hB_g`;
`|g(x)| = |G(x)|∏|x−a_i| ≥ M(R−R')^{−n}e^{−hB_g}∏|x−a_i| ≥ m e^{−hB_g}∏|x−a_i|/(R−R')`.
(c) `n = 0`: set empty. `n ≥ 1`: by (b) the set lies in `{∏|x−a_i| < ((R−R')t)^n}`; Pólya: measure `≤ 4(R−R')t·2^{−1/n}`. ∎

---

## 3. Theorem A (Remez inequality on the fibre)

`2 ≤ κ < κ_0 ≤ 15`, `h := (κ_0+κ)/(κ_0−κ)`, `A_κ := 12κ_0(1−1/κ)/j_0`, `B := B_e`, `B > 0`. For every probability `ν = p d𝔥` on `F_e`, `s_ν := 𝔥(F_e)·ess sup p ≥ 1`:

**(A1)** `𝔥{U∈F_e: f_e(U) < ηm} ≤ A_κ(ηe^{hB})^{log κ/B}𝔥(F_e)`, `0 < η ≤ e^{−hB}`;
**(A2)** `log(sup_{F_e}f_e/E_νf_e) ≤ log(8s_ν) + B[h + log(4s_νA_κ)/log κ]`;
**(A3)** `0 < s < log κ/B`: `E_ν(f_e/m)^{−s} ≤ e^{shB}[1 + s_νA_κ s/(log κ/B − s)]`.
`B = 0`: `f_e ≡ m` on `F_e`.

Proof. (A1) Ray `θ̂`, `ρ = ρ_θ`, `R = κ_0ρ` (Lemma 1.1: `R ≤ 15 tan R_F < 0.2612`), `R' = R/κ > ρ`, `h = (R'+ρ)/(R'−ρ)`, `B_θ ≤ B`, `n_θ ≤ B_θ/log κ ≤ B/log κ`. `t := (ηe^{hB})^{log κ/B} ≤ 1` ⇒ `ηm = me^{−hB}t^{B/log κ} ≤ me^{−hB_θ}t^{n_θ}` ⇒ by 2.1(c)
`bad_θ := {τ∈[0,ρ_θ]: f_e(U(τθ̂)) < ηm}`, `|bad_θ| ≤ 4κ_0(1−1/κ)tρ_θ`.
Polar coordinates at `0 ∈ K` (`K` convex):
`𝔥{f_e<ηm} ≤ c∫_{S²}dθ̂∫_{bad_θ}τ²dτ ≤ c∫ρ_θ²|bad_θ|dθ̂ ≤ 4κ_0(1−1/κ)t·c∫ρ_θ³dθ̂`, `𝔥(F_e) ≥ cj_0∫ρ_θ³dθ̂/3` (`(1+τ²)^{−2} ≥ j_0`)
⇒ ratio `≤ 12κ_0(1−1/κ)t/j_0 = A_κ t`.
(A2) `c' := 1/(2s_ν)`, `ω := {p ≥ c'‖p‖_∞}`: `ν(ω^c) ≤ c'‖p‖_∞𝔥(F_e) = ½` ⇒ `𝔥(ω) ≥ 1/(2‖p‖_∞) = 𝔥(F_e)/(2s_ν)`. `η` with `A_κt = 1/(4s_ν)`, i.e. `t = (4s_νA_κ)^{−1}`, `η = e^{−hB}t^{B/log κ}`: `𝔥(ω∩{f_e ≥ ηm}) ≥ 𝔥(F_e)/(4s_ν)` ⇒
`E_νf_e ≥ c'‖p‖_∞·ηm·𝔥(F_e)/(4s_ν) = ηm/(8s_ν)` ⇒ `sup f_e/E_νf_e ≤ 8s_ν/η`.
(A3) `X := (f_e/m)^{−s} ≥ 1`, `α := log κ/B`, `u_0 := e^{shB}`: `E_νX ≤ u_0 + ∫_{u_0}^∞ s_νA_κ(u^{−1/s}e^{hB})^{α}du = u_0 + s_νA_κe^{αhB}u_0^{1−α/s}s/(α−s)`. ∎

Constants (`consts_I.out`, `κ` optimised on a grid of step `1/4`):
| `κ_0` | `s_ν=1`: `a_1 := h+log(4A_κ)/log κ` | `s_ν = 226.2`: `a_1` | `a_0 = log 8s_ν` |
|---|---|---|---|
| 6 | 7.786 (`κ=3`) | 12.380 (`κ=3.5`) | 2.079 / 7.501 |
| 15 | 5.896 (`κ=5.75`) | 8.837 (`κ=6.75`) | 2.079 / 7.501 |
`s_ν = 226.2 = (4π/3)·54.0`: round fibre with bump weight `π^w` [N, (I6)].
With (I3): **`log Φ_e ≤ β/4800 + log(8s^w_F) + a_1(s^w_F)B_e`**, `s^w_F := s_{π^w_e}`.  (3.1)
Negative moments ((A3), `ν = π_e`, `s = p−1`): `E_{π_e}f_e^{−(p−1)} ≤ m^{−(p−1)}e^{(p−1)hB_e}[1 + s_{π_e}A_κ(p−1)/(log κ/B_e − p + 1)]` for `p−1 < log κ/B_e`.
`M` links (product of gnomonic charts, `d = 3M`; `‖Σ_{i∈S}ΔH_i‖ ≤ 8max_iε_i` by the Schur test, 8 links per site): (A1)–(A3) with `A_κ → 4dκ_0(1−1/κ)/j_0^M`, `κ_0 tan R_F < (g/8)/(2+g/8)` (`κ_0 < 2.54`), rays with `τ|θ̂_i| ≤ tan R_F`.

---

## 4. Lower bound (Proposition C)

`U_0 = U(τ_0θ̂) ∈ F̄_e`, `0 < τ_0 ≤ ρ_θ`, `f_e(U(τθ̂)) ≤ C|τ−τ_0|^q` on real `τ` near `τ_0` ⇒ `g_θ` has a zero of order `≥ q` at `τ_0` ⇒ (Jensen, `|g_θ(0)| = m`)
**`B_e ≥ q log(κ_0ρ_θ/τ_0) ≥ q log κ_0`**.
(I7) (Prop 5): `dim ker D(U_0) = 4k` ⇒ `q ≥ 2k` on every line through `U_0` ⇒ `B_e ≥ 2k log κ_0` (`= 3.58k`, `κ_0 = 6`).
Hence any bound `sup_{env}B_e < ∞` requires `sup_{env}k < ∞` (`k` = number of quartets vanishing at one fibre point); (I7) model: `log Φ^w ≥ 8.4√k − O(1)` [N, `FM@P:121-127`].

---

## 5. Upper bounds on B_e

### 5.1 Proposition E (Carleman at the maximiser)
`x := κ_0 tan R_F`, `ε_* := 2x/(1−x) < g`, `s_t := (g²+t²)^{1/2}`, `J(ε) := ∫_ℝdt/(s_t−ε)²`, `𝒢_2(U) := (1/π)∫_ℝtr[P_e(H+it)^{−1}|D|^{−2}(H−it)^{−1}P_e]dt`:
**`B_e ≤ c_1𝒢_1(U*) + c_2𝒢_2(U*)`**, `c_1 := 3ε_*g/(g−ε_*)`, `c_2 := ε_*²J(ε_*)/(16π)`; `κ_0 = 6`: `ε_* = 0.2223`, `c_1 = 0.9724`, `c_2 = 0.00711`.
Proof. `Z` on a circle of §1.2, `Δ := H(Z)−H(U*) = P_eΔP_e`, `‖Δ‖ ≤ ε_*`, `rank Δ ≤ 12` (two blocks, `rank ½(1∓γ_μ) = 2`, `rank ΔR ≤ 3`). `G_t := (H(U*)−it)^{−1}`, `‖P_eG_tP_e‖ ≤ 1/s_t`.
`H(Z)−it = (H−it)(1+G_tΔ)` ⇒ `(H(Z)−it)^{−1}ΔG_t = G_tP_eM_tP_eG_t`, `M_t := Δ_e(1+g_tΔ_e)^{−1}` (24×24, `Δ_e = P_eΔP_e`, `g_t = P_eG_tP_e`), `‖M_t‖ ≤ ε_*s_t/(s_t−ε_*)`, `rank M_t ≤ 12`.
`δ := D(Z)−D(U*) = −(1/2π)chir∫G_tP_eM_tP_eG_tdt`, `X := D(U*)^{−1}δ`, `log|F(Z)/F(U*)| = ½log|det(1+X)| ≤ ½|trX| + ¼‖X‖_2²`.
`|trX| ≤ (1/2π)∫‖M_t‖_1‖P_eG_tD^{−1}chirG_tP_e‖dt ≤ (6ε_*/π)(g/(g−ε_*))∫½(γ(t)+γ(−t))dt = 6ε_*(g/(g−ε_*))𝒢_1` (I5).
`‖X‖_2 ≤ (1/2π)∫‖D^{−1}chirG_tP_e‖_2‖M_t‖‖P_eG_t‖dt`, `‖D^{−1}chirG_tP_e‖_2² = tr P_eG_t^*|D|^{−2}G_tP_e =: γ_2(t)` (`D` normal, `chir|D|chir = |D|`), `‖M_t‖‖P_eG_t‖ ≤ ε_*/(s_t−ε_*)`;
Cauchy–Schwarz: `‖X‖_2² ≤ (ε_*²/4π²)·π𝒢_2·J(ε_*)`. ∎
Failure for uniformity [N] (§7): J5 environments: `B_e` `V`-independent, `𝒢_2(U*) ∝ V` (`2³×4 → 3³×4`: ratio `3.375 = 108/32`; 2D `6²,8²,12²`: ratios `64/36`, `144/64`); bound `3.2·10⁴` (`V=32`), `1.1·10⁵` (`V=108`) vs `B_e = 10.2`. Cause: a delocalised zero quartet with amplitude `|φ(e)|² ∝ V^{−1}` is lifted at `U*` only to `√v ∝ ρ/V`; `B_e` sees the relative change `O(κ_0)`, Hilbert–Schmidt sees `|φ(e)|²ε²/v ∝ V`. Same mechanism as `AR@P:100` (f3).

### 5.2 Proposition T (polynomial truncation; Weinstein–Aronszajn form)
`ε_n(H) := (H/7)Σ_{k≤n}c_k(1−H²/49)^k = Σ_{j≤2n+1}b_jH^j`, `D_n := ½(1+chir ε_n(H))`. **`det D_n` is a polynomial of degree `≤ d_n := 24(2n+1)` in the 9 entries of `R = Ad U_e`.**
Proof. `m := 2n+1`; block matrix on `(x,x_1..x_m)`: row 0 `(A+Bb_0)x + BHx_1`, rows `k<m`: `−b_kx + x_k − Hx_{k+1}`, row `m`: `−b_mx + x_m`; `A = ½`, `B = ½chir`. Lower-right block unit upper-triangular (`det = 1`); Schur complement `A + B(b_0 + Hy_1)`, `y_1 = b_1 + Hb_2 + … + H^{m−1}b_m` ⇒ `det 𝕄 = det(A+Bε_n(H)) = det D_n`. `R` enters `H` affinely (`R`, `R^T`) in the 24 rows at the endpoints of `e`, once per block row `0..m−1` ⇒ `≤ 24m` rows of `𝕄` depend on `R`, each affinely ⇒ Leibniz expansion has degree `≤ 24m`. ∎
Chart: `Ad U(y) = Q(1,y)/(1+|y|²)`, `Q` quadratic ⇒ `g_θ(τ) = P̃(τ)/(1+τ²)^{d_n}`, `deg P̃ ≤ 2d_n`; Bernstein–Walsh on `[0,ρ_θ]`, `|2τ/ρ_θ − 1| ≤ 2κ_0+1`, `ξ_0 := 2κ_0+1+((2κ_0+1)²+1)^{1/2}`:
`B_e(|det D_n|) ≤ d_n[2log ξ_0 + log((1+tan²R_F)/(1−x²))] = 6.530d_n` (`κ_0=6`); `f_n := |det D_n|^{1/2}`: `B_e(f_n) ≤ 3.265d_n = 78.4(2n+1)` (Theorem A for `|F|^{1/2}`: thresholds `η² ↔ η`).
⇒ `log Φ^w(f_n) ≤ log(8s^w_F) + 78.4(2n+1)a_1(s^w_F)`, uniform in `N`, env.
Exact `D`: the degree bound needs one polynomial `p` with `sign H(U_e) = p(H(U_e))` for all `U_e ∈ F_e`; `ε_n` has `‖D−D_n‖ ≤ 49(97/98)^{n+1}` (I1), which controls `f/f_n` only through `Σ_jlog(1+‖D−D_n‖/σ_{(j)})` (Weyl majorant, `FM@P:55`), i.e. `n ≳ 98log(49/σ_min)`; `B_e(f_n)` does not converge to `B_e(f)` (the series diverges on the discs for `ε_c > 0.0178`, `FM@P:52`). No uniform bound passes to `n → ∞` by this route.

---

## 6. Zero sets at J5

### 6.1 Proposition 6' (J5(0): codimension 1)
`env` = J5(0) off `e`, `e` spatial (`U_e^0 = 1`). For `z ⊥ e_1`: **`f_e(exp(iz·σ)) = 0`**; `{f_e = 0} ⊇ {exp(iz·σ): z_1 = 0}` (a 2-surface in the 3-dim fibre).
Proof. `n̂ := z/|z|`: `Ad(exp(iz·σ))n̂ = n̂`; spatial and non-seam temporal links `1`; seam `Ad(iσ_1)n̂ = −n̂` (`n̂ ⊥ e_1`) × spin antiperiodicity `−1` ⇒ the four constant spinors in colour `n̂` are fixed by every covariant shift ⇒ zero modes (argument of (I7), Prop 6, with `σ_3 → n̂·σ`). ∎
`α ≠ 0`: direction-0 links `exp(±iασ_3)` fix only `±e_3` ⇒ (I7) curve. Correction to (I7): at `α = 0` the zero set is the plane, not two curves.
[N] `plane_222x4_a0.out` (`2³×4`): on `z_1 = 0`, `|z| ≤ 0.008`, angles `0°–90°`: `v_1 = … = v_8` (two quartets) `≤ 3·10^{−15}`; along `e_1`: `v = 3.906·10^{−9}` at `s = 0.002` (`v/s² = 9.77·10^{−4}`); `log f(2s)−log f(s) = 2.7726 = 4log2` on the lines `(s,0,0)` and `(s,0.004,0)` ⇒ transverse order `q = 4` along the plane. `α = 2·10^{−4}` (`plane_222x4_a2e-4.out`): on the plane `v ≤ 2.3·10^{−14}` at `|z| = 0.008` (near-zero plane, exact zeros on the `e_3` axis).
Consequences.
- `𝔥{f_e < εm} ≍ ε^{1/q} = ε^{1/4}` ⇒ `f_e^{−s} ∈ L¹(F_e)` iff `s < c/q = 1/4` (`c` = codimension 1) [N for the uniform order]. Theorem A(A3) gives `s < log κ/B_e = 0.108` (`κ_0=6`, `κ=3`, `B_e = 10.21`).
- `𝒢̃_1(u) ≥ |∂_{u_1}log f_e|/4 ≈ |u_1−u_1^0|^{−1}` (Thm 3(b), (I5)) ⇒ `∫_{Z_F}𝒢̃_1|u|^{−2}d³u = ∞`: the right side of (I6)(3.1) and the integrand of `(I_p)` are `+∞` at this admitted environment, while `log Φ^w_e = 6.81` (`FM@P:108`) and `B_e = 10.21` are finite. Near J5(0) (noise `δ`) [H]: integrand `≍ δ^{−(16/3)pσ^w_F}`.
- (I6) (D2(iii)) "codimension-1 zero sets not excluded": realised.

### 6.2 Jensen check [N]
Ray from `U*` through `U_e^0 = 1` (`τ_0 = 0.00833`, `R = 0.1000`, `log(R/τ_0) = 2.4850`): Jensen mean `(1/2π)∫log|g_θ|dφ − log m` `= 9.9399 = 4×2.4850` (4D J5(0), `2³×4` and `3³×4`), `4.9700 = 2×2.4850` (2D analogue): one zero of order 4 (resp. 2) in the disc; matches Prop C with `k = 2` and 6.1.

---

## 7. Numerics (`sl.py`; round fibre `|z| ≤ r_F = 2arcsin(1/240)` (= `F_e` for J5(0), flat staples), uniform Haar `ν` (`s_ν = 1`); `κ_0 = 6`; `U*` = grid argmax; `B_e` from `nc` circle points per ray (lower estimate); Newton sign of the non-Hermitian `H(Z)`, check vs `eigh` at `U*`: `≤ 2.2·10^{−12}`; Prop E column with the measured `min|H(U*)|` (`≥ 0.998`) in place of `g`; `m=4`: 14 rays, `nc=16`; `m=2`: 14 rays (4D) / 6 rays (2D), `nc=8`)

| lattice, env | `V` | `B_e` | `log Φ_unif` | `𝒢_1(U*)` | `𝒢_2(U*)` | Prop E bound | Thm A bound (`κ=3`) | `v_min(U*)` |
|---|---|---|---|---|---|---|---|---|
| `2³×4` J5(0) (`m=4`) | 32 | 10.2132 | 2.5401 | 240.60 | `7.374·10⁶` | `3.17·10⁴` | 81.60 | `6.78·10^{−8}` |
| `2³×4` J5(2·10^{−4}) | 32 | 10.2132 | 2.5401 | 240.60 | `7.374·10⁶` | `3.17·10⁴` | 81.60 | `6.78·10^{−8}` |
| `2³×4` J5(0)+noise `10^{−4}` | 32 | 10.0973 | 2.5668 | 233.34 | `6.934·10⁶` | `2.99·10⁴` | 80.70 | `7.21·10^{−8}` |
| `2³×4` free+noise `3·10^{−4}` | 32 | 0.00426 | `1.2·10^{−5}` | 0.791 | 19.69 | 0.762 | 2.11 | 0.146 |
| `2³×4` J5(0) (`m=2`) | 32 | 10.2132 | 2.3570 | 240.60 | `7.374·10⁶` | `3.17·10⁴` | 81.60 | `6.78·10^{−8}` |
| `3³×4` J5(0) (`m=2`) | 108 | 10.2210 | 2.3571 | 240.48 | `2.489·10⁷` | `1.06·10⁵` | 81.66 | `5.95·10^{−9}` |
| 2D `6²` j5 | 36 | 5.12034 | 1.6247 | 241.05 | `4.148·10⁶` | `1.80·10⁴` | 41.95 | `5.36·10^{−8}` |
| 2D `8²` j5 | 64 | 5.12039 | 1.6247 | 241.15 | `7.374·10⁶` | `3.17·10⁴` | 41.95 | `1.70·10^{−8}` |
| 2D `12²` j5 | 144 | 5.12040 | 1.6247 | 241.25 | `1.659·10⁷` | `7.11·10⁴` | 41.95 | `3.35·10^{−9}` |
| 2D `6²/8²/12²` free+noise `10^{−3}` | 36/64/144 | `4.6/1.9/0.8·10^{−4}` | `≤10^{−5}` | 1.33/1.35/1.38 | 22.0/24.1/27.1 | 1.23/1.26/1.17 | 2.08 | 0.067/0.038/0.017 |

2D: Wilson `r=1`, mass `−1`, `γ = (σ_1,σ_2)`, `chir = σ_3`, j5 analogue = seam `iσ_1` on the last time slice. 4D kernel as (I7)/`CC/fibre4d.py` conventions (own implementation). Files: `s4_*.out`, `s2_*.out`.
Readings [N]: `B_e` and `Φ_unif` `V`-independent at J5 (4D `32 → 108`: `10.2132 → 10.2210`; 2D: `5.1203` for `V = 36..144`); `𝒢_1(U*)` `V`-independent, `𝒢_2(U*) ∝ V`; free-type environments `B_e ≤ 5·10^{−3}`, decreasing in `V`; J5(2·10^{−4}) indistinguishable from J5(0) at `r_F = 0.00833` (near-zero plane, §6.1).

---

## 8. Consequences

### 8.1 (Φ_p), Lemma F_mean
(3.1) ⇒ **`(B_p)`: `K^B_p := E_0[(8s^w_F)^p exp(p a_1(s^w_F)B_e)] < ∞` ⇒ `E_0Φ_e^p ≤ e^{pβ/4800}K^B_p`** ⇒ (I2) `μ_0(A) ≤ e^{β/4800}(K^B_p)^{1/p}(E_0π_e(A))^{1−1/p}`.
Comparison with `(I_p)` (I6): `(B_p)` uses only `U*` and the complex discs; `B_e < ∞` for every `env` with `f_e ≢ 0`, including codimension-1 zero sets (§6.1), where the `(I_p)` integrand is `+∞`. Neither of `(I_p)`, `(B_p)` is implied by (W2), (DL) (first moments).
Status: `(B_p)` not proved for any `p > 1`. Proved: pointwise (3.1) with constants; `B_e ≥ 2k log κ_0` at `4k`-fold kernels (§4). Open inputs: (i) exponential `μ_0`-moment of `B_e` (by §4 `(B_p)` contains an exponential moment of the number `k` of quartets vanishing at one fibre point; [N] §7: at J5 `B_e` is `V`-independent although the zero modes are delocalised, coupling `∝ V^{−1}`); (ii) moments of `log s^w_F` and `a_1(s^w_F)` (thin fibres, `FM@P:136`(ii)). Proposition E reduces (i) to exponential moments of `𝒢_j(U*)`, which fail `V`-uniformity at J5 (§5.1); not usable.

### 8.2 ζ_1 (replacement of Lemma 6.1, `AR@P:146-148`)

> Correction (`zeta1_logmoment/zeta1_logmoment.md`): the step `E_{π_S}p_m ≤ E_{π_S}[p_0e^{m²V(Y+A)}]` ignores the `h ≥ 1` part of the fibre, where `A_S` lies. Valid only on `{Φ^{(m)}_Sπ_S(h≥1) ≤ ½}`, at the cost of a factor 2. A fibre carrying an index change has `M > 85273` links, and the factor `e^{Mβ/4800}` then cancels the `[J4]` gain.
`U ∈ F̄_S`, `h(U) = 1`, `Ȳ_S := sup_{F_S}(Y+A)`, `m² := (VȲ_S)^{−1}`, `Φ^{(m)}_S := sup_{F_S}p_m/E_{π_S}p_m`:
`p_red(U) ≤ m^{−2}p_m(U) ≤ m^{−2}Φ^{(m)}_SE_{π_S}p_m ≤ m^{−2}Φ^{(m)}_SE_{π_S}[p_0e^{m²V(Y+A)}] ≤ eVȲ_SΦ^{(m)}_SE_{π_S}p_0` (`p_m ≥ m²p_red`, `p_m = p_0∏(1+m²w_l)`, `AR@P:148`).
`π_S` = conditional law of `U_S` given `env` under `μ_β` ⇒ for `A` with `h=1` on `A`:
**`E_β[p_red1_A] ≤ eZ_0E_0[VȲ_SΦ^{(m)}_Sπ_S(A)]`**, `Z_0 = E_βp_0`.
In `AR@P:152-157` this replaces `K_M = sup E_0[(Y+A)e^{c_F(M)𝒢_S}]` (exponential moment of a second-order Green function, `AR@P:157`: expected infinite for `M ≥ 2`) by `K^B_M := sup_{|S|≤M}E_0[Ȳ_SΦ^{(m)}_S]`, `Φ^{(m)}_S ≤ e^{Mβ/4800}8s_S exp(a_1^{(M)}B^{(m)}_S)` (§3, `M` links, `κ_0 < 2.54`). The codimension-4 mechanism of `AR@P:100` (f2) gives `B^{(m)}_S` bounded (degree 2) [H]. `K^B_M < ∞`: open; remaining items of `AR@P:159` (Lemma G, Lemma D, `h ≥ 2`) unchanged.

### 8.3 (F_B,p)
Single link: `‖ρ_e‖_{L^p(π_e)} ≤ Φ_e ≤ e^{β/4800}8s^w_F e^{a_1(s^w_F)B_e}` (pointwise in `env`) ⇒ single-link (F_B,p) ⇐ `sup_{env}(s^w_F, B_e) < ∞`. `sup_{env}B_e < ∞` requires `sup_{env}k < ∞` (§4); admitted `k = 2` exists (J5(0), `B_e = 10.2`); unbounded `k`: open (`FM@P:136`(i)).
Box `B` (`M = |links(B)| ∝ L⁴`): Theorem A with `d = 3M`, `A_κ ∝ M`, `j_0^{−M}`, `κ_0 < 2.54`, and `B_S ≥ Σ`(zero orders) — no `L`-independent constant from this route; `GD@P:134` status unchanged.
