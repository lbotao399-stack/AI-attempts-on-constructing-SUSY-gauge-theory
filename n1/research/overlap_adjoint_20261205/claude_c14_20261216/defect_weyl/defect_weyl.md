Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head cbad04e. Distinct (non-Anthropic) analytic review requested.

# Coarse Weyl count without (H̄0): deterministic defect-tolerant bound, sharpness of the threshold, consequence for (W_1) G-meso

Keys. `P` = `cbad04e1150d1e862cf407e6b4cd4f016aa1acad` (PR #600 head, read-only clone). `OA` = `n1/research/overlap_adjoint_20261205/`, `CC` = `OA/claude_c14_20261216/`.
`CO` = `CC/coarse_overlap_comparison.md`, `CE` = `CC/coarse_excision/coarse_excision.md`, `CG` = `CC/coarse_gate/coarse_gate.md`, `LMC` = `CC/low_mode_coercivity.md`, `W1` = `CC/w1_vacuum/w1_vacuum.md`, `GD` = `CC/gaussian_domination_gauge.md`, `WH` = `CC/weighted_holonomy.md`, `RZ` = `CC/residual_Za/residual_Za.md`, `SL` = `CC/sharp_locality/sharp_locality.md`, `SW` = `OA/overlap_spectral_windows_dec13.md` (all `@P`).
[N] numerical, [H] heuristic, [D] derived here without full proof; unmarked = proved here or imported. Files `c14/WD/`: `guard.sh` (copy of `c14/R2/guard.sh`), `dw2d.py`, `dw4d.py`, `num_t2.py`; outputs `r_*.out`, `q4_*.out`, `nt2.out`.

## 0. Imported

- (I1) `CO@P:116-123` Theorem 1 (every field, every coarse operator). `CO@P:182-184` chain (3.1): `(1−ε/2)k(t) ≤ rankΠ_{ℓt[(1−δ)^{-1/2}+η]}(D̄) + (ε/2)Vt⁴ + E_Z`. `CO@P:188-194` (H̄0)–(H̄3) for the coarse Weyl count; `CO@P:197` (H̄0) supply: site-`L⁴` mean only.
- (I2) `CE@P:36-50` Lemma HJL_loc: every coarse field, any rep, any `d`, periodic or seam-signed: `S² := H² = (D_W−1)^*(D_W−1) ≥ 1 − 3W`, `W` = multiplication by `w(x) = Σ_{p∋x}ω_p`, `ω_p = ‖1−R(Ū_p)‖`. `CE@P:21` `sgn 0 := +1`, `D(Ū) = ½(1 + chir·sgnH)` GW-normal for every `Ū`. `CE@P:66` `sgnȞ = sgnH`. `CE@P:111-112` `p_req` (fixed threshold `1/576`, budget `∝ ℓ⁶t⁶`). `CE@P:120-123` (G_0^+[ℓ]) plaquette tail `P_0(‖1−Ū_p̄‖ > r + 2κ_Kn_□L_{n_□}) ≤ 6e^{K_0}e^{−βr²/(6σ_G²·4G_3(0)ℓ)} + 12e^{K_0}n_□β^{−p}`. `CE@P:131` excision window, rigorous `F_2`: `log β ≥ 38.40`, `ℓ = 3^14`. `CE@P:153` open item (local Weyl law with defects or admissible repair `Ũ`).
- (I3) `LMC@P:11` `lap_i`, `diff_i`, `inc_i`, `H_0 = −1 + Σinc_i`, `L := Σlap_i = 1 + Re H_0`. `LMC@P:13` `S = (H_0^*H_0)^{1/2}`, `X = (H_0H_0^*)^{1/2}`, `H_0 = V_polS`, `2D = 1 + V_pol`, `H_0^* = chir H_0 chir`. `LMC@P:14` `‖1−AdU‖ ≤ 2‖1−U‖`. `LMC@P:24` (F1) `[Π,D] = [Π,D^*] = [Π,chir] = 0`. `LMC@P:44-51` Lemma 1. `LMC@P:67` operator form `−Δ_U ≤ 28D^*D + (4−2√2)W` (admitted fields). `LMC@P:71-79` Prop B. `LMC@P:170-171` `ℓ_max ≍ ε^{1/2}(β/log β)^{1/4}`, `t_lo`.
- (I4) `SL@P:37` `D_W − 1 = (d−1) − Σ_μV_μ`, `V_μ^*V_μ = 1` ⇒ `‖H‖ ≤ 2d−1` (every field).
- (I5) `W1@P:58` diamagnetic: `‖e^{sΔ_U}(x,y)‖ ≤ e^{sΔ_0}(x,y)`, `N_{−Δ_U}(μ) ≤ e·Tr e^{Δ_U/μ} ≤ n·e·Tr e^{Δ_0/μ}`. `W1@P:61-72` chain (2.2), (H̄_mean), base cases, "No base case in `(0, β^{−1/2}]`". `W1@P:102` (G-meso).
- (I6) `WH@P:146-148` `S_1` conditions: `ℓ ≤ ℓ_max(εδ/4)`, `ℓt ≤ √(εδ)/16`, `t ≥ t_a = (16K)^{1/4}(εδ)^{−1/2}ℓβ^{−1/2−1/1760}`.
- (I7) `GD@P:198-202` (H̄0) as a supremum fails with probability `→ 1` along `B_T`. `CG@P:173-182` coarse index `≠` fine index on non-admissible `Ū`. `RZ@P:22-36` part 0 window constraints (code: `CE` `num_x.py@P:6-51`, copied verbatim into `num_t2.py`). `SW@P:89-96` (3): `k ≤ CVt⁴` is an input of the SW count.

Notation. Coarse lattice `(N̄)^d`, `V̄ = N̄^d`, `n = n_sn_c` components per site (`d = 4` adjoint: `n = 12`). `χ := chir`. `S := |H|`, `X := χSχ`. `Π_s := 1_{D^*D ≤ s²}`, `k_s := rankΠ_s(D)`. `N_A(λ) := #{eig A ≤ λ}`. `−Δ := −Δ_Ū = 2L`. `Y ⊂` sites, `1_Y` site projector (rank `n|Y|`), `Y_κ := {x: 3w(x) > κ}`, `w_c(Y) := max_{x∉Y}w(x)`.

---

## 1. Exact identity and the local input (every field)

`sgn 0 := +1` ⇒ `V := χ sgnH` unitary, `H_0 = χH = χ sgnH·S = VS`, `VSV^* = χ sgnH S sgnH χ = χSχ = X`.
`2D = 1 + V` ⇒ `2DSD^* = ½(1+V)S(1+V^*) = ½(S + VS + SV^* + VSV^*) = ½(S + X) + Re H_0`.
`L = 1 + Re H_0` (I3) ⇒
**`L = 2DSD^* + ½(1−S) + ½(1−X)`.**   (1.1)
No gap, no admissibility (= `LMC@P:44-51` identity at operator level; there `H_0` invertible was assumed, not used).
`‖S‖ ≤ 2d−1` (I4), `D` normal ⇒ `2DSD^* ≤ 2(2d−1)DD^* = c_dD^*D`, `c_d := 2(2d−1)` (`c_4 = 14`).   (1.2)
`1 − S = (1+S)^{−1}(1−S²) = (1+S)^{−1/2}(1−S²)(1+S)^{−1/2}`; (I2) `1 − S² ≤ 3W` ⇒
**`1 − S ≤ 3(1+S)^{−1/2}W(1+S)^{−1/2}`,  `1 − X ≤ 3χ(1+S)^{−1/2}W(1+S)^{−1/2}χ`** (`χWχ = W`).   (1.3)

---

## 2. Theorem DW (deterministic, every coarse field)

`G := 3(1+S)^{−1/2}W1_{Y^c}(1+S)^{−1/2}`, `F_1 := 3(1+S)^{−1/2}W1_Y(1+S)^{−1/2}`, `G' := ½(G + χGχ)`, `F := ½(F_1 + χF_1χ)`.
(1.1)–(1.3):
**`L ≤ c_dD^*D + G' + F`,  `F ≥ 0`,  `rank F ≤ 2n|Y|`,  `G ≤ 3w_c(Y)`.**   (2.1)
**(i) Trace form.** For all `s, λ' > 0`, every `Y`:
`k_s ≤ N_L(c_ds² + λ') + 2n|Y| + Tr(Π_sGΠ_s)/λ'`,  `Tr(Π_sGΠ_s) = 3Σ_{x∉Y}w(x)ρ̃(x)`, `ρ̃(x) := tr[(1+S)^{−1/2}Π_s(1+S)^{−1/2}](x,x) ∈ [0,n]`, `Σ_xρ̃ ≤ k_s`.
Proof. `V_0 := ranΠ_s ∩ ker F`, `dim V_0 ≥ k_s − 2n|Y|`. `ψ ∈ V_0`: `⟨ψ,Lψ⟩ ≤ c_ds²‖ψ‖² + ⟨ψ,G'ψ⟩` ((2.1), `Fψ = 0`, `D^*D ≤ s²` on `ranΠ_s`). Compression `C_0 := P_{V_0}LP_{V_0}|_{V_0} ≤ c_ds² + G'_0` ⇒ `λ_i^↑(C_0) ≤ c_ds² + λ_i^↑(G'_0)` ⇒ `#{i: λ_i^↑(C_0) > c_ds² + λ'} ≤ TrG'_0/λ'`; `TrG'_0 ≤ Tr(Π_sG'Π_s) = Tr(Π_sGΠ_s)` (`P_{V_0} ≤ Π_s`, `[Π_s,χ] = 0` (I3)). Cauchy interlacing `λ_i^↑(L) ≤ λ_i^↑(C_0)`, `i ≤ dim V_0`. ∎
**(ii) Max form.** `λ' := 3w_c(Y)`, `G'_0 ≤ 3w_c` ⇒ no trace term; `Y = Y_κ` (`3w_c ≤ κ`):
**`k_s ≤ N_L(c_ds² + κ) + 2n|Y_κ|`,  every `κ > 0`.**   (2.2)
(iii) Diamagnetic (I5), periodic free kernel (path count; seam signs `|±1| = 1`), `4sin²(p/2) ≥ 4p²/π²` on `|p| ≤ π`, Riemann bound on the periodic grid:
`N_L(λ) = N_{−Δ}(2λ) ≤ e·n·∏_{a≤d}min{N̄_a, 1 + N̄_a√(2πλ)/4}`.   (2.3)
`d = 4`, `n = 12`, `κ = θs²`:
**`rankΠ_s(D(Ū)) ≤ C_θV̄s⁴[1 + 4/(N̄s√(2π(14+θ)))]⁴ + 24·#{x: 3w(x) > θs²}`,  `C_θ := eπ²n(14+θ)²/64 = 5.030(14+θ)²`.**   (2.4)
Free value `6/π² = 0.608`; `C_10 = 2.90·10³`. Defect cost `2n = 24` per site, every field: rough patches, exact zero modes (`CG@P:173-182`), nonzero coarse index, `N(H) > 0` all allowed. No repaired field `Ũ`, no Theorem 1 with `Q = 1`, no sign-function comparison: `D` enters only through (1.1), `H` only through `S = |H|` and (I2).
On (a)/(b) of the request: `sgnȞ = sgnH` (I2) ⇒ spectral surgery leaves `D` unchanged; a rank-`r` local change of `H` interlaces `N_{|H|}(μ)` (shift `≤ r`) but not `sgnH` (`sgnH − sgnH'` is not of rank `≤ r` in general); `|D| = ½|χ + sgnH|` (`(χ+sgnH)² = 2 + {χ,sgnH} = 4D^*D`). The rank-`2n|Y|` interlacing in (2.1) acts on the form of `L`, not on `D^*D(Ū)` vs `D^*D(Ũ)`.

---

## 3. Sharpness: the defect threshold must be second order

Constant-flux fields (U(1) charge 1, `d = 4`, `m` quanta in planes 12 and 34, plaquette angle `b = 2πm/N̄²`): `index = m²` ([N] `q4_*.out`: `index = m_{12}m_{34}`, `dim ker D = |index|`, `(m_{12},m_{34}) = (1,1),(1,2),(2,2),(2,1)+noise`, `L = 4`; `LMC@P:19` (J10): SU(2) adjoint, `m = 1`, `|index| = 8`; adjoint `m > 1` (`8m²` expected) not read in the repo [H]).
`w(x) = 8|1−e^{ib}| ≤ 8b` (8 flux plaquettes per site), `k_s ≥ k_0 = m² = V̄b²/(4π²)`.
Any bound `k_s ≤ CV̄s⁴ + C'#{x: 3w(x) > κ(s)}`, all fields: choose `b < κ(s)/24` ⇒ no defects ⇒ `V̄b²/(4π²) ≤ CV̄s⁴` for all such `b` ⇒
**`κ(s) ≤ 48π√C·s²`.**
Consequences.
- Fixed thresholds (`1/576`, `CE@P:105`; `1/120`, (H̄0)) cannot carry the count below `s² ≍ b`: the flux field is admissible for `b < 1/120`, has `N(H) = 0` (`H² ≥ 1 − 24|1−e^{ib}| > ½`, (I2)) and `k_0 = V̄b²/(4π²) ≫ V̄s⁴`. No bound `k_s ≤ CV̄s⁴ + C'N(H) + C''#{first-order defects}` exists; the excess modes sit in the gapped part of `H`.
- (H̄0) is neither the operative hypothesis of the SW count nor removable at first order: the flux field satisfies (H̄0) and violates `k̄(τ) ≤ CV̄τ⁴` for `τ² ≪ b`; SW assumes the latter (`SW@P:93`, (H̄2) `CO@P:191`).
- (2.4) is optimal in the order of `κ(s)`; constants `14+θ`, `24` not optimized.

---

## 4. Mean form; replacement of (H̄0)–(H̄2) in the chain

`3w(x) > κ` ⇒ `∃p ∋ x` (24 plaquettes): `ω_p > κ/72` ⇒ `‖1−Ū_p‖ > κ/144` (`ω_p ≤ 2‖1−Ū_p‖`, (I3)). `E_0|Y_κ| ≤ V̄max_xP_0(3w(x) > κ)` (no invariance used):
**`E_0rankΠ_τ(D(Ū)) ≤ C_θV̄τ⁴(1+o(1)) + 576·V̄·max_{p̄}P_0(‖1−Ū_{p̄}‖ > θτ²/144)`,  `o(1) = O(1/(N̄τ))`.**   (4.1)
(T2) := `576·max_{p̄}P_0(‖1−Ū_{p̄}‖ > θτ²/144) ≤ ε_Tτ⁴` for `τ ∈ [τ_1(t_*), τ_1(β^{−1/2})]`, `τ_1(t) = ℓt[(1−δ)^{−1/2}+η]`.
(T2) ⇒ (H̄_mean) (`W1@P:67`) with `C̄ = C_θ(1+o(1)) + ε_T`; (I1) chain:
`(1−ε/2)E_0k(t) ≤ [C_θ(1+o(1)) + ε_T]((1−δ)^{−1/2}+η)⁴Vt⁴ + (ε/2)Vt⁴ + E_0E_Z`.
(H̄0), (H̄1), (H̄2), (H̄3) not used. Comparison with `CE@P:111`: per-defect cost `24` (vs `6(1+θ_X^{−1})`), budget `ε_Tτ⁴/576 ∝ ℓ⁴t⁴` (vs `∝ ℓ⁶t⁶`), threshold `θτ²/144 ∝ ℓ²t²` (vs `1/576`); the threshold order is forced by §3.

---

## 5. (T2) under (G_0^+[ℓ]) (`num_t2.py`, `nt2.out`)

Tail (I2) `CE@P:121`, `σ_G = 1`, `K_0 = 0`, `β → λ = β + 2κ_w`, `2κ_w = 236193.3`, `δ → 0`, `η = ε_T = 1` (`τ_1 = 2ℓt`), `r = θτ²/144 − 2κ_Kn_□L_{n_□}`; `p` raised to `p_T` (remainder `≤ ε_Tτ⁴/4`), range and `δ`-remainder rechecked with `p_T`; Gaussian part `≤ ε_Tτ⁴/2`.
Gaussian exponent `λr²/(6·4G_3(0)ℓ) ≈ 16θ²λℓ³t⁴/(144²·24G_3(0)) = θ²λℓ³t⁴/7861` ⇒
**`ℓ ≥ ℓ_T(t) := (7861·L_g/θ²)^{1/3}(λt⁴)^{−1/3}`, `L_g = log(6912/(ε_Tτ⁴))`; at `t = β^{−1/2}`: `ℓ_T ≈ (7861L_g/θ²)^{1/3}β^{1/3}`.**
On the window of `CE@P:131` / `RZ@P:22-36` (`ℓ = 3^j ≤ 2H+1 ≍ 2√β/log β`, all its constraints, `θ_X = 0.01`, rigorous `F_2`):

| `θ` | `C_θ` | first `log β` with window and (T2) at `t_hi` |
|---|---|---|
| 3 | 1454 | 42.15 |
| 10 | 2897 | 38.40 |
| 30 | 9738 | 38.40 |

| `log β` | `ℓ` (window range) | `t_λ/t_hi` | `t_def/t_hi`, `θ = 3 / 10 / 30` |
|---|---|---|---|
| 38.40 | 3^14 (3^14) | 0.534 | fails / 0.984 / 0.580 |
| 40 | 3^15 (3^14–3^15) | 0.283 | fails / 0.641 / 0.378 |
| 50 | 3^19 (3^14–3^19) | 0.029 | 0.522 / 0.292 / 0.172 |
| 80 | 3^32 (3^15–3^32) | 0 (`a = 0`) | 0.024 / 0.013 / 0.0077 |
| 150 | 3^63 (3^16–3^63) | 0 (`a = 0`) | 8.9e-6 / 4.9e-6 / 2.8e-6 |

`t_def` = smallest `t` with (T2) at that `ℓ` ((T2) checked on a 400-point grid of `[t_def, t_hi]`, no violation). For `log β ≥ 45` the smallest window `ℓ` fails (T2) for `θ ≤ 30` (`nt2.out`): (T2) selects `ℓ ≳ ℓ_T`.
⇒ On the Z-window (T2) is not binding for `θ ≥ 10`: (H̄_mean) holds there conditional on (G_0^+[ℓ]) only.

Compatibility with the `S_1` inputs (I6), (I3) `LMC@P:170`: `ℓ ≤ ℓ_max ≍ (εδ)^{1/2}(β/log β)^{1/4}`:
`ℓ_T(β^{−1/2})/ℓ_max ≍ β^{1/12}(log β)^{1/4}(L_g/θ²)^{1/3}(εδ)^{−1/2} → ∞`; `ℓ ≤ ℓ_max` in (T2) ⇒ `t⁴ ≥ 7861L_g/(θ²λℓ_max³)` ⇒ **`t ≥ t_× ≍ (L_g/θ²)^{1/4}(εδ)^{−3/8}(log β)^{3/16}β^{−7/16} > β^{−1/2}`**. With `t_a < β^{−1/2}` (`ℓ < (16K)^{−1/4}(εδ)^{1/2}β^{1/1760}`, (I6)) the gap is larger. No common `(ℓ,t)` with `t ≤ β^{−1/2}`.

---

## 6. Consequence for (W_1), (G-meso)

- Base case (`W1@P:68-72`): (2.4)/(4.1) is a one-scale bound for `D(Ū)`; (H̄_mean) ⇐ (T2), no recursion, no coarse (W_1). The "no base case" item is replaced by (T2).
- Reduction: (G-meso) on `[t_*, β^{−1/2}]` ⇐ (Z_mean) + `S_1` inputs + (T2), each at the same `ℓ = ℓ(t)`.
- Obstruction (exact): (T2) needs `ℓ ≥ ℓ_T(t)`, `ℓ_T(β^{−1/2}) ≍ β^{1/3}`; the proved `S_1` route needs `ℓ ≤ ℓ_max ≍ β^{1/4}` (first-order fine coercivity: `S_1 ≲ 8ℓ²(4t² + 70.29h)k`, `LMC@P:166`; first order necessary, `LMC@P:71-79`). Both are first-order roughness obstructions of the coercivity method, on the fine lattice (`ℓ²·W_fine ≪ 1`) and on the coarse lattice (`W̄ ≪ ℓ²t²`, §3). Overlap only for `t ≥ t_× ≍ β^{−7/16}`.
- Sufficient to close (G-meso) on `[max(t_*, t_def), β^{−1/2}]` via this route, given (Z_mean) and (G_0^+[ℓ]): `S_1(t) ≤ (εδ/2)(k + Vt⁴)` at `ℓ ≍ ℓ_T(t)` (up to `≍ β^{1/3}(log β)^{1/3}` at `t = β^{−1/2}`); via (J8) of `LMC@P:17` this is `8ℓ²(4−2√2)E_0Σ_xW(x)ρ(x) ≲ εδ(E_0k + Vt⁴)`, i.e. (with `λ ≤ εδ/4`, (I6)) low-mode-weighted fine roughness `⟨W⟩_ρ := Σ_xW(x)ρ(x)/k ≲ εδ/(37.5ℓ_T²) ≍ β^{−2/3}` against typical `W ≍ β^{−1/2}` [H]: a (DL)-type decorrelation (`W1@P:73`), or second-order coercivity (`LMC@P:158` (f2)).

---

## 7. What remains

- `S_1` at `ℓ ≍ β^{1/3}` (§6), or a coarse count with a first-order local threshold in mean: excluded deterministically (§3); in mean it needs a law-level statement excluding coherent coarse flux `b ≫ τ²` on extensive regions (topological/zero-mode density of `μ_0∘(U ↦ Ū)^{−1}`), not local tails.
- (G_0^+[ℓ]) conditional (`CE@P:120`); area route (E8 of `CE@P:18`) for (T2) not evaluated.
- Constants: `C_θ/(6/π²) ≈ 4.8·10³` at `θ = 10`; enters `C_1` only.
- Trace form (2.2 (i)) with `Tr(Π_sGΠ_s)` replaces the max by a low-mode-weighted coarse roughness; bounding it needs delocalization of `Π_s(D(Ū))`, open (`CO@P:174`).

---

## 8. Numerics

2D U(1) charge 1, `L = 16` (`dw2d.py`, `r_*.out`, seed 3; `c_2 = 6`, `n = 2`, (2.2) with `κ = s², 10s²`, best `κ` over a grid, trace form at `Y = Y_{1/2}`, `λ' = 6s²`):

| field | `ind` | `N(|H|<2^{−1/2})` | `max w` | identity res. | `λ_min(S²−1+3W)` | `λ_min(c_2D^*D + G' + F − L)`, `κ = s²` | `k_s` (`s = .1/.2/.3`) | best (2.2) (`s = .1/.2/.3`) |
|---|---|---|---|---|---|---|---|---|
| smooth 0.1 | 0 | 0 | 0.37 | 1.3e-14 | 0.080 | 0.136 | 2 / 6 / 16 | 116 / 134 / 176 |
| noise 1.0 | 0 | 63 | 6.35 | 8.4e-15 | 4.12 | 3.23 | 2 / 6 / 16 | 512 / 512 / 512 |
| patch:3 + 0.05 | 1 | 7 | 5.73 | 1.0e-14 | 0.047 | 0.113 | 3 / 5 / 15 | 150 / 170 / 202 |
| flux:3 | −3 | 0 | 0.29 | 1.0e-14 | 0.81 | 0.413 | 3 / 9 / 15 | 90 / 108 / 150 |
| lump:1:3 + 0.05 | −1 | 1 | 2.75 | 1.6e-14 | 0.046 | 0.108 | 3 / 5 / 15 | 118 / 138 / 170 |

(2.1) (`κ = s²`) and (2.2) (all `κ` tried, trace form) hold in every row and every `s ∈ {.02,.05,.1,.15,.2,.3}` (`λ_min > 0`; bounds `≥ k_s`); (2.3) against the `κ = s²` counts `N_L ≤ 56`; at `V̄ = 256` the bounds are not sharp (constant `c_2`, `2n`).
4D U(1) (`dw4d.py`, `L = 4`, `q4_*.out`): identity residual `≤ 9.2·10^{−14}`, `‖S‖ ≤ 6.75 ≤ 7`, `λ_min(S²−1+3W) ≥ 0` (print precision `10^{−4}`; free: `−0.0000`), `λ_min(14D^*D + 3max w − L) ≥ 1.76`; `index = m_{12}m_{34}`, `dim ker D = |index|` for `(0,0),(1,1),(1,2),(2,2),(1,1)+0.1,(2,1)+0.2`.

Runs (`guard.sh`: `python3 -I -B`, one thread, 900 MB RSS / 115 s wall, one process at a time):

| command | output | wall | peak RSS |
|---|---|---|---|
| `dw2d.py 16 {smooth .1, noise 1, patch:3 .05, flux:3 0, lump:1:3 .05} 3` | `r_*.out` | ≤ 1 s | 126 MB |
| `dw4d.py 4 m12 m34 amp 5` (6 cases) | `q4_*.out` | ≤ 2 s | 254 MB |
| `num_t2.py` | `nt2.out` | < 1 s | 18 MB |
Largest array `1024²` complex (17 MB).
