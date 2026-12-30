Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head c88547f. Distinct (non-Anthropic) analytic review requested.

# (f2): second-order low-mode coercivity of the adjoint overlap modulo the Pauli term; consequence for the (W_1) G-meso window

Keys. `P` = `c88547f` (PR #600 head, read-only clone). `CC` = `n1/research/overlap_adjoint_20261205/claude_c14_20261216/`.
`LMC` = `CC/low_mode_coercivity.md`, `DW` = `CC/defect_weyl/defect_weyl.md`, `WH` = `CC/weighted_holonomy.md`, `OS` = `CC/one_scale_spectral_step.md`, `PL` = `CC/perimeter_lasso/perimeter_lasso.md`, `GD` = `CC/gaussian_domination_gauge.md`, `NT2` = `CC/defect_weyl/num_t2.py`.
[N] numerical, [C] conditional on a stated unproved input; unmarked = proved here or imported. Files in `c14/F2/`: `f2toy.py`, `num_f2.py`, `g4.py`, `guard.sh`, `runall2d.sh`, `runall4d.sh`, `runnf.sh`, outputs `r*.out`, `nf_*.out`, `g4.out`.

## 0. Imported

- (I1) `DW@P:23-32`: `V = χ sgnH` unitary, `H_0 = VS`, `S = |H|`, `X = χSχ = VSV*`, `2D = 1+V`, `L = 1 + Re H_0 = 2DSD* + ½(1−S) + ½(1−X)`, `−Δ = 2L`; `2DSD* ≤ 14D*D` (`d = 4`, `D` normal).
- (I2) `LMC@P:12`: `S² = 1 + P + R`, `P ≥ 0`, `W(x) = 30·max{‖1−Ad U_p‖: p has a vertex within graph distance 4 of x}`; `LMC@P:14`: admitted ⇒ `0 ≤ W ≤ ½`; `LMC@P:21`: `m := m_ad = W/30`, `0 ≤ ρ(x) := trΠ_t(x,x) ≤ 12`, `Σρ = k`.
- (I3) `LMC@P:83-94` (Prop C): `R = R_A + R_B`, `R_A = Σ_{i<j}½[(1−T_i)*B_ij + h.c.]`, `B_ij = [1−T_i, lap_j]`, `‖B_iju‖² ≤ ⟨u,m²u⟩`, `‖Ru‖² ≤ ⟨u,W²u⟩`, `S ≥ (1+R)^{1/2}`, `1 − (1+r)^{1/2} ≤ −r/2 + c_0r²` (`r ≥ −½`, `c_0 = 3−2√2`).
- (I4) `LMC@P:44-51, 60-67`: `G := (1−2D*D)Π_t`, `0 ≤ G ≤ Π_t` (`t ≤ 2^{−1/2}`), `TrΠ_t(−Δ)Π_t = 4Tr(D*DΠ_t) + 2Tr((1−S)G)`; first-order bound `−Δ ≤ 28D*D + (4−2√2)W` (`LMC@P:67`).
- (I5) `LMC@P:71-79` (Prop B): constant flux forces a first-order term. `LMC@P:99-108` (Prop D, `a_* = 60[(1+1/440)log β/(cβ)]^{1/2}`), `LMC@P:163-176` (`S_1` route, `ℓ_max`).
- (I6) `OS@P:140-149` (Prop 5): `S_1(t) ≤ 8ℓ²TrΠ_t(−Δ)Π_t + 2Σ_yh(y)ρ(y)`.
- (I7) `WH@P:124-135` (S-b): `Σhρ ≤ δ_2k + A_b`, `δ_2 ≤ 1520c^{−1}ℓ²u_0²`; (M) floor `288CK_mℓ⁴Vσ/β`. `WH@P:144-157`: window conditions; floor `t_b' ∝ ℓβ^{−1/2−1/1760}`.
- (I8) `DW@P:83`: `ℓ ≥ ℓ_T(t) = (7861L_g/θ²)^{1/3}(λt⁴)^{−1/3}`; `DW@P:104`: `t_× ≍ β^{−7/16}`; `DW@P:112-113`: sufficient: `S_1(t) ≤ (εδ/2)(k + Vt⁴)` at `ℓ ≍ ℓ_T(t)`, via (f2).
- (I9) `PL@P:15`: `G_3(0) = 0.2527310099`, `V_1(C) = ⟨j,Gj⟩`; `PL@P:44-49` (Lemma 1.1): path of `m` coordinate-monotone pieces ⇒ `V_1 ≤ mG_3(0)|q|`; `PL@P:100-116` ((G_0[ℓ]), Thm 2.1: tails `6e^{K_0}exp(−βr²/(6σ_G²V_1))`).
- (I10) `GD@P:93-94`: `G(0) = 0.1549333902`, single-link Lemma G ⇒ `P(|a_e| > s) ≤ 6e^{K_0}exp(−βs²/(6σ_G²G(0)))`; `GD@P:91-100`: G uniform in the boundary field false (unconditioned law only). `PB` Lemma G (quoted `PL@P:126-131`): missing.
- (I11) `NT2@P:2-94`: `tails, ltails, ok_at, logT2, t2_ok, window_l, tdef` (copied verbatim into `num_f2.py:2-94`).

Notation. `diff_i := ½(T_i − T_i*)`, `lap_i := 1 − ½(T_i + T_i*)`, `H_0 = −1 + Σ_i(lap_i + γ_i diff_i)`. `K := −Σ_{i<j}γ_iγ_j[diff_i,diff_j]` (Pauli term), `R_{B1} := Σ_{i<j}(γ_j[lap_i,diff_j] + γ_i[lap_j,diff_i])`, `R_B = R_{B1} + K`. `ω_p := ‖1 − Ad U_p‖`, `w(x) := Σ_{p∋x}ω_p` (24 plaquettes). Gauge `g`: `A_g(x)² := Σ_{b∋x}‖1 − Ad U^g_b‖²` (8 links). `η_1, η_2 ∈ (0,1)`, `ω := 1 − η_1 − η_2`.

---

## 1. Exact identity and parities (every field)

`4D*D = (1+V*)(1+V) = 2 + V + V*`, `−Δ = 2 + H_0 + H_0* = 2 + VS + SV*` ⇒
**`−Δ − 4D*D = V(S−1) + (S−1)V* = {χ, sgnH(S−1)}`.**   (1.1)
`χγ_iχ = −γ_i`, `χγ_iγ_jχ = γ_iγ_j`, `χ` commutes with `lap, diff, B_ij` ⇒
**`χR_Aχ = R_A`, `χR_{B1}χ = −R_{B1}`, `χKχ = K`** ⇒ `R + χRχ = 2(R_A + K)`.   (1.2)
[N] residuals: (1.1) `≤ 1.8·10^{−13}`, (1.2) `0` (all `r*.out`).

## 2. Operator form (admitted fields)

(I1), (I3): `1−S ≤ −R/2 + c_0R²`, `1−X = χ(1−S)χ ≤ −χRχ/2 + c_0χR²χ`; (1.2) ⇒
`−Δ = 4DSD* + (1−S) + (1−X) ≤ 28D*D − R_A − K + c_0(R² + χR²χ)`.   (2.1)
`R² ≤ W² = 900m²`, `χR²χ ≤ χW²χ = W²` ⇒ `c_0(R² + χR²χ) ≤ 1800c_0m² = 308.83m²`.
`|⟨u,R_Au⟩| ≤ Σ_{i<j}d_i‖B_iju‖`, `d_i := ‖(1−T_i)u‖`, `Σ_i d_i(Σ_{j>i}‖B_iju‖) ≤ (Σd_i²)^{1/2}(Σ_i n_iΣ_{j>i}‖B_iju‖²)^{1/2}`, `n_i = 3,2,1,0` ⇒
`|⟨u,R_Au⟩| ≤ √14·⟨u,−Δu⟩^{1/2}⟨u,m²u⟩^{1/2} ≤ η_1⟨u,−Δu⟩ + (3.5/η_1)⟨u,m²u⟩`.
**Theorem F2-op.** Admitted `U`, `η_1 ∈ (0,1)`:
**`(1−η_1)(−Δ) ≤ 28D*D − K + C_1m²`,  `C_1 = 3.5/η_1 + 1800(3−2√2)`.**   (2.2)
Compare `LMC@P:67`: `(4−2√2)W = 35.1m` (first order) → `C_1m²` (second order) plus `−K`.

## 3. Lemma PG (Pauli term, any gauge)

`K(U^g) = 𝒢K(U)𝒢*`, `−Δ`, `A²` covariant ⇒ compute in gauge `g`. `diff_i = diff_i⁰ + δ_i`, `[diff_i⁰,diff_j⁰] = 0`:
`[diff_i,diff_j] = [diff_i,δ_j] + [δ_i,diff_j] − [δ_i,δ_j]`.
`diff_i* = −diff_i`, `δ_i* = −δ_i`, `‖γ_iγ_j‖ = 1`, `‖diff_iψ‖ ≤ ‖(1−T_i)ψ‖` (`(1−T)*(1−T) = (1−T*)*(1−T*)`) ⇒ `Σ‖diff_iψ‖² ≤ ⟨−Δ⟩`.
`(δ_jψ)(x) = ½[(U_j(x)−1)ψ(x+j) + (U_j(x−j)−1)*ψ(x−j)]` ⇒ `α_j² := ‖δ_jψ‖² ≤ ½⟨ψ,A_j²ψ⟩`, `Σ_jA_j² = A_g²`.
`|⟨K⟩| ≤ 2Σ_{i≠j}d_iα_j + 2Σ_{i<j}α_iα_j ≤ 8(Σd_i²)^{1/2}(Σα_j²)^{1/2} + 3Σα_j²` ⇒
**`|⟨ψ,Kψ⟩| ≤ η⟨ψ,−Δψ⟩ + (3/2 + 8/η)⟨ψ,A_g²ψ⟩`** (used below with `2 + 8/η`).   (3.1)
[N] `λ_min(η(−Δ) + (2+8/η)A_g² ∓ K) > 0`, `η = 0.1, 0.5`, gauges given/Landau/axial, all runs.
⇒ (2.2): `ω(−Δ) ≤ 28D*D + C_1m² + (2+8/η_2)A_g²` (one global gauge) [N: `λ_min > 0`, all runs].

## 4. IMS localisation of `K`

`φ_n(u) := cos(π(u−nr)/(2r))1_{|u−nr| ≤ r}`, `Σ_nφ_n² = 1`, `Σ_n(φ_n(u)−φ_n(u+1))² ≤ π²/(4r²) =: κ`; `χ_B := Π_μφ_{n_μ}(x_μ)`, `Σ_Bχ_B² = 1`, 16 boxes `B` (side `2r`) per site.
`Σ_Bχ_B T_μχ_B − T_μ = −½T_μ∘M_μ`, `0 ≤ M_μ ≤ κ` ⇒ `Σ_B⟨χ_Bψ,−Δχ_Bψ⟩ ≤ ⟨−Δ⟩ + 4κ‖ψ‖² = ⟨−Δ⟩ + (π²/r²)‖ψ‖²`.
`[T_i^s,T_j^{s'}] = (1−Ω)T_i^sT_j^{s'}`, `‖1−Ω‖ = ω_p`; `Σ_B(χ_B(x)−χ_B(x±i±j))² ≤ 2κ` ⇒ `|Σ_B⟨χ_Bψ,Kχ_Bψ⟩ − ⟨ψ,Kψ⟩| ≤ (π²/(8r²))⟨ψ,wψ⟩`.
(3.1) in box `B` with its own gauge `g_B` (defined on `supp χ_B + 1`), `a_r(x)² := Σ_Bχ_B(x)²A_{g_B}(x)²`:
**`−⟨ψ,Kψ⟩ ≤ η_2[⟨ψ,−Δψ⟩ + (π²/r²)‖ψ‖²] + (2+8/η_2)⟨ψ,a_r²ψ⟩ + (π²/(8r²))⟨ψ,wψ⟩`.**   (4.1)

## 5. Theorem F2 (trace form)

(I4): `TrΠ(−Δ)Π = 4Tr(D*DΠ) + 2Tr((1−S)G) ≤ 4t²k + Tr((−R + 2c_0R²)G)`; `χGχ = G`, (1.2) ⇒ `Tr(R_{B1}G) = 0`; `G = Σg_i|ψ_i⟩⟨ψ_i|`, `g_i ∈ [0,1]`; §2 per `ψ_i`; (4.1) per `ψ_i`:
**Theorem F2.** Admitted `U`, every `0 < t ≤ 2^{−1/2}`, `r ≥ 1`, `η_1,η_2`, every choice of box gauges `{g_B}`:
**`ω·TrΠ_t(−Δ)Π_t ≤ (4t² + π²η_2/r²)k + C_1Σ_xm(x)²ρ(x) + (2+8/η_2)Σ_xa_r(x)²ρ(x) + (π²/(8r²))Σ_xw(x)ρ(x)`.**   (5.1)
`C_1 = 3.5/η_1 + 308.83` (`= 322.8` at `η_1 = ¼`). Gauge-invariant variant (no box gauges, §7): `ω·TrΠ(−Δ)Π ≤ 4t²k + ¼Σwρ + (C_1 + 9/η_2)Σm²ρ`.
Sharpness [N] (`r2_flux1.out`, `b = 0.0245`, index `−1`): zero mode `⟨−Δ⟩ − 4⟨D*D⟩ = 0.0245`, `−⟨K⟩ = 0.0242`; Landau `⟨A²⟩_ρ = 0.18`. Coherent flux `b` on a box: `A_g ≳ br` in every gauge ⇒ `min_r[π²η_2/r² + (8/η_2)b²r²] ≍ b`: (5.1) is first order exactly for coherent flux, as `LMC@P:71-79` requires.
[N] admitted 4D (`r4_noise003.out`, `W = 0.32`, `t = 0.4`, `k = 8`): `⟨−Δ⟩ − 4⟨D*D⟩ = 5.0·10^{−6}`, `−⟨K⟩ = 5.0·10^{−7}`, `⟨m²⟩_ρ = 1.1·10^{−4}`, `⟨A²⟩_ρ`: Landau `1.9·10^{−5}`, axial `2.0·10^{−4}`, given gauge `16.4`.

## 6. Count form (lattice CLR via Birman–Schwinger)

`[diff_i,diff_j] = ¼Σ_{s,s'}ss'(1−Ω_{ss'})[1 + (T_i^sT_j^{s'} − 1)]` ⇒ `K = F_P + K_E`, `‖F_P(x)‖ ≤ ¼w(x)`, `|⟨K_E⟩| ≤ ‖mψ‖·3Σ_id_i ≤ 6⟨−Δ⟩^{1/2}⟨m²⟩^{1/2}` (`ω_p ≤ m(x)` for `p ∋ x`) ⇒ `−K ≤ ¼w + η_2(−Δ) + (9/η_2)m²`.
(2.2) ⇒ `ω(−Δ) ≤ 28D*D + 𝒱`, `𝒱 := ¼w + (C_1 + 9/η_2)m²`; min–max ⇒ `k(t) ≤ N(ω(−Δ) − 𝒱 ≤ 28t²)`.
`X = ½ω(−Δ) − 56t²`, `Y = ½ω(−Δ) + 28t² − 𝒱`, `N(X+Y ≤ 0) ≤ N(X ≤ 0) + N(Y ≤ 0)`; BS + Hilbert–Schmidt; diamagnetic `‖(−Δ_U+μ²)^{−1}(x,y)‖ ≤ G_μ(x−y)`; Schur:
**`k(t) ≤ N_{−Δ_U}(112t²/ω) + 48ω^{−2}g_4(56t²/ω)Σ_x𝒱(x)²`,  `g_4(μ²) := Σ_zG_μ(z)² = (ln(1/μ²) + 3.79201)/(16π²) + o(1)`** [N `g4.out`, `μ² ≤ 10^{−6}`, 5 digits].
Verdict: `E_0Σ𝒱² ≥ (1/16)E_0Σw² ≍ V/β` ⇒ extensive term `≍ V log β/β` vs required `εVt⁴ ≤ εV/β²` at `t ≤ β^{−1/2}`: useless for the window.

## 7. Consequence for (W_1), (G-meso)

Requirement (I8): `S_1(t) ≤ (εδ/2)(k + Vt⁴)` in mean, `ℓ = 3^j` in the Z-window (I11), (T2) at `θ`.
(I6), (I7), (5.1), layer cake `Σfρ ≤ ȳ_fk + 12Σ_xf1_{f>ȳ_f}`:
`S_1 ≤ [8ℓ²(4t² + P + C_1ȳ_m)/ω + 2δ_2]k + (8ℓ²/ω)·12Σ_x[C_1m²1_{m²>ȳ_m} + (2+8/η_2)a_r²1_{a_r²>ȳ_a} + (π²/8r²)w1_{w>ȳ_w}] + 2A_b`,
`P := π²η_2/r² + (2+8/η_2)ȳ_a + π²ȳ_w/(8r²)`.
Budget (sufficient): `32ℓ²t²/ω`, `8ℓ²P/ω`, `8ℓ²C_1ȳ_m/ω`, `2δ_2` each `≤ εδ/8`; each mean tail `≤ (εδ/8)Vt⁴`; `2A_b ≤ (εδ/8)Vt⁴`.
⇒ `ℓ ≤ ℓ_{S1} := min(ℓ_P, ℓ_m, ℓ_h)`, `ℓt ≤ (εδω/256)^{1/2}`, `ℓ_P = (εδω/(64P))^{1/2}`, `ℓ_m = (εδω/(64C_1ȳ_m))^{1/2}`, `ℓ_h = (εδ/24320)^{1/2}u_0^{−1}`.
Tails (Gaussian parts, `σ_G = 1`, `K_0 = 0`, `λ = β + 2κ_w`; `κ_K` shifts, `β^{−p}` remainders omitted; per site, `ȳ = c·L/λ` with `L` the fixed point of `(8ℓ²/ω)·12·E[f1_{f>ȳ}] = (εδ/8)t⁴`):
- `m²`: `m² ≤ 4max_{p∈N(x)}|A_p|²`, `#N(x) ≤ 24·9⁴`, `V_1(∂p) = 0.5` ⇒ `P(m² > ȳ) ≤ 6·24·9⁴e^{−λȳ/12}`, `ȳ_m = 12L_m/λ`.
- `w`: `ω_p ≤ 2|A_p|`, 24 plaquettes ⇒ `P(w > ȳ) ≤ 144e^{−λȳ²/6912}`, `ȳ_w = 48(3L_w/λ)^{1/2}`.
- `a_r²`: `A² ≤ 4Σ_{8 links}|a_e|²`, 16 boxes ⇒ `P(a_r² > ȳ) ≤ 768e^{−λȳ/(192v)}`, `ȳ_a = 192vL_a/λ`, `v` = per-link variance proxy:
  - R2 (axial gauge in each box; closed ladder loops, 8 monotone pieces, length `≤ 12r+2`; (I9) Lemma 1.1, (G_0)-type tails [C]): `v = 8G_3(0)(12r+2)`, `r` optimised.
  - R3 (single-link box Lemma G, Landau-type, unconditioned `μ_0` (I10) [C]): `v = G(0) = 0.1549`, `r = 2H+1`.
- R1 (first order, `LMC@P:170`): `ℓ_{S1} = [(εδ/4)/(16(4−2√2)a_*)]^{1/2}`, `c = 1`.
R2 closed form: `P(r) ≈ π²η_2/r² + c_ar`, `c_a = (2+8/η_2)·18432G_3(0)L_a/λ` ⇒ `P_* = 3(π²η_2)^{1/3}(c_a/2)^{2/3} = 7478(L_a/λ)^{2/3}` (`η_2 = ¼`) ⇒ **`ℓ_P = 7.2·10^{−4}(εδω/0.25)^{1/2}(λ/L_a)^{1/3}`**; `ℓ_T(β^{−1/2})/ℓ_P = (7861L_g/θ²)^{1/3}(64·7478/(εδω))^{1/2}L_a^{1/3}` ⇒
**`t_×^{R2} ≍ (7861L_gL_a/θ²)^{1/4}(4.8·10⁵/(εδω))^{3/8}β^{−1/2}`.**
[N] (`nf_tab*.out`, `εδ = 0.5`, `η_1 = η_2 = ¼`; `ℓ_T(β^{−1/2})` = smallest `3^j` with (T2), `θ = 30`):

| `log β` | `ℓ_{S1}` R1 | `ℓ_{S1}` R2 | `ℓ_{S1}` R3 | `ℓ_T(β^{−1/2})` |
|---|---|---|---|---|
| 40 | 92.3 | 92.3 | 4.74e4 | 3^14 = 4.8e6 |
| 60 | 1.24e4 | 6.70e4 | 9.57e8 | 3^20 = 3.5e9 |
| 80 | 1.71e6 | 4.99e7 | 1.96e13 | 3^27 = 7.6e12 |
| 150 | 5.82e13 | 5.50e17 | 2.55e28 | 3^48 = 8.0e22 |
| 400 | 6.33e40 | 6.17e53 | 3.36e82 | 3^124 = 1.9e59 |

R3 binding term `ℓ_m` (`C_1m²`), `ℓ_{S1} ≍ (β/log β)^{1/2}`. Optimising `(η_1,η_2)` on a `10×10` grid (`nf_opt*.out`): R2 `×1.2–1.6`, R3 `×1.2`.
`t_×·β^{1/2}` := `min_{ℓ=3^j} max(t_def(ℓ), t_{S1}(ℓ))·β^{1/2}` (`θ = 30`, `εδ = 0.5`; Z-window not imposed; `nf_tx*.out`):

| `log β` | 40 | 60 | 80 | 100 | 150 | 200 | 300 | 400 |
|---|---|---|---|---|---|---|---|---|
| R1 | 3434 | 2.06e4 | 5.29e4 | 3.06e5 | 1.05e7 | 1.53e8 | 1.63e11 | 7.40e13 |
| R2 | 3434 | 3926 | 4407 | 4892 | 6168 | 7590 | 1.11e4 | 1.57e4 |
| R3 | 53.6 | 5.13 | 0.484 | 0.0452 | 7.8e-5 | 3.0e-7 | 8.2e-13 | 5.0e-18 |

R2 with `(η_1,η_2) = (0.02, 0.2)`: identical for `log β ∈ [40, 400]`, `2276` at `log β = 38.4` (`nf_tx2o.out`).
Full check (Z-window `window_l` + (T2) + `ℓ ≤ ℓ_{S1}` + `ℓt ≤ (εδω/256)^{1/2}`, `t = 0.999β^{−1/2}`; `nf_f*.out`):
- R1, R2 (`εδ = 0.5, θ = 30` and `εδ = 0.05, θ = 10`): no window below `β^{−1/2}` for `log β ∈ [38, 400]`.
- R3 [C]: first `log β = 69.50` (`εδ = 0.5`, `θ = 30`): `ℓ = 3^23`, window `[0.917, 1)·β^{−1/2}`; `log β = 83.00` (`εδ = 0.05`, `θ = 10`): `ℓ = 3^28`, `[0.778, 1)·β^{−1/2}`. Lower end set by `t_def` ((T2)); `ℓ/β^{1/3} = 8.2` resp. `22.1`.
Exact obstruction.
- (5.1) is second order in `m` and in the box potentials `a_r`; the residual first-order content is the Pauli term, controlled only through a gauge. With gauge-invariant closed-loop tails only (R2, same input class as (T2)): `A_g² ∝ rL/λ` (ladder perimeter) against IMS cost `r^{−2}` ⇒ `P_* ≍ (L/λ)^{2/3}` ⇒ `ℓ_P ≍ β^{1/3}` with constant `7.2·10^{−4}` against `ℓ_T(β^{−1/2}) ≈ (7861L_g/θ²)^{1/3}β^{1/3}`: same exponent, ratio `≈ 1.5·10^5` at `log β = 80`; `t_×^{R2}/β^{−1/2} ∈ [2.3·10³, 1.6·10^4]` on `log β ∈ [38,400]`, growing as `(L_gL_a)^{1/4}`. `DW@P:113` claim (window below `β^{−1/2}` at `ℓ ≍ β^{1/3}` via (f2)): false at these constants for R2.
- Opens [C] iff a box gauge with `O(1/λ)` single-link variance uniform in box size `≍ β^{1/2}` exists in mean (R3; `PB` Lemma G at single links, `GD@P:91-100` restricts it to the unconditioned law), and `2A_b ≤ (εδ/8)Vt⁴` without the (M) floor: with (I7)(M) `t_b' < β^{−1/2}` needs `ℓ ≲ β^{1/1760}(log β)^{1/2}` for every route. `A_b` under (G_0^+[ℓ]) (PL Thm 2.1(b), floor-free) not computed here.

## 8. Numerics (`f2toy.py`: U(1) charge 1, `d = 2, 4`, antiperiodic seam, random gauge transform on the given field; Landau gauge by checkerboard relaxation from axial, 3000 sweeps)

| run | field | `W` | `λ_min(1+R)` | (2.1) `λ_min` | F2-op `λ_min` (Landau/axial) | `t`, `k` | off `= ⟨−Δ⟩−4⟨D*D⟩` | `−⟨K⟩` | `−⟨R_A⟩` | `⟨A²⟩_ρ` Landau/axial |
|---|---|---|---|---|---|---|---|---|---|---|
| r2_sm16 | smooth 0.02, L16 | 0.097 | 0.958 | 0.056 | 0.14/0.34 | 0.1, 2 | 6.7e-4 | 6.6e-4 | 1.5e-5 | 2.1e-3/0.040 |
| r2_noise01 | noise 0.01, L16 | 0.149 | 0.966 | 0.077 | 0.10/0.12 | 0.1, 4 | 3.7e-5 | 1.2e-5 | 3.1e-5 | 6.5e-5/7.2e-4 |
| r2_flux1 | flux 1, L16 | 0.123 | 0.927 | 2.8e-4 | 0.52/0.86 | 0.1, 1 | 0.0245 | 0.0242 | 3.0e-4 | 0.18/0.48 |
| r4_noise003 | noise 0.003, L4 | 0.318 | 0.976 | 3.51 | 3.84/3.85 | 0.4, 8 | 5.0e-6 | 5.0e-7 | 1.2e-5 | 1.9e-5/2.0e-4 |
| r4_noise02 | noise 0.02, L4 | 2.12 (not adm.) | 0.841 | 3.51 | 5.43/5.65 | — | — | — | — | 8.4e-4/8.7e-3 |
| r4_flux1 | flux 1, L4 | 11.7 (not adm.) | −0.941 | 0.238 | 65.4/70.4 | 0.1, 1 | 0.749 | 0.639 | 0.138 | 1.91/4.15 |

`d = 2` constants: `28 → 12`, `W = 5m`. Further runs: `r2_sm8`, `r2_sm24` (Landau `⟨A²⟩ = 1.6e-3, 8.2e-4`; axial `6.5e-3, 0.0216`), `r2_flux2` (off `0.0488`, `−⟨K⟩ = 0.0479`), `r2_lump` (`W = 1.97`, off `0.125`), `r2_noise05`, `r4_smooth005` (off `−1.3e-5`). Every run: (1.1), (1.2), (3.1), F2-op `λ_min > 0`.

## 9. Runs (guard: 900 MB RSS / 115 s, one thread, `python3 -I -B`, one process at a time)

| command | output | wall | peak RSS |
|---|---|---|---|
| `bash runall2d.sh` (8 runs, `f2toy.py 2 L model amp seed`) | `r2_*.out` | ≤ 6 s each | ≤ 497 MB (L = 24) |
| `bash runall4d.sh` (4 runs, `f2toy.py 4 4 model amp 5`) | `r4_*.out` | ≤ 5 s each | ≤ 355 MB |
| `./guard.sh g4 g4.py` | `g4.out` | 0 s | 57 MB |
| `bash runnf.sh` (`num_f2.py table 1..3`, `opt 2/3 0.5`, `tx 1..3 0.5 30 [0.02 0.2]`, `first r εδ θ lo hi step`) | `nf_*.out` | ≤ 3 s each | ≤ 30 MB |
