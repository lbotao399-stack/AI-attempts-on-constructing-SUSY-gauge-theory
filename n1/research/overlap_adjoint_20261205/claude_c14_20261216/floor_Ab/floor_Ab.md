Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 81f7bf0. Distinct (non-Anthropic) analytic review requested.

# The (M) floor of `A_b` in the (W_1) G-meso chain: origin, sharpest unconditional form, floor-free conditional form, window

Keys. `P` = `81f7bf0b90f7981a5d81cdb0f2e85f409a088eec` (PR #600 head, read-only clone). `OA` = `n1/research/overlap_adjoint_20261205/`, `CC` = `OA/claude_c14_20261216/`.
`SO` = `CC/second_order/second_order.md`, `WH` = `CC/weighted_holonomy.md`, `OS` = `CC/one_scale_spectral_step.md`, `LMC` = `CC/low_mode_coercivity.md`, `W1` = `CC/w1_vacuum/w1_vacuum.md`, `BG` = `CC/box_gauge/box_gauge.md`, `PL` = `CC/perimeter_lasso/perimeter_lasso.md`, `G0T` = `CC/g0_transfer/g0_transfer.md`, `CE` = `CC/coarse_excision/coarse_excision.md`, `PZ` = `CC/peierls_zeta1/peierls_zeta1.md`, `RM` = `OA/overlap_rectangle_moments_dec13.md`, `CL` = `OA/overlap_coefficient_laws_dec13.md` (all `@P`).
[N] numerical, [C] conditional on a stated unproved input, [H] heuristic, [D] derived here; unmarked = proved here or imported. Files `c14/AB/`: `ab.py` (lines 2–174 = `CC/box_gauge/num_bg.py@P:1-173` verbatim, new code after), `guard_v2.sh`, outputs `hc.out`, `win.out`, `unc.out`, `*.err`.

## 0. Imported

- (I1) `OS@P:142-149`: `L_{xy} = γ_{xy}^{−1}∘(x r y)`, `h(y) := ℓ^{−4}Σ_{x∈B}‖1 − hol(L_{xy})‖²_op` (adjoint, `f: B → ℂ^{12}`), `S_1(t) ≤ 2dℓ²TrΠ_t(−Δ_U)Π_t + 2Σ_yh(y)trΠ_t(y,y)`.
- (I2) `WH@P:62-68`: `P(L_{xy}) = P(c_y)^{−1}Ω_y^{−1}Ω_xΘ_{xy}^{−1}P(c_y)`, `h(y) ≤ 12[ℓ^{−4}Σ_xθ_{xy} + ℓ^{−4}Σ_xo_x + o_y]`. `WH@P:45-58`: `Ω_x` = product of `≤ 6(j−1)` rectangle lassos, sides `δ^{(s)}_μ ∈ {3^s, 2·3^s}` × `X^{(>s)}_ν ≤ ℓ − 3^{s+1}`; `Θ_{xy}`: `≤ 6` lassos, sides `|x_μ−y_μ|` × `y_ν`. `WH@P:40`: `‖1 − P(w_0)P(w_m)^{−1}‖ ≤ Σ_ic_{R_i}`. `WH@P:76`: `K_m ≤ 420`.
- (I3) `WH@P:94-104` (P1)–(P3); `WH@P:122`: `a_σ`, `e^{−ca_σ} = σ`; `WH@P:126-133` Theorem (S-b), (M): `E_0Σ_yhρ ≤ δ_2E_0k + 288CK_mℓ⁴Vσ/β + 6912(G_Θ+n_ΩG_Ω)Ve^{−Vσ}`; `WH@P:147-154`: `2A_b ≤ (εδ/4)Vt⁴` ⇒ `t ≥ t_b' = (2304CK_m/(εδ))^{1/4}ℓβ^{−1/2−1/1760}`.
- (I4) `RM@P:24-41` (1): `σ = β^{−1−1/440}`, `s = β^{−221/220}`, event of failure `≤ e^{−Vσ}`, `⟨|1−U_{d×l}|²1_{X≥a}⟩ ≤ C[(dl/β)e^{−ca} + (dl)²σ/β]`. `RM@P:52-59`: pure gauge log moment `Λ_g(F_{dl,a}) := log E_ge^{F_{dl,a}} ≤ CN³(1+log β) + CVe^{−ca}/(dl)`, `F_{dl,a} := (c_0/dl)Σ_xX_{d,l}(x)1_{X_{d,l}(x)≥a}`. `RM@P:66-70`: "None uses σ"; allowance `8Vσ`, Markov, union ⇒ pure failure `≤ e^{−7Vσ}`. `RM@P:72-81`: transfer to the sea/coefficient laws at cost `e^{CVs}` after the square root; `s/σ → 0`.
- (I5) `CL@P:18`: `s = β^{−221/220}`. `CL@P:84-91` (3): `E_g[(Z_gp(m1)/Z_m)²] ≤ e^{CVs}`, `0 ≤ m ≤ 1`. `CL@P:129-138`: `P_m(E^c) ≤ (E_gρ_m²)^{1/2}P_g(E^c)^{1/2}`, includes `m = 0` (density `p_0/Z_0` against `μ_β`).
- (I6) `SO@P:17` (I7), `SO@P:86-88`: `S_1 ≤ [… + 2δ_2]k + … + 2A_b`; budget `2δ_2 ≤ εδ/8`, `2A_b ≤ (εδ/8)Vt⁴`. `SO@P:124`: open item. `BG@P:145`: same open item.
- (I7) `PL@P:44-49` (Lemma 1.1): `m` coordinate-monotone pieces ⇒ `⟨j_q,Gj_q⟩ ≤ mG_3(0)|q|`; rectangles `V_1(d×l) < 2G_3(0)(d+l)`. `PL@P:101-106`: (G_0[ℓ]), (GI[ℓ]). `PL@P:108-114` Theorem 2.1 ((b): `‖1−g‖ ≤ |A| + 2κ_KnL_n` on `𝒢`, `P(𝒢^c) ≤ 12e^{K_0}nβ^{−p}`, `E_0e^{2Z} ≤ 2^{3/2}e^{K_0}`).
- (I8) `BG@P:82-86`: (GI^H[K]) `E_0exp(λ‖1−W(ℓ)‖²/(τ²V_1(ℓ))) ≤ 2`; Gaussian model `τ² = 5.4067` (every loop); from `(G_0)`-type tails `τ² = 4σ_G²(3/2 + K_0/log 2)` (`= 6`). `BG@P:93` (Orlicz norm argument). `BG@P:119-133` window table, `num_bg.py@P:142-173`. `CE@P:119-120`: (G_0^+[ℓ]) = (G_0[ℓ]) with `𝒮_b` enlarged by dyadic subpaths of the coarse plaquette loops `∂p̄`.
- (I9) `G0T@P:30-46` (Prop 1.1, Cor 1.2: local Hölder transfer, floor-free under (H1), (H2)). `G0T@P:90-91` [H]: `log R_p^p = ¼p(p−1)trX² + …`, `trX² ≍ M/β²`.
- (I10) `LMC@P:167-171`: `A_def = Kℓ⁴Vσ/(εβ)`, `t_lo ∝ ℓβ^{−1/2−1/1760}`. `W1@P:73`: origin "additive `Vσ/β`". `PZ@P:31` (1.1) `ε̂ = exp[−βΔ_η + C√(βMη) + CM]`, `PZ@P:38-39` (entropy `(c^{−1}β^{3/2})^M`).

Notation. `G_3(0) = 0.2527310099`, `λ = β + 2κ_w`, `ρ(y) = trΠ_t(y,y) ∈ [0,12]`, `Σρ = k`, `ℓ = 3^j`. For `X ≥ 0`: `‖X‖_{ψ_1} := inf{u: Ee^{X/u} ≤ 2}`, `‖X‖_{ψ_2} := ‖X²‖_{ψ_1}^{1/2}`.

---

## 1. `A_b`: definition and entry

`A_b` := additive term of (S-b) (I3):
`Σ_yh(y)ρ(y) ≤ δ_2k + A_b`,  (M): `A_b = 288CK_mℓ⁴Vσ/β (+ 6912(G_Θ+n_ΩG_Ω)Ve^{−Vσ})`.
Loops: `L_{xy}`, `x,y ∈ B` (I1); after (I2): rectangles `R_{s,μν}(x)` (`Ω_x`, `≤ 6(j−1)`), `R^Θ_{μν}(x,y)` (`Θ_{xy}`, `≤ 6`), all sides `≤ ℓ−1`.
Entry: `S_1 ⊃ 2Σhρ` (I1) ⇒ `S_1 ⊃ 2δ_2k + 2A_b` (I6) ⇒ (W_1) chain needs `2A_b ≤ (εδ/8)Vt⁴`. Not in the coercivity term `TrΠ(−Δ)Π` (that is (5.1) of `SO`).
Exponent: `576CK_mℓ⁴σ/β ≤ (εδ/8)t⁴` ⇔ `t ≥ (4608CK_m/(εδ))^{1/4}ℓβ^{−1/4}σ^{1/4} = (4608CK_m/(εδ))^{1/4}ℓβ^{−1/2−1/1760}` (`σ^{1/4} = β^{−1/4−1/1760}`).

## 2. Origin of the floor

(I4): `P_g(F_{dl,a} > Λ_g + 8Vσ) ≤ e^{−8Vσ}` (Markov), union `≤ e^{−7Vσ}`; on the complement
`Σ_xX1_{X≥a} ≤ (dl/c_0)[CN³(1+log β) + CVe^{−ca}/(dl) + 8Vσ]` ⇒ `⟨|1−U|²1_{X≥a}⟩ = (dl/β)⟨X1⟩ ≤ C[(dl/β)e^{−ca} + (dl)²σ/β]`.
Transfer (I5): `P_0(E_RM^c) ≤ (E_gρ_0²)^{1/2}P_g(E_RM^c)^{1/2} ≤ e^{CVs/2 − 7Vσ/2} ≤ e^{−Vσ}` ⇐ `s/σ → 0`.
⇒ floor = Markov allowance; allowance must exceed the extensive change-of-measure cost `log E_gρ_0² ≤ CVs`; `σ = β^{−1−1/440} = (s·β^{−1})^{1/2}` is one admissible choice of `s ≪ σ`.
Pure law: `Λ_g` has no floor (`e^{−ca}` and `N³` only, "None uses σ", `RM@P:66`). Floor source = fermion weight `p_0` (density `ρ_0 = Z_gp_0/Z_0`), not large fields.
Large fields / Peierls (`PZ@P:31,38-39`): suppress index-changing fillings by `e^{−βΔ_η}` against entropy `(c^{−1}β^{3/2})^M`; they bound neither `log E_gρ_0²` nor `Λ_g`. An `e^{−cβ}` floor would be harmless (`Ve^{−cβ}ℓ⁴ ≤ (εδ/8)Vβ^{−2}` iff `cβ ≥ 2log β + 4log ℓ + O(1)`), but no such floor is available for this term: the floor is `V`-extensive change of measure, size `≥ H(P_0|P_g)`.

## 3. Unconditional: sharpest mean form

### Lemma 3.1 (mean transfer) [D]
`F ≥ 0` measurable, `ρ_0 = dP_0/dP_g`:
`E_0e^{F/2} = E_g[ρ_0e^{F/2}] ≤ (E_gρ_0²)^{1/2}(E_ge^F)^{1/2}` ⇒ (Jensen) **`E_0F ≤ Λ_g(F) + log E_gρ_0² ≤ Λ_g(F) + CVs`**.
`F = F_{dl,a}` (I4):
`E_0Σ_xX1_{X≥a} ≤ (dl/c_0)[CN³(1+log β) + CVe^{−ca}/(dl) + CVs]` ⇒
**`⟨E_0|1−U_{d×l}|²1_{X≥a}⟩ ≤ C'[(dl/β)e^{−ca} + (dl)²s/β] + C'(dl)²(1+log β)/(Nβ)`**,  `C' = C/c_0`.   (1_M)
= (1) with `σ → s`, no event, no `e^{−Vσ}` term; last term `→ 0` (`N → ∞`).

### Theorem 3.2 ((S-b) in mean, `σ → s`) [D]
(P3) of `WH@P:103` with (1_M) (translation invariance unchanged), `a := a_s = (1+1/220)log β/c` (`e^{−ca_s} = s`), proof of `WH@P:134` verbatim:
**`E_0Σ_yh(y)ρ(y) ≤ δ_2^sE_0k + 288C'K_mℓ⁴Vs/β`**,  `δ_2^s = 12(1+1/220)c^{−1}(G_Θ+2G_Ω)log β/β ≤ 1520c^{−1}ℓ²u_0²`.
Same substitution in `A_def` (`LMC@P:167-171`, single plaquettes) [D].
Budget `2A_b ≤ (εδ/8)Vt⁴`:
**`t ≥ t_b^s := (4608C'K_m/(εδ))^{1/4}ℓβ^{−1/2−1/880}`**;  `t_b^s < β^{−1/2}` ⇔ **`ℓ < (εδ/(4608C'K_m))^{1/4}β^{1/880}`**.
`1/1760 → 1/880`: the `1/1760` exponent is the choice `σ = (sβ^{−1})^{1/2}`; within (I4)+(I5) the sharpest floor is `s`.
[N] (`unc.out`, `C' = 1`, `K_m = 420`, `εδ = 0.5`): `(εδ/(4608C'K_m))^{1/4} = 0.0225`; `ℓ = 3` (`K_m = 53`) admissible below `β^{−1/2}` only for `log β > 3849` (`s`), `> 7697` (`σ`). Window needs `ℓ ≥ ℓ_T(β^{−1/2})`: `3^23 = 8.18β^{1/3}` (`log β = 69.5`), `3^26 = 9.31β^{1/3}` (79), `3^30 = 17.7β^{1/3}` (90.25) (`θ = 30`). `0.0225β^{1/880} < 8β^{1/3}` for all `β ≥ 1` ⇒ **no window on the unconditional route, any `β`**.

### 3.3 Floor intrinsic to the route
Route = (pure exponential moment of `F_{dl,a}` at multiplier `c_0/(dl)`) + (change of measure `log E_gρ_0²` or `H(P_0|P_g)`).
Per rectangle: floor `(dl/c_0)·H/V` in `⟨X1⟩` ⇒ `(dl)²H/(c_0Vβ)` in `⟨|1−U|²1⟩`.
Any lasso decomposition, weights `w_i`: `(Σw_i)(Σ_iA_i²H/(c_0Vβw_i)) ≥ (Σ_iA_i)²H/(c_0Vβ)` (Cauchy–Schwarz); `Σ_{i∈Ω_x}A_i ≍ ℓ²` ⇒ floor `≳ ℓ⁴H/(c_0Vβ)` per site.
[H] (`G0T@P:90-91` with `B` = whole lattice, `p = 2`): `log E_gρ_0² ≈ ½trX² ≍ c_HV/β²` (one loop) ⇒ `2A_b ≤ (εδ/8)Vβ^{−2}` ⇔ `ℓ ≲ (εδβ/(9216C'K_mc_H))^{1/4}` (`7.2·10⁶` at `log β = 79`, `c_H = 1`) vs `ℓ_T ≍ 9β^{1/3}` (`2.5·10^{12}`): exponent `1/4 < 1/3` ⇒ even the one-loop relative entropy closes no window.
⇒ Exact unconditional obstruction: extensive change of measure `P_g → P_0` against a sitewise additive budget `Vt⁴ ≤ Vβ^{−2}`; removal requires a local transfer (`G0T@P:30-46`, (H1) open) or a direct `μ_0` hypothesis (§4).

## 4. Conditional: floor-free `A_b`

### Hypotheses (gauge-invariant minimal form, class of (GI^H) (I8))
(GI_3^h[ℓ]) [C]: for all `x,y ∈ B`: `E_0exp(λ‖1−W(L_{xy})‖²/(τ²V_1(L_{xy}))) ≤ 2` (`W` fundamental).
(GI_2^□[ℓ]) [C]: for all rectangles `R` of (I2): `E_0exp(λc_R²/(τ²V_1(R))) ≤ 2`.
Gaussian model: both true, `τ² = 5.4067` (`BG@P:85`, any closed loop). (G_0^+[ℓ]) as defined (`CE@P:119-120`) contains neither family (`C_y`-subpaths, `∂p̄`-subpaths only): literal `A_b` under (G_0^+[ℓ]) not defined; enlargement of `𝒮_b` needed.

### Lemma 4.1 (geometry) [D]
`L_{xy}`: `π_y^{−1}` (coordinates nonincreasing), `π_x` (nondecreasing, all `δ^{(s)} ≥ 0`), `γ_{xy}^{−1}` (one run per axis) ⇒ `m = 3` monotone pieces;
`|L_{xy}| = |x|_1 + |y|_1 + |x−y|_1 = Σ_ν2max(x_ν,y_ν) ≤ 8(ℓ−1)` ⇒ (I7) **`V_1(L_{xy}) ≤ 24G_3(0)(ℓ−1)`**.
`R ∈ Ω_x`: `V_1 < 2G_3(0)(2·3^s + ℓ − 3^{s+1}) < 2G_3(0)ℓ`; `R ∈ Θ_{xy}`: `V_1 < 4G_3(0)(ℓ−1)`.

### Lemma 4.2 (Orlicz) 
`‖·‖_{ψ_1}`, `‖·‖_{ψ_2}` norms (Luxemburg), monotone; `E_0e^{h/b} ≤ 2` ⇒ `P(h > y) ≤ 2e^{−y/b}`, **`E[h1_{h>y}] = yP(h>y) + ∫_y^∞P(h>u)du ≤ 2(y+b)e^{−y/b}`**.

### Theorem 4.3 (direct route) [C: (GI_3^h[ℓ])]
`h(y) ≤ 4ℓ^{−4}Σ_x‖1−W(L_{xy})‖²` (`‖1−AdW‖ ≤ 2‖1−W‖`, `LMC@P:14`);
`b_D := 96τ²G_3(0)(ℓ−1)/λ = 24.26τ²(ℓ−1)/λ`:
`E_0e^{h(y)/b_D} ≤ ℓ^{−4}Σ_xE_0exp(λ‖1−W‖²/(τ²·24G_3(0)(ℓ−1))) ≤ ℓ^{−4}Σ_x2^{V_1(L_{xy})/(24G_3(0)(ℓ−1))} ≤ 2` (convexity of `exp`; Jensen, power `≤ 1`; Lemma 4.1).
Layer cake `hρ ≤ ȳρ + 12h1_{h>ȳ}`, Lemma 4.2, `ȳ = b_DL`:
**`E_0Σ_yh(y)ρ(y) ≤ b_DL·E_0k + 24V b_D(L+1)e^{−L}`**, every `L > 0`, every `t`; no floor.

### Theorem 4.4 (rectangle route) [C: (GI_2^□[ℓ])]
`‖θ_{xy}^{1/2}‖_{ψ_2} ≤ Σ_{i≤6}‖c_{R_i}‖_{ψ_2} ≤ 6τ(4G_3(0)(ℓ−1)/λ)^{1/2}`, `‖o_x^{1/2}‖_{ψ_2} ≤ 6(j−1)τ(2G_3(0)ℓ/λ)^{1/2}` (I2, Lemma 4.1);
`h ≤ 12[avgθ + avg o + o_y]`, triangle inequality in `ψ_1`:
**`‖h(y)‖_{ψ_1} ≤ b_R := 1728τ²G_3(0)[(ℓ−1) + (j−1)²ℓ]/λ`**; same conclusion with `b_D → b_R`. Loss `(j−1)²` = rectangle splitting (cf. `PL@P:83`).

### Corollary 4.5 (budget)
`2Σhρ` in `S_1`: `2b·L·k + 48Vb(L+1)e^{−L}`. Sufficient (`SO@P:88`):
`2bL ≤ εδ/8`,  `L = log(384b(L+1)/(εδt⁴))` (fixed point).
At `t = β^{−1/2}`: `L ≈ 2log β + log ℓ + O(1)`; `ℓ_h^D ≍ εδλ/(388τ²L)`.
Compare (M): `δ_2 ≍ 1520c^{−1}ℓ²u_0²` (area, unknown `c`) + floor `ℓ⁴Vσ/β` → `2b_DL ≍ ℓ log β/λ` (perimeter, explicit) + no floor.

### (G_0)-form [D]
(G_0^h[ℓ]) := (G_0[ℓ]) (I7) on `B` with `𝒮` = `{u1_q: q` dyadic subpath of a monotone piece of `L_{xy}`, `x,y ∈ B}`. `PL` Thm 2.1(b) proof with `C_y → L_{xy}`, `n = 8ℓ`: `τ² = 4σ_G²(3/2+K_0/log 2)` (`BG@P:86`), `β` in place of `λ`; extra `k`-coefficient `64κ_K²n²L_n²`, extra additive `36864e^{K_0}ℓVβ^{−p}`.
`log β = 79`, `ℓ = 3^26`, `εδ = 0.5`, `t = β^{−1/2}`, `K_0 = 0`: `p = log(5.9·10⁵ℓ/(εδt⁴))/log β = 2.54`, `κ_K = 1217/β`, `4κ_KnL_n² = 1.0·10^{−14} ≤ 1`, `64κ_K²n²L_n² = 2·10^{−31}`: negligible.

### [N] values (`hc.out`, `τ² = 6`, `λ = β + 236193.3`)

| `log β` | `ℓ` | `εδ` | `b_D` | `b_R` | `L` (`t = β^{−1/2}`, D / R) | `2bL/(εδ/8)` D / R |
|---|---|---|---|---|---|---|
| 69.50 | 3^23 | 0.5 | 9.0e-18 | 7.8e-14 | 111.1 / 120.3 | 3.2e-14 / 3.0e-10 |
| 79.00 | 3^26 | 0.5 | 1.8e-20 | 2.0e-16 | 124.0 / 133.4 | 7.2e-17 / 8.7e-13 |
| 83.00 | 3^28 | 0.05 | 3.0e-21 | 3.9e-17 | 132.6 / 142.1 | 1.3e-16 / 1.8e-12 |
| 90.25 | 3^30 | 0.05 | 1.9e-23 | 2.9e-19 | 142.1 / 151.8 | 8.7e-19 / 1.4e-14 |

`t = 10^{−3}β^{−1/2}`: `L` `+27.8`, ratios `×1.2`. Largest admissible `3^j` (`εδ = 0.5`, `t = β^{−1/2}`): `log β = 79`: `3^59` (D), `3^49` (R) vs old `ℓ_h` (`c = 1`) `7.3·10^{13}`, `2H+1 = 2.3·10^{15}`, window `3^26`.
⇒ Under (GI_3^h) or (GI_2^□): `2A_b ≤ (εδ/8)Vt⁴` holds for every `t` in the window and below (`t = 10^{−3}β^{−1/2}` checked), every `ℓ = 3^{23..30}`, `log β ∈ [69.5, 90.25]`, with `k`-coefficient `≤ 3·10^{−10}·εδ/8`.

## 5. Window with the corrected `A_b` (`win.out`)

`num_bg.py` (`first_g`) with `ℓ_h` (`δ_2` of (M), `c = 1`) replaced by Corollary 4.5 (D or R), `A_b` tail included; other constraints unchanged (`Z`-window, (T2), `ℓ_P`, `ℓ_m`, `ℓt ≤ (εδω/256)^{1/2}`, `t = 0.999β^{−1/2}`, `η_1 = η_2 = ¼`):

| route (`PREF:v`) | `εδ = 0.5, θ = 30` | `εδ = 0.05, θ = 10` |
|---|---|---|
| R3 (768:0.1549) | 69.50, `3^23`, `[0.917,1)` | 83.00, `3^28`, `[0.778,1)` |
| hierarchical route 2, Lemma-1.1 tail (768:1.8797) | 72.75, `3^24`, `[0.917,1)` | 86.25, `3^29`, `[0.777,1)` |
| hierarchical route 1, exact `V_1` (256:4.3498) | 76.00, `3^25`, `[0.917,1)` | 89.50, `3^30`, `[0.776,1)` |
| hierarchical route 1, analytic (256:9.673) | 79.00, `3^26`, `[0.86,1)` | 90.25, `3^30`, `[0.939,1)` |

Identical for h-routes D and R, identical to `BG@P:126-133` (A_b omitted there): `A_b` is not binding; lower ends set by `t_def` ((T2)). Dependence on the unknown RM constants `c` (in `δ_2`) and `C` (floor) removed from the conditional window.

## 6. Statements

- Proved [D]: Lemma 3.1, (1_M), Theorem 3.2: unconditional mean (S-b) with floor `288C'K_mℓ⁴Vs/β`, `s = β^{−1−1/220}`; `t_b^s ∝ ℓβ^{−1/2−1/880}`; replaces `σ = β^{−1−1/440}`, exponent `1/1760` (`WH@P:149`, `W1@P:73`, `SO@P:124`). Lemmas 4.1–4.2; Theorems 4.3–4.4 as implications.
- Exact unconditional obstruction: floor = change of measure `P_g → P_0` (`log E_gρ_0² ≤ CVs`, `CL@P:90`), not large fields; route floor `≳ ℓ⁴H/(Vβ)`; `t_b^s < β^{−1/2}` ⇔ `ℓ < 0.0225(…)β^{1/880}`, incompatible with `ℓ ≥ 8β^{1/3}` for every `β`; [H] one-loop `H ≍ V/β²` still gives only `ℓ ≲ β^{1/4}`.
- Conditional [C: (GI_3^h[ℓ]) or (GI_2^□[ℓ]); same class as (GI^H): gauge-invariant sub-Gaussian loop tails with proxy `V_1/λ`, loops of length `≤ 8ℓ ≪ 2^{K+4}`; 3 resp. 2 monotone pieces]: floor-free `A_b = 24Vb(L+1)e^{−L}`, `k`-coefficient `bL`, `b = b_D` or `b_R`; `2A_b ≤ (εδ/8)Vt⁴` with margin `≥ 10^9`; window [C] unchanged: `log β = 69.50/72.75/76.00/79.00` (`εδ = 0.5`, `θ = 30`) by route.
- Not obtained: `A_b` under (G_0^+[ℓ]) as defined in `CE@P:119-120` (family lacks `L_{xy}` and the `WH` rectangles); `μ_0` proof of (GI_3^h), (GI_2^□) (obstruction list `G0T@P:134-137` unchanged).

## 7. Runs (`guard_v2.sh`: kill `-9` at 700 MB RSS / 115 s wall; `python3 -I -B`; one thread; one process at a time; arithmetic only, no arrays > 1 MB)

| command | output | wall | peak footprint |
|---|---|---|---|
| `./guard_v2.sh hc ab.py hcheck` | `hc.out` | 0 s | 19 MB |
| `./guard_v2.sh win ab.py win R3=768:0.1549333902 RH2b=768:1.8797 RH1x=256:4.3498 RH1=256:9.673` | `win.out` | 4 s | 19 MB |
| `./guard_v2.sh unc ab.py unc` (twice; second after budget constant `2304 → 4608`) | `unc.out` | 0 s | 19 MB |
