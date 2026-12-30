Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 4af8ad0. Distinct (non-Anthropic) analytic review requested.

# (Σ4) proved through a Hessian bound that bypasses σ; Q-gain reduced to a directional rough-part statement; exact remaining obstruction

Keys. `P` = `4af8ad0` (PR #600 head, branch `work/305-claude-c14-regime-finetags`, read-only clone). `CC` = `n1/research/overlap_adjoint_20261205/claude_c14_20261216/`.
`WP` = `CC/w_prime/w_prime.md`, `WE` = `CC/w_ell/w_ell.md`, `SO` = `CC/second_order/second_order.md`, `LMC` = `CC/low_mode_coercivity.md`, `SL` = `CC/sharp_locality/sharp_locality.md`, `RR` = `CC/residual_R1p/residual_R1p.md`, `DW` = `CC/defect_weyl/defect_weyl.md` (all `@P`).
[N] numerical (2D U(1)), [D] arithmetic, [C] conditional; unmarked = proved here or imported. Files `c14/S4/`: `s4.py` (lines 2–64 = `CC/w_prime/wp.py@P:2-64` verbatim), `chk_twist.py`, `ana.py`, `consts.py`, `run.sh`, `rzlib.py` (copy of `CC/w_prime/rzlib.py@P`), `guard_v2.sh`; outputs `s_*.out`, `chk_twist.out`, `ana.out`, `consts.out`.

## 0. Imported

- (I1) `WP@P:18-20` notation (`∇_μ = 1−T_μ`, `k`, `τ = ℓt`, `ρ`, `C_ℓ`, `f_ℓ`, `K_μ`, `Λ_2`, `σ`, `c_p`, `wf`). `WP@P:29` (1.1) `E_5 = −Σ_μQK_μinc_μ²Π = QΣ_μf_ℓ(B_μ)Π`. `WP@P:33-35` Lemma N `‖f_ℓ(B_μ)ψ‖ ≤ C_ℓ‖2lap_μψ‖`. `WP@P:37-39` (1.2) `‖E_5‖² ≤ dC_ℓ²Λ_2`. `WP@P:65-69` Prop Λ (contains `σ` and the first-order `X_B`). `WP@P:96-101` (Σ4). `WP@P:109-112`, `WP@P:114-119` (Prop B lower bound), `WP@P:121-132` ([N] loss `ℓ^{2.7–3.5}`), `WP@P:134-135` (obstruction).
- (I2) `WE@P:17` (`P^∓_μ`, `B_μ`, `inc_μ`, `M`, `‖M‖ ≤ t`, tree lassos `λ̂_μ`, `L_μ`). `WE@P:33-35` (`S² − 1 = Σ_{μ≠ν}inc_μ^*inc_ν`, `‖(S−1)Π‖ ≤ ‖(S²−1)Π‖`). `WE@P:50-58` Lemma T. `WE@P:76` `𝒟² ≤ 12.93t²k + 645.7Σm²ρ + 68Σa_r²ρ + 2.47t²Σwρ` (`r ≥ 1/t`, `η_1 = η_2 = ¼`). `WE@P:89` (H0) with coefficient `∝ ℓ` admissible.
- (I3) `SO@P:42-43` Theorem F2-op: admitted `U`, `(1−η_1)(−Δ) ≤ 28D^*D − K + C_1m²`, `C_1 = 3.5/η_1 + 1800(3−2√2)`. `SO@P:63` (4.1): every `ψ`, `−⟨ψ,Kψ⟩ ≤ η_2[⟨ψ,−Δψ⟩ + (π²/r²)‖ψ‖²] + (2+8/η_2)⟨ψ,a_r²ψ⟩ + (π²/(8r²))⟨ψ,wψ⟩`. `SO@P:69` (5.1).
- (I4) `LMC@P:21` `−Δ = Σ_μ∇_μ^*∇_μ`. `LMC@P:24` (F1) `[Π,D] = [Π,D^*] = [Π,χ] = 0`. `LMC@P:89` `[T_i,T_j] = (1−Ω)T_iT_j`, `‖1−Ω(x)‖ = c_{p(x)}`. `LMC@P:91` (iv): `S ≥ (1+R)^{1/2}`, `1+R ≥ 1−W ≥ ½` (admitted) ⇒ `μ := min|specH| ≥ 2^{-1/2}`.
- (I5) `SL@P:50-64` Prop L' (2.2): `|H(Ū)| ≥ μ`, `|H(Ū')| ≥ μ'`, `0 ≤ P ≤ 1`: `‖(D(Ū)−D(Ū'))P^{1/2}‖²_HS ≤ (d/(4πμ))Σ_bε_b²ρ̂_b`, `ε_b = ‖R(Ū_b)−R(Ū'_b)‖`, `ρ̂_b = tr(1_b∫R'_sPR'^*_sds)`, `0 ≤ ρ̂_b ≤ (π/μ')rank1_b`, `Σ_bρ̂_b ≤ 2dπtrP/μ'`.
- (I6) `RR@P:71` `J_a^*H_ℓJ_a = H(Ūg^{(a)})`, `[H_ℓ,J_aJ_a^*] = 0`. `RR@P:118-121` classes (H1), (H0), (Λ), (C).

Notation. `φ_i := ∇_iΠ`; **`𝓗 := Σ_{i,j}‖∇_j∇_iΠ‖²_HS`**; `g(y) := Σ_i|φ_i(y)|²` (`Σ_yg = 𝒟²`); `f^♮(y) := max{f(y), f(y−î): i ≤ d}`; `c_i := ‖[D,∇_i]Π‖_HS`; `ω := 1−η_1−η_2`; `w_max := 4d(d−1)` (`ω_p ≤ 2`, `2d(d−1)` plaquettes per site).

---

## 1. Theorem H (Hessian of the low modes without σ)

### 1.1 Identities
(I4): `Σ_i⟨φ_i,(−Δ)φ_i⟩_HS = Σ_iΣ_j‖∇_jφ_i‖²_HS = 𝓗`.
`T_i` unitary ⇒ `∇_i` normal ⇒ `‖∇_i²ψ‖ = ‖∇_i^*∇_iψ‖ = ‖2lap_iψ‖` ⇒ **`Λ_2 = Σ_i‖∇_i∇_iΠ‖² ≤ 𝓗`**.
[N] residual of the first identity `≤ 3.1·10^{-15}` (119 rows).

### 1.2 Lemma C (commutator = twisted-field sign difference)
`U^{(i)}_μ(x) := U_i(x−î)^{-1}U_μ(x−î)U_i(x−î+μ̂)`:
`(T_i^*T_μT_iψ)(x) = U_i(x−î)^{-1}U_μ(x−î)U_i(x−î+μ̂)ψ(x+μ̂)` ⇒ `T_i^*T_μ(U)T_i = T_μ(U^{(i)})`; `[T_i,γ_μ] = [T_i,χ] = 0` ⇒ `T_i^*H(U)T_i = H(U^{(i)})` ⇒ **`T_i^*D(U)T_i = D(U^{(i)})`**;
`U^{(i)}_μ(x)U_μ(x)^{-1}` = holonomy of `p_i(x,μ) := (x−î; i,μ)` ⇒ **`ε^{(i)}_{(x,μ)} = ‖1 − R(U_{p_i(x,μ)})‖`** (`= 0` for `μ = i`; scalar seam signs cancel on parallel links).
`[D,∇_i] = −[D,T_i] = −T_i(D(U^{(i)}) − D(U))` ⇒ `c_i = ‖(D(U^{(i)}) − D(U))Π‖_HS`; `|specH(U^{(i)})| = |specH(U)|`.
(I5) with `Ū = U^{(i)}`, `Ū' = U`, `P = Π`:
**`Σ_ic_i² ≤ (d/(4πμ))Σ_iΣ_bε^{(i)2}_bρ̂_b`,  `ρ̂_b = tr(1_b∫R_sΠR_s^*ds)`, `R_s = (H(U)−is)^{-1}`.**   (1.1)
[N] `chk_twist.out`: `max|T_i^*DT_i − D(U^{(i)})| = 6.7·10^{-16}`, chord identity `4.4·10^{-16}`; (1.1) LHS/RHS `≤ 0.248` (curved rows, `N = 30`); `[D,∇_i]Π` residual `≤ 9.7·10^{-15}`.

### 1.3 Low-mode equation for `φ_i`
(F1): `DΠ = ΠM` ⇒ `Dφ_i = ∇_iΠM + [D,∇_i]Π = φ_iM + [D,∇_i]Π` ⇒
**`Σ_i‖Dφ_i‖²_HS ≤ (1+θ)t²𝒟² + (1+θ^{-1})Σ_ic_i²`.**   (1.2)
[N] `Σ‖Dφ_i‖²/(2t²𝒟² + 2Σc_i²) ≤ 0.517`.

### 1.4 No-doubler bound applied to `φ_i`
(I3) (2.2) + (4.1), every `ψ`:
`ω⟨ψ,−Δψ⟩ ≤ 28‖Dψ‖² + C_1⟨ψ,m²ψ⟩ + (2+8/η_2)⟨ψ,a_r²ψ⟩ + (π²η_2/r²)‖ψ‖² + (π²/(8r²))⟨ψ,wψ⟩`.
`ψ` = columns of `φ_i`, `Σ_i`; `r ≥ 1/t`; `w ≤ w_max`; `|φ_i(y)|² ≤ 2ρ(y) + 2ρ(y+î)` ⇒ `Σ_yf g ≤ 4dΣ_yf^♮ρ`; (1.2), (1.1):
**Theorem H.** Admitted `U`, `0 < t ≤ 2^{-1/2}`, `η_1,η_2`, `θ > 0`, box gauges at `r ≥ 1/t`:
**`ω𝓗 ≤ A_Ht²𝒟² + 28(1+θ^{-1})(d/(4πμ))Σ_{i,b}ε^{(i)2}_bρ̂_b + 4dΣ_y[C_1m^{♮2} + (2+8/η_2)a_r^{♮2}](y)ρ(y)`,  `A_H := 28(1+θ) + π²η_2 + π²w_max/8`.**   (1.3)
[D] (`consts.out`; `d = 4`, `η_1 = η_2 = ¼`, `θ = 1`, `μ ≥ 2^{-1/2}`; `A_H = 117.7`), with (I2) `WE@P:76`:
**`𝓗 ≤ 3.04·10³t⁴k + 50.4Σ_{i,b}ε^{(i)2}_bρ̂_b + 1.03·10⁴Σm^{♮2}ρ + 1.09·10³Σa_r^{♮2}ρ + t²(1.52·10⁵Σm²ρ + 1.60·10⁴Σa_r²ρ) + 581t⁴Σwρ`.**   (1.4)
No `σ`, no first-order `X_B` (`WP@P:62`), no circularity (`WP@P:91, 97`).
[N] 2D analogue of the step (`28 → 4(2d−1) = 12`): `𝓗/(12Σ‖Dφ_i‖²) ≤ 0.333` (free; `≤ 1` proved free: `WP@P:79` ⇒ `−Δ = 4SD^*D − 2(S−1) ≤ 4SD^*D`, `‖S‖ ≤ 2d−1 = 3` `DW@P:14`), `≤ 0.526` (curved, no weight needed at these fields); `𝓗/(24t²𝒟² + 24Σc_i²) ≤ 0.260` (curved); free `𝓗/(t⁴k) ≤ 9.80`, `𝓗/(t²𝒟²) ≤ 3.52`; `Σc_i²/Σwfρ ≤ 0.125`; `𝓗/Σwfρ ≤ 19.0`.

---

## 2. Corollary Σ4 ((Σ4) proved)

`inc_ν = P^-_ν∇_ν + P^+_ν∇_ν^*`, `inc_μ^* = P^-_μ∇_μ^* + P^+_μ∇_μ`, `P^-P^+ = 0`, `[P^±,∇] = 0` ⇒
`‖inc_μ^*inc_νψ‖² ≤ ‖∇_μ∇_νψ‖² + ‖∇_μ∇_ν^*ψ‖² + ‖∇_μ^*∇_νψ‖² + ‖∇_μ^*∇_ν^*ψ‖² = 2‖∇_μ∇_νψ‖² + 2‖∇_μ∇_ν^*ψ‖²`  (`∇_μ^* = −T_μ^*∇_μ`);
`∇_μ∇_ν^* = −T_ν^*(T_ν∇_μT_ν^*)∇_ν`, `T_ν∇_μT_ν^* = ∇_μ + [T_μ,T_ν]T_ν^*` ⇒ `‖∇_μ∇_ν^*ψ‖ ≤ ‖∇_μ∇_νψ‖ + κ_{μν}`, `κ_{μν}² := Σ_xc²_{p(x;μν)}|∇_νψ(x+μ̂)|²` (I4) ⇒
`‖inc_μ^*inc_νψ‖² ≤ 6‖∇_μ∇_νψ‖² + 4κ_{μν}²`, `Σ_{μ≠ν}κ_{μν}² ≤ Σ_ywf(y)g(y) ≤ 4dΣwf^♮ρ`;
(I2) `σ ≤ ‖(S²−1)Π‖_HS ≤ Σ_{μ≠ν}‖inc_μ^*inc_νΠ‖_HS`, Cauchy–Schwarz over `d(d−1)` pairs:
**`σ² ≤ ‖(S²−1)Π‖²_HS ≤ 6d(d−1)𝓗 + 16d²(d−1)Σ_ywf^♮(y)ρ(y)`.**   (2.1)
(1.4), `d = 4`: **(Σ4) `σ² ≤ c_4t⁴k + Σ_yc_σ(y)ρ(y) + Σ_bc'_bρ̂_b`, `c_4 = 2.19·10^5`**, `c_σ = 72·[1.03·10⁴m^{♮2} + 1.09·10³a_r^{♮2} + t²(1.52·10⁵m² + 1.60·10⁴a_r²) + 581t⁴w] + 768wf^♮`, `c'_b = 72·50.4Σ_iε^{(i)2}_b` (smeared density `ρ̂`, (I5)).
[N] `σ²/𝓗 ≤ 0.182`, `‖(S²−1)Π‖²/𝓗 ≤ 0.571` (all rows; analytic `12` in `d = 2`); free `σ²/𝓗 ≤ 4.2·10^{-5}`; curved `σ²/Σwfρ ≤ 0.091`.
(Σ4) is not needed downstream: `Λ_2 ≤ 𝓗` (§1.1) replaces Prop Λ (`WP@P:65-69`); [N] `[(4t²√k+2σ)² + X_B]/𝓗 ∈ [1.16, 24.7]`.

---

## 3. Unblocked route after Theorem H

(I1) (1.2), §1.1, (1.4):
**`‖E_5‖²_HS ≤ dC_ℓ²𝓗 ≤ 3.04·10³(1−ℓ^{-1})²τ⁴k + dC_ℓ²·[t-free weights of (1.4)] + d(1−ℓ^{-1})²(ℓ²τ²/4)(1.52·10⁵Σm²ρ + 1.60·10⁴Σa_r²ρ) + …`** (`d = 4`).
- `k`-term: `C'_0 = 3.04·10³(1−ℓ^{-1})²`; [D] margin `(τ²/16)/(C'_0τ⁴)` (rescaled from `WP@P:83`) `= 3.5·10³, 6.3·10⁴, 7.4·10⁵` at `log β = 69.50, 79.00, 90.25`: admissible.
- First-order term `dC_ℓ²𝒟(Σwfρ)^{1/2}` of `WP@P:112`: absent.
- `t²`-weights: (H1) form (with `m²`, `a_r²` in place of the block-mean chord² of `RR@P:118`), coefficient `≍ 1.5·10⁵ℓ²` (`RR@P:118`: `C^{H1}_max = 3.2·10^{26}` vs `1.4·10^{27}` at `log β = 69.50`; `9.9·10^{29} < 3.8·10^{30}`, `6.4·10^{33} < 2.6·10^{35}` at `79.00`, `90.25`) [D].
- `t`-free weights `50.4Σε^{(i)2}ρ̂ + 1.03·10⁴Σm^{♮2}ρ + 1.09·10³Σa_r^{♮2}ρ` with coefficient `dC_ℓ² ∝ ℓ⁴`: (H0)-`ℓ⁴`, not admissible (`RR@P:119`). Forced: `WP@P:114-119` (`Λ_2 ≥ d^{-1}c²(1−√(2c))²dim ker D`).
[N] `Σ_ywf(y)g(y)/(t²Σwfρ) ∈ [1.54, 399]` (curved): the gradient density is not `t²`-suppressed near curvature; the `m^♮²`, `a_r^♮²` terms do not become (H1) by a local `g ≲ t²ρ̂` bound.
⇒ the only remaining input of (W'_ℓ) is the Q-gain on the `t`-free part of `𝓗`.

---

## 4. Q-gain

### 4.1 Lemma R (rough part; every field, every operator `G`, every `ℓ`, `θ > 0`)
`E_5[G] := QΣ_μf_ℓ(B_μ)G`, `f_ℓ(B_μ) = (1−B_μ^ℓ) − ℓinc_μ` (I1); `‖Q‖ = 1`, `B_μ` unitary, Lemma T (I2):
**`‖Qf_ℓ(B_μ)G‖²_HS ≤ (1+θ)ℓ²[(6/ℓ)‖G‖²_HS + 3L_μ(G)] + 4(1+θ^{-1})‖G‖²_HS`,  `‖E_5[G]‖² ≤ dΣ_μ‖Qf_ℓ(B_μ)G‖²`.**   (4.1)
Same through `RR@P:71`: `J_a^*D_W^{(ℓ)} = D_W(Ūg^{(a)})J_a^*` ⇒ `E_5[G] = ℓ^{-d/2}Σ_aD_W(Ūg^{(a)})J_a^*G − ℓQD_WG`, `‖ℓ^{-d/2}Σ_aD_W(Ūg^{(a)})J_a^*G‖² ≤ (2d)²‖G‖²` (`Σ_aJ_aJ_a^* = 1`), `ℓQD_WG` by Lemma T: coefficient `ℓ`, no further gain.

### 4.2 Proposition QD (directional reduction)
Lemma N on the smooth part, (4.1) on the rough part, per `μ` any split `Π = Π_s^{(μ)} + Π_B^{(μ)}`:
**`‖E_5‖² ≤ dΣ_μ[C_ℓ‖2lap_μΠ_s^{(μ)}‖ + ((1+θ)ℓ²((6/ℓ)‖Π_B^{(μ)}‖² + 3L_μ(Π_B^{(μ)})) + 4(1+θ^{-1})‖Π_B^{(μ)}‖²)^{1/2}]²`.**   (4.2)
Directional cut: `2lap_μ = ∇_μ^*∇_μ` (spin-scalar, decoupled `μ`-lines, 1D covariant), `ν_μ` := spectral measure of `2lap_μ` in `Π` (`ν_μ([0,4]) = k`, `∫κ²dν_μ = ‖2lap_μΠ‖²`), `Π_s^{(μ)} := 1_{2lap_μ≤κ}Π`:
**(W'_ℓ) ⟸ (D_ℓ): `Σ_μ[C_ℓ²∫_{[0,κ_ℓ]}κ²dν_μ + ℓν_μ((κ_ℓ,4]) + ℓ²L_μ(1_{2lap_μ>κ_ℓ}Π)] ≤ C(τ⁴k + ℓΣwfρ + ΣW̄²ρ̄)` + (Λ).**
Flat fields: `ν_μ` supported in `[0, Ct²]` ⇒ (D_ℓ) = Theorem F (`WP@P:74-81`).
Proved input (§1): `∫κ²dν_μ ≤ 𝓗 ≲ t⁴k + O(1)·chord²` ⇒ Chebyshev `ν_μ((κ,4]) ≤ 𝓗/κ²`: at `κ_ℓ = ℓ^{-3/2}` coefficient `ℓ·ℓ³`: not (D_ℓ).
Isotropic smoothing (`Π_s = e^{sΔ}Π`) fails: `2lap_μψ ≈ ia_μψ` with `Σ_μ` cancelling to `O(κ)` on low modes of `−Δ`; `e^{sΔ}` fixes such `ψ`.

### 4.3 [N] (`ana.out`; `𝔇 := 1.476τ⁴k + ℓΣwfρ + ΣW̄²ρ̄` = denominator of `WP@P:123`; sup over `τ ∈ {0.3,…,0.7}`; true `‖E_5‖²/𝔇 ≤ 0.47`, ℓ-flat, `WP@P:132`)

| field | `N`, `ℓ` | `dC_ℓ²Λ_2(e^{Δ}Π)/𝔇` | `dC_ℓ²Λ_2(e^{ℓ²Δ/4}Π)/𝔇` | (4.2) cut `ℓ^{-3/2}`, no lassos | (4.2) cut `ℓ^{-3/2}`, lassos | (4.2) best cut |
|---|---|---|---|---|---|---|
| perim `0.2` | 30: 3 / 5 | `0.34 / 2.27` | `0.29 / 1.33` | `4.38 / 3.55` | `4.51 / 4.18` | `0.53 / 1.59` |
| perim `0.2` | 35: 5 / 7 | `2.23 / 7.16` | `1.30 / 2.39` | `4.93 / 5.52` | `6.04 / 7.45` | `1.67 / 2.78` |
| intra_rand `1.0` | 30: 3 / 5 | `0.58 / 3.57` | `0.33 / 0.34` | `0.68 / 0.56` | `0.93 / 0.91` | `0.92 / 0.91` |
| intra_rand `1.0` | 35: 5 / 7 | `1.52 / 4.88` | `0.057 / 0.0079` | `7.24 / 8.76` | `12.1 / 20.3` | `6.41 / 11.7` |
| area `0.3` | 30: 3 / 5 | `0.24 / 1.47` | `0.18 / 0.73` | `6.05 / 9.81` | `6.23 / 11.8` | `0.43 / 1.94` |
| area `0.3` | 35: 5 / 7 | `1.41 / 5.18` | `0.68 / 1.45` | `7.52 / 13.5` | `8.36 / 18.7` | `2.06 / 5.03` |
| smooth `0.3` | 30: 3 / 5 | `0.31 / 0.44` | `0.22 / 0.20` | `12.8 / 11.8` | `12.8 / 11.9` | `0.43 / 0.54` |
| smooth `0.3` | 35: 5 / 7 | `0.59 / 0.78` | `0.36 / 0.34` | `8.32 / 7.90` | `8.33 / 7.92` | `0.66 / 0.86` |
| flux `2` | 30: 3 / 5 | `0.42 / 0.85` | `0.37 / 0.49` | `11.5 / 14.8` | `11.5 / 14.8` | `0.54 / 0.95` |
| flux `2` | 35: 5 / 7 | `0.68 / 0.73` | `0.53 / 0.43` | `6.88 / 9.38` | `6.88 / 9.40` | `0.71 / 0.76` |
| free | 30: 3 / 5; 35: 5 / 7 | `≤ 1.96` | `≤ 1.75` | `≤ 2.01` | `≤ 2.01` | `≤ 2.01` |

Exponents (`3 → 5` at `N = 30`, `5 → 7` at `N = 35`): heat `s = 1`: `3.5–3.9` (perim, intra_rand, area); directional cut `ℓ^{-3/2}` without lassos: perim `−0.4 / 0.33`, smooth `≈ 0`, flux `0.5 / 0.9`, intra_rand `−0.4 / 0.57`, area `0.95 / 1.75`; with lassos area `1.25 / 2.39`, intra_rand `−0.06 / 1.54`.
⇒ [N] (D_ℓ) with `κ_ℓ = ℓ^{-3/2}` (no lassos): perimeter-type, coherent and period-`ℓ` classes exponents `≤ 0.92`, constant `≤ 15`; on independent-plaquette (area) curvature it loses `ℓ^{1–1.75}` (`ℓ^{1.25–2.4}` with Lemma-T lassos) against the ℓ-flat true `E_5`.

### 4.4 Exact remaining obstruction
(a) Distributional statement on `ν_μ` beyond its second moment: `ν_μ((ℓ^{-3/2},4]) ≲ Σwfρ` (no `ℓ³`) and `∫_{[0,ℓ^{-3/2}]}κ²dν_μ ≲ t⁴k + ℓ^{-3}Σwfρ + ℓ^{-4}ΣW̄²ρ̄`; Theorem H gives only `∫κ²dν_μ ≲ t⁴k + O(1)Σchord²ρ`.
(b) Transverse averaging: Lemma T telescopes along `μ` only; for incoherent area-type curvature the block average over the `ℓ^{d−1}` transverse lines must convert the fine-curvature part of `f_ℓ(B_μ)Π` into coarse plaquettes (`W̄²`, class (C)) — a Stokes identity on block faces for `Q(D_W^{(ℓ)} − ℓD_W)Π`, not available. Without (b), (4.2) loses `ℓ^{1–2.4}` [N] on area-type fields.

---

## 5. Consequences

- (Σ4): proved (Corollary Σ4) for admitted fields, `c_4 = 2.19·10^5` (`d = 4`), weights `c_σ` (chord², box-gauge potential²) and `ρ̂`-smeared commutator weight; superseded by `Λ_2 ≤ 𝓗` (Theorem H).
- (W'_ℓ): `k`-term proved for every admitted field with `C'_0 = 3.04·10³(1−ℓ^{-1})²` (admissible, margins `≥ 3.5·10³`); first-order cross term removed; `t²`-weights (H1)-form; `t`-free chord² weights carry `ℓ⁴` (inadmissible) ⇒ open, single remaining input = Q-gain (§4.4 (a)+(b)); [N] (D_ℓ) holds ℓ-flat except area-type.
- (W_ℓ) ⟺ (W'_ℓ) mod admissible terms (`WE@P:103`): open on the same input. (R1') ⟸ (W_ℓ) (`RR@P:55`): open.
- Window: `RR@P:131-134`, `WE@P:151`, `WP@P:141` unchanged and conditional; no constant of `ab_r1p.py` (`t_λ`, `t_def`, `t_{S1}`, `DEFC`) changes: not rerun.

---

## 6. Runs (`guard_v2.sh`: `python3 -I -B`, one thread, kill at 700 MB RSS / 115 s wall; one process at a time)

| command | output | wall | peak RSS |
|---|---|---|---|
| `chk_twist.py` (`N = 8`, random U(1), seam) | `chk_twist.out` | `< 1` s | small |
| `run.sh`: `s4.py 30 3,5 {1 free, 5 perim .2, 6 area .3, 7 smooth .3, 7 flux 2, 8 intra_rand 1.0 (period 3)} 1 0.3,…,0.7` (`PROPL=1`); `s4.py 35 5,7 {1 free, 5 perim .2, 6 area .3, 7 smooth .3, 7 flux 2, 11 intra_rand 1.0 (period 7)} 1 0.3,…,0.7` | `s_*.out` (119 rows) | `≤ 40` s | `≤ 638` MB |
| `ana.py`, `consts.py` | `ana.out`, `consts.out` | `< 1` s | — |

Fields: `CC/w_prime/wp.py@P:16-42` generator (seeds as `CC/w_prime/run.sh@P`), 2D U(1), half overlap, Wilson `ρ = 1`, antiperiodic time. Heat flow and directional cuts: dense `eigh` of the scalar covariant `−Δ`, `2lap_0`, `2lap_1` (`N² × N²`). Prop L' check (`PROPL=1`, `τ = 0.7`): dense `𝒩 = Z[C∘(Z^*Π)(Z^*Π)^*]Z^*`, `C_{ab} = 2π/(|λ_a|+|λ_b|)1[λ_aλ_b>0]` (`SL@P:64`). Largest array `2450²` complex (96 MB).
