Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 0eada15. Distinct (non-Anthropic) analytic review requested.

# (R1): the aligned residual Z♭_a = D(Ū^a)Q − QD♭; part 0: window on B_T

Keys. `P` = `0eada15` (PR #600 head, branch `work/305-claude-c14-regime-finetags`, read-only clone). `CC` = `n1/research/overlap_adjoint_20261205/claude_c14_20261216/`.
`LZ` = `CC/lemma_Z_mean/lemma_Z_mean.md`, `SL` = `CC/sharp_locality/sharp_locality.md`, `PL` = `CC/perimeter_lasso/perimeter_lasso.md`, `CO` = `CC/coarse_overlap_comparison.md`, `LMC` = `CC/low_mode_coercivity.md`, `GD` = `CC/gaussian_domination_gauge.md`, `KR` = `CC/kappa_regime.md`, `RL` = `CC/reference_law/reference_law.md`, `W1` = `CC/w1_vacuum/w1_vacuum.md`, `RM` = `n1/research/overlap_adjoint_20261205/overlap_rectangle_moments_dec13.md` (all `@P`).
[N] numerical, [H] heuristic, [D] derived here; unmarked = proved here or imported. Files `c14/R1/`: `num0.py`, `rz.py`, `rzlib.py` (functions of `rz.py`), `vel.py`, `agg.py`, `fitform.py`, `guard.sh` (copy of `c14/S/guard.sh`); outputs `*.out`, `*.err`.

## 0. Imported

- (A1) `LZ@P:51-58`: `Q(X,y) = ℓ^{-d/2}R(T(y))`, `g_μ(y) = Ū_μ(X)^{-1}T(y)U^{(ℓ)}_μ(y)T(y')^{-1}`, `y' = y+ℓμ̂`, `m_b = ℓ^{-d}Σ_yg_b(y)`, `Ū^a = Ūm/|m|`, `Z♭ = [D(Ū)−D(Ū^a)]Q + Z♭_a`. `LZ@P:121` (R1). `LZ@P:115` (Proposition 3 in mean: (Z3) needs `t ≳ 30u_0/(η√(cε))`). `LZ@P:28` (Z_mean).
- (A2) `CO@P:89-91` `D♭ = ℓD[1+(ℓ−1)D]^{-1}`; `CO@P:145-162` Prop 3 (i)–(vii): `D = ½D_W + ½V_pol(1−S)`, `D♭ = ℓD − (ℓ−1)DD♭`, `|a_ℓ| ≤ ((ℓ²−ℓ)/2)|1−e^{iθ}|²`, `‖(1−S)Π‖_HS ≤ 2√6Λ_2^{1/2} + (TrΠW²Π)^{1/2}`, `‖DD♭Π‖_HS ≤ tt♭√k`. `CO@P:77,80` free `‖Z♭Π_t‖²_HS = z_ℓτ⁶k`.
- (A3) `SL@P:50-72` Prop L' (`sgnH − sgnH' = −π^{-1}∫R_tδHR'_tdt`, Cauchy–Schwarz in `t`, `S' = 1/2`); `SL@P:108-131` (§3, collar proxy `ℓ_1β/λ = 0.099aβ`).
- (A4) `PL@P:35-38` (`‖1−g‖² = 2−2g_0`, `m_0 = 1 − F̄_b/2`); `PL@P:100-115` ((G_0[ℓ]), (GI[ℓ]), Thm 2.1, range `ℓL_n² ≤ β/(40K log β)`); `PL@P:120-121` (collar `σ_G²/β → σ_G²/λ`); `PL@P:127-153` (§3.1–3.3: `t_λ`, `a`, `p`, `ℓ_1`, `δ`-remainder, window `ℓ ∈ (ℓ_1, 2H+1]`).
- (A5) `LMC@P:14` (`‖1−AdU‖ ≤ 2‖1−U‖`), `LMC@P:60-67` (Thm A, first order), `LMC@P:71-79` (Prop B: zero modes, `⟨ψ,−Δψ⟩ ≥ c(1−√(2c))`), `LMC@P:170-171` (`ℓ_max`, `t_lo = K^{1/4}ε^{-1/2}ℓβ^{-1/2-1/1760}`, `K = 3072(24−16√2)C_WC`).
- (A6) `KR@P:42-43` (`B_T`); `RL@P:42,50,56` (`λ = β+2κ_w`, `2κ_w = 236193.3`, `≥ 57597`); `RL@P:227` ([H] constant-mode `λ_eff = 2κ_w + O(log log N)` on `B_T`); `RM@P:24-25` (`H`); `W1@P:61-67` (chain (2.2), `t ≤ min(β^{-1/2}, √(εδ)/(16ℓ))`); `GD@P:198-202` (§5.3: (H̄0) as a supremum fails along `B_T`, `log V = (4π²/3)β(1+o(1))`).

Notation. `Π = Π_t(D)`, `k = rankΠ`, `τ = ℓt`, `P = Q*Q`, `ρ̄(X) = tr(QΠQ*)(X,X)`, `s_1(X) := ‖1_{B(X)}(1−P)Π‖²_HS` (`Σ_Xs_1 = S_1`). `V_b := m_b/|m_b|`, `h_y := V_b^{-1}g_b(y)`. `T̄^a_μ` coarse shift with `Ū^a`. `ΔT^{a+}_μ := T̄^a_μQ − QT^ℓ_μ`, `ΔT^{a−}_μ := T̄^{a*}_μQ − QT^{−ℓ}_μ`.

---

## 1. Part 0: conditional window on B_T (`num0.py`, `num0.out`)

Inputs: PL §3.3 with `S → S' = 1/2` (A3), stiffness `λ = β+2κ_w` in every tail slot (`t_λ`, `a`, `p`, `κ_K = K log λ/λ`), target `t_hi := min(β^{-1/2}, 1/(16ℓ))` (W1 chain, `ε = δ = 1`), `ℓ = 3^j ≤ 2H+1` (RM), (G_0[ℓ]) or (GI[ℓ]) and `G_c` assumed.
`t_λ² = f·65536f_1S'²a/(ℓλ)`, `a = max(0, log(8K_A) − log λ − 5log ℓ − 6log t_hi)`, `K_A = 98304v_maxS'²C_T(1+θ)`,
range `40K log λ·ℓL_n² ≤ λ`, `δ`-remainder `λ²t_hi² ≥ 2·3.2768·10⁶S'²(1+θ^{-1})K²(log λ)²L_n²`, `K = 24pG_3(0)`, `p = max(1, log(4.72·10⁷S'²/(ℓ⁵t_hi⁶))/log λ)`; window ⟺ `∃ℓ`: `t_λ < t_hi` (+ range, remainder in "all").

| variant | `2κ_w` | `log β_0` | `ℓ` | `a` | open for all `log β ≥` | `log N_0 ≈ (π²/3)β_0` |
|---|---|---|---|---|---|---|
| repo convention (remainders dropped) | 0 / 57597 / 236193 | 33.40 | 3^12 | 13.99 | 33.40 | 1.1·10¹⁵ |
| all constraints (`θ=1`, halves, range, `δ`-rem.) | 0 / 57597 / 236193 | 34.85 | 3^13 | 12.09 | 37.75 | 4.5·10¹⁵ (first); 8.2·10¹⁶ (all larger) |
| repo + `ℓ ≤ (β/logβ)^{1/4}` (`LMC` `ℓ_max`, `c_max=1`) | same | 61.25 | 3^13 | 64.2 | 65.70 | 1.3·10²⁷ (first); 1.1·10²⁹ (all larger) |
| all + `ℓ ≤ (β/logβ)^{1/4}` | same | 70.20 | 3^15 | 71.8 | 70.20 | 1.0·10³¹ |

Binding constraints (all-constraints row, `2κ_w = 236193.3`, `num0.out` last block, flags per `ℓ = 3^j`): range fails for `log β ≤ 10` (`40K log λ·ℓL_n²/λ = 1.37` at `ℓ = 3`, `p = 1`, `β ≤ 3·10⁴`); `δ`-remainder fails for `log β ≤ 30` (`ℓ = 3`, `p = 1`, `t_hi = β^{-1/2}`: `λ²/β ≥ 6.65·10¹¹`; `p → 3`, `L_n`, `log λ` grow); `t_λ < t_hi` ⟺ `ℓ > 4ℓ_1a·β/λ` fails for every `ℓ ≤ 2H+1 ≈ 2√β/log β` until `log β = 34.85`.
Asymptotics [D]: `β/λ → 1`, `t_λ²/t_hi² = O(aβ/(ℓλ)) = O(log β/ℓ)`, `a ≤ 2log β + O(1)`, caps `2H+1 ≍ √β/log β`, `ℓ_max ≍ (β/log β)^{1/4}`, range and remainder `∝ (log β)²L_n²/β → 0` ⇒ every inequality holds for `β ≥ β_0` ⇒ window opens for `N ≥ N_0`. Collar: irrelevant at `β_0` (`β_0/2κ_w ≥ 5.8·10⁹`); in the collar regime `β ≤ 10⁵` excluded by range and `δ`-remainder (flags `000` at `log β = 5, 10`).
Running to scale `ℓ` [H]: `β → β − (3/π²)·O(log ℓ)`, `log ℓ ≤ ½log β ≪ β`; the constant-mode `λ_eff = 2κ_w + O(log log N)` of `RL@P:227` is not the lasso stiffness at `ℓ ≤ 2H+1`.
Additional chain constraint (not in PL): `LMC@P:171` `t_lo < β^{-1/2}` ⟺ `ℓ < K^{-1/4}β^{1/1760}`, `K^{1/4} = 1243C^{1/4}` ⇒ `ℓ ≥ 3`: `log β ≥ 1.45·10⁴`; with `ℓ > 4ℓ_1a`: `log β ≈ 5·10⁴` (`C = 1`). Finite.
Hypotheses: `G_c` = `|H(Ū)|, |H(Ū^a)| ≥ 2^{-1/2}` (no probability estimate in the repo); its sufficient criterion (H̄0) (all coarse plaquettes `< 1/120`) fails with probability `→ 1` along `B_T` for every `ℓ` (`GD@P:198-202`: `E# ≥ exp[β(4π²/3 − θ_0²/(2V_1(ℓ)))(1+o(1))]`, rigorous for fine-plaquette suprema). The union over `V = e^{(4π²/3)β(1+o(1))}` sites is structural on `B_T` (`log V/β → 4π²/3`), independent of `S'`, `κ_w`, `N_0`.

---

## 2. Aligned hopping mismatch (exact, every field)

### 2.1 Identities
`‖1−h‖² = 2 − 2h_0` (unit quaternion), `ℓ^{-d}Σ_yh_y = V_b^{-1}m_b = |m_b|·1` ⇒
`v_b := ℓ^{-d}Σ_y‖g_b(y) − V_b‖² = ℓ^{-d}Σ_y‖1−h_y‖² = 2(1 − |m_b|)`,   `F̄_b − v_b = 2(|m_b| − m_{b,0}) = 2|m⃗_b|²/(|m_b|+m_{b,0}) ≥ 0`   (A4).
`QT^ℓ_μQ* = T̄^a_μM_μ`, `M_μ` coarse-site-diagonal, `M_μ(X+μ̂) = ℓ^{-d}Σ_{y∈B(X)}R(h_y)`, `ν_b := ‖1 − M_μ(X_b+μ̂)‖`.
Fundamental: `ν_b = 1 − |m_b| = v_b/2`. Adjoint: `Ad(h)x = x + 2h_0(h⃗×x) + 2h⃗×(h⃗×x)`, `avg h⃗ = 0` ⇒ `ℓ^{-d}ΣAd(h_y) − 1 = 2[avg((h_0−1)h⃗)]_× + 2avg([h⃗]_×²)`, `|h_0−1| = ½‖1−h‖²`, `|h⃗| ≤ ‖1−h‖ ≤ 2` ⇒ `ν_b ≤ 4v_b`.
`ΔT^{a+}_μ = T̄^a_μ(1−M_μ)Q − QT^ℓ_μ(1−P)`,   `ΔT^{a−}_μ = (1−M_μ^*)T̄^{a*}_μQ − QT^{−ℓ}_μ(1−P)`   (`QP = Q`).

### 2.2 Lemma H
`w_b := ℓ^{-d}Σ_y‖1 − R(h_y)‖² ≤ 4v_b` (adjoint, A5; fundamental `w_b = v_b`). For every `t`:
`‖QT^{±ℓ}_μ(1−P)Π‖²_HS ≤ Σ_{b∥μ}w_bs_1(X_b^±)`,   `‖(1−M_μ)QΠ‖²_HS ≤ Σ_{b∥μ}ν_b²ρ̄(X_b^+)`,   `X_b^+ = X_b+μ̂`, `X_b^− = X_b`.
Proof. `χ = (1−P)φ` ⇒ `Qχ = 0` ⇒ `ζ_y := R(T(y'))χ(y')`, `Σ_{y∈B(X)}ζ_y = 0`. `T(y)U^{(ℓ)}_μ(y) = Ū_μ(X)g_μ(y)T(y')`:
`(QT^ℓ_μχ)(X) = ℓ^{-d/2}R(Ū)Σ_yR(g_y)ζ_y = ℓ^{-d/2}R(Ū^a)Σ_y[R(h_y) − 1]ζ_y`;
Cauchy–Schwarz: `‖(QT^ℓχ)(X)‖² ≤ [ℓ^{-d}Σ_y‖1−R(h_y)‖²]·Σ_{y'∈B(X+μ̂)}‖χ(y')‖² = w_b‖1_{B(X+μ̂)}χ‖²`; columns of `Π`. `T^{−ℓ}`: same with `b = (X−μ̂,μ)`. Second: `M_μ` site-diagonal. ∎
[N] (`rz.py`, 2D U(1), 141 rows): `‖QT^ℓ(1−P)Π‖²_HS / Σ_bv_bs_1 ≤ 0.508`; identity residual `≤ 7.3·10^{−15}`.
Order: `ν_b² ≤ 16v_b²` (second order in the lasso chords), `w_bs_1` (lasso chord² × block defect). First-order `ε_b` absent.

---

## 3. Proposition R (deterministic; sharpest proved form)

`H_0`, `H̄_0^a` invertible, every `0 < t < 1`, every `ℓ`, `d = 4`, `c_ℓ := (ℓ²−ℓ)/2 + (π²/2)ℓ²`:
**`‖Z♭_aΠ_t‖_HS ≤ ½Σ_μ[c_ℓ‖(1−T_μ)²Π‖_HS + (‖ΔT^{a+}_μΠ‖²_HS + ‖ΔT^{a−}_μΠ‖²_HS)^{1/2}] + (ℓ/2)[2√6Λ_2^{1/2} + (TrΠW²Π)^{1/2}] + ½[2√6Λ̄^{a1/2}_2 + (Σ_XW̄^a(X)²ρ̄(X))^{1/2}] + (ℓ−1)tt♭√k`,**
`‖ΔT^{a±}_μΠ‖_HS ≤ 4(Σ_{b∥μ}v_b²ρ̄(X_b^±))^{1/2} + 2(Σ_{b∥μ}v_bs_1(X_b^±))^{1/2}`; `Λ̄^a_2`, `W̄^a` = CO (v) with `Ū^a`.
Proof. (A2)(iii) holds for any coarse field: `Z♭_a = ½(D̄^a_WQ − ℓQD_W) + ½V̄^a_pol(1−S̄^a)Q − (ℓ/2)QV_pol(1−S) + (ℓ−1)QDD♭`.
`D̄^a_WQ − ℓQD_W = Σ_μ{Q[a_ℓ(T_μ) + iγ_μb_ℓ(T_μ)] − P^−_μΔT^{a+}_μ − P^+_μΔT^{a−}_μ}` (`CO@P:149-150` with `T̄ → T̄^a`).
`b_ℓ(θ) = sin ℓθ − ℓ sin θ`, `|θ| ≤ π`: `ℓ|θ| ≤ 1` ⇒ `|b_ℓ| ≤ (ℓ³−ℓ)|θ|³/6 + (ℓ⁵+ℓ)|θ|⁵/120 ≤ ℓ²θ²/5`; `ℓ|θ| > 1` ⇒ `|b_ℓ| ≤ 1 + ℓ|θ| < 2ℓ²θ²`; `θ² ≤ (π²/4)|1−e^{iθ}|²` ⇒ `|b_ℓ| ≤ (π²/2)ℓ²|1−e^{iθ}|²` ([N] `CO@P:151`: `1/π`). Spectral calculus of unitary `T_μ`, `|1−e^{iθ}|² = |(1−e^{iθ})²|`. `‖P^−X + P^+Y‖ ≤ (‖X‖²+‖Y‖²)^{1/2}`. Lemma H, `‖V̄_pol‖ = ‖V_pol‖ = 1`, (A2). ∎
Exact decomposition [N]: residual `≤ 7.3·10^{−15}` (all rows).
(Z_mean)-usability, `λ_Z ≤ (ε/4)(1−δ)η²τ²`:
- hopping: `16Σv_b²ρ̄ ≪ η²τ²k`, `4Σv_bs_1 ≤ 4max v·S_1`, `S_1 ≍ τ²k` ⇒ `max_b v_b ≪ η²`; in mean `v_b ≤ F̄_b`, `E_0F̄_b ≤ (1+θ)3σ_G²(1+K_0')F_1(ℓ)/β + remainders` (`PL@P:110-111`, conditional on (G_0[ℓ]));
- `(ℓ−1)²t²t♭²k ≤ τ⁴k`: `C_0τ⁴k` type;
- `(ℓ/2)²TrΠW²Π`: fine plaquettes, no `(1−P)` factor: `t ≳ 30u_0/(η√(cε))` (`LZ@P:115`);
- `c_ℓ²‖(1−T_μ)²Π‖²`, `ℓ²Λ_2`: second-order covariant smoothness; deterministic coercivity is first order (`LMC@P:60-67`) and Prop B (`LMC@P:71-79`) + Cauchy–Schwarz `‖(−Δ)Π‖²_HS ≥ (TrΠ(−Δ)Π)²/k` give a first-order curvature floor.
⇒ Proposition R closes (Z_mean) for no `t ≤ u_0`. [N]: pieces `‖ZW‖² := ‖½(D̄^a_WQ−ℓQD_W)Π‖²`, `‖ZS‖² := ‖(ℓ/2)QV_pol(1−S)Π‖²`, `‖ZDD‖²` exceed `‖Z♭_aΠ‖²` by `≤ 22` (rough), `≤ 210` (free: `ZW`, `ZDD` each `τ⁴`, sum `τ⁶`), `≤ 8.7·10³` (§5 fields; `ZS/k = 7.3·10^{−3}`, `ZW/k = 4.9·10^{−3}`, `τ`-independent at `A = 1`).

### 3.1 Resolvent sandwich for `Z♭_a`
`QQ* = 1`, `[chir,Q] = 0`, `H = chir(D_W−1)`, `H̄^a = chir(D̄^a_W−1)`:
`(H̄^a−it)^{-1}Q − Q(H−it)^{-1} = (H̄^a−it)^{-1}chir(QD_W − D̄^a_WQ)(H−it)^{-1}` ⇒
`D̄^aQ − QD = (2π)^{-1}chir∫R̄^a_t chir(QD_W − D̄^a_WQ)R_tdt`, `‖(D̄^aQ − QD)φ‖² ≤ (4πμ̄)^{-1}∫‖(QD_W − D̄^a_WQ)R_tφ‖²dt` (A3 (ii));
`Z♭_a = (D̄^aQ − QD) − (ℓ−1)QD(1−D)(1+(ℓ−1)D)^{-1}`.
Low modes: `QD_W − D̄^a_WQ ≈ (1−ℓ)Qγ·∇` ⇒ both terms `O(τ)`; the bound gives `‖Z♭_aΠ‖² ≤ Cτ²k`, not `≪ η²τ²k`. Rescaling `sgn(cH̄^a) = sgnH̄^a`: `c = ℓ^{-1}` matches derivatives, leaves mass mismatch `(1−ℓ^{-1})chirQ = O(1)`. ⇒ the sandwich (Prop L') applies to coarse–coarse differences only (Corollary `LZ@P:78`, `SL@P:66-72`); it does not reach `Z♭_a`.

---

## 4. Obstruction: (R1) as stated in `LZ@P:121` is false

### 4.1 Field class `𝓘_ℓ` (exact)
`U_0(x) = exp(iθ(x mod ℓ)σ_3)` (`U(1) ⊂ SU(2)`; 2D toy: `e^{iθ}`), `Σ_{a<ℓ}θ(a, x_⊥) = 0` for every `x_⊥`, `U_ν = 1` (`ν ≠ 0`), any gauge transform.
Every closed loop that is a union of full-period `x_0`-runs and pairs of `ℓ`-translates (all `C_y`, any translation-covariant tree, all coarse plaquettes of `Ū`): holonomy `1`.
⇒ `g_b(y) ≡ 1`, `m_b = 1`, `ε_b = v_b = w_b = ν_b = 0`, `Ū^a = Ū ≃ 1`: every `ω^a_b` built from `ℓ`-scale holonomies vanishes; fine plaquettes `θ(a,x_⊥) − θ(a,x_⊥+ν̂) ≠ 0`.
`ψ` eigenvector of `D`, `D♭ψ = λ♭ψ`, `D̄^a` normal ⇒
**`‖Z♭_aψ‖ = ‖(D̄^a − λ♭)Qψ‖ ≥ dist(λ♭, spec D̄^a)·‖Qψ‖`.**

### 4.2 [N] witness (`vel.py`; 2D, `ℓ = 3`, `θ = A sin(2πa/3+0.3)cos(2πx_1/3)`, rms fine plaquette `0.866A`; `ε_b, v_b ≤ 1.5·10^{−15}`; eigen-residual `≤ 7.6·10^{−15}`), mode `i = 2` of the lowest cluster:

| `N` | `A` | `τ = |λ♭|` | `dist(λ♭, specD̄^a)` | `‖Qψ‖²` | `‖Z♭_aψ‖²/τ²` | `‖Z♭_aψ‖²/τ⁶` |
|---|---|---|---|---|---|---|
| 18 / 21 / 24 / 27 / 30 / 33 | 1.0 | .264 / .229 / .202 / .180 / .163 / .149 | 5.55 / 6.41 / 6.68 / 6.69 / 6.59 / 6.43 ·10^{−3} | .71–.76 | 3.14 / 5.73 / 8.14 / 10.35 / 12.39 / 14.31 ·10^{−4} | .065 / .209 / .49 / .98 / 1.76 / 2.93 |
| 18 / 24 / 30 / 33 | 1.5 | .285 / .220 / .180 / .165 | 2.74 / 2.60 / 2.42 / 2.34 ·10^{−2} | .50–.56 | 4.6 / 7.4 / 9.9 / 11.1 ·10^{−3} | .70 / 3.1 / 9.4 / 14.8 |
| 18 / 24 / 30 / 33 | 0.5 | .256 / .195 / .157 / .143 | 2.98 / .478 / .315 / .494 ·10^{−3} | .88–.92 | 1.2 / .054 / .037 / .110 ·10^{−4} | .028 / .0038 / .0061 / .026 |

`|λ♭|/|λ♭_free| = 1.041, 1.045, 1.049` (`A = 1`, `N = 18, 24, 30`) ⇒ `c − 1 ≈ 0.05`; `dist/τ = 0.021 → 0.043` (`N = 18 → 33`) increasing towards `|c−1|`; `‖Z♭_aψ‖²/τ²` increasing towards `(c−1)²‖Qψ‖² ≈ 1.9·10^{−3}`; `A = 0.5`: `c−1 ≈ 0.009`, crossing with the free `O(τ²)` relative defect near `τ ≈ 0.17`.
Free reference (`free30.out`): `sup ‖Z♭_aΠ_t‖²_HS/(kτ⁴) = C_0 = 9.86·10^{−3}` (`ℓ = 3,5`, `τ ∈ [0.15, 0.5]`). `rz.py` at `N = 30`: 4 of 40 `𝓘_3` rows (sinusoidal and iid `θ`) have `‖Z♭_aΠ_t‖²_HS > C_0τ⁴k` with all `ℓ`-loop data `≡ 0` (max `za/(kτ⁴) = 1.7·10^{−2}`, `intra_rand A = 1`, `τ = 0.2`).
Statement. For `𝓘_ℓ` at fixed `A`: `‖Z♭_aΠ_t‖²_HS ≥ (c(A)−1)²τ²‖Qψ‖²(1+o(1))` as `N → ∞` at `t` just above the lowest cluster [N, `N ≤ 33`], hence no bound `‖Z♭_aΠ_t‖²_HS ≤ C_0τ⁴k + C_aΣ_bω^a_bρ̄_b` with `ω^a` a function of `ℓ`-scale holonomies holds for any `C_0, C_a`.
Mechanism [H]: homogenization of the `ℓ`-periodic sub-block field: fine low modes have velocity `c(A) ≠ 1` (`c − 1 = O(A²)`), `D♭ ≈ (iγ·cP)/2`, `D(Ū') ≈ (iγ·P)/2` for every coarse `U(1)` field `Ū'`: first order in `τ`, second order in the sub-block curvature, invisible to every loop of the class 4.1.

---

## 5. Corrected target (R1') [N/H]

**(R1')** `‖Z♭_aΠ_t‖²_HS ≤ C_0τ⁴k + C_aΣ_XW̄^a(X)²ρ̄(X) + C_hΣ_b(v_b²ρ̄ + v_bs_1) + C_inτ²Σ_Xω^{in}(X)²ρ̄(X)`,   `ω^{in}(X) := ℓ^{-d}Σ_{p⊂B(X)}‖1−U_p‖²`.
[N] (`fitform.out`; 2D U(1), `N = 30`, `ℓ = 3,5`, ensembles free / flux 2 / area .1 / perim .06 / smooth .1 / `𝓘_3` (sin `A = .5, 1`; iid `A = .5, 1`), 141 rows), `C_h = 0`: `C_0 = 9.86·10^{−3}`, `C_a = 2.36·10^{−2}` (non-`𝓘` rows), `C_in = 2.8·10^{−3}` (`𝓘_3` rows, all other terms `≡ 0`); the four constants together hold on all 141 rows. Witness 4.2 extrapolated (`A = 1`, `ω^{in} = 0.651`, cluster `k = 4`, `Σρ̄ = k − S_1 ≈ 3.27`, `‖Z♭_aψ_{0,2}‖²/τ² → 6·10^{−5}, 1.9·10^{−3}` [D]): `C_in ≳ 2.9·10^{−3}`. Without the last term: fails on `𝓘_3` (§4.2).
`ε_b²ρ̄`, `v_bρ̄` alone (non-`𝓘` rows): `C = 4.8·10^{−2}`; `ΣW̄^a²ρ̄` (coarse plaquettes of `Ū^a`) suffices for flux, area, perimeter, smooth rows.
(Z_mean) with (R1') [D]: `C_aΣW̄^{a2}ρ̄`: coarse input (same type as (R2), (H̄0)–(H̄1)); `C_hΣv_bs_1`: `max v_b ≪ η²`; `C_inτ²E_0Σω^{in2}ρ̄ ≤ (ε/8)(1−δ)η²τ²E_0k` ⟸ `C_inκ_{in}E_0⟨ω^{in2}⟩ ≤ (ε/8)(1−δ)η²`, `κ_{in}` the decorrelation ratio of `LZ@P:102` with `ω^{in2}`: `τ`-independent; `E_0⟨ω^{in}⟩ = O(1/β)` [H] ⇒ no lower bound on `t` from this term.
Open: a proof of (R1') (any constants). Needed: a decomposition of `Z♭_a` in which the Pauli/sub-block parts of `(ℓ/2)QV_pol(1−S)`, `(ℓ−1)QDD♭`, `Q a_ℓ(T)` appear only through `Q`-block averages (`→ W̄^a`) plus `(1−P)Π`-weighted and second-order (`ω^{in2}`) remainders; Proposition R splits them individually (`ZS/za ≤ 8.7·10³` on `𝓘_3`, `≤ 4.2` on flux).

---

## 6. Runs (`guard.sh`: `python3 -I -B`, one thread, kill at 900 MB RSS / 115 s wall; one process at a time)

| command | output | wall | peak RSS |
|---|---|---|---|
| `num0.py` | `num0.out` | 21 s | 28 MB |
| `rz.py 30 3,5 1 free 0 1 0.15,…,0.5` | `free30.out` | 7 s | 487 MB |
| `rz.py 30 3 2 intra {0.5,1.0} 1 0.15,…,0.5` | `intra30_a05.out`, `intra30_a10.out` | 7 s | 486 MB |
| `rz.py 30 3 {8,9} intra_rand {0.5,1.0} 4 0.15,…,0.5` | `ir05.out`, `ir10.out` | 25–26 s | ≤ 707 MB |
| `rz.py 30 3,5 {4,5,6} {perim .06, area .1, smooth .1} 4` | `p06.out`, `a10.out`, `s10.out` | 26–27 s | ≤ 703 MB |
| `rz.py 30 3,5 7 flux 2 1` | `f2.out` | 7 s | 489 MB |
| `vel.py 18,21,24,27,30 3 0.5,1.0,1.5 sin` | `vel_sin2.out` | 49 s | 480 MB |
| `vel.py 33 3 0.5,1.0,1.5 sin` | `vel33.out` | 46 s | 645 MB |
`agg.py`, `fitform.py`: arithmetic (`agg.out`, `fitform.out`). Largest array `2178²` complex (76 MB).
