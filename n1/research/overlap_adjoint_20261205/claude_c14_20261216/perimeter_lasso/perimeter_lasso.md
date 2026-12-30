Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 0e06889. Distinct (non-Anthropic) analytic review requested.

# (R3): perimeter-type mean and tails for the lasso mismatch; free field exact, μ_0 conditional, threshold in Theorem Z1

Keys. `P` = `0e06889` (PR #600 head, read-only clone, branch `work/305-claude-c14-regime-finetags`). `CC` = `n1/research/overlap_adjoint_20261205/claude_c14_20261216/`.
`LZ` = `CC/lemma_Z_mean/lemma_Z_mean.md`, `PB` = `CC/perimeter_block_holonomy.md`, `GD` = `CC/gaussian_domination_gauge.md`, `ER` = `CC/errata_review_604.md`, `WH` = `CC/weighted_holonomy.md`, `RL` = `CC/reference_law/reference_law.md`, `C3` = `CC/clause3_normalization.md`, `RM` = `n1/research/overlap_adjoint_20261205/overlap_rectangle_moments_dec13.md`, `KR` = `CC/kappa_regime.md` (all `@P`).
[N] numerical, [H] heuristic, [D] derived here; unmarked = proved here or imported. Files `c14/R3/`: `lasso.py` (module), `run_f1.py`, `run_f2.py`, `fit.py`, `numbers.py`, checks `t_check.py`, `t_f2brute.py`, `t_hierbuild.py`, `guard.sh` (copy of `c14/Z/guard.sh`, time limit wall-clock via `date`); outputs `*.out`, `*.err`.

## 0. Imported

- (J1) `LZ@P:21`: `d = 4`, `ℓ = 3^j`, `τ = ℓt`, `u_0² = log β/β`. `LZ@P:28`: (Z_mean) `λ_Z ≤ (ε/4)(1−δ)η²τ²`, `A_Z ≤ (ε/4)(1−δ)η²τ²·Vt⁴`.
- (J2) `LZ@P:51-57`: `g_μ(y) = Ū_μ(X)^{-1}T(y)U^{(ℓ)}_μ(y)T(y')^{-1}`, `y' = y+ℓμ̂`, `m_μ = ℓ^{-d}Σ_yg_μ(y)`, `Ū^a = Ūm/|m|`, `ε_b = ‖AdŪ_b − AdŪ^a_b‖ ≤ 4ℓ^{-d}Σ_y‖1−g_b(y)‖`, `ε_b² ≤ 16ℓ^{-d}Σ_y‖1−g_b(y)‖²`. `LZ@P:64`: `n_M ≤ 12j`. `LZ@P:77-78`: `α_0 = log(1+1/16)`, `S = 2coth(α_0/2)^d = 2.37·10⁶`, `‖[D(Ū)−D(Ū^a)]QΠ_t‖²_HS ≤ 4dSΣ_bε_b²ρ̄_b`, `ρ̄_b ≤ 12S`, `Σ_bρ̄_b ≤ dS(k−S_1)`.
- (J3) `LZ@P:84-92` Theorem Z1: `λ_1 = 64d²S²a_σG_M/β`, `A_1 ≤ 1.58·10⁸jS²CVσ/β + O(jS²Ve^{−Vσ})`, `σ = β^{−1−1/440}`; use `λ_1 ≤ (ε/8)(1−δ)η²τ²`. `LZ@P:102-106` (§3.3), `LZ@P:117-122` ((R1)–(R4)).
- (J4) `WH@P:11` (B1), `WH@P:30-31`: `π_x = ∏_{s=j−1}^{0}e_1^{δ^{(s)}_1}⋯e_4^{δ^{(s)}_4}`, `c_x = e_1^{x_1}⋯e_4^{x_4}`. `CC/coarse_gate/coarse_gate.md@P:207` (via `LZ@P:19`): `Ū` = straight root-to-root line.
- (J5) `PB@P:18` conventions (`U = exp(ia·σ)`, `G = Δ^{-1}` on `ℤ⁴`, `G(x) = ∫_0^∞Π_μe^{−2t}I_{x_μ}(2t)dt`, `V_1(C) = ⟨j,Gj⟩`). `PB@P:26-29`: `1−⟨½TrW(C)⟩ = (3/2β)V_1(C) + O(β^{−2})`. `PB@P:33-35`: `Σ_nG(ne_1+v) = G_3(v_⊥) ≤ G_3(0) = 0.2527310099`. `PB@P:41`: `V_1(d×d)`. `PB@P:54` (fermion weight, [H], relative `O(1/β)`). `PB@P:112-118` Lemma 4.2. `PB@P:124-131` Lemma G, G_V. `PB@P:133-138` Thm 5.1. `PB@P:140-158` Thm 5.2. `PB@P:175-182` Prop 6.2. `PB@P:88-93` Prop 3.2.
- (J6) `GD@P:41-45` Prop 1.3 (no global convexity). `GD@P:68-73` Prop 2.3 (`⟨j,M^{-1}j⟩ ≤ V_1` for closed `j`, every slice). `GD@P:91-102` Props 3.1–3.2 (G uniform in boundary data false). `GD@P:129-136` Prop 3.5 (`p_0` only via (F_B,p) or `e^{−Vσ'}` events; (F_B,p) open). `GD@P:142-148` Thm 4.1, `GD@P:160-173` Cor 4.3 (box, `b ≡ 1`, Wilson, `L ∈ {4,6,8}`, `β ≥ β_0(L) ∈ [4.64·10¹², 5.59·10¹⁶]`). `GD@P:194-196` §5.2.
- (J7) `ER@P:28` (block-root sublattice moments), `ER@P:39` (one common gauge per box).
- (J8) `RL@P:42`: `λ := β + 2κ_w`; `RL@P:50`: `2κ_w = 236193.3`; `RL@P:56`: `λ ≥ 57597` [R]. `KR@P:43`: `B_T`: `β_N = (3/π²)log N + (1/π²)log log N + β_* + o(1)`.
- (J9) `RM@P:24-25`: `H` = largest power of 2 `≤ √β/log β`; `RM@P:31-41` (rectangle tails (1), `1 ≤ d,l ≤ 2H`).
- (J10) `C3@P:85`: `p_c/p_0 = det(1+x²Y²)^{1/4} ≥ 1`; `C3@P:100`: `Z_c/Z_0 = E_0[det(1+x_c²Y_c²)^{1/4}] + …`.

Notation. `C_y = C_{b,y}`: closed loop `r →π_y→ y →e_μ^ℓ→ y' →(τπ_y)^{-1}→ r' →e_μ^{−ℓ}→ r` (`τ` = translation by `ℓμ̂`), current `j_y = 1_{π_y} + 1_{[y,y']} − τ1_{π_y} − 1_{[r,r']}`, `∂j_y = 0`; `g_b(y) = P(C_y)` up to cyclic conjugation (J2). `J̄_b := ℓ^{-4}Σ_{y∈B(X)}j_y` (closed). `F_1(ℓ) := ℓ^{-4}Σ_yV_1(C_y)`, `F_2(ℓ) := ⟨J̄_b,GJ̄_b⟩`, `f_i := F_i/ℓ`, `v_max := max_yV_1(C_y)/ℓ`. `F̄_b := ℓ^{-4}Σ_y‖1−g_b(y)‖²`. `m = m_0 + im⃗·σ`. `Ā_b := ⟨J̄_b,a⟩ = ℓ^{-4}Σ_yA(C_y)`.

---

## 1. Free field, leading order (exact)

### 1.1 Gaussian model
`RL@P:42`: `−log W_β(U) = const + (λ/2)(2−TrU) + O((2−TrU)²)`, `2−TrU = |θ|²+O(θ⁴)` ⇒ quadratic action `(λ/2)Σ_p|(curl a)_p|²`, per colour component; Feynman kernel `G/λ` (Hodge, `GD@P:53`). `A(C) = ⟨j,a⟩`, closed `j` ⇒ gauge invariant, `A ~ N(0, (V_1(C)/λ)1_3)`.
`‖1−g‖² = 2−2g_0 = |A|² + O(|A|⁴)` ⇒
`E_ν‖1−g_b(y)‖² = 3V_1(C_y)/λ + O(λ^{−2})`,   `E_νF̄_b = 3F_1(ℓ)/λ + O(λ^{−2})`.   (1.1)
Tail, leading order: `P_ν(‖1−g_b(y)‖² > s) = P(χ²_3 > λs/V_1(C_y))(1+o(1))`, `P(χ²_3 > x) = 2Φ̄(√x) + (2x/π)^{1/2}e^{−x/2}`.

### 1.2 Exact identities for `ε_b` (every field)
`g ∈ SU(2)`: `‖1−g‖² = (1−g_0)² + |g⃗|² = 2 − 2g_0` ⇒
`m_0 = 1 − F̄_b/2`.   (1.2)
`V := m/|m| = cos φ + i sin φ n·σ`, `|sin φ| = |m⃗|/|m|`; `Ad V` = rotation by `2φ` ⇒ `‖1 − Ad V‖ = 2|sin φ|`; `ε_b = ‖AdŪ(1 − Ad V)‖` ⇒
`ε_b = 2|m⃗|/|m|`  (exact, `m ≠ 0`);   `F̄_b < 2` ⇒ `ε_b ≤ 2|m⃗|/(1 − F̄_b/2)`.   (1.3)
`|g⃗(y) − A(C_y)| ≤ ‖g(y) − 1 − iA(C_y)·σ‖ =: δ_y` ⇒ `|m⃗ − Ā_b| ≤ δ̄_b := ℓ^{-4}Σ_yδ_y`.   (1.4)
Gaussian, leading order: `m⃗ = Ā_b + O(a²)`, `Ā_b ~ N(0,(F_2/λ)1_3)` ⇒
`E_νε_b² = 12F_2(ℓ)/λ + O(λ^{−2})`  (vs the bound route (J2): `E_ν16F̄_b = 48F_1/λ`).   (1.5)
`F_2 ≤ F_1` (`‖ℓ^{-4}Σ_yG^{1/2}j_y‖² ≤ ℓ^{-4}Σ_y‖G^{1/2}j_y‖²`).

### 1.3 Lemma 1.1 (deterministic perimeter bound, rigorous)
`q` a path that is a concatenation of `m` coordinate-monotone pieces, `|q|` its length, `j_q` its current (any signs). Then `⟨j_q,Gj_q⟩ ≤ mG_3(0)|q|`.
Proof. `G > 0`, `⟨j,Gj⟩ ≤ Σ_{e∈q}Σ_{e'∈q, e'∥e}G(x_e − x_{e'})`. Within one monotone piece the `ν`-edges have distinct `ν`-coordinates. `I_k(2t) ≤ I_0(2t)` ⇒ `G(ne_ν + v) ≤ G(ne_ν)`. ⇒ per piece `Σ_{e'}G ≤ Σ_{n∈ℤ}G(ne_ν) = G_3(0)` (J5). ∎
`π_y` monotone (all `δ^{(s)}_ν ≥ 0`, J4), `[y,y']`, `[r,r']` straight ⇒ `C_y` and every subpath `q ⊂ C_y`: `m ≤ 4`:
`V_1(C_y) ≤ 4G_3(0)|C_y|`, `|C_y| ≤ 2|π_y| + 2ℓ ≤ 10ℓ − 8` ⇒ `v_max < 40G_3(0) = 10.11`; `E_y|C_y| ≤ 6ℓ` ⇒ `f_2 ≤ f_1 < 24G_3(0) = 6.07`;   `⟨1_q,G1_q⟩ ≤ 4G_3(0)|q|`.   (1.6)
Rectangles (`PB@P:28`, `S_opp > 0`, `S_self(d) < dG_3(0)`): `V_1(d×l) < 2G_3(0)(d+l)`.

### 1.4 Numerics [N] (`lasso.py`; Bessel representation of `G`; Gauss–Legendre in `log t` on `[10^{−6}, 400ℓ²]`, dipole tail `‖D‖²/(64π²T²)`)
Checks: squares `V_1(d) = 0.500000, 1.369312, 3.261484, 7.167860, 31.149865` (`d = 1,2,4,8,32`) = `PB@P:41` to all printed digits, independent of `n_t ∈ {150,250}` and `T ∈ {50,400,4000}d²` (`t_check.out`); segment method = field method on a lasso (`2.864815`) and on `J̄` (`ℓ = 3`: `0.853286`, 594 segments, `t_f2brute.out`); hierarchical `J̄` builder = explicit sum (`ℓ = 9`, diff `1.2·10^{−13}`, `t_hierbuild.out`); `∂J̄ = 0` (`≤ 1.6·10^{−16}`); `F_2(24)` identical for `n_t = 64, 96, 140`.
Hierarchical paths (the actual `Q`, J4), `μ` = coarse direction (`0` = axis 1):

| `ℓ` | `f_1` (`μ=0,1,2,3`) | `v_max` (max over `μ`) | `f_2` (`μ=0,1,2,3`) |
|---|---|---|---|
| 3 | .6913, .7461, .7461, .6913 | 1.326 | .1780, .2457, .2730, .2844 |
| 9 | 1.0286, 1.1154, 1.1337, 1.1102 | 1.949 | .2109, .3040, .3363, .3477 |
| 27 | 1.1971, 1.2984, 1.3277, 1.3258 | 2.260 | .2186, .3236, .3590, .3709 |
| 81 | 1.2797, 1.3875, 1.4224, 1.4293 | 2.408 | — |

`ℓ = 3, 9`: all `y`; `ℓ = 27, 81`: `3·10⁴` uniform `y` (sem `≤ 0.15`) plus `y = (ℓ−1)^4`; `v_max` attained at `y = (ℓ−1)^4`.
Canonical paths `c_y` (one-level tree), `ℓ = 2..32` (`f1_canon_{a,b,c}.out`, `f2_canon_{a,b}.out`): `f_1(32) = 1.1763, 1.3931, 1.3931, 1.1763`; `f_2(32) = .1803, .3980, .4096, .4107`.
Fits `F = c_1ℓ + c_0log ℓ + c` (`fit.out`, canonical `ℓ ≥ 8`; hierarchical all points):

| | `μ` | `c_1` | `c_0` | `c` | max res. |
|---|---|---|---|---|---|
| `F_1` canon | 0 / 1 / 2 / 3 | 1.2613 / 1.5171 / 1.5163 / 1.2616 | −.386 / −.660 / −.641 / −.407 | −1.34 / −1.66 / −1.70 / −1.30 | `4·10^{−2}` |
| `F_2` canon | 0 / 1 / 2 / 3 | .1674 / .4217 / .4206 / .4205 | .155 / −.094 / .040 / .035 | −.12 / −.43 / −.49 / −.44 | `4·10^{−4}` |
| `F_1` hier (3,9,27,81) | 0 / 1 / 2 / 3 | 1.337 / 1.449 / 1.488 / 1.502 | −.83 / −.89 / −.95 / −1.05 | −1.00 / −1.11 / −1.16 / −1.26 | `6·10^{−2}` |
| `F_2` hier (3,9,27) | 0 / 1 / 2 / 3 | .2199 / .3335 / .3714 / .3841 | .041 / −.002 / −.019 / −.026 | −.17 / −.26 / −.27 / −.27 | exact |

Identification of `c_1` [N, D]:
- `F_1`: `c_1 = G_3(0)·E_y|C_y|/ℓ`; canonical `E|C_y| = 2Σ_{ν≠μ}E y_ν + 2ℓ = 5ℓ − 3` (`μ` first/last axis: the `μ`-runs of `π_y`, `τπ_y` cancel against `[r,r']`, `[y,y']`), `= 6ℓ − 4` (`μ` middle): `5G_3(0) = 1.2637`, `6G_3(0) = 1.5164` vs fits `1.2613–1.2643`, `1.5163–1.5206`.
- `F_2`: `c_1 = G_3(0)·ℓ^{-1}Σ_{coordinate lines through r, r'}Σ_eJ̄_e²` (line self-energy; diffuse part `O(log ℓ)`). Canonical `μ = 0`: tent `(k+1)/ℓ` on the root axis, `Σ ≈ 2ℓ/3` ⇒ `(2/3)G_3(0) = 0.1685` (fit `0.1674`); `μ ≥ 1`: `[r,r']` with weight `−1` (`ℓ`) plus axis-1 tents `(ℓ−1−k)/ℓ` at `r`, `r'` (`2ℓ/3`) ⇒ `(5/3)G_3(0) = 0.4212` (fits `0.4205–0.4217`). Source: the straight line of `Ū` (J4) against the averaged tree trunk.
⇒ 4D perimeter law: `F_1 ≍ 1.2–1.5ℓ`, `F_2 ≍ 0.17–0.42ℓ`, `log ℓ` coefficient `O(1)`, no `ℓ²`, no `ℓlog ℓ`.
Leading order, `ℓ ≤ 81`: `E_νF̄_b ≤ 4.29ℓ/λ`, `E_νε_b² = 12F_2/λ ≤ 4.45ℓ/λ` (hier, `ℓ = 27`), `≤ 5.06ℓ/λ` (canonical asymptote); area-type input (`LZ@P:102`): `E_0⟨ε²⟩ ≤ 8.6·10³Cℓ²/β`.

### 1.5 Rectangle route (deterministic reduction)
`‖1−g‖ ≤ Σ_{i≤n_M}c_{R_i}` (J2); fixed weights `w_i = V_1(R_i)^{1/2}`, Cauchy–Schwarz:
`‖1−g‖² ≤ (Σ_iV_1(R_i)^{1/2})·Σ_ic_{R_i}²/V_1(R_i)^{1/2}`.
Input `E c_R² ≤ C_PV_1(R)/β` per rectangle ⇒ `E‖1−g‖² ≤ C_P(Σ_iV_1(R_i)^{1/2})²/β ≤ C_Pn_MΣ_iV_1(R_i)/β < C_P(12j)²·4G_3(0)ℓ/β = 145.6C_Pj²ℓ/β` (`d_i + l_i ≤ 2ℓ`).
Gaussian: `C_P = 3`: `437j²ℓ/λ` vs direct loop `3v_maxℓ/λ ≤ 7.3ℓ/λ`: rectangle splitting loses `≍ j² ≍ (log ℓ)²`; with the area weights `√A_i` of `LZ@P:65` and perimeter inputs: `s_MΣ_iV_1(R_i)/√A_i ≍ ℓ^{3/2}` [H, level-`s` rectangles `3^s × O(ℓ)`].

---

## 2. Transfer to μ_0

### 2.1 Status of the tools (all `@P`)
- Area-type, proved: rectangle tails (1) on `E_RM` (`RM@P:31-41`) ⇒ `E_0⟨ε²⟩ ≤ 8.6·10³Cℓ²/β` (`LZ@P:102`), Theorem Z1 (J3).
- Perimeter, conditional only: `PB@P:133-158` (Thms 5.1–5.2, on G / G_V; `ER@P:39`: one common gauge per box).
- Methods with only (K4)-type input cannot give perimeter (`PB@P:88-93`).
- BL: no global convexity (`GD@P:41-45`); truncated BL proved for the box ensemble with `b ≡ 1`, Wilson weight, `L ≤ 8`, `β ≥ 5.59·10¹⁶` at `L = 8` (`GD@P:160-173`). Lasso box side `2ℓ+2` ⇒ `ℓ = 3` only (`L = 8`); not `μ_β`, not `μ_0`, not collar.
- G uniform in boundary data: false (`GD@P:91-102`) ⇒ box-by-box Markov reduction gives no G; G is a statement on the unconditioned law.
- `p_0`: no semiconvexity [H] (`GD@P:135`); enters only through (F_B,p) (open) or events of failure `e^{−Vσ'}` (`GD@P:129-136`).
- `p_0 ≤ p_c` (J10): `E_0F ≤ (Z_c/Z_0)E_cF`, `F ≥ 0`; needs `sup_NZ_c/Z_0 < ∞` (G0, open) and the same bound under `μ_c` (`p_c` equally non-local). No gain.
- RP: gauge sector only; joint RP open (`PB@P:188`).
⇒ Sharpest proved bound under `μ_0`: area-type, `E_0ℓ^{-4}Σ_y‖1−g_b(y)‖² ≤ 32CG_M/β ≤ 8.6·10³Cℓ²/β` (`LZ@P:102`), tails (1) of `RM@P:31-41` per rectangle on `E_RM`. No unconditional perimeter statement.

### 2.2 Exact conditional input (G_0[ℓ])
Box `B_b := r + {0,…,2ℓ}_μ × {0,…,ℓ}³` (contains all `C_y`, `y ∈ B(X)`). There is a measurable gauge `U ↦ g_b(U)` on `B_b` such that the Lie coordinates `a` of `U^{g_b}` satisfy, for all `s ∈ 𝒮_b`,
`log E_{μ_0}exp⟨s,a⟩ ≤ (σ_G²/2β)⟨s,Gs⟩ + K_0`,
`𝒮_b^{(1)} := {u1_q: q ∈ Q(C_y), y ∈ B(X), u ∈ ℝ³}` (dyadic subpaths, one common gauge), `𝒮_b^{(2)} := 𝒮_b^{(1)} ∪ {uJ̄_b}`.
= `PB@P:126-127` (Lemma G) with `μ_β → μ_0`, single box, minimal form; no joint form (`μ_0` translation invariant under all fine translations, `PB@P:157` Step 6 ⇒ `E_0f(C_y at r) = E_0f(C_y at any site)`; `ER@P:28` does not arise in mean).
Gaussian model: true with `σ_G = 1`, `K_0 = 0`, `β → λ` (`PB@P:131`; closed `J̄`: every slice `≤ F_2`, `GD@P:68-73`).
Gauge-invariant minimal form (GI[ℓ]): `E_0exp(c_*βε_b²/F_2(ℓ)) ≤ K_1` (route 2), resp. `E_0exp(c_*β‖1−g_b(y)‖²/V_1(C_y)) ≤ K_1` for all `y` (route 1). (GI) is what the layer cake in §3 uses; (G_0) ⇒ (GI) on the good event (Thm 2.1 proof).

### 2.3 Theorem 2.1 (lasso, mean and tails; conditional on (G_0[ℓ]), floor-free)
`n := 10ℓ`, `L_n := ⌈log₂n⌉ + 1`, `p ≥ 1`, `K := 24pσ_G²G_3(0)`, `κ_K := K log β/β`, `0 < θ ≤ 1`. If `4κ_KnL_n² ≤ 1`:
(a) `E_0‖1−g_b(y)‖² ≤ (1+θ)3σ_G²(1+K_0')V_1(C_y)/β + (1+θ^{-1})4κ_K²n²L_n² + 48e^{K_0}nβ^{−p}`;
`E_0F̄_b ≤ (1+θ)3σ_G²(1+K_0')F_1(ℓ)/β + (same remainders)`, `F_1 ≤ 1.43ℓ` [N, `ℓ ≤ 81`], `< 6.07ℓ` (1.6).
(b) tails: `P_0(‖1−g_b(y)‖ > r + 2κ_KnL_n) ≤ 6e^{K_0}exp(−βr²/(6σ_G²V_1(C_y))) + 12e^{K_0}nβ^{−p}`; `Z_y := β|A(C_y)|²/(8σ_G²V_1(C_y))`: `E_0e^{2Z_y} ≤ 2^{3/2}e^{K_0}`, `E_0[Z_y1_{Z_y≥a}] ≤ 2^{3/2}e^{K_0−1}e^{−a}` (no floor).
(c) route 2 (`𝒮^{(2)}`): `E_0ε_b² ≤ 4.27[(1+θ)3σ_G²(1+K_0')F_2(ℓ)/β + (1+θ^{-1})4κ_K²n²L_n²] + 48e^{K_0}nℓ⁴β^{−p}`, `F_2 ≤ 0.42ℓ` [N]; `P_0(ε_b > 2.07(r + 2κ_KnL_n)) ≤ 6e^{K_0}e^{−βr²/(6σ_G²F_2)} + 12e^{K_0}nℓ⁴β^{−p}`.
Proof. `q ⊂ C_y`: per component proxy `v_q = σ_G²⟨1_q,G1_q⟩/β ≤ 4σ_G²G_3(0)|q|/β` (1.6); `P(|A(q)|² > κ_K|q|) ≤ 6e^{K_0}exp(−κ_Kβ/(24σ_G²G_3(0))) = 6e^{K_0}β^{−p}`; `#Q ≤ 2n−1` ⇒ `P(𝒢_y^c) ≤ 12e^{K_0}nβ^{−p}`. On `𝒢_y`: `PB@P:115` (Lemma 4.2(iii)) ⇒ `δ_y ≤ 2κ_KnL_n`; `‖1−g‖² ≤ (|A|+δ)² ≤ (1+θ)|A|² + (1+θ^{-1})δ²`; `E|A|² ≤ 3v_C(1+K_0')` (`PB@P:138`); `𝒢^c`: `‖1−g‖² ≤ 4`. (b): sub-Gaussian tail per component; `e^{2Z} = E_g exp((β/(2σ_G²V_1))^{1/2}g·A)`, Tonelli (`PB@P:152`); `Z1_{Z≥a} ≤ e^{−a}e^{2Z}·Ze^{−Z} ≤ e^{−a−1}e^{2Z}`. (c): on `𝒢_X := ∩_y𝒢_y`: `|A(C_y)|² ≤ κ_Kn ≤ 1/(4L_n²)`, `δ_y ≤ 1/(2L_n)` ⇒ `F̄_b ≤ L_n^{−2} ≤ 1/16` ⇒ (1.2) `m_0 ≥ 31/32`; (1.3), (1.4); `E|Ā|² ≤ 3σ_G²(1+K_0')F_2/β` (`s = uJ̄_b`); `ε_b ≤ 2` on `𝒢_X^c`. ∎
Range: `4κ_KnL_n² ≤ 1` ⇔ `ℓL_n² ≤ β/(40K log β)`; perimeter term dominates `4κ_K²n²L_n²` iff `400K²(log β)²ℓL_n² ≪ 3σ_G²f_1β`.

### 2.4 Event version (G_V + `PB@P:149-157`), floors
Same as `PB@P:140-158` with `C → C_y`, `R = 4ℓ` (`R | N` for `N = 32·3^i`, `i ≥ j`): on `E_P`, `⟨Z_y1{Z_y ≥ h}⟩ ≤ 9e^{−h} + 2R⁴σ' = 9e^{−h} + 512ℓ⁴σ'`, `σ' ≥ 8C_{K2}s`, `s = β^{−221/220}`. Floor intrinsic for every event of failure `< ½e^{−Vσ'}` (`PB@P:177-182`, Gaussian model). Not intrinsic in mean (1.1).

### 2.5 Collar stiffness
If (G_0) holds with the collar-Gaussian proxy, every `σ_G²/β` above becomes `σ_G²/λ`, `λ = β + 2κ_w ≥ 57597` (J8); on `B_T` (`β = (3/π²)log N + …`) `λ = 2.36·10⁵(1 + O(log N/10⁵))`. Fermion weight: relative `O(1/λ)` at one loop [H, `PB@P:54`].

---

## 3. Theorem Z1 with perimeter input; thresholds

### 3.1 First-order coefficient
Route 1 (`ε_b² ≤ 16F̄_b`, J2; Thm 2.1(a,b); `F_y ≤ (1+θ)(8σ_G²V_1(C_y)/β)(a + Z_y1_{Z_y>a}) + (1+θ^{-1})δ_y²` on `𝒢_y`):
`λ_1^{(1)} = 4d²S²·16·(1+θ)8σ_G²af_1ℓ/β = 8192(1+θ)σ_G²S²af_1ℓ/β`   (old: `64d²S²a_σG_M/β`, `G_M ≤ 268.6ℓ²`; ratio `0.0298(1+θ)σ_G²f_1/ℓ`).
Route 2 (Thm 2.1(c), (1.3)):
`λ_1^{(2)} = 4d²S²·(4/m_0²)(1+θ)8σ_G²af_2ℓ/β = 2048(1+θ)σ_G²S²af_2ℓ/(m_0²β)`.
Remainders `δ²`: `+4d²S²·16(1+θ^{-1})4κ_K²n²L_n²` (route 1) — contributes `t ≥ 1.81·10³SKL_n(log β)(1+θ^{-1})^{1/2}/(βη(ε(1−δ))^{1/2})`, `≪ β^{−1/2}` for large `β`.
(Z_mean), `λ_1 ≤ (ε/8)(1−δ)η²ℓ²t²`:
`t ≥ t_λ^{(1)} := 256Sσ_G((1+θ)af_1)^{1/2}/(η(ε(1−δ)ℓβ)^{1/2})`,   `t ≥ t_λ^{(2)} := 128Sσ_G((1+θ)af_2)^{1/2}/(m_0η(ε(1−δ)ℓβ)^{1/2})`.
`256S = 6.07·10⁸` (old `1486S = 3.52·10⁹`, `ℓ`-independent). `t_λ ∝ ℓ^{−1/2}u_0(a/log β)^{1/2}`.

### 3.2 Additive term: the event floor fixes `t ≳ β^{−1/3}` [D]
(Z_mean) requires `A ≤ (ε/4)(1−δ)η²ℓ²t⁶V`.
Theorem Z1 as stated (J3): `A_1/V ≈ 1.58·10⁸jS²Cσ/β` ⇒
`t ≥ t_A := [6.32·10⁸jS²C/(ε(1−δ)η²ℓ²)]^{1/6}β^{−1/3−1/2640} = 3.91·10³(jC/(ε(1−δ)η²ℓ²))^{1/6}β^{−1/3−1/2640}`;
`t_A/u_0 ≍ β^{1/6}(log β)^{−1/2} → ∞`: Theorem Z1 is usable only for `t ≥ max(t_λ, t_A)`; `LZ@P:92,117` state only `t_λ`.
Perimeter, event version (§2.4): `A_1^{(1)} = 98304(1+θ)σ_G²v_maxS²V(9e^{−a} + 512ℓ⁴σ')/(βℓ³)` ⇒ floor `t ≥ [2.73·10²¹·8C_{K2}(1+θ)σ_G²v_max/(2.41ε(1−δ)η²ℓ)]^{1/6}β^{−441/1320}` (`v_max = 2.41`, `numbers.out`).
⇒ With event-transferred tails (area (1) or perimeter G_V) no `t ≤ β^{−1/2}`, and no `t ≤ u_0`, for any `ℓ` (`LZ@P:106`, layer-cake bullet, needs this correction). A window needs floor-free mean tails: Thm 2.1(b), i.e. (G_0[ℓ]) (or (GI[ℓ])), allowed floor `φ ≤ ε(1−δ)η²ℓ⁵/(3.93·10⁵(1+θ)σ_G²v_maxS²β²)` at `t = β^{−1/2}`.

### 3.3 Window under (G_0[ℓ]) (floor-free)
`A_1^{(1)} = 98304(1+θ)σ_G²v_maxS²V·2^{3/2}e^{K_0−1}e^{−a}/(βℓ³) + 4dS·12S·64·(dV/ℓ⁴)·12e^{K_0}nβ^{−p}`;
`A_1 ≤ (ε/8)(1−δ)η²ℓ²t⁶V` at `t = β^{−1/2}` ⇐ `a = 2log β + log(7.86·10⁵(1+θ)σ_G²v_maxS²·2^{3/2}e^{K_0−1}/(ε(1−δ)η²ℓ⁵))`, `p = 3 + log(4.72·10⁷S²e^{K_0}/(ε(1−δ)η²ℓ⁵))/log β`.
`t_λ < β^{−1/2}` ⇔
route 1: `ℓ > ℓ_1 := 65536(1+θ)σ_G²S²af_1/(ε(1−δ)η²) = 3.69·10¹⁷f_1·(1+θ)σ_G²a/(ε(1−δ)η²) = 5.27·10¹⁷(1+θ)σ_G²a/(ε(1−δ)η²)` (`f_1 = 1.43`);
route 2: `ℓ > ℓ_2 := 16384(1+θ)σ_G²S²af_2/(m_0²ε(1−δ)η²) = 3.42·10¹⁶(1+θ)σ_G²a/(m_0²ε(1−δ)η²)` (`f_2 = 0.371`, hier);
mean + decorrelation `κ` (`LZ@P:103-105`, `E_0⟨ε²⟩` from Thm 2.1(c)): `ℓ > ℓ_3 := 6144κ(1+θ)σ_G²(1+K_0')S²f_2/(m_0²ε(1−δ)η²) = 1.46·10¹⁶κ(1+θ)σ_G²(1+K_0')/(m_0²ε(1−δ)η²)` (`f_2 = 0.42`).
Below `u_0` (route 1): `ℓ > ℓ_1·log β/a`.
Window: `t ∈ [t_λ, β^{−1/2}]`, `t_λ = β^{−1/2}(ℓ_i/ℓ)^{1/2}`, for `ℓ = 3^j ∈ (ℓ_i, 2H+1]`, `2H+1 ≤ 2√β/log β + 1` (J9); also `4κ_KnL_n² ≤ 1` (satisfied there).
Smallest `β` with a nonempty window (`ε = η = σ_G = 1`, `θ, δ → 0`, `K_0 = 0`, `m_0 = 1`; `numbers.out`):
route 1: `log β = 96.5` (`β = 8.1·10⁴¹`), `2H+1 = 1.8·10¹⁹`, `ℓ ≥ 3^j = 1.2·10¹⁹`, `a = 17.1`;
route 2: `log β = 92.5` (`β = 1.5·10⁴⁰`), `2H+1 = 2.3·10¹⁸`, `ℓ ≥ 1.4·10¹⁸`, `a = 20.1`.
`B_T` (J8): `log N ≈ (π²/3)β ≈ 2.7·10⁴²` (route 1). With `ℓ ≤ ℓ_max ≍ ε^{1/2}(β/log β)^{1/4}` (`LZ@P:106`) in addition: `β/log β ≳ (ℓ_i/c_max)⁴` (`c_max` not fixed in the repo). Collar proxy (§2.5): `ℓ_i → ℓ_iβ/λ`; on `B_T` with `β ≤ 10³`: `ℓ_1β/λ ≥ 2.2·10¹²aβ ≫ 2H+1 = 3`.
At every `β` with `H ≤ 2` (`√β/log β < 4`, i.e. `β ≲ 7·10²`) `ℓ ≤ 3`: no window.
Binding constant: `S² = 5.63·10¹²` (Combes–Thomas, gap `2^{−1/2}`, `LZ@P:97`); perimeter removes `ℓ²→ℓ`, not `S²`.

### 3.4 Sharpest statements
- Proved (μ_0): area-type (§2.1); Theorem Z1 usable only for `t ≥ max(t_λ^{old}, t_A)`, `t_A ≍ β^{−1/3−1/2640}`.
- Proved (deterministic): (1.2)–(1.4), Lemma 1.1, (1.6), §1.5.
- Exact at leading order (free field): (1.1), (1.5), §1.4: `E‖1−g‖²`, `Eε_b²` perimeter, `F_1 = c_1ℓ + O(log ℓ)`, `c_1 = G_3(0)E|C_y|/ℓ`.
- Conditional on (G_0[ℓ]) (single box, `μ_0`, mean): Thm 2.1, window §3.3 for `ℓ > ℓ_{1,2}`, `β ≳ 10⁴⁰`.
- Remaining input for (R3): (G_0[ℓ]) or (GI[ℓ]) under `μ_0`; equivalently floor-free mean tails for `β‖1−g_b(y)‖²/V_1(C_y)`. Obstructions to its proof on the present tools: `GD@P:91-102` (no boundary-uniform G), `GD@P:129-136` ((F_B,p) open), `PB@P:88-93` ((K4) dimension-blind), §3.2 (event floors).

---

## 4. Runs (`guard.sh`: `python3 -I -B`, one thread, kill at 900 MB RSS / 115 s wall; one process at a time)

| command | output | wall | peak RSS |
|---|---|---|---|
| `t_check.py` | `t_check.out` | 1 s | 58 MB |
| `t_f2brute.py 3` | `t_f2brute.out` | 2 s | 57 MB |
| `t_hierbuild.py` | `t_hierbuild.out` | 0 s | 63 MB |
| `run_f1.py canon 2..12 30000` / `13..22` / `24..32` | `f1_canon_{a,b,c}.out` | 3 / 11 / 10 s | 93 / 116 / 114 MB |
| `run_f1.py hier 3,9,27,81 30000` | `f1_hier.out` | 17 s | 223 MB |
| `run_f2.py canon 2..24 0,1,2,3 96` / `28,32` | `f2_canon_{a,b}.out` | 7 / 38 s | 203 / 522 MB |
| `run_f2.py hier 3,9,27 0,1,2,3 96` | `f2_hier.out` | 8 s | 360 MB |
| `run_f2.py canon 24 3 {64,140}` | `f2_conv{,2}.out` | 1 / 2 s | 140 / 119 MB |
`fit.py`, `numbers.py`: arithmetic only. Largest array `64×32³` float64 (17 MB). Columns `mean|C|`, `mean(V1/|C|)` of `f1_*.out` use `2Σ_{ν≠μ}y_ν + 2ℓ` (exact for `μ` first/last axis only); not used above.
