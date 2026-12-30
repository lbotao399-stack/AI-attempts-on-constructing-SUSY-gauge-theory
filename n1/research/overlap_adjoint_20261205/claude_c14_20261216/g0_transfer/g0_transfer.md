Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 67c9d09. Distinct (non-Anthropic) analytic review requested.

# G_0[ℓ] by Hölder transfer from the gauge measure: exact transfer inequality, conditional G_0 with variance factor q, obstructions on the proved route

Keys. `P` = `67c9d09dbfa4de77430bd5283368cfddeecb4242` (PR #600 head, read-only clone, branch `work/305-claude-c14-regime-finetags`). `CC` = `n1/research/overlap_adjoint_20261205/claude_c14_20261216/`.
`PL` = `CC/perimeter_lasso/perimeter_lasso.md`, `PB` = `CC/perimeter_block_holonomy.md`, `GD` = `CC/gaussian_domination_gauge.md`, `BFW` = `CC/box_fermion_weight/box_fermion_weight.md`, `HM` = `CC/higher_moments/higher_moments.md`, `SLF` = `CC/single_link_fibre/single_link_fibre.md`, `LW` = `CC/local_wegner/local_wegner.md`, `LZ` = `CC/lemma_Z_mean/lemma_Z_mean.md`, `RM` = `n1/research/overlap_adjoint_20261205/overlap_rectangle_moments_dec13.md` (all `@P`).
[N] numerical, [H] heuristic, [D] derived here; unmarked = proved here or imported. Files `c14/G0/`: `win.py`, `win2.py` (arithmetic only), `guard.sh` (copy of `c14/R3/guard.sh`); outputs `win.out`, `win2.out`, `*.err`.

## 0. Imported

- (J1) `PL@P:100-104`: `G_0[ℓ]`: `log E_{μ_0}exp⟨s,a⟩ ≤ (σ_G²/2β)⟨s,Gs⟩ + K_0`, `s ∈ 𝒮_b^{(1)}` (dyadic subpaths of `C_y`), `𝒮_b^{(2)} = 𝒮_b^{(1)} ∪ {uJ̄_b}`; box `B_b = r + {0,…,2ℓ}_μ × {0,…,ℓ}³`; single box, no joint form (translation invariance, `PB@P:157` Step 6). `PL@P:106`: (GI[ℓ]).
- (J2) `PL@P:108-115` Theorem 2.1 (floor-free, conditional on `G_0[ℓ]`); `PL@P:112` (b): `E_0[Z_y1_{Z_y≥a}] ≤ 2^{3/2}e^{K_0−1}e^{−a}`, `Z_y = β|A(C_y)|²/(8σ_G²V_1(C_y))`.
- (J3) `PL@P:146-156`: `A_1^{(1)}` under `G_0`, `a = 2log β + log(7.86·10⁵(1+θ)σ_G²v_maxS²2^{3/2}e^{K_0−1}/(ε(1−δ)η²ℓ⁵))`; `ℓ_1 = 65536(1+θ)σ_G²S²af_1/(ε(1−δ)η²)`, `ℓ_2 = 16384(1+θ)σ_G²S²af_2/(m_0²ε(1−δ)η²)`; window `ℓ_i < ℓ ≤ 2H+1`; `β_min`: `log β = 96.5` (route 1), `92.5` (route 2). `PL@P:48` (1.6): `V_1(C_y) ≤ 4G_3(0)|C_y|`. `PL@P:74`: `E_y|C_y| = 5ℓ−3`, `6ℓ−4` (canonical).
- (J4) `PB@P:126-127`: Lemma G (`log E_μ exp⟨s,a⟩ ≤ (σ_G²/2β)⟨s,Gs⟩ + K_0`, box of side `2d+2`, one measurable gauge); `PB@P:131` minimal form; `PB@P:54` fermion weight [H, perturbative]: `log p_0(e^a) − log p_0(1) = −½⟨a,Π_fa⟩ + O(a³)`, `Π_f` `β`-independent.
- (J5) `GD@P:91-96` (Prop 3.1), `GD@P:98-102` (Prop 3.2): G uniform in the boundary data `b` false. `GD@P:114`: sup-type truncation `⇒ L ≲ (β/log β)^{1/4}`. `GD@P:131`: `μ_β` Markov. `GD@P:132-133`: `ρ_B := p_0/E_β[p_0|out]`. `GD@P:160-173`: Cor 4.3 (`L ≤ 8`). `GD@P:179-181`: Prop 4.4 (ii) background moments.
- (J6) `BFW@P:25-27`: `R_p^p = E_νf^p/(E_νf)^p`; `E_0[ρ_B^{p−1}|out] = R_p^p`. `BFW@P:105-107`: `sup_out R_p = ∞` given (C1)–(C3). `BFW@P:113`: `R_p(ν) ≤ e^{Mβ/4800}R_p(ν^w)`. `BFW@P:114` (5.2) [H]: `e^{Mβ/4800}` not intrinsic. `BFW@P:119`: (F̄_B,p) `E_0[ρ_B^{p−1}] ≤ K̄_p`. `BFW@P:120-122` (§6.1). `BFW@P:125`: `E_0[ρ_B^{p−1}] ≤ e^{(p−1)Mβ/4800}E_0[(8s^w_B)^{p−1}exp(tB_B)]`, `t = (p−1)a_1^{(M)}`.
- (J7) `HM@P:77` Theorem M (`1 ≤ s < 4`, under `(W_1)`); `HM@P:79`: `limsup_N‖𝒢'_B‖_{L^s(μ_0)} ≤ √2|B|K_s`; `HM@P:86`: `μ_0(#𝒮_B ≥ n) ≤ (√2K_s|B|/(ρn))^s`, `s < 4`. `HM@P:117-123` chain, proved part: `{N^*_B ≤ n}` part of the middle factor bounded iff `4a_2tn < s < 4`, `p−1 < 1/(a_2na_1^{(M)})`; `n = 1`, single-link `a_1(1) = 7.786`, `a_2 = 3`: `p < 1.0428`. `HM@P:126-130` (R1)–(R5): (LR) open; (LW_λ) open; `s^w_B` open; `e^{(p−1)Mβ/4800}` uniform iff `p−1 ≤ θ/β`; `(W_1)` hypothesis.
- (J8) `SLF@P:22`: `j_0 = cos⁴R_F = 0.999445`, `R_F = 2arcsin(1/120)`. `SLF@P:56,73`: `a_1 := h + log(4A_κ)/log κ`, `h = (κ_0+κ)/(κ_0−κ)`, `2 ≤ κ < κ_0`. `SLF@P:80`: `M` links: `A_κ → 4dκ_0(1−1/κ)/j_0^M`, `d = 3M`, `κ_0 < 2.54`.
- (J9) `RM@P:31-41` (1): site-averaged rectangle tails, floor `C(dl)²σ/β`, `σ = β^{−1−1/440}`. `LZ@P:91`: per rectangle position `C(e^{−ca} + ℓ²σ)`. `LW@P:128`: (LR_γ) `μ_0(N^* ≥ k) ≤ C_Re^{−γk log k}`.

Notation. `B` any set of links, `out` = all other links, `ν := μ_β(dU_B|out)`, `∂^+B` := links `∉ B` sharing a plaquette with a link of `B`. Hybrid law **`μ̃_B := ∫μ_0(d out)·μ_β(dU_B|out)`** (`μ_0`-law of `out`, `μ_β`-resampled box). By (J5) Markov: `μ_β(·|out) = μ_β(·|b)`, `b := U|_{∂^+B}`. `q := p/(p−1)`.

---

## 1. Transfer inequality (exact)

### Proposition 1.1
`X ≥ 0` measurable w.r.t. `U_B` (and possibly `out`), `A` any event, `1 < p < ∞`:
**`E_0[X1_A] ≤ (E_0[ρ_B^{p−1}1_A])^{1/p}·(E_{μ̃_B}X^q)^{1/q}`.**   (1.1)
Proof. `μ_0(dU_B|out) = ρ_Bν` (J5, `GD@P:132`) ⇒ `E_0[X1_A|out] = E_ν[ρ_B1_AX] ≤ (E_ν[ρ_B^p1_A])^{1/p}(E_νX^q)^{1/q}`.
`E_ν[ρ_B^p1_A] = E_ν[ρ_B·ρ_B^{p−1}1_A] = E_0[ρ_B^{p−1}1_A|out]`; `E_νX^q =: h(out)`.
Hölder in `out` under `μ_0`: `E_0[α^{1/p}h^{1/q}] ≤ (E_0α)^{1/p}(E_0h)^{1/q}`, `E_0h = E_{μ̃_B}X^q`. ∎
`A = Ω`: first factor `= K̄_p^{1/p}` of (F̄_B,p) (`BFW@P:119`) exactly. `K̄_p ≥ 1` (`E_νρ_B^p ≥ (E_νρ_B)^p = 1`). Free case `p_0` const: `ρ_B ≡ 1`, `μ̃_B = μ_β`, `p → ∞`, no loss.
Compared with `BFW@P:120-122` (`sup_out G_q`): (1.1) needs no `sup_out`; it needs the second factor under `μ̃_B`.

### Corollary 1.2 (conditional G_0[ℓ])
Hypotheses:
(H1) `E_0[ρ_B^{p−1}1_A] ≤ K̄_{p,A}`, `B ⊃` support of `𝒮_b`;
(H2) `log E_{μ̃_B}exp⟨s,a⟩ ≤ (σ̃²/2β)⟨s,Gs⟩ + K̃`, `s ∈ 𝒮_b` (same gauge `g_b`).
(1.1) with `X = e^{⟨s,a⟩}`, (H2) at `qs`:
**`log E_0[e^{⟨s,a⟩}1_A] ≤ (qσ̃²/2β)⟨s,Gs⟩ + K̃/q + p^{−1}log K̄_{p,A}`**   (1.2)
⇒ `G_0[ℓ]` on `A` with **`σ_G² = qσ̃²`, `K_0 = K̃/q + p^{−1}log K̄_{p,A}`**; `A = Ω`: `G_0[ℓ]` itself.
Tails: `P_0(E ∩ A) ≤ K̄_{p,A}^{1/p}μ̃_B(E)^{1/q}`. Under (H2) sub-Gaussian, proxy `qσ̃²V/β`, no floor: Theorem 2.1 (J2) holds verbatim with `σ_G² → qσ̃²`. Not stretched, not power-law.
Moments only (no exp form in (H2)): `E_0|A|^{2k} ≤ K̄^{1/p}(E_{μ̃}|A|^{2kq})^{1/q}`; Gaussian `|A|² = vχ²_3`: mean factor `(Eχ²_3{}^q)^{1/q}/3 = 7.11` (`q = 24.36`), `10.71` (`q = 38.68`) vs `q` in the tail exponent (`win2.out`). The layer cake uses tails ⇒ factor `q`.
Event split: `E_0[X] ≤ (1.1)|_A + ‖X‖_∞μ_0(A^c)`: `μ_0(A^c)` enters linearly as a floor.
Floor inside `μ̃_B`: `μ̃_B(E) ≤ c e^{−x} + φ̃` ⇒ `P_0(E) ≤ K̄^{1/p}(ce^{−x} + φ̃)^{1/q}`: floor `φ̃ → φ̃^{1/q}`.

### 1.3 Box marginal
`K̄_{p,A}`: one box, full field (`ρ_B` non-local through `p_0` and `E_β[p_0|out]`); `μ_0` translation invariant ⇒ one location suffices (as `PL@P:104`). `BFW@P:119` is exactly the `A = Ω` first factor.
`E_{μ̃_B}X^q = E_0[E_β[X^q|b]]`: depends on the `μ_0`-law of the shell `b = U|_{∂^+B}`, not on the `μ_0` box marginal. (H2) is not a `μ_β` statement.

---

## 2. (H1) on the proved route

### 2.1 Lemma 2.1 (M-link Remez constant) [D]
`SLF@P:80`: `2 ≤ κ < κ_0 < 2.54` ⇒ `h = (κ_0+κ)/(κ_0−κ) > (κ_0+2)/(κ_0−2) > 4.54/0.54 = 8.407`; `4A_κ = 48Mκ_0(1−1/κ)j_0^{−M} ≥ 48Mj_0^{−M}`; `0 < log κ < log 2.54 = 0.93216`:
**`a_1^{(M)} > 8.407 + (log(48M) + 5.5559·10^{−4}M)/0.93216`** (`log(1/j_0) = 5.5559·10^{−4}`, `win.out`).
`M = 1`: `a_1^{(1)} > 12.561` (`κ_0 < 2.54` forced for the `M`-link form; `7.786` of `HM@P:123` is the single-link `κ_0 = 6` value). `M → ∞`: `a_1^{(M)} > 5.960·10^{−4}M`.
`HM@P:123`, `s < 4`, `a_2 > 1` ⇒ `p − 1 < s/(4a_2na_1^{(M)}) < 1/(na_1^{(M)})` ⇒ **`q > 1 + n·a_1^{(M)}`**; `a_2 = 3`: `q > 1 + 3na_1^{(M)}`.

| `M` | 1 | 10² | 10⁴ | 10⁶ | 10¹² | 10¹⁸ |
|---|---|---|---|---|---|---|
| `a_1^{(M)} >` | 12.56 | 17.56 | 28.40 | 623.4 | 5.96e8 | 5.96e14 |
| `q >` (`a_2 > 1`, `n = 1`) | 13.56 | 18.56 | 29.40 | 624.4 | 5.96e8 | 5.96e14 |

`M` for the lasso: `B ⊃ C_y` ⇒ `M ≥ |C_y| ≥ V_1(C_y)/(4G_3(0))` ((J3) (1.6)); `B ⊃ ∪_yC_y` (route 2, `J̄_b`): `M ≍ ℓ⁴`.

### 2.2 Proposition 2.2 (perimeter → area on the proved range) [D]
Route 1, per `y`, `q_y > 1 + a_1^{(M_y)} > 5.960·10^{−4}M_y`, `σ̃ = 1`:
`q_yV_1(C_y) > 5.960·10^{−4}|C_y|V_1(C_y) ≥ 5.896·10^{−4}V_1(C_y)²`; Cauchy–Schwarz in `y`:
**`ℓ^{−4}Σ_yq_yV_1(C_y) > 5.896·10^{−4}F_1(ℓ)² = 5.896·10^{−4}f_1²ℓ²`**: the transferred proxy is area-type.
Window condition `ℓ > ℓ_1` (J3) with `σ_G²F_1 → ℓ^{−4}Σ_yq_yV_1`: `1 > 65536(1+θ)S²·5.896·10^{−4}f_1²a/(ε(1−δ)η²) = 2.17·10^{14}(1+θ)f_1²a/(ε(1−δ)η²)`; `f_1 ≥ 0.6913` [N, `PL@P:57`]: `≥ 1.04·10^{14}a`. **False for every `β`, `ℓ`.**

### 2.3 Proposition 2.3 (the factor e^{(p−1)Mβ/4800}) [D]
`BFW@P:125` ⇒ `log K̄_p ≤ (p−1)Mβ/4800 + log E_0[…]`; as delivered, `K_0 ≥ p^{−1}(p−1)Mβ/4800` ⇒ **`qK_0 ≥ Mβ/4800`**, every `p`.
(J3): `a = K_0 − 1 + 2log β + log(7.86·10⁵·2^{3/2}(1+θ)qv_maxS²/(ε(1−δ)η²ℓ⁵))`, `ℓ ≤ 2√β/log β + 1` ⇒ `σ_G²a ≥ qK_0 − O(q log β)` ⇒ `ℓ_1 ≥ 65536S²f_1Mβ/4800·(1−o(1)) = 7.68·10^{13}f_1Mβ(1−o(1)) ≫ 2H+1`. **No window.** Uniform alternative `p−1 ≤ θ/β` (`HM@P:129`): `q ≥ β/θ`, `σ_G²/β ≥ σ̃²/θ`: no `1/β` gain.

### 2.4 Proposition 2.4 (the event {N*_B > n}) [D]
Required floor (J3, failure term `4dS·12S·64·(dV/ℓ⁴)φ ≤ (ε/8)(1−δ)η²ℓ²t⁶V` at `t = β^{−1/2}`, `ε_b² ≤ 64`):
**`φ ≤ φ_req := ε(1−δ)η²ℓ⁶/(2.212·10^{18}β³)`** (`win.out`; `8.4·10^{−31}` at `log β = 92.5`, `ℓ = 1.35·10^{18}`).
Proved (`HM@P:86`, under `(W_1)`, `limsup_N`): `μ_0(N^*_B > n) ≤ (√2K_s|B|/(ρ(n+1)))^s`, `s < 4` (`N^*_B ≥ #𝒮_B`, so this bounds `#𝒮_B`; `N^*_B = #𝒮_B` needs `m_σ = 4`, `HM@P:86`).
⇒ `n + 1 ≥ √2K_s|B|ρ^{−1}φ_req^{−1/s} > √2K_s|B|ρ^{−1}(2.212·10^{18}β³/(εη²ℓ⁶))^{1/4}`, then `q > 1 + na_1^{(M)}`.
`|B| ≥ ℓ` (`B ⊃ B_b`, or `B ⊃ C_y` with `≥ ℓ` sites): `q > a_1^{(M)}√2K_sρ^{−1}(2.212·10^{18}/(εη²))^{1/4}β^{3/4}ℓ^{−1/2} =: c·β^{3/4}ℓ^{−1/2}`; `ℓ > ℓ_1 ∝ qa` ⇒ `ℓ^{3/2} > c'β^{3/4}a` ⇒ `ℓ > c'^{2/3}a^{2/3}β^{1/2}`, contradicting `ℓ ≤ 2√β/log β + 1`. **No window** (`win2.out`: none to `log β = 700`).
`|B| = 1`, `a_1^{(M)} → 12.561`, `K_s = 12`, `ρ = 1` (lower bounds only): `β_min = e^{143.25}` (route 1), `e^{136.0}` (route 2), `q ≈ 5–8·10⁹` (`win2.out`).
(LR_γ) (`LW@P:128`) would give `n log n ≥ γ^{−1}log(C_R/φ_req)`, `n ≍ log β/(γ log log β)` [D]: open (`HM@P:126`).

### 2.5 Remaining on the proved route
`HM@P:127` (R2) `E_0e^{λR^*} < ∞`: open. `HM@P:128` (R3) `s^w_B`: open. `HM@P:130` (R5) `(W_1)`: hypothesis. `BFW@P:105-107`: `sup_out R_p = ∞` (given (C1)–(C3)) — no effect on (1.1), which uses only `E_0`.
Intrinsic size [H, `PB@P:54`]: `ν ≈ N(0,G/β)` on `B`, `log ρ_B ≈ −½⟨a,Π_fa⟩ + c(out)`, `X := (G^{1/2}Π_fG^{1/2})|_B/β`:
`log R_p^p = −½tr log(1+pX) + (p/2)tr log(1+X) = ¼p(p−1)trX² + O(trX³)`, `trX² ≍ M/β²` ⇒ `log K̄_p ≍ p(p−1)M/β²`, `O(1)` for `M ≲ β²` (`M ≍ ℓ⁴`, `ℓ ≤ √β`). Perturbatively `p` large, `q → 1` admissible; Lemma 2.1 and `e^{Mβ/4800}` are artefacts of the sup/inf (`BFW@P:113-114`) and Remez (`SLF@P:80`) bounds; non-perturbative input: homogeneous zeros (`BFW@P:38-45`, `log R_G ≈ k log p`).

---

## 3. (H2): the hybrid law

### 3.1 Reduction
`E_{μ̃_B}e^{⟨s,a⟩} = E_0[E_β[e^{⟨s,a⟩}|b]]`. `sup_b`: false (`GD@P:91-102`; Prop 3.2: conditional mean `m(b) = a_F`, `⟨j,m⟩ = F_0d²`).
Centred form: `E_β[e^{⟨s,a⟩}|b] = e^{⟨s,m(b)⟩}E_β[e^{⟨s,a−m(b)⟩}|b]`; with `𝒢_b` a set of shells:
`E_{μ̃_B}e^{⟨s,a⟩} ≤ sup_{b∈𝒢_b}E_β[e^{⟨s,a−m(b)⟩}|b]·E_0e^{⟨s,m(b)⟩} + e^{π‖s‖_1}μ_0(b ∉ 𝒢_b)`   (3.1)
(`|a_e| ≤ π`). Inputs: (i) centred conditional G on `𝒢_b`; (ii) `E_0e^{⟨s,m(b)⟩}` = `G_0`-type statement for the background current on `∂^+B` (`GD@P:179-181` (ii) with `μ_β → μ_0`): recursive; (iii) last term small at the `s` used by the layer cake: `s = ((β/(2σ_G²V_1))^{1/2}g)1_{C_y}`, `g ~ N(0,1_3)` (`e^{2Z_y}`, `PL@P:114`) ⇒ `‖s‖_1 ≍ |g||C_y|(β/V_1)^{1/2} ≍ |g|(βℓ)^{1/2}` ⇒ needs `μ_0(b ∉ 𝒢_b) ≲ e^{−c(βℓ)^{1/2}}` (after `E_g`: `e^{−cβℓ}`-type): no polynomial floor allowed.
Available `μ_0` events (J9): floor `≥ Cσ` per plaquette, `σ = β^{−1−1/440}`; a sup-type `𝒢_b` over `∂^+B` (`≍ ℓ³` plaquettes): floor `≍ ℓ³σ` (`= 1.3·10^{14}` at `log β = 92.5`, `ℓ = 1.35·10^{18}`, `win.out`) vs `φ_req = 8.4·10^{−31}` (§2.4, linear split) and vs `e^{−c√(βℓ)}` (inside (3.1)).
(i) under `μ_β`: proved only `L ≤ 8`, `b ≡ 1` (`GD@P:160-173`); sup-type truncation needs `L ≲ (β/log β)^{1/4}` (`GD@P:114`) `= 3.6·10⁹` at `log β = 92.5` vs `ℓ ≥ 1.35·10^{18}` in the window (J3).

### 3.2 Gaussian/perturbative check [H]
`μ_0 = μ_β` up to `O(1/β)` (`PB@P:54`): `μ̃_B = μ_β + O(1/β)`, (H2) with `σ̃ = 1 + O(1/β)`, `K̃ = 0`. (H2) is then Lemma G for `μ_β` (`PB@P:126-127`) itself: open beyond `L ≤ 8`.

---

## 4. Theorem Z1 window

### 4.1 Under (H1), (H2) as hypotheses (`A = Ω`, `σ̃ = 1`, `K̃ = 0`)
`σ_G² = q`, `K_0 = p^{−1}log K̄_p`; `ℓ_i → q·ℓ_i(a')`, `a' = a + log q + K_0`. Smallest `β` (`ε = η = 1`, `θ, δ → 0`, `m_0 = 1`, step `Δlog β = 0.25`; `win.out`):

| `q` | `K_0` | route 1 `log β` | route 2 `log β` |
|---|---|---|---|
| 1 | 0 | 96.50 | 92.25 (`PL@P:156`: 92.5 at step 0.5) |
| 13.56 (§2.1, `M = 1`, `a_2 → 1`) | 0 / 10 | 103.75 / 103.75 | 96.50 / 98.00 |
| 24.36 (`p = 1.0428`) | 0 / 10 | 103.75 / 105.00 | 98.00 / 98.00 |
| 38.68 (`M = 1`, `a_2 = 3`) | 0 / 10 | 105.00 / 105.00 | 98.00 / 100.75 |
| 10² | 0 / 10 | 105.00 / 108.00 | 100.75 / 100.75 |
| 10³ | 0 / 10 | 109.25 / 112.25 | 105.00 / 108.00 |
| 10⁴ | 0 / 10 | 116.50 / 116.50 | 109.25 / 112.25 |

Scaling: `ℓ_i ∝ qa'`, `2H+1 ≍ 2√β/log β` ⇒ `β_min ∝ q²(log)²`, i.e. `Δlog β ≈ 2log q` up to the dyadic/`3^j` steps. `q = 24.36`: `β_min` `1.2·10^{40} → 3.6·10^{42}` (route 2), `8.1·10^{41} → 1.1·10^{45}` (route 1); window `ℓ ≥ 3.6·10^{19}` (route 2).

### 4.2 On the proved route
§2.2 (`a_1^{(M)} ∝ M`): no window, any `β`. §2.3 (`e^{(p−1)Mβ/4800}`): no window, any `β`. §2.4 (`N^*`-split with `HM@P:86`, `|B| ≥ ℓ`): no window, any `β`. Each separately; plus §3 ((H2) open, recursive).

---

## 5. Statement

**Theorem 5.1 (proved).** For every link set `B ⊃ supp 𝒮_b`, event `A`, `p > 1`: (1.1), (1.2). Hence `G_0[ℓ]` (and (GI[ℓ]), Theorem 2.1 of `PL` with `σ_G² = qσ̃²`, `K_0 = K̃/q + p^{−1}log K̄_{p,A}`, tails sub-Gaussian, floor-free) ⇐ (H1) + (H2); on `A ≠ Ω` add floor `μ_0(A^c)` (linear).
**Conditional on**: (H1) = (F̄_B,p) (`BFW@P:119`, open: `HM@P:126-130` (R1) (LR), (R2) (LW_λ), (R3) `s^w_B`, (R4) `e^{(p−1)Mβ/4800}`, (R5) `(W_1)`); (H2) = Lemma G for the hybrid `μ̃_B` (open; reduces by (3.1) to centred conditional G on a shell event, background `G_0` on `∂^+B`, and a shell-failure bound without polynomial floor).
**Window.** If (H1) holds at fixed `p` with `K̄_p` independent of `N`, `β`, `M`, and (H2) with `σ̃ = 1`, `K̃ = 0`: `β_min` multiplies by `≈ q²`; `p = 1.0428`: `log β_min = 98.0` (route 2), `103.75` (route 1) (vs `92.25`, `96.5`).
**Obstruction (proved route).** (a) `q > 1 + a_1^{(M)} > 5.96·10^{−4}M`, `M ≥ |C_y| ≥ V_1(C_y)/(4G_3(0))` ⇒ transferred proxy `≥ 5.9·10^{−4}F_1²/β` (area-type) ⇒ `t_λ ≥ β^{−1/2}(1.04·10^{14}a)^{1/2}`; (b) `qK_0 ≥ Mβ/4800`; (c) `μ_0(N^*_B > n)` polynomial (`s < 4`) ⇒ `q ≳ β^{3/4}ℓ^{−1/2}`. Each excludes `t_λ < β^{−1/2}` for every `β`. (d) Shell events from (J9) carry floors `≍ ℓ³σ`.

---

## 6. Runs (`guard.sh`: `python3 -I -B`, one thread, kill at 900 MB RSS / 115 s wall; one process at a time)

| command | output | wall | peak RSS |
|---|---|---|---|
| `win.py` (3 runs; last = `win.out`) | `win.out` | 0–1 s | 28 MB |
| `win2.py` | `win2.out` | 3 s | 28 MB |

Outside the guard: one `python3 -c` (three products `65536S²c f_1²`, identical to the last lines of `win.out`) and two empty-stdin `python3` invocations (no code). Arithmetic only; no arrays.
