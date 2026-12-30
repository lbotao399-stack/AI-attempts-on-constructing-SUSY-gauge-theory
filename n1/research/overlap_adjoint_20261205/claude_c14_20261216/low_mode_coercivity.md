Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 8c51053. Distinct (non-Anthropic) analytic review requested.

# Lemma S(a): low-mode coercivity of the covariant Laplacian for the adjoint half overlap

Keys. `M` = `8c51053326ed80c035c0d4dd769a57e607ab18de` (PR #600 head, read-only clone). `OA` = `n1/research/overlap_adjoint_20261205/`, `NM` = `n1/research/november_majorana_transfer_20261201/`.
`OS` = `OA/claude_c14_20261216/one_scale_spectral_step.md`, `PLC` = `OA/plaquette_low_mode_count.md`, `GW` = `OA/gauge_weight.md`, `RM` = `OA/overlap_rectangle_moments_dec13.md`, `SW` = `OA/overlap_spectral_windows_dec13.md`, `FRS` = `OA/fixed_resolution_saturation.md`, `IRZ` = `OA/in_range_thermal_zero_modes.md`, `AUD` = `NM/adjoint_full_operator_audit.md`, `WRS` = `NM/wilson_restricted_sign_dec12.md`.
[H] = heuristic. Unmarked = proved here or imported with citation. Scripts/outputs: `c14/S/*.py`, `c14/S/*.out`.

Imported (read at `M`):
- (J1) `AUD@M:136-154`: `polarity(H)` = real-coefficient series in `H`, `polarity(H)² = 1`; `overlap = (1 + chir·polarity(H))/2`. `WRS@M:52-54`: `H = chir·D_W(−1)` (Wilson `r = 1`, kernel mass `ρ = 1`).
- (J2) `PLC@M:13`: `lap_i = 1 − (T_i+T_i*)/2`, `diff_i = (T_i−T_i*)/2`, `inc_i = lap_i + γ_i diff_i`, `H_0 = −1 + Σ_i inc_i`, `L := Σ_i lap_i = 1 + Re H_0`; `T_i` unitary shifts with adjoint links and flat scalar seam.
- (J3) `PLC@M:15-28`: `H_0*H_0 ≥ 1 − W`, `H_0H_0* ≥ 1 − W`, `W(x) = 30·max{‖1 − Ad U_p‖ : p has a vertex within graph distance 4 of x}` (`PLC@M:9`); proof: `inc_i*inc_i = inc_i + inc_i*`; per pair `i<j`, `inc_i*inc_j + inc_j*inc_i = P_ij + R_ij`, `P_ij = (1−T_i)*lap_j(1−T_i) ≥ 0`, `R_ij` = the five-commutator remainder, a combination of path differences `G_α` (two paths, same endpoints, one face, endpoints within 3 steps of a face vertex) with `Σ_α|c_α| ≤ 5` per pair.
- (J4) `PLC@M:30-35`: `S = (H_0*H_0)^{1/2}`, `X = (H_0H_0*)^{1/2}`, `H_0 = V_pol S`, `‖S‖ ≤ 7`, `2D = 1 + V_pol`, exact `L = 2DSD* + 1 − (S+X)/2`. `H_0* = chir H_0 chir` (`PLC@M:28`).
- (J5) `GW@M:63-77, 79-93`: every admitted field: `‖1−U_p‖ < 1/120` (fundamental, closed support `≤`), `‖1 − Ad U_p‖ ≤ 2‖1−U_p‖ ≤ 1/60`. Hence `0 ≤ W ≤ 1/2`.
- (J6) `PLC@M:55`: each face enters the maximum defining `W(x)` for at most `4·9⁴` sites.
- (J7) `RM@M:24-41`: event `E_RM`, failure `≤ exp(−Vσ)`, `σ = β^{−1−1/440}`; for `1 ≤ d,l ≤ 2H`, every orientation, every `a ≥ 0`: `⟨|1−U_{d×l}|² 1_{X_{d,l}≥a}⟩ ≤ C[(dl/β)e^{−ca} + (dl)²σ/β]`, `X_{d,l} = β|1−U_{d×l}|²/(dl)`, unit-quaternion norm (= `‖·‖_op`, `GW@M:33`).
- (J8) `OS@M:131-138` (Theorem 4), `OS@M:140-149` (Prop 5: `S_1(t) ≤ 2dℓ²Tr(Π_t(−Δ_U)Π_t) + 2Σ_y h(y)trΠ_t(y,y)`, `−Δ_U = Σ_b(∇_b)*∇_b`), `OS@M:157-169` (Lemma S, (S-a), (S-b), Γ-term).
- (J9) `SW@M:47-67`: for `u_0 ≤ t ≤ t_0` on its event, `|rank Π_t/(Vt⁴) − 6/π²| ≤ C[u_0/t + t² + 1/(Nt)]`.
- (J10) `FRS@M:38,44`, `IRZ@M:26`: admitted `SU(2)` fields (all `N = 32b` large), `L ⊕ L^{−1}` links diagonal in adapted frames, one constant unit of flux in planes 12 and 34, fundamental plaquette angle `2π/N²` there, other faces flat, `|index| = 8`.

Notation. `−Δ := −Δ_U = Σ_i(1−T_i)*(1−T_i) = 2L`. `Π := Π_t(D) = 1_{D*D ≤ t²}`, `k = rank Π`, `trΠ(x,x)` = trace of the `12×12` diagonal block, `Σ_x trΠ(x,x) = k`, `0 ≤ trΠ(x,x) ≤ 12`. `h := max_p ‖1−U_p‖` (fundamental), `m_ad(x) := W(x)/30`. `u_0 := (log β/β)^{1/2}`.

Elementary facts used.
(F1) `2D − 1 = chir·polarity(H)` unitary (J1) ⇒ `D` normal, `D + D* = 2D*D`; `chir(2D)chir = 1 + polarity(H)chir = (2D)*` ⇒ `chir D chir = D*` ⇒ `[chir, D*D] = 0` ⇒ `[Π, D] = [Π, D*] = [Π, chir] = 0`.
(F2) `chir·polarity(chir H_0) = H_0 S^{−1} = V_pol` (since `|chir H_0| = S`), consistent with `2D = 1 + V_pol` (J4).

---

## 1. Free theory, exact (`free_symbolic.py`, `free_symbolic.out`)

Per momentum, `c_i = cos p_i`, `w = Σ(1−c_i)`, `a = w − 1`, `b = Σ sin²p_i`: `H_0(p) = a + iγ·sin p`, `S_0 = (a² + b)^{1/2}`.
`S_0² − 1 = Σ_{i≠j}(1−c_i)(1−c_j) ≥ 0` (sympy: residual 0),
`|d|² = (1 + a/S_0)/2` (sympy: residual 0),
`L = w = 2S_0|d|² + 1 − S_0` (sympy: residual 0)
`= 2|d|² − (S_0 − 1)(1 − 2|d|²)`.
⇒ on `|d|² ≤ 1/2`: `4|d|² − 2(S_0−1) ≤ −Δ ≤ 4|d|²`.
Along `p = r n̂`: `L/|d|² = 2 + O(r²)`, `S_0 − 1 = (r⁴/4)Σ_{i<j}n_i²n_j² + O(r⁶)`; numerically `sup_{|d|≤t}(S_0−1)/t⁴ ≤ 1.49` (`t ≤ 0.3`), `sup_{|d|≤t} L/|d|² = 2.00000`.
The quantity controlled by `‖Dψ‖` is `⟨−Δ⟩ − 4⟨D*D⟩ = −2⟨(S_0−1)(1−2D*D)⟩ ∈ [−2.98t⁴, 0]` (lower end numerical, `t ≤ 0.3`); the cancellation `|H_0| = 1 − w + b/2 + …` is absorbed exactly by the identity in (J4).

---

## 2. Deterministic coercivity

### 2.1 Lemma 1 (exact trace identity)

For every field with `H_0` invertible and every `t`:
`Tr(ΠLΠ) = 2Tr(D*DΠ) + Tr((1−S)(1−2D*D)Π)`.
Proof. (J4), (F1):
`Tr(ΠDSD*Π) = Tr(S D*ΠD) = Tr(S D*DΠ)`,
`Tr(ΠXΠ) = Tr(Π chir S chir Π) = Tr(ΠSΠ)`,
`Tr(ΠLΠ) = 2Tr(S D*DΠ) + TrΠ − Tr(SΠ) = 2Tr(D*DΠ) + 2Tr((S−1)D*DΠ) + Tr((1−S)Π)`. ∎

### 2.2 Lemma 2

Admitted field (J5). `S ≥ (1−W)^{1/2}`, and `Y := 1 − (1−W)^{1/2} = W/(1+(1−W)^{1/2}) ≤ (2−√2)W`.
Proof. `S² = H_0*H_0 ≥ 1 − W ≥ 1/2` (J3, J5), operator monotonicity of `√·`; `W ≤ 1/2`. ∎

### 2.3 Theorem A (Lemma S(a), first-order form)

Every admitted field, every `0 < t ≤ t_1 := 2^{−1/2}`:
`Tr Π_t(−Δ_U)Π_t ≤ 4Tr(D*DΠ_t) + 2Tr(Π_tYΠ_t)`
`≤ 4t²k + (4−2√2) Σ_x W(x) trΠ_t(x,x)`
`≤ [4t² + δ_1(h)] k`, `δ_1(h) = 60(4−2√2)h = (240 − 120√2)h ≈ 70.29h`, `h < 1/120`.
Proof. `G := (1−2D*D)Π_t`, `0 ≤ G ≤ Π_t` (`t² ≤ 1/2`, `G, Π_t` functions of `D*D`). Lemma 2:
`Tr((1−S)G) = Tr(G^{1/2}(1−S)G^{1/2}) ≤ Tr(G^{1/2}YG^{1/2}) = Tr(Y^{1/2}GY^{1/2}) ≤ Tr(Y^{1/2}Π_tY^{1/2}) = Tr(Π_tYΠ_t)`.
Lemma 1, `−Δ = 2L`, `Tr(D*DΠ_t) ≤ t²k`, `Y ≤ (2−√2)W`, `W ≤ 30·2h`. ∎
Constant `4`: sharp (free equality as `t → 0`, §1). Operator form (all spectrum, from (J4), `‖S‖ ≤ 7`, Lemma 2): `−Δ_U ≤ 28D*D + (4−2√2)W`.

### 2.4 Proposition B (first order is necessary)

Fields of (J10). `F = 2π/N²`, `c := 2 sin(2π/N²) = |1 − e^{2iF}|` (adjoint chord), `h = 2 sin(π/N²)`, `c = 2h cos(π/N²)`. For every unit `ψ ∈ ker D`:
`⟨ψ, −Δ_U ψ⟩ ≥ c(1 − √(2c))`.
Proof. Adapted frames (J10): links diagonal ⇒ adjoint space `= E_0 ⊕ E_+ ⊕ E_−`, preserved by all `T_i`, `D`, `−Δ`. On `E_0` all links act trivially ⇒ `D|_{E_0}` = free overlap, antiperiodic time, invertible ⇒ `ker D ⊂ E_+ ⊕ E_−`, `−Δ` block diagonal. On `E_±`, every 12-face holonomy is `e^{±2iF}` ⇒ `[T_1,T_2] = (1 − e^{∓2iF})T_1T_2` (scalar factor, seam flat). For unit `φ ∈ E_±`, `g := ⟨φ,−Δφ⟩`:
`|⟨φ,[T_1,T_2]φ⟩| = |⟨φ,[T_1−1,T_2−1]φ⟩| ≤ 2‖(1−T_1)φ‖‖(1−T_2)φ‖ ≤ g` (`‖(T−1)*φ‖ = ‖(1−T)φ‖`),
`|⟨φ,T_1T_2φ⟩| ≥ 1 − ‖(1−T_1T_2)φ‖ ≥ 1 − ‖(1−T_1)φ‖ − ‖(1−T_2)φ‖ ≥ 1 − √(2g)` (`1−T_1T_2 = (1−T_1) + T_1(1−T_2)`),
⇒ `g ≥ c(1−√(2g))` ⇒ `g ≥ c(1−√(2c))`. Sum over `E_+, E_−` with weights `‖ψ_±‖²`. ∎
Consequence. `|index| = 8` ⇒ `dim ker D ≥ 8`; for `0 < t <` smallest nonzero singular value, `Π_t = 1_{ker D}`, `k ≥ 8`, `Tr(D*DΠ_t) = 0`. Any bound `TrΠ_t(−Δ)Π_t ≤ (Ct² + δ_1(h))k` valid for all admitted fields and all `t ∈ (0,t_1]` forces, `t → 0`:
`δ_1(h_N) ≥ 2cos(π/N²)(1 − √(2c))h_N = (2 − o(1))h_N`, `h_N = 2 sin(π/N²)`.
⇒ deterministic `δ_1 = O(h²)` is false; `2h(1−o(1)) ≤ δ_1^{opt}(h) ≤ 70.29h`.

### 2.5 Proposition C (the first-order term is spin-traceless)

`P := Σ_{i<j}P_ij ≥ 0`, `R := Σ_{i<j}R_ij`, `S² = 1 + P + R` (J3). Split `R = R_A + R_B`:
`R_A = Σ_{i<j}[½(1−T_i)*[1−T_i, lap_j] + h.c.]`,
`R_B = Σ_{i<j}[γ_j[lap_i,diff_j] + γ_i[lap_j,diff_i] − γ_iγ_j[diff_i,diff_j]]`.
(Derivation: `inc_i*inc_j + inc_j*inc_i = {lap_i,lap_j} + [R_B]_ij`, `lap_i = ½(1−T_i)*(1−T_i)` ⇒ `{lap_i,lap_j} − P_ij = [R_A]_ij`. Numerical residual `≤ 1.4·10^{−14}` in all toy fields.)
Bounds (admitted field, forms on all `u`):
(i) `|⟨u,R_Bu⟩| ≤ 18⟨u,m_ad u⟩ = (3/5)⟨u,Wu⟩`; spin factors `γ_i, γ_j, γ_iγ_j` (`i≠j`) are traceless ⇒ `Tr(ΠR_BΠ) = 0` whenever `Π = Π' ⊗ 1_spin`.
(ii) `B_ij := [1−T_i,lap_j] = ½([T_i,T_j] + [T_i,T_j*])`, `[T_i,T_j^{(*)}] = (1−Ω)T_iT_j^{(*)}`, `‖1−Ω(x)‖ ≤ m_ad`: `‖B_iju‖² ≤ ⟨u,m_ad²u⟩`; `|⟨u,R_Au⟩| ≤ Σ_{i<j}‖(1−T_i)u‖‖B_iju‖ ≤ (3η/2)⟨u,−Δu⟩ + (3/η)⟨u,m_ad²u⟩`.
(iii) `‖Ru‖² ≤ (Σ|c_α|)Σ|c_α|‖G_αu‖² ≤ 30·30⟨u,m_ad²u⟩ = ⟨u,W²u⟩`.
(iv) `S ≥ (1+R)^{1/2}` (`P ≥ 0`, `1+R ≥ 1−W ≥ 1/2`), `1 − √(1+r) + r/2 = r²/(2(1+√(1+r))²) ≤ (3−2√2)r²` on `r ≥ −1/2` ⇒ `1 − S ≤ −R/2 + (3−2√2)R²`.
Then, `0 < t ≤ t_1`, `0 < η < 2/3`, with Lemma 1, `G = (1−2D*D)Π`, `‖ΠRΠ‖_1 ≤ Tr(ΠWΠ)` (from `−W ≤ R ≤ W`):
`2Tr((1−S)G) ≤ −Tr(RG) + 2(3−2√2)Tr(R²G) ≤ −Tr(ΠRΠ) + 2t²Tr(ΠWΠ) + 2(3−2√2)Tr(ΠW²Π)`,
`(1 − 3η/2) TrΠ(−Δ)Π ≤ 4t²k − Tr(ΠR_BΠ) + 2t²Σ_xW trΠ(x,x) + [2(3−2√2) + 1/(300η)]Σ_x W² trΠ(x,x)`.
⇒ `δ_1 = O(h²)` for a given field and `t` ⟺ `|Tr(Π_tR_BΠ_t)| ≤ O(h²)k` (up to `t²k`). In (J10) this fails (`R_B` carries the whole zero-mode offset, §4).

---

## 3. Coercivity on the event `E_RM`

Proposition D. On `E_RM` (J7), every `t ∈ (0,t_1]`, every `a ≥ a_* := 60[(1+1/440)log β/(cβ)]^{1/2}`:
`Σ_x W(x)trΠ_t(x,x) ≤ a k + 24 C_W C Vσ/(aβ)`, `C_W := 3600·4·9⁴·6`,
`Tr Π_t(−Δ_U)Π_t ≤ [4t² + (4−2√2)a]k + (4−2√2)·24C_WC·Vσ/(aβ)`.
Proof. `m(x) := max_{p∈N(x)}‖1−U_p‖`, `W ≤ 60m`:
`ΣW trΠ ≤ aΣ_{W≤a}trΠ(x,x) + 12Σ_x W1_{W>a} ≤ ak + 12Σ_x W1_{W>a}`,
`W1_{W>a} ≤ 60m·(60m/a)1_{m>a/60} ≤ (3600/a)Σ_{p∈N(x)}‖1−U_p‖²1_{β‖1−U_p‖² > βa²/3600}`,
(J6) and six planes, (J7) with `d = l = 1`: `Σ_x W1_{W>a} ≤ (3600·4·9⁴/a)·6V·C[β^{−1}e^{−cβa²/3600} + σ/β]`,
`a ≥ a_*` ⇒ `e^{−cβa²/3600} ≤ β^{−1−1/440} = σ`; Theorem A. ∎
`a_* ≍ u_0`: on `E_RM` the per-mode offset is first order in the typical chord `u_0`, plus the additive defect `≍ Vσ/(u_0β)`.

---

## 4. Toys

### 4.1 2D U(1), `N = 36`, kernel identical to `toy2d_u1.wilson_X` (`s2d.py`, `s2d_N36_trace_{a,b,c}.out`, `s2d_N24_op.out`)

2D constants: `W = 5·max chord` (radius 4), `‖S‖ ≤ 3`. Exact checks (all fields): identity (J4) residual `≤ 4.1·10^{−14}`; pair decomposition `≤ 4.4·10^{−16}`; `λ_min(W∓R) > 0`, `λ_min(W²−R²) > 0`, `λ_min(S − (1−W)^{1/2}) > 0`, `λ_min(12D*D + (4−2√2)W − (−Δ)) > 0`.
`off := ⟨−Δ⟩ − 4⟨D*D⟩` per mode, lowest modes (`t = 0.03` flux, `0.05` others):

| field | chord (max / rms) | `k` | `off` | `off/h` or `off/σ²` | `(4−2√2)⟨W⟩` | `−⟨R_B⟩` | `−⟨R_A⟩` |
|---|---|---|---|---|---|---|---|
| free | 0 | 4 | `0` (`−7.6·10^{−5}` at `t=0.1`) | – | 0 | 0 | 0 |
| flux Q=1 | 0.00485 | 1 | 0.004845 | `off/h = 1.00` | 0.0284 | 0.00484 | `1.2·10^{−5}` |
| flux Q=2 | 0.00970 | 2 | 0.009685 | 1.00 | 0.0568 | 0.00965 | `4.7·10^{−5}` |
| flux Q=4 | 0.0194 | 4 | 0.019346 | 1.00 | 0.1136 | 0.0192 | `1.9·10^{−4}` |
| perim .01 | .072/.020 | 4 | `1.23·10^{−4}` | `off/σ² = 1.23` | 0.293 | `4.6·10^{−5}` | `1.0·10^{−4}` |
| perim .02 | .146/.041 | 4 | `5.06·10^{−4}` | 1.27 | 0.629 | `1.9·10^{−4}` | `4.2·10^{−4}` |
| perim .05 | .346/.099 | 4 | `2.84·10^{−3}` | 1.14 | 1.52 | `9.5·10^{−4}` | `2.5·10^{−3}` |
| perim .1 | .639/.194 | 4 | `1.19·10^{−2}` | 1.19 | 2.91 | `4.5·10^{−3}` | `9.3·10^{−3}` |
| area .01 | .034/.010 | 4 | `0.99·10^{−4}` | 0.99 | 0.152 | `7.9·10^{−5}` | `2.4·10^{−5}` |
| area .02 | .077/.019 | 4 | `3.27·10^{−4}` | 0.82 | 0.295 | `2.5·10^{−4}` | `9.6·10^{−5}` |
| area .05 | .170/.050 | 4 | `2.58·10^{−3}` | 1.03 | 0.721 | `2.1·10^{−3}` | `6.2·10^{−4}` |
| area .1 | .369/.099 | 4 | `1.37·10^{−2}` | 1.37 | 1.52 | `1.2·10^{−2}` | `2.5·10^{−3}` |

Flux: `off = h` to 3 digits (continuum lowest Landau level value), carried by `R_B`; lower bound `c(1−√(2c))` of Prop B holds. Random fields: `off ≈ (0.29–0.32)·h_rms²` (perim, `h_rms ≈ 2σ`), `≈ (0.87–1.39)·h_rms²` (area, `h_rms ≈ σ`): second order; `R_B` first order as an operator, second order in trace. Theorem A bound exceeds `off` by `10²–2·10³` (random), `≈ 6` (flux). Higher `t` (flux): `off` decreases with `k` (Landau levels `n ≥ 1` have zero spin-averaged offset).

### 4.2 4D SU(2) adjoint, `4×4×2×4`, antiperiodic time, links `exp(iε a·σ)`, `a ~ N(0,1)³` (`s4d.py`, `s4d_4424.out`)

Exact checks: pair decomposition (6 pairs) `≤ 1.4·10^{−14}`; identity (J4) `≤ 1.1·10^{−14}`; `‖S‖ = 6.74 ≤ 7`; `λ_min(W∓R)`, `λ_min(W²−R²)`, `λ_min(S−(1−W)^{1/2})`, `λ_min(28D*D + (4−2√2)W − (−Δ))` all `> 0`.
Lowest 24 modes (`t = 0.4`, free `|d| ≈ 0.38`):

| `ε` | max fund chord | max `W` | `off` | `2⟨Y⟩` | `−⟨R_A⟩` | `−⟨R_B⟩` |
|---|---|---|---|---|---|---|
| 0 | 0 | 0 | `−3.6·10^{−15}` | 0 | 0 | 0 |
| 0.0004 | 0.0035 | 0.21 | `2.10·10^{−6}` | 0.222 | `7.2·10^{−6}` | `2.4·10^{−7}` |
| 0.0007 | 0.0060 | 0.36 | `5.64·10^{−6}` | 0.403 | `1.9·10^{−5}` | `5.1·10^{−7}` |
| 0.002 | 0.0174 | 1.05 | `4.90·10^{−5}` | (W > 1/2) | `1.7·10^{−4}` | `5.0·10^{−6}` |
| 0.006 | 0.0455 | 2.73 | `4.49·10^{−4}` | – | `1.6·10^{−3}` | `4.8·10^{−5}` |
| 0.02 | 0.160 | 9.54 | `4.95·10^{−3}` | – | `1.8·10^{−2}` | `4.5·10^{−4}` |

`off` ratios `8.7, 9.2, 11.0` vs `ε²` ratios `8.2, 9.0, 11.1` ⇒ second order; `off ≈ (0.04–0.05)·(max adj chord)²`. Inside the collar (`ε ≤ 0.0007`, `W ≤ 1/2`) Theorem A holds with margin `≈ 10⁵`. No 4D flux toy (smallest quantized flux at `N = 4` lies outside the collar).

---

## 5. What fails

(f1) Deterministic `δ_1 = O(h²)`: false (Prop B, 2D flux rows).
(f2) `O(h²)` on `E_RM`: not proved. By Prop C it is equivalent to `|Tr(Π_tR_BΠ_t)| ≤ C t²k + CΣW²trΠ_t + (defect)`; `R_B` is spin-traceless and the toys show this cancellation for random fields [H: linear response, first-order spin polarization of `Π_t` averages out], but `Π_t` is not spin-scalar and topological/flux regions realise the first-order value. A proof would need a bound on the spin polarization of `ran Π_t` against local curvature.
(f3) Pointwise smallness `h → 0`: unavailable. (J5) gives only `h < 1/120`; [H] at `β ≍ log N` the maximum over `6V` plaquettes of `β‖1−U_p‖²` is `≍ log V ≍ β`, so `h` is not `o(1)` under the law; Theorem A with `h` is therefore used only through the local form `ΣW trΠ` (Prop D).

---

## 6. Consequence for `S_1` and Lemma C*(i)

(J8), `d = 4`: `S_1(t) ≤ 8ℓ² TrΠ_t(−Δ_U)Π_t + 2Σ_y h(y)trΠ_t(y,y)` (block-internal gradient `≤` full).
Deterministic (Theorem A): `S_1 ≤ 8ℓ²(4t² + 70.29h)k + 2Σ_y h(y)trΠ_t(y,y)`.
On `E_RM` (Prop D): `S_1 ≤ λk + A_def + 2Σ_y h(y)trΠ_t(y,y)`, `λ = 8ℓ²[4t² + (4−2√2)a]`, `A_def = 8ℓ²(4−2√2)·24C_WC·Vσ/(aβ)`.
Theorem 4 (J8), `λ < 1` absorbed:
`(1−λ) rank Π_t(D) ≤ rank Π_{τ_θ}(D_c) + A_def + 2Σ_y h(y)trΠ_t(y,y) + θ^{−2}Γ_t²`.
Choice `a = ε/(16(4−2√2)ℓ²)`, `ℓt ≤ √ε/8` ⇒ `λ ≤ ε`; `a ≥ a_*` ⟺ `ℓ ≤ ℓ_max := [ε/(16(4−2√2)a_*)]^{1/2} ≍ ε^{1/2}(β/log β)^{1/4}`;
`A_def = Kℓ⁴Vσ/(εβ)`, `K = 3072(24−16√2)C_WC`; `A_def ≤ εVt⁴` ⟺ `t ≥ t_lo := K^{1/4}ε^{−1/2} ℓ β^{−1/2−1/1760}`.
Result. On `E_RM`, `ℓ ≤ ℓ_max`, `t_lo ≤ t ≤ √ε/(8ℓ)`:
`(1−ε) rank Π_t(D) ≤ rank Π_{τ_θ}(D_c) + εVt⁴ + 2Σ_y h(y)trΠ_t(y,y) + θ^{−2}Γ_t²`.
The gradient part of `S_1` is then `≤ εk + εVt⁴` with no upper bound on `k` required.
Range below `u_0`: `t_lo < u_0` ⟺ `ℓ < K^{−1/4}ε^{1/2}β^{1/1760}(log β)^{1/2}`; for larger `ℓ` the window lies in `t ≥ u_0`, where (J9) already controls `k`. `t_lo` reproduces the `σ`-floor threshold `β^{−1/2−1/1760}` of `OS@M:65-68` (times `ℓ`).
Conditional [H-conditional]: if (f2) held with defect `CVσ/β`, Prop C with layer cake on `W²` gives `δ ≍ u_0²`, `ℓ ≤ cε^{1/2}u_0^{−1}`, `t ≥ C ε^{−1/4}ℓ^{1/2}β^{−1/2−1/1760}`.

Remaining for Lemma S:
(S-b) `2Σ_y h(y)trΠ_t(y,y)`: untouched. The same layer cake (`h1_{h>b} ≤ 2ℓ^{−d}Σ_xφ_{xy}1_{φ_{xy}>b/2}`, then per-rectangle tails (J7)) reduces it to the multiplicity of a fixed rectangle in the decompositions of the loops `L_{xy}` (`OS@M:147`); that count is not done here.
(S-c) `θ^{−2}Γ_t²`: `Γ_t² ≤ (1−t²)^{−1}[4S_1 + t²‖(1−P)Π_t‖²_op Σ_{v'<t²/4}v'^{−1}‖(1−P)ψ'‖²]` (`OS@M:167-168`); the `4S_1` part is covered above with `ε ≪ θ²`; the inverse moment of deeper modes is open.
