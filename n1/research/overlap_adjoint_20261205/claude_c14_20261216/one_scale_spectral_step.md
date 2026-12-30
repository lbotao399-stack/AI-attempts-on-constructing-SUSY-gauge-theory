Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input main f92c07c25ae6536a4db246e1012b191d1126d039. Distinct (non-Anthropic) analytic review requested.

# One-scale spectral step (frontier §5.3, Lemma C): audit, exact coarse operator, proved half, missing lemma

Keys. `M` = main `f92c07c25ae6536a4db246e1012b191d1126d039` (read-only clone). `OA` = `n1/research/overlap_adjoint_20261205/` at `M`.
`SW` = `OA/overlap_spectral_windows_dec13.md`, `CR` = `OA/overlap_color_resolution_dec13.md`, `BA` = `OA/overlap_binary_averages_dec13.md`, `RM` = `OA/overlap_rectangle_moments_dec13.md`, `UV` = `OA/uv20_exact_blocking.md`, `TM` = `OA/overlap_tube_marks_dec16.md`.
`FR` = scratch `c14/frontier.md`, `KR` = scratch `c14/regime/kappa_regime.md` (not repo files).
[H] = heuristic step. Unmarked = proved here or imported with citation. Scripts/outputs: `c14/C/*.py`, `c14/C/*.out`.

Imported statements (read at `M`):
- (I1) `SW@M:47-67`: on an event `E_SW`, `μ(E_SW^c) ≤ e^{-Vσ}`, for `u_0 ≤ t ≤ t_0`: `|rank Π_t − Tr B_t| ≤ CVt³u_0`, `|rank Π_t/(Vt⁴) − 6/π²| ≤ C[u_0/t + t² + 1/(Nt)]`; `SW@M:330-333`: no control below `t = C_0u_0`.
- (I2) `SW@M:79-97`: `R = AF − FA_f`, `‖RP_p‖²_HS ≤ Cu_0²`; `F` = colour resolution, `FF† = 1` (`CR@M:26-43`), mean squared hop `⟨Σ_{x'}‖O(x,x')F(x')−F(x)‖²_HS⟩ ≤ Cu_0²`.
- (I3) `BA@M:69-86` (3): site-`L⁴` chord of a `d×l` rectangle `≤ C√((dl/β)(1+d/H)(1+l/H))`, `H` = largest power of 2 `≤ √β/log β` (`RM@M:21-23`).
- (I4) `RM@M:24-40` (1): `⟨|1−U_{d×l}|² 1_{X_{d,l}≥a}⟩ ≤ C[(dl/β)e^{−ca} + (dl)²σ/β]`, `σ = β^{−1−1/440}`, `1 ≤ d,l ≤ 2H`, event failure `≤ e^{−Vσ}`.
- (I5) `UV@M:33-46`: fermion block `Q`: 81 spinors transported to the root along the increasing-coordinate tree, coefficient `1/9`; `QQ† = 1`, `QC^{-1}Q^T = C^{-1}`, `Q chir = chir Q`, `Q` trivial on spin. `UV@M:66-71`: coarse gauge link = ordered product of its three fine links. `UV@M:163-191`: `Q_b`, `b = 3^j`, hierarchical paths, `Q_bQ_b† = 1`, accumulated kernel covariance `−c_bC^{-1}`, `c_b = (1−b^{-1})/2`. `UV@M:116-126`: plus convention, `⟨λλ^T⟩ = −A^{-1}` for exponent `+λ^TAλ/2`. `UV@M:16`: `C = spinJ^{-1}chir` (spin only).
- (I6) `TM@M:22-30, 70-77`: tube = links `e^{iH_μ/N}e^{Y_e}`, `‖Y_e‖ ≤ M/N²`.
- (I7) `FR:22-24`: `2D−1` unitary, `D+D* = 2D*D`; `μ_0 = p_0 dμ_β/Z_0`, `p_0 = ∏_l v_l`.
- "Straight transports Haar-mix at distance `Cβ`" (`FR:169`): not located in `OA` at `M` (grep for Haar/mix/distance). Closest: `FR:87` citing `#305/7662927466` (straight terminal products at `b=N/32` within `Cβ^{−1/440}` of product Haar). Not used below.

Notation. `d = 4`, `ℓ = 3^j`, `n = 12V`, `n̄ = 12V/ℓ⁴`, `Q = Q_ℓ : ℂ^n → ℂ^{n̄}`, `P = Q*Q`. `Π_t(D) = 1_{D*D ≤ t²}` (`|chir D| = |D|`). `k(t) = rank Π_t(D)`. `s_ℓ = (1+ℓ^{-1})/2`.

---

## 1. Audit of the statement

### 1.1 What `Ū` is

`UV@M:66-71, 163-170` ⇒ `Ū_μ(X) = ∏_{a=0}^{ℓ−1} U_μ(ℓX + aμ̂)` (straight ordered product). The 81-path average is the fermion map `Q` (`UV@M:33-46`), not the gauge map. Correction 0: "81-path average" in `FR:165` refers to `Q`.

Exact consequence: coarse `d̄×l̄` rectangle holonomy of `Ū` = fine `ℓd̄ × ℓl̄` rectangle holonomy of `U`.

### 1.2 Dimensions and free normalization

Fine count: `rank Π_t(D_f) = 12·#{p thermal: s(p) ≤ t}`. Coarse lattice `N/ℓ` (even temporal period, `UV@M:27-30`), thermal set `{P = ℓp}` identical.
`rank Π_{ℓt}(D̄_f) = 12·#{P: s(P) ≤ ℓt} ≈ 12·(V/ℓ⁴)(2π)^{−4}·(π²/2)(2ℓt)⁴ = (6/π²)Vt⁴ = rank Π_t(D_f)` at leading order. Consistent; argument `ℓt` correct; both ranks on full spin–colour spaces (`12V`, `12V/ℓ⁴`).

Subleading (free symbol, `free4d_counts.out`, continuum rays, `2·10⁵` directions):
`rank Π_t(D_f)/((6/π²)Vt⁴) − 1 = −0.665 t² + O(t⁴)`,
`rank Π_{ℓt}(D̄_f)/rank Π_t(D_f) − 1 = −0.665(ℓ²−1)t² + O(ℓ⁴t⁴)` (measured `/(ℓt)²`: `−0.588` at `ℓ=3`, `−0.65` at `ℓ=9,27`, small `t`);
grid at `N=486`: extra `O(1/(Nt))` (1–5 % at `Nt ≈ 15–24`).

Correction 1: even for `U ≡ 1`, `|rank Π_t − rank Π_{ℓt}(D̄)| ≥ c(ℓ²−1)t²·Vt⁴`. With `ℓ ≈ u_0^{-1}` and `t ≤ u_0/C`, `(ℓt)² ≤ C^{-2}` is not `o(1)`. Required: `ε = ε(β) + C(ℓt)² + C/(Nt)`, or upper end `t ≤ ε_1/ℓ` with `ε_1 → 0`.

### 1.3 Coarse range and coarse `u_0` under the proved gauge input

By 1.1 and (I3), coarse rectangle chords of `Ū`:
`|1−Ū_{d̄×l̄}|_4 ≤ C√((d̄l̄/β̄)(1+d̄/H̄)(1+l̄/H̄))`, `β̄ := β/ℓ²`, `H̄ := H/ℓ`.

Coarse plaquette (`d̄=l̄=1`):
`|1−Ū_p|_4 ≤ C(ℓ/√β)(1+ℓ/H)`.
At `ℓ ≈ u_0^{-1} = √(β/log β)`: `ℓ/√β = (log β)^{−1/2}`, `ℓ/H = (log β)^{1/2}` ⇒ bound `≍ C`. Not small.
At `ℓ ≤ εH`: bound `≤ Cε/log β`.

Scaling of the colour-resolution recipe (`CR@M:47-153`, `BA@M:24-59`) with (I3) as the only gauge input (a transcription of the recipe, not a coarse theorem): every quantity enters through `(β, H) → (β̄, H̄)`:
`ū² ≍ h_J^{−2} + (1 + J + h_J²/H̄²)/β̄`, optimum `ū² ≍ ℓ² log β/β`, i.e.
`ū = ℓu_0`.
Coarse local-law range (I1 transcribed): `ū ≤ ℓt ≤ t_0` ⟺ `u_0 ≤ t ≤ t_0/ℓ`.
⇒ With area-type chords the coarse law is the fine law in coarse units: one blocking step gains nothing below `u_0`. At `ℓ ≈ u_0^{-1}` the interval `[u_0, t_0/ℓ] = [u_0, t_0u_0]` is empty.
(The coarse chain additionally needs coarse admissibility/locality of `D̄` and its own event; neither is available. [H] With coarse chord `O(1)` in `L⁴`, coarse plaquettes beyond the collar threshold occur at positive density, so `D̄(Ū)` needs a definition off the admitted support.)

Correction 2: `ℓ ≤ εH` (not `ℓ ≈ u_0^{−1}`); the lower end `Cu_0²` presupposes `ū ≈ u_0` in coarse units, which needs a sub-area (perimeter-type) chord bound `|1−U_{d×l}|_4² ≤ C(d+l)β^{−1}polylog β` for `d,l ≤ ℓ` — not available.

### 1.4 Probability level

(I4) has the floor `(dl)²σ/β`, so on any event of failure `e^{−Vσ}` a site fraction `ρ_r ≍ σ/β = β^{−2−1/440}` of rough plaquettes (`|1−U_p| ≥ c_0`) is not excluded. Each rough site can be bounded in a rank count only by its fibre dimension `12`.
Defect budget: `12ρ_rV ≤ εVt⁴` ⟺ `t ≥ (12ρ_r/ε)^{1/4} ≍ β^{−1/2−1/1760}`.
[H] Forcing a fraction `ρ` of sites into a configuration carrying an unblockable low mode costs `log`-probability `≍ ρVβ`; at level `e^{−cVσ}` this allows `ρ ≍ σ/β`, which exceeds `εt⁴` for `t ≲ u_0/log β`.
Correction 3: for `t < u_0` the event probability must be weakened to `1 − exp(−cεVt⁴β)` (or the statement made in `E_0`-mean), unless a local large-deviation bound removes the floor.

### 1.5 Heuristic truth

Scales: `aΛ = e^{−π²β/3}(2π²β/3)^{1/3}(1+O(1/β))` (`KR:28`) `≪ u_0⁴` for every `κ`, also on the matched trajectory `B_T` (`KR:42-44`). Hence `t ∈ [u_0², u_0]` ⇒ `Nt ≫ ΛN`: perturbative UV window in every regime of `KR:125-132`; the `κ` thresholds `2/π²`, `3/π²` concern only `t ~ 1/N`.

[H] Perturbative: `s_fine = Z|p|/2`, `Z − 1 = O(1/β)`; straight-product coarse field carries link noise of variance `≍ ℓ/β` (perimeter self-energy), `Z̄ − 1 = O(ℓ/β)`. Hence
`rank Π_{ℓt}(D̄)/rank Π_t(D) − 1 = O(ℓ/β + (ℓt)² + 1/(Nt))` [H], for `ℓ ≪ β` and coarse field admissible.
So Lemma C is expected true (with Corrections 1–3) in the free regime and on `B_T`; it is not reachable with area-type inputs (1.3).

### 1.6 Corrected statement

Lemma C* (two halves).
(C*i) Fine ↔ exact RG coarse operator `D_c` (defined in §2.1): for `ℓ ≤ εH`, `t_lo ≤ t ≤ ε_1/ℓ`, on an event of probability `≥ 1 − exp(−cεVt⁴β)`:
`rank Π_{ℓt}(D_c) ≤ rank Π_{t(1+Cℓ²t²)}(D)` and `rank Π_t(D) ≤ rank Π_{ℓt(1+θ)}(D_c) + εVt⁴`, `θ, ε → 0`.
(C*ii) `D_c` ↔ overlap `D̄(Ū)`: `|rank Π_τ(D_c) − rank Π_τ(D̄)| ≤ ε V̄τ⁴` up to threshold shifts, coarse field admissible.
The first inequality of (C*i) is proved below for every field and every `t`. The second reduces exactly to Lemma S (§3). (C*ii) is open; toy evidence §4.

---

## 2. Proved

### 2.1 The exact coarse operator

`D` normal (`2D−1` unitary), eigenvalues `(1+e^{iθ})/2`. `μ_0`-a.s. invertible (`p_0 = ∏v_l = 0` on `ker D ≠ 0`, I7).
`D^{-1} = 1 − i tan(θ/2) =: 1 + iK`, `K = −i(D^{-1}−1) = −i(1−D)D^{-1}` Hermitian, `v = |d|² = (1+κ²)^{-1}`.
`√v ≤ t` ⟺ `|κ| ≥ a(t) := √(t^{−2}−1)`.

At fixed fine `U`, `χ_ℓ = ℓ^{−1/2}Qλ + ζ`, `⟨ζζ^T⟩ = −c_ℓC^{-1}` (I5), `⟨λλ^T⟩ = −D^{-1}C^{-1}`, `[C,Q]=0` (C spin-only, Q spin-trivial):
`⟨χχ^T⟩ = −[ℓ^{-1}QD^{-1}Q* + c_ℓ]C^{-1} =: −D_c^{-1}C^{-1}`,
`D_c^{-1} = ℓ^{-1}(1 + iQKQ*) + c_ℓ = s_ℓ + iK̄`, `K̄ := ℓ^{-1}QKQ*`.
Properties:
`D_c^{-1} + D_c^{-1*} = 2s_ℓ` ⇒ `D_c + D_c* = 2s_ℓD_c*D_c`, `2s_ℓD_c − 1` unitary;
`D_c` normal; gauge covariant (`K ↦ GKG^{-1}`, `Q ↦ ḠQG^{-1}`, `Ḡ` = `G` at roots ⇒ `K̄ ↦ ḠK̄Ḡ^{-1}`);
`σ(D_c)² = (s_ℓ² + κ̄²)^{-1}`; free low modes: `κ ≈ −2/|p|`, `σ(D_c) ≈ ℓ|p|/2 = |P|/2`.
`σ(D_c) ≤ τ` ⟺ `|eig QKQ*| ≥ ā(τ) := ℓ√(τ^{−2} − s_ℓ²)`.

### 2.2 Proposition 1 (unconditional upper bound on coarse count)

For every field with `D` invertible, every `ℓ = 3^j`, every `t` with `(ℓ−1)(ℓ+3)t² < 4`:
`rank Π_{ℓt}(D_c) ≤ rank Π_{t_+}(D)`, `t_+ = t[1 − (ℓ−1)(ℓ+3)t²/4]^{−1/2}`.
Proof. `QQ* = 1` ⇒ Poincaré separation: `λ_i^↓(QKQ*) ≤ λ_i^↓(K)`, `λ_i^↓(−QKQ*) ≤ λ_i^↓(−K)`, `i ≤ n̄`. Hence `#{|eig QKQ*| ≥ A} ≤ #{|κ| ≥ A}` for all `A > 0`. Take `A = ā(ℓt)`:
`ā(ℓt)² = ℓ²((ℓt)^{−2} − s_ℓ²) = t^{−2} − ℓ²s_ℓ² = t^{−2} − 1 − (ℓ−1)(ℓ+3)/4 = a(t_+)²`. ∎
Constants absolute; no `β`, `N`, event. Composition: `Q_{ℓℓ'} = Q_{ℓ'}Q_ℓ`, `c_{3b} = 1/3 + c_b/3` (`UV@M:182-191`) ⇒ same bound at every width, including `b = N/32`.
Direction: lower bound on the fine low count by the coarse one. C14 (Lemma B, `FR:142-147`) needs the converse.

### 2.3 Proposition 2 (exact identity)

For `A, A' > 0`, `Π = 1_{|K|≥A}`, `E = 1_{|QKQ*|≥A'}`:
`rank Π − rank E = ‖(1−P)Π‖²_HS + ‖(1−E)QΠ‖²_HS − ‖EQ(1−Π)‖²_HS`.
Proof. `Tr Π = Tr(PΠ) + Tr((1−P)Π)`, `Tr(PΠ) = Tr(QΠQ*) = Tr(EQΠQ*) + Tr((1−E)QΠQ*)`, `Tr E = Tr(EQQ*) = Tr(EQΠQ*) + Tr(EQ(1−Π)Q*)`. ∎
Check: residual `≤ 1.1·10^{−14}` in all toy runs (`toy2d_N36_l3.out`, column `id_err`).

### 2.4 Proposition 3 (leakage through the intertwining defect)

`R := QK − (QKQ*)Q = QK(1−P) = −iQD^{-1}(1−P)` (since `Q(1−P) = 0`).
Eigenvectors `QKQ*φ = κ̄φ`, `Kψ = κψ`: `(κ − κ̄)⟨φ,Qψ⟩ = ⟨φ,Rψ⟩`.
`A' = (1−θ)A`, `|κ| ≥ A`, `|κ̄| < A'` ⇒ `|κ − κ̄| ≥ θ|κ|` ⇒
`‖(1−E)QΠ‖²_HS ≤ θ^{−2}‖RK^{-1}Π‖²_HS = θ^{−2}Γ²`,
`K^{-1} = iD(1−D)^{-1}`, `Γ := ‖QD^{-1}(1−P)D(1−D)^{-1}Π‖_HS`.
`(1−P)D − D(1−P) = [D,P]`, `Q(1−P) = 0` ⇒ `QD^{-1}(1−P)D = QD^{-1}[D,P]`; on `ran Π_t`, `‖(1−D)^{-1}‖ ≤ (1−t²)^{−1/2}`:
`Γ_t² ≤ (1−t²)^{−1}‖QD^{-1}[D,P]Π_t‖²_HS`.

### 2.5 Theorem 4 (two-sided bracket, unconditional form)

For `0 < θ < 1`, `t < 1`:
`rank Π_{ℓt}(D_c) ≤ rank Π_{t_+}(D)`,
`rank Π_t(D) ≤ rank Π_{τ_θ}(D_c) + S_1(t) + θ^{−2}Γ_t²`,
`S_1(t) := ‖(1−P)Π_t(D)‖²_HS`, `τ_θ = [s_ℓ² + (1−θ)²(t^{−2}−1)ℓ^{−2}]^{−1/2} ≤ ℓt/((1−θ)√(1−t²))`.
Proof. Prop 1; Prop 2 with `A = a(t)`, `A' = (1−θ)a(t) = ā(τ_θ)`, drop `−‖EQ(1−Π)‖²`, Prop 3. ∎
Lemma C*(i) ⟸ `S_1(t) + θ^{−2}Γ_t² ≤ εVt⁴` (Lemma S) plus `t_+ = t(1+O(ℓ²t²))`.

### 2.6 Proposition 5 (covariant block Poincaré, canonical paths)

Block `B` (side `ℓ`), `f: B → ℂ^{12}`, `(∇_bf) = U_bf(x+μ̂) − f(x)`. `γ_{xy}`: coordinate-ordered path `y → x` (coordinate 1 first). `T_γ` its transport; `T_{xry}` = tree transport `y → root → x` (the one in `P`). `L_{xy} = γ_{xy}^{−1}∘(x r y)` closed. `h(y) := ℓ^{−d}Σ_{x∈B}‖1 − hol(L_{xy})‖²_op`.
`‖(1−P)f‖²_B ≤ 2dℓ²‖∇_Uf‖²_B + 2Σ_{y∈B}h(y)|f(y)|²`.
Proof. `((1−P)f)(x) = ℓ^{−d}Σ_y[f(x) − T_{xry}f(y)]`, `f(x) − T_{xry}f(y) = [f(x) − T_γf(y)] + T_γ[1 − hol(L_{xy})]f(y)`.
`|f(x) − T_γf(y)|² ≤ |γ|Σ_{b∈γ}|∇_bf|²`, `|γ| ≤ dℓ`; `#{(x,y): b ∈ γ_{xy}} ≤ ℓ^{d+1}` (bond in direction `μ` fixes `x_ν, ν<μ` and `y_ν, ν>μ`; free: `ℓ^{d−μ}·ℓ^{μ−1}·ℓ²`).
Jensen, `|a+b|² ≤ 2|a|²+2|b|²`: `Σ_x|(1−P)f(x)|² ≤ 2ℓ^{−d}·dℓ·ℓ^{d+1}‖∇f‖² + 2Σ_yh(y)|f(y)|²`. ∎
`hol(L_{xy})`: product of `≤ d²` conjugated rectangle holonomies of sides `≤ ℓ` ⇒ by (I3), `⟨h⟩ ≤ Cd⁴(ℓ²/β)(1+ℓ/H)²`; `ℓ ≤ εH` ⇒ `⟨h⟩ ≤ Cε²/(log β)²`.
HS form, `ψ_i` orthonormal basis of `ran Π_t`:
`S_1(t) ≤ 2dℓ² Tr(Π_t(−Δ_U)Π_t) + 2Σ_y h(y) tr Π_t(y,y)`.

### 2.7 Proposition 6 (HS → subspace)

`X = Π_t(1−P)Π_t`, `Tr X = S_1`. For `η ∈ (0,1)`: `S' = 1_{X≤η}ran Π_t`, `dim S' ≥ k − S_1/η`, `‖Qψ‖² ≥ (1−η)‖ψ‖²` on `S'`. Immediate (Markov on eigenvalues of `X`).

---

## 3. The missing estimate

Lemma S (low-mode blockability). For `ℓ ≤ εH`, `t_lo ≤ t ≤ ε_1/ℓ`, some `θ(β) → 0`, `ε(β) → 0`, on an event `E_S`:
`‖(1−P_ℓ)Π_t(D)‖²_HS + θ^{−2}‖Q_ℓD^{-1}[D,P_ℓ](1−D)^{-1}Π_t(D)‖²_HS ≤ ε(β)Vt⁴`.

Theorem 4 + Lemma S ⇒ Lemma C*(i) with error `εVt⁴` and threshold factors `1+θ`, `1+Cℓ²t²`. Same-threshold form needs in addition the shell bound `rank Π_{(1+θ)t}(D) − rank Π_t(D) ≤ εVt⁴` (available only for `t ≥ u_0`, `SW@M:217-227` (5)).

Reduction of the first term by Prop 5 to two inputs:
(S-a) coercivity: `Tr(Π_t(−Δ_U)Π_t) ≤ C_*t²k + δ_1k`, `ℓ²δ_1 → 0`. Free: `−Δ ≤ C_*D_f*D_f` (ratio `→ 4` at `p → 0`; toy `4.00`). Interacting: available deterministic input is the kernel gap `H_W² ≥ 1 − 30·(adjoint chord)` (`OA/charged_interior_mixed_action.md@M:41`); [H] a norm-based coercivity proof from it carries a first-order curvature error `δ_1 ≍ |F| ≍ β^{−1/2}` ⇒ needs `ℓ ≪ β^{1/4}`. Toy: offset is second order, `δ_1 ≈ 1.25σ²` (perim), `≈ 0.8σ²` (area) ⇒ [H] `δ_1 ≍ 1/β`, `ℓ ≪ √β` suffices. The cancellation is not proved.
(S-b) defect budget/delocalization: `Σ_yh(y)trΠ_t(y,y) ≤ δ_2k`, `δ_2 → 0`. Site means (I3) do not suffice: `trΠ_t(y,y)` is controlled only for `t ≥ u_0` (`SW@M:311-322` (7)). Sufficient: either `trΠ_t(y,y) ≤ Ck/V` off a set of `εVt⁴` sites, or `⟨h^p⟩^{1/p} ≤ Cpℓ²/β` for `p ≤ C log β` without the `σ`-floor of (I4) (then Hölder: `Σh·diag ≤ (12V⟨h^p⟩)^{1/p}k^{1−1/p} ≤ εk` at `t ≥ u_0²`). By §1.4 the second fails at probability level `e^{−Vσ}`.
The `Γ`-term: orthonormal eigenbasis `Dψ' = d'ψ'` (`D` normal, `ran Π_t` invariant), split `|d'| ≥ |d|/2` / `|d'| < |d|/2`:
`Γ_t² ≤ (1−t²)^{−1}Σ_{ψ∈Π_t}Σ_{ψ'}|d/d'|²|⟨ψ',(1−P)ψ⟩|² ≤ (1−t²)^{−1}[4S_1(t) + t²‖(1−P)Π_t‖²_op Σ_{v' < t²/4}v'^{−1}‖(1−P)ψ'‖²]`:
a roughness-weighted inverse moment of deeper modes, i.e. a Lemma B-type input at scale `ℓ`.

Single precise missing statement (smallest form found): Lemma S, equivalently (S-a)+(S-b)+(Γ), on an event of probability `≥ 1 − exp(−cεVt⁴β)`.
Why the local-law mechanism does not supply it: (I1) tests `D` against free plane waves `F P_p` (delocalized, site means suffice); Lemma S tests `(1−P)` against the unknown modes of `D` (localization unknown below `u_0`).

---

## 4. Toy checks (2D U(1), overlap `ρ = 1`, antiperiodic time, `N = 36`, seed 11; `toy2d_u1.py`, `toy2d_grad.py`)

Fields: free; `perim` (iid link angles `N(0,σ²)`, loop variance `∝` perimeter); `area` (iid plaquettes `N(0,σ²)`, loop variance `∝` area); random gauge transformation added. Each run `≈ 20 s`, `< 0.5 GB`.

Exact statements (every run, every `τ`): Prop 1 `ok`; Prop 2 residual `≤ 10^{−14}`; Theorem 4 bracket holds (`θ = 0.2, 0.5`).

`ℓ = 3`, `τ = ℓt = 0.5`, `k = rank Π_t(D)`:
| field | `k` | `#D_c` | `#D̄(Ū)` | `S_1/k` | `Γ²/k` | coarse plaq rms |
|---|---|---|---|---|---|---|
| free | 24 | 24 | 24 | 0.038 | 0.0019 | 0 |
| perim 0.1 | 24 | 24 | 24 | 0.048 | 0.0028 | 0.38 |
| perim 0.2 | 24 | 20 | 24 | 0.077 | 0.0064 | 0.77 |
| perim 0.3 | 24 | 20 | 24 | 0.121 | 0.0148 | 1.15 |
| area 0.1 | 24 | 22 | 26 | 0.043 | 0.0024 | 0.28 |
| area 0.2 | 26 | 24 | 26 | 0.059 | 0.0042 | 0.55 |
| area 0.3 | 26 | 24 | 26 | 0.082 | 0.0076 | 0.83 |
Free `S_1/k` vs `(ℓ²−1)t²/6`: `0.038` vs `0.037`.

Noise floor `S_1/k − (S_1/k)_free` (lowest 4 modes):
`ℓ=3`: perim `0.0105, 0.041, 0.088` (`σ = .1,.2,.3`) `≈ 1.0σ²`; area `0.0063, 0.025` `≈ 0.62σ²`.
`ℓ=9` (`toy2d_N36_l9.out`): perim `0.048, 0.177` (ratio to `ℓ=3`: `4.6, 4.3` ≈ path-length ratio 4); area `0.045, 0.168` (ratio `7.1, 6.7`, toward `ℓ²` ratio 9).
⇒ `‖(1−P)ψ‖² ≈ c(ℓt)² + δ_gauge²`, `δ_gauge² ≍` mean squared block-loop holonomy (`≍ ⟨h⟩`), not `ℓ²×` holonomy. 4D transcription [H]: `δ_gauge² ≍ ℓ/β` (perimeter) or `≤ ℓ²/β` (area input, I3).

Coercivity (`toy2d_grad_N36_l3.out`, independent draws): `⟨−Δ_U⟩/k = 4⟨D*D⟩/k + offset`, offset `0.012, 0.050` (perim `.1,.2`), `0.007, 0.033` (area `.1,.2`): second order in `σ`. Prop 5 RHS/`S_1` `≈ 45–55` (constant `2dℓ²` times the gradient offset); holonomy part `2Σh|ψ|²/k = 0.054, 0.18, 0.017, 0.072` vs floor `0.011, 0.039, 0.006, 0.025` (overestimate `≈ 3–5`).

(C*ii) evidence: `#D̄(Ū)` tracks `k` within `±2` while coarse plaquette rms `≲ 1`; at `ℓ = 9`, area `σ = 0.2` (coarse plaquette rms `1.51`, coarse `|H_W|_min = 0.08`): `#D̄ = 1` vs `k = 4`, `#D_c = 4`. `D_c` stays consistent where `D̄(Ū)` degenerates (the regime of §1.3 at `ℓ ≈ u_0^{−1}`).

Free 4D (`free4d_counts.out`): §1.2 numbers.

---

## 5. Constants

Prop 1–3, Theorem 4, Prop 6: deterministic, absolute constants, all `β, N`, every field with `D` invertible (`μ_0`-a.s.).
Prop 5: constants `2dℓ²`, `2`; `⟨h⟩ ≤ Cd⁴(ℓ²/β)(1+ℓ/H)²` on `E_RM` (I3), `C` absolute.
§1.2: `0.665(ℓ²−1)t²` numerical (free symbol, `ρ = 1`).
§1.3: `ū = ℓu_0` up to the constants of `CR`, `BA` (no `N` dependence beyond the event).
§1.4: `ρ_r ≍ β^{−2−1/440}` from (I4) at `a ≍ β`; threshold `t ≍ β^{−1/2−1/1760}`.
