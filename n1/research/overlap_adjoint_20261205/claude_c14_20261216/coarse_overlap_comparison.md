Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 82535a7; review #604. Distinct (non-Anthropic) analytic review requested.

# (C*ii): fixed-`U` coarse operator `D_c` versus coarse overlap `D̄ = D(Ū)`

Keys. `P` = `82535a748c1f0186ce29c175cd025bc11d50bbb0` (PR #600 head, read-only clone). `R` = `dc54614e432a3e5e52fd6bff7c129c508f4dfd9a` (main). `OA` = `n1/research/overlap_adjoint_20261205/`, `CC` = `OA/claude_c14_20261216/`.
`OS` = `CC/one_scale_spectral_step.md`, `WH` = `CC/weighted_holonomy.md`, `ER` = `CC/errata_review_604.md`, `LMC` = `CC/low_mode_coercivity.md`, `PB` = `CC/perimeter_block_holonomy.md`, `PLC` = `OA/plaquette_low_mode_count.md`, `SW` = `OA/overlap_spectral_windows_dec13.md`, `CRV` = `OA/review_claude_c14_20261216/coercivity_review.md`, `TB` = `n1/research/transport_bounds_20261216/terminal.md`.
[N] numerical, [H] heuristic, unmarked = proved here or imported. Scripts/outputs (`c14/Cii/`): `free4d_cii.py`, `free4d_cii.out` (sections A–F); `toy2d_cii.py`, `t_<model><amp>_l<ℓ>.out`.

## 0. Imported (read at the stated commit)

- (A1) `OS@P:96-103`: `D_c^{-1} = ℓ^{-1}QD^{-1}Q* + c_ℓ = s_ℓ + iK̄`, `K̄ = ℓ^{-1}QKQ*`, `K = −i(D^{-1}−1)`, `s_ℓ = (1+ℓ^{-1})/2`, `c_ℓ = (1−ℓ^{-1})/2`; `D_c` normal; gauge covariance `Q ↦ ḠQG^{-1}`, `Ḡ = G` at roots; `σ(D_c)^{-2} = s_ℓ² + κ̄²`. `OS@P:28-30`: `Ū_μ(X) = ∏_{a<ℓ}U_μ(ℓX+aμ̂)`. `WH@P:11`: `Q_b`: one tree path per fine site, coefficient `b^{-2}`, `QQ* = 1`.
- (A2) `CRV@R:164-204`: `D` invertible, `0<δ<1/2`: `k(t) ≤ rank Π_{τ_{2δ}}(D_c) + 2S_1(t)/δ`, `τ_{2δ} ≤ ℓt/(1−2δ)`. `CRV@R:206-237`, `TB@R:20-30`: `s_ℓD_c = A(1)`, detected kernels.
- (A3) `ER@P:24-25`: uniform free rank separation withdrawn (`N=486, ℓ=3, t=0.03`: both counts `28392`). `CRV@R:84-92`: `s(rn)² = r²/4 + r⁴(1/16 − Σn_i⁴/12) + O(r⁶)`.
- (A4) `LMC@P:11-14` = `PLC@P:9,13,28,30-33`: `lap_i = 1−(T_i+T_i*)/2`, `diff_i = (T_i−T_i*)/2`, `inc_i = lap_i + γ_idiff_i`, `H_0 = −1 + Σ_iinc_i`; `H_0*H_0 − 1 = Σ_{i<j}(P_ij + R_ij)`, `P_ij = (1−T_i)*lap_j(1−T_i)`; `R_ij` = path differences, total coefficient `≤ 5` per pair, each with one face, block norm `≤` face chord, endpoints within three steps of a face vertex; `W(x)` = 30·max adjoint chord of faces within distance 4; `S = |H_0|`, `H_0 = V_polS`, `2D = 1 + V_pol`, `‖S‖ ≤ 7`; `L ≤ 14D*D + W` (PLC (3)). `LMC@P:14`: `‖1−Ad U‖ ≤ 2‖1−U‖`. `LMC@P:31-33`: free `a = Σ(1−c_i)−1`, `b = Σsin²p_i`, `S_0 = (a²+b)^{1/2}`, `|d|² = (1+a/S_0)/2`.
- (A5) `WH@P:124-135` (Theorem (S-b)); `WH@P:144-157` (§3.4: `S_1 ≤ λk + A_def + 2δ_2k + 2A_b`, conditions, window `max(t_a,t_b) ≤ t ≤ √(εδ)/(16ℓ)`, and the open upper bound on `rank Π_τ(D_c)`, `τ < ℓu_0`).
- (A6) `SW@P:14-29` (hypotheses: admitted collar fields, `β/log N` in a compact interval, event of threshold erasure), `SW@P:47-67` ((1), (2)), `SW@P:79-97` (inputs (3)), `SW@P:102-128` (free symbol), `SW@P:330-333` (no control below `C_0u_0`).
- (A7) `OS@P:46-61` (coarse chords under area-type input, `β̄ = β/ℓ²`, `ū = ℓu_0`, transcription only; Correction 2). `PB@P:166-173` (rough-plaquette floor at failure `e^{−Vσ'}`), `PB@P:193-200` (§8: area ⇒ empty window below `u_0`; perimeter [H] ⇒ `ū ≍ ℓ^{1/2}u_0`). `ER@P:39`: PB Theorems 5.1–5.2 conditional on Lemma G.
- (A8) `OS@P:199-201`: toy `#D̄(Ū)` within `±2` of `k` while coarse plaquette rms `≲ 1`.

Notation. `d = 4`, `ℓ = 3^j`, `P = Q*Q`. `Π_t(X) = 1_{X*X ≤ t²}`, `k(t) = rank Π_t(D)`, `ρ(x) = trΠ_t(x,x)`, `S_1(t) = ‖(1−P)Π_t‖²_HS`. GW-normal: `X + X* = 2X*X`; then `X*X = Re X`, and, `X` invertible, `X = (1+iK_X)^{-1}`, `K_X` Hermitian, `σ(X)^{-2} = 1 + κ_X²`.

---

## 1. Free theory

### 1.1 Symbols (exact)

`D(p) = (S_0 + a + iγ·sin p)/(2S_0)` ⇒ `D(p)^{-1} = 1 − iγ·sin p/(S_0+a)` ⇒
`K(p) = −γ·k(p)`, `k(p) = sin p/(S_0+a) = sin p·(S_0−a)/b`  (`(S_0+a)(S_0−a) = b`),
`σ(D(p))^{-2} = 1 + |k(p)|²`.
`Q` at `U ≡ 1`: `Q e^{ip·x} = q(p)e^{iℓp·X}`, `|q(p)|² = ∏_μ sin²(ℓp_μ/2)/(ℓ²sin²(p_μ/2))`; aliases `p_m = (P+2πm)/ℓ`, `m ∈ ℤ_ℓ⁴`, `Σ_m|q(p_m)|² = 1` ([N] A: `≤ 2·10^{−15}`).
`QKQ*(P) = −γ·B(P)`, `B(P) := Σ_m|q(p_m)|²k(p_m)`.
`D_c(P)^{-1} = s_ℓ − iγ·B/ℓ`, `σ_c^{-2} = s_ℓ² + |B|²/ℓ²`;
`D̄(P) = (1 − iγ·k(P))^{-1}`, `σ_o^{-2} = 1 + |k(P)|²`;
`D̂(P) := (1 − iγ·B/ℓ)^{-1}`, `σ̂^{-2} = 1 + |B|²/ℓ² = σ_c^{-2} + 1 − s_ℓ²`.
Thermal: `ℓ` odd ⇒ `ℓ(n+½) = ℓn + (ℓ−1)/2 + ½`, `P_0` antiperiodic on `N/ℓ`. `D_c`, `D̄`, `D̂` diagonal in `P`, eigenvalue multiplicity `12` per `P` (`γ`-odd parts `±|B|/ℓ`, `±|k(P)|`).
Per mode: `‖(α + iγ·β)χ‖² = (α² + |β|²)‖χ‖²`, `α ∈ ℝ`, `β ∈ ℝ⁴`.

### 1.2 Common continuum limit [N, A]

`|σ_o(rn)/(r/2) − 1| ≤ 0.012`, `σ_c(rn)/(r/2) − 1 ∈ [0.0044, 0.0080]` at `r = 0.4`, both `∝ r²` (`ℓ = 3, 9, 27`): `σ_c, σ_o = |P|/2 + O(|P|³)`.

### 1.3 Discrepancy

[N, E] `|B(P)/ℓ|² − |k(P)|² = (4/3)(1−ℓ^{-2})(1 − Σ_μn_μ⁴) + O(r²)`, `P = rn` (residual`/r² ≤ 0.46`, `ℓ = 3, 9, 27`).
⇒ `σ̂^{-2} − σ_o^{-2} = (4/3)(1−ℓ^{-2})(1−Σn⁴) + O(r²)`,
`σ_o/σ̂ = 1 + (2/3)(1−ℓ^{-2})(1−Σn⁴)σ̂² + O(σ⁴)`, coefficient `∈ [0, (1−ℓ^{-2})/2]` (`Σn⁴ ∈ [1/4,1]`).
`σ_c = σ̂[1 − (1−s_ℓ²)σ̂²]^{-1/2}` ⇒
`σ_o/σ_c = 1 + c_ℓ(n)σ_c² + O(σ⁴)`, `c_ℓ(n) = (2/3)(1−ℓ^{-2})(1−Σn⁴) − (1−s_ℓ²)/2 ∈ [−c_−, c_+]`,
`c_+ = (s_ℓ² − ℓ^{-2})/2 = (1−ℓ^{-1})(1+3ℓ^{-1})/8`, `c_− = (1−s_ℓ²)/2 = (1−ℓ^{-1})(3+ℓ^{-1})/8`.
`ℓ=3`: `c_+ = 1/6`, `c_− = 5/18`; `ℓ=9`: `4/27`, `28/81`; `ℓ→∞`: `1/8`, `3/8`.
[N, A] `sup (σ_o/σ_c−1)/σ_c² = 0.1666, 0.1481, 0.1337`; `inf = −0.2778, −0.3457, −0.3655` (`ℓ = 3,9,27`, `r ≤ 0.4`; sup decreasing in `r`).
Relative discrepancy `O((ℓp)²) = O(τ²)`, both signs.

### 1.4 Free rank comparison, tolerance form

Same `P`, same multiplicity ⇒ every grid:
`rank Π_τ(D_c) ≤ rank Π_{ρ_+τ}(D̄)`, `rank Π_τ(D̄) ≤ rank Π_{ρ_−τ}(D_c)`, `ρ_+ := sup_{σ_c(P)≤τ}σ_o/τ`, `ρ_− := sup_{σ_o(P)≤τ}σ_c/τ`;
[N] `ρ_+ ≤ 1 + c_+τ²`, `ρ_− ≤ 1 + c_−τ² + O(τ⁴)`, `τ ≤ 0.2`.
Grid [N, D] (`12×` momenta):
| `ℓ` | `N̄` | `τ` | `k(τ/ℓ)` | `#D_c(τ)` | `#D̄(τ)` | `#D̄(τ(1+c_+τ²))` |
|---|---|---|---|---|---|---|
| 3 | 162 | 0.10 | 43032 | 43032 | 43032 | 43032 |
| 3 | 162 | 0.15 | 211728 | 211728 | 209424 | 211872 |
| 3 | 162 | 0.20 | 664992 | 651120 | 654288 | 672624 |
| 3, 9 | 54 | 0.10–0.20 | equal | equal | equal | equal |
Same-threshold order of `#D_c`, `#D̄` changes sign between `τ = 0.15` and `0.20` (A3): only the tolerance form holds.

### 1.5 Fine → coarse overlap

`D^♭ := ℓD[1+(ℓ−1)D]^{-1}` (§2.1): `σ(D^♭(p)) = ℓs[1+(ℓ²−1)s²]^{-1/2}`, `s = σ(D(p))`.
(A3): `s(rn)^{-2} = 4/r² − 1 + (4/3)Σn⁴ + O(r²)` ⇒ with `R = ℓr`:
`σ(D^♭(p))^{-2} = 1 + ℓ^{-2}(s^{-2}−1) = 4/R² + 1 − (2 − (4/3)Σn⁴)ℓ^{-2} + O(r²)`,
`σ(D̄(ℓp))^{-2} = 4/R² − 1 + (4/3)Σn⁴ + O(R²)` ⇒
`σ(D̄(ℓp))/σ(D^♭(p)) = 1 + (1−ℓ^{-2})(1 − (2/3)Σn⁴)σ² + O(σ⁴)`, coefficient `∈ (1−ℓ^{-2})[1/3, 5/6]` ([N, B]: `[0.2963, 0.7407]` at `ℓ=3`).
`σ(D^♭)/(ℓs) = 1 − ½(1−ℓ^{-2})(ℓs)² + O` ⇒ `σ(D̄(ℓp))/(ℓs(p)) − 1 ∈ (1−ℓ^{-2})[−1/6, 1/3](ℓs)²`.
Intertwining defect on plane waves: `Z^♭ψ_p = [D̄(ℓp) − D^♭(p)]Qψ_p`, `‖Qψ_p‖ = |q(p)|‖ψ_p‖`; [N, B] `‖Z^♭ψ_p‖/σ(D^♭)³ ∈ (1−ℓ^{-2})[1/3, 5/6] + O(σ²)`.
Ball averages [N, C], `τ = ℓt ≤ 0.1`:
`S_1(t)/k = (2/9)(1−ℓ^{-2})τ²(1+O(τ²))` (`0.198, 0.219, 0.221`; `1−|q(p)|² = (1−ℓ^{-2})(ℓs)²/3 + O`, `⟨s²⟩ = (2/3)t²`),
`‖Z^♭Π_t‖²_HS/k = z_ℓτ⁶`, `z_ℓ = 0.149, 0.183, 0.187` (`ℓ = 3, 9, 27`).

---

## 2. Exact gauge-covariant statements (every field; `2D−1` unitary)

### 2.1 Unit-circle rescaling of the fine operator

`g(λ) := ℓλ/(1+(ℓ−1)λ)`: real Möbius, `g(0)=0`, `g(1)=1`, `g(ℝ) = ℝ` ⇒ `g` maps the circle `|λ−½| = ½` (through `0,1`, orthogonal to `ℝ`) onto itself.
`Re D = D*D ≥ 0` ⇒ `Re(1+(ℓ−1)D) ≥ 1` ⇒ `D^♭ := g(D) = ℓD[1+(ℓ−1)D]^{-1}` defined for every field; normal, `D^♭ + D^♭* = 2D^♭*D^♭`, `ker D^♭ = ker D`, `‖D^♭‖ ≤ 1`.
`λ = (1+iκ)^{-1}` ⇒ `g(λ)^{-1} = ℓ^{-1}(1+iκ) + 1 − ℓ^{-1} = 1 + iκ/ℓ` ⇒ `|g(λ)|^{-2} = 1 + ℓ^{-2}(|λ|^{-2} − 1)`;
`D` invertible: `(D^♭)^{-1} = 1 + iK/ℓ`.
`rank Π_t(D) = rank Π_{t^♭}(D^♭)`, `t^♭ := ℓt[1+(ℓ²−1)t²]^{-1/2} ≤ ℓt`.

### 2.2 Coarse unit-circle operator

`D` invertible: `D̂ := (1 + iK̄)^{-1} = (1 + iℓ^{-1}QKQ*)^{-1}`.
(a) `D̂^{-1} = Q(D^♭)^{-1}Q*` (`QQ* = 1`).
(b) `D_c^{-1} = D̂^{-1} − (1−s_ℓ)`, `σ(D_c)^{-2} = σ(D̂)^{-2} − (1−s_ℓ²)` ⇒ `rank Π_τ(D_c) = rank Π_{τ̂}(D̂)`, `τ̂ := τ[1+(1−s_ℓ²)τ²]^{-1/2}`.
(c) `A(1) = s_ℓD_c = (1 + iK̄/s_ℓ)^{-1}` (TB): unit circle, `κ` scaled by `s_ℓ^{-1}`; free `σ(A(1))/σ_o → s_ℓ`, `σ̂/σ_o → 1` (1.3): `D̂` is the normalization matched to `D̄`.

### 2.3 Intertwining defect and identities

`Z^♭ := D̄Q − QD^♭` (coarse ← fine).
Covariance: `D ↦ GDG^{-1}` ⇒ `D^♭ ↦ GD^♭G^{-1}`; `Q ↦ ḠQG^{-1}` (A1); `Ū_μ(X) ↦ G(ℓX)Ū_μ(X)G(ℓX+ℓμ̂)^{-1}` ⇒ `D̄ ↦ ḠD̄Ḡ^{-1}` ⇒ `Z^♭ ↦ ḠZ^♭G^{-1}`.
Eigenvectors: `D^♭ψ = λ^♭ψ` ⇒ `Z^♭ψ = (D̄ − λ^♭)Qψ`.
(I-a) `D, D̄` invertible: `D̄^{-1}Z^♭(D^♭)^{-1}Q* = Q(D^♭)^{-1}Q* − D̄^{-1}QQ*` ⇒
`D̂^{-1} − D̄^{-1} = D̄^{-1}Z^♭(D^♭)^{-1}Q*`.
(I-b) `D_c^{-1} − D̄^{-1} = D̄^{-1}Z^♭(D^♭)^{-1}Q* − (1−ℓ^{-1})/2`; `K̄ − K̄_o = −iD̄^{-1}Z^♭(D^♭)^{-1}Q*`, `K̄_o := −i(D̄^{-1}−1)`.
(I-c) `D` invertible, `D̄` arbitrary: `L^♭ := (D^♭)^{-1}Q*D̂`:
`QL^♭ = D̂^{-1}D̂ = 1`, `D^♭L^♭ = Q*D̂` (⇒ `(1−P)D^♭L^♭ = 0`),
`Z^♭L^♭ = D̄QL^♭ − QQ*D̂` ⇒ `D̄ − D̂ = Z^♭L^♭`.
(`L^♭u`: fine field with block value `u` and `D^♭L^♭u ∈ ran P`.) Toy residual `≤ 3·10^{−15}` (`idres`).

### 2.4 Theorem 1 (fine → coarse overlap)

Every field, every coarse operator `D̄`, `0<t<1`, `0<δ<1`, `η'>0`:
`k(t) ≤ rank Π_{τ_1}(D̄) + S_1(t)/δ + ‖Z^♭Π_t‖²_HS/((1−δ)η'²)`, `τ_1 := t^♭(1−δ)^{-1/2} + η' ≤ ℓt(1−δ)^{-1/2} + η'`.
Proof. `Π = Π_t(D)`, `X = Π(1−P)Π`, `Tr X = S_1`. `R :=` span of eigenvectors of `X|_{ran Π}` with eigenvalue `≤ δ`: `dim R ≥ k − S_1/δ`. `U`: isometry onto `R`, `M := U*PU = 1 − U*XU ≥ 1−δ`, `W := QUM^{-1/2}`, `W*W = M^{-1/2}U*PUM^{-1/2} = 1`.
`D̄W = QD^♭UM^{-1/2} + Z^♭UM^{-1/2}`.
`D^♭ = g(D)` leaves `ran Π` invariant, `‖D^♭Π‖ ≤ t^♭` ⇒ `‖QD^♭UM^{-1/2}z‖ ≤ t^♭(1−δ)^{-1/2}‖z‖`.
`B := Z^♭UM^{-1/2}`, `T := ran 1_{B*B ≤ η'²}`: `codim T ≤ ‖B‖²_HS/η'² ≤ ‖Z^♭Π‖²_HS/((1−δ)η'²)` (`UU* ≤ Π`).
`z ∈ T`: `‖D̄Wz‖ ≤ τ_1‖Wz‖`; `dim WT = dim T` ⇒ min–max: `rank 1_{D̄*D̄ ≤ τ_1²} ≥ dim T`. ∎
No invertibility, no `Γ`-term, no `D_c`. `η' = ηℓt`: `τ_1 ≤ ℓt[(1−δ)^{-1/2} + η]`, error `‖Z^♭Π_t‖²_HS/((1−δ)η²ℓ²t²)`.
Free (1.5): `S_1/δ = (2/9)(1−ℓ^{-2})τ²k/δ`, Z-term `= z_ℓτ⁴k/((1−δ)η²)` [N].

Form version (1′). `D̄` GW-normal ⇒ `W*D̄*D̄W = Re(W*D̄W)`, `Q*D̄Q = PD^♭ + Q*Z^♭`, `Re(U*D^♭U) = U*|D^♭|²U ≤ t^{♭2}`:
`W*D̄*D̄W ≤ t^{♭2}M^{-1} + M^{-1/2}(E_1+E_2)M^{-1/2}`, `E_1 := −Re(U*(1−P)D^♭U)`, `E_2 := Re(U*Q*Z^♭U)`,
`‖E_1‖_1 ≤ ‖(1−P)U‖_HS‖(1−P)ΠD^♭U‖_HS ≤ S_1t^♭`.
⇒ `k(t) ≤ rank Π_{τ_2}(D̄) + S_1/δ + (S_1t^♭ + ‖E_2‖_1)/((1−δ)ζ)`, `τ_2² := t^{♭2}/(1−δ) + ζ`.
`Z^♭` enters only through the compression `Re(U*Q*Z^♭U)`; free: diagonal, `⟨ψ_p, Re Q*Z^♭ψ_p⟩ = |q|²(σ_o(ℓp)² − σ(D^♭(p))²) = O(τ⁴)`.

### 2.5 Theorem 2 (`D_c` → `D̄`)

`D` invertible, `τ, ζ > 0`, `S := ran 1_{σ(D_c)≤τ} = ran 1_{σ(D̂)≤τ̂}`, `E_S` its projection, `Y := D̄ − D̂ = Z^♭L^♭`:
`rank Π_τ(D_c) ≤ rank Π_{τ̂(1+ζ)^{1/2}}(D̄) + #{eig(E_S Re(Y)E_S|_S) > ζτ̂²}`
`≤ rank Π_{τ̂(1+ζ)^{1/2}}(D̄) + min{‖E_SYE_S‖_1/(ζτ̂²), ‖Z^♭L^♭E_S‖²_HS/(ζτ̂²)²}`.
Proof. `D̄*D̄ = Re D̄`. `C := E_S(Re D̄)E_S|_S = |D̂|²E_S + E_S(Re Y)E_S` (`D̂` normal, commutes with `E_S`), `|D̂|²E_S ≤ τ̂²`. Weyl: `#{eig C > (1+ζ)τ̂²} ≤ #{eig E_S(Re Y)E_S > ζτ̂²}`. Cauchy interlacing: `λ_i^↑(D̄*D̄) ≤ λ_i^↑(C)`, `i ≤ dim S`. Markov; `‖E_S(Re Y)E_S‖_{1,HS} ≤ ‖E_SYE_S‖_{1,HS} ≤ ‖YE_S‖_{1,HS}`. ∎
Operator form: `‖E_S(Re Y)E_S‖ ≤ ζτ̂²` ⇒ `rank Π_τ(D_c) ≤ rank Π_{τ̂√(1+ζ)}(D̄)`.
Free [N, A]: `‖Yψ_P‖ ≤ ((1−ℓ^{-2})/2 + O(σ²))σ̂³`; `⟨ψ_P, Re Yψ_P⟩ = σ_o² − σ̂² = O(σ̂⁴)`.
With (A2): `k(t) ≤ rank Π_{τ̂_{2δ}√(1+ζ)}(D̄) + 2S_1/δ + ‖Z^♭L^♭E_S‖²_HS/(ζτ̂_{2δ}²)²`, `τ̂_{2δ} ≤ ℓt/(1−2δ)`.
Theorems 1, 2 reduce (C*ii) to `Z^♭` on `ran Π_t(D)`, resp. on `L^♭E_S`.

### 2.6 Proposition 3 (decomposition of `Z^♭`, norm bound)

(i) `D_W := 1 + H_0 = Σ_μinc_μ`; `2D = 1 + V_pol`, `H_0 = V_polS` (A4) ⇒ `D = ½D_W + ½V_pol(1−S)`; same on the coarse lattice with `Ū`: `D̄_W`, `V̄_pol`, `S̄`.
(ii) `D^♭(1+(ℓ−1)D) = ℓD` ⇒ `D^♭ = ℓD − (ℓ−1)DD^♭`.
(iii) `Z^♭ = ½(D̄_WQ − ℓQD_W) + ½V̄_pol(1−S̄)Q − (ℓ/2)QV_pol(1−S) + (ℓ−1)QDD^♭`.
(iv) Wilson part. `T_μ`, `T̄_μ` fine, coarse shifts; `ΔT^±_μ := T̄_μ^{±1}Q − QT_μ^{±ℓ}`; for the unitary `T_μ` (spectral calculus, `T_μ = e^{iθ}`): `a_ℓ(θ) := (1−cos ℓθ) − ℓ(1−cos θ)`, `b_ℓ(θ) := sin ℓθ − ℓ sin θ`.
`lap̄_μQ + γ_μdiff̄_μQ = Q − ½(1−γ_μ)T̄_μQ − ½(1+γ_μ)T̄_μ*Q`, `[Q,γ_μ] = 0` ⇒
`D̄_WQ − ℓQD_W = Σ_μ{Q[a_ℓ(T_μ) + iγ_μb_ℓ(T_μ)] − ½(1−γ_μ)ΔT^+_μ − ½(1+γ_μ)ΔT^−_μ}`.
`|sin ℓx| ≤ ℓ|sin x|` ⇒ `−ℓ(1−cos θ) ≤ a_ℓ ≤ (ℓ²−ℓ)(1−cos θ)` ⇒ `|a_ℓ| ≤ ((ℓ²−ℓ)/2)|1−e^{iθ}|²`; [N, F] `|b_ℓ| ≤ C_bℓ²|1−e^{iθ}|²`, `C_b = 0.2887, 0.3151, 0.3180, 0.3183` (`ℓ = 3,9,27,81`), `C_b ≤ 1/π` [N].
`|1−T|²ψ = −T*(1−T)²ψ` ⇒ `‖a_ℓ(T)ψ‖ ≤ ((ℓ²−ℓ)/2)‖(1−T)²ψ‖`, `‖b_ℓ(T)ψ‖ ≤ C_bℓ²‖(1−T)²ψ‖`.
Holonomy: `y = ℓX + a`, `y' = y+ℓμ̂`, `T_{r←y}` tree transport of `Q`, `U^{(ℓ)}_μ(y)` straight run:
`(ΔT^+_μf)(X) = ℓ^{-2}Σ_aT_{r(X)←y}U^{(ℓ)}_μ(y)[Ω^+_μ(y) − 1]f(y')`, `Ω^+_μ(y) := [T_{r(X)←y}U^{(ℓ)}_μ(y)]^{-1}Ū_μ(X)T_{r(X+μ̂)←y'}` (closed loop `y'→r(X+μ̂)→r(X)→y→y'`, length `≤ 10ℓ`, in `B(X)∪B(X+μ̂)`); same for `−`.
Cauchy–Schwarz (`ℓ⁴` terms, coefficient `ℓ^{-2}`), (A4) `‖1−Ad Ω‖ ≤ 2‖1−Ω‖`:
`‖ΔT^±_μΠ‖²_HS ≤ Σ_yω^±_μ(y)ρ(y±ℓμ̂)`, `ω^±_μ(y) := 4‖1 − Ω^±_μ(y)‖²`.
(v) Sign parts. `|1−S| = |1−S²|(1+S)^{-1} ≤ |1−S²|`; `‖P_ijψ‖ ≤ ‖1−T_i‖·½‖1−T_j‖‖(1−T_j)(1−T_i)ψ‖ ≤ 2‖(1−T_j)(1−T_i)ψ‖`; `‖R_ijψ‖ ≤ 5‖(W/30)ψ‖` (A4) ⇒
`‖(1−S)Π‖_HS ≤ 2√6Λ_2^{1/2} + (TrΠW²Π)^{1/2}`, `Λ_2 := Σ_{i,j}‖(1−T_i)(1−T_j)Π‖²_HS`;
`‖(1−S̄)QΠ‖_HS ≤ 2√6Λ̄_2^{1/2} + (TrΠQ*W̄²QΠ)^{1/2}`, `Λ̄_2 := Σ_{i,j}‖(1−T̄_i)(1−T̄_j)QΠ‖²_HS`.
(vi) `‖DD^♭Π‖_HS ≤ tt^♭√k`.
(vii) `Σ_μ‖(1−T_μ)²Π‖_HS ≤ 2Λ_2^{1/2}`; `‖V̄_pol‖ = ‖Q‖ = ‖½(1±γ_μ)‖ = 1` ⇒
`‖Z^♭Π_t‖_HS ≤ [(ℓ²−ℓ)/2 + C_bℓ² + √6ℓ]Λ_2^{1/2} + √6Λ̄_2^{1/2} + ½Σ_{μ,±}(Σ_yω^±_μρ(·±ℓμ̂))^{1/2} + (ℓ/2)(TrΠW²Π)^{1/2} + ½(TrΠQ*W̄²QΠ)^{1/2} + ℓ²t²√k`.

### 2.7 Requirements from Proposition 3 for Theorem 1 with error `≤ εVt⁴`, `η' = ηℓt`

Each term squared `≲ ε(1−δ)η²ℓ²t²·Vt⁴`, `k ≍ Vt⁴`:
(Z1) `Λ_2 ≤ C_2t⁴k + δ_3k`, `δ_3 ≪ η²t⁴`: second-order coercivity. Not available: (S-a) is first order (`TrΠ(−Δ)Π`, LMC), and `−Δ = 2L ≤ 28D*D + 2W` (A4). Free: `Λ_2 = Σ(Σ_μ4sin²(p_μ/2))²·(mult) ≤ 16t⁴(1+O(t²))k`. With (Z1) the `Λ_2`-terms give `≲ C_2τ²k/η²`: need `τ ≪ η`.
(Z2) `Σ_yω^±_μ(y)ρ(y) ≪ η²ℓ²t²k`: ℓ-scale loop holonomy, same layer-cake as WH §3 (decomposition of `Ω^±_μ` into rectangle lassos by the swap identity `WH@P:37-40` not written). With `sup_{E_RM}`-type `ℓ²/β` (area) or `ℓ/β` [H, perimeter]: `t ≫ β^{-1/2}/η`, resp. `t ≫ (ℓβ)^{-1/2}/η`.
(Z3) `TrΠW²Π ≪ η²t²k`: fine plaquette density on low modes; [H] `W ≍ 30·β^{-1/2}` typical ⇒ `t ≫ 30β^{-1/2}/η`, independent of `ℓ`. The triangle split (iii) discards the block average `Q` on the rough Pauli part `R_ij` and [H] the cancellation of the smooth `σ·F` parts between the first, third and fourth terms of (iii) (`F̄ = ℓ²F`: `¼(ℓ² − ℓ − (ℓ²−ℓ))F = 0`).
(Z4) `Λ̄_2`, `TrΠQ*W̄²QΠ`: coarse plaquettes of `Ū` (ℓ×ℓ loops) small on blocked modes: same input as (H̄0)–(H̄1) below.
⇒ Norm route: `E_Z` small requires `t ≳ β^{-1/2}·const/η` (Z3) and ℓ-loop chord `≪ ηℓt` (Z2, Z4). Under area-type inputs no window below `u_0` beyond a factor `≍ (log β)^{1/2}η`.
Missing statement, Lemma Z (smallest form found): on an event of the required probability, for `t < u_0`,
`‖Re(Π_tQ*Z^♭Π_t)‖_1 ≤ εηt^{♭2}Vt⁴` (Theorem 1′, `ζ = ηt^{♭2}`), or the stronger `‖Z^♭Π_t‖²_HS ≤ εη²ℓ²t²Vt⁴` (Theorem 1).
In the form version only the block-compressed, mode-diagonal part of `Z^♭` enters; this is where averaging of rough Pauli/holonomy terms over the support of delocalized modes could act [H]; it needs localization information on `Π_t` below `u_0` (same obstruction as (S-b), `OS@P:166, 172`).

---

## 3. One-step statement

### 3.1 Chain

(A5): on its event and conditions, `S_1 ≤ (εδ/2)k + (εδ/2)Vt⁴` for `max(t_a,t_b) ≤ t ≤ √(εδ)/(16ℓ)` (`λ ≤ εδ/4`, `A_def ≤ (εδ/4)Vt⁴`, `2δ_2 ≤ εδ/4`, `2A_b ≤ (εδ/4)Vt⁴`). Theorem 1 ⇒
`(1−ε/2)k(t) ≤ rank Π_{ℓt[(1−δ)^{-1/2}+η]}(D̄) + (ε/2)Vt⁴ + ‖Z^♭Π_t‖²_HS/((1−δ)η²ℓ²t²)`.   (3.1)
Proved: every term except the last. This replaces `k(t) ≤ rank Π_{τ_{2δ}}(D_c) + 2S_1/δ` (A2) plus an upper bound on `rank Π_τ(D_c)` (A5, `WH@P:155`).

### 3.2 Coarse spectral window for `D̄ = D(Ū)`: hypotheses on `Ū`

SW (1)–(2) is proved for the fine field under the laws of `SW@P:14-29`; `SW@P:79-197` is deterministic given (3) and the free symbol (lattice independent). For `D̄` on `(N/ℓ)⁴` with `ū` in place of `u_0` it needs:
(H̄0) `D̄` the thermal adjoint half overlap of `Ū` with the admitted kernel gap: `‖1 − Ū_p̄‖ < 1/120` for every coarse plaquette (sup over ℓ×ℓ fine loops; (A4) `LMC@P:14`).
(H̄1) coarse colour resolution `F̄`, `F̄F̄† = 1`, `‖R̄P̄_P‖²_HS ≤ Cū²` for every coarse thermal `P` (`SW@P:89-97`, first line of (3)).
(H̄2) `k̄(τ) ≤ CV̄τ⁴`, `‖Π̄_τR̄Ā_f^{-1}‖²_HS ≤ Cū²√(k̄V̄)` (second line of (3)).
(H̄3) `ū ≤ τ ≤ t_0`, `(N/ℓ)ū → ∞`.
Then `|rank Π_τ(D̄)/((V/ℓ⁴)τ⁴) − 6/π²| ≤ C[ū/τ + τ² + ℓ/(Nτ)]` and (3.1) gives
`(1−ε/2)k(t) ≤ (6/π²)Vt⁴[(1−δ)^{-1/2}+η]⁴(1 + C[ū/(ℓt) + ℓ²t² + 1/(Nt)]) + (ε/2)Vt⁴ + E_Z`.
Supply at width `ℓ`:
- Area-type rectangle bounds (A7): coarse chord `≤ C√((d̄l̄/β̄)(1+d̄/H̄)(1+l̄/H̄))`, `β̄ = β/ℓ²` ⇒ `ū = ℓu_0` (transcription, not a coarse theorem) ⇒ (H̄3) at `τ = ℓt` ⟺ `t ≥ u_0`: no gain.
- (H̄0): only `|1−Ū_p̄|_4 ≤ C(ℓ/√β)(1+ℓ/H)` in site-`L⁴` mean (`OS@P:49-52`); sup not implied; rough-plaquette density `≍ σ/β` not excluded at failure `e^{−Vσ}` (`PB@P:166-173`).
- (H̄1), (H̄2): proved for the fine collar laws only (`SW@P:80-97`), not for the image of `μ_0` under `U ↦ Ū`.
- Perimeter [H] (`PB@P:197`): `ū ≍ ℓ^{1/2}u_0` ⇒ `t ≥ ℓ^{-1/2}u_0`; conditional on Lemma G_V (`ER@P:39`) and on (H̄0)–(H̄2).
- (Z2), (Z4) are the same ℓ-loop smallness as (H̄1) (`ū ≪ τ`); (Z1), (Z3) are additional.

### 3.3 Status

Closed one-step statement below `u_0` from proved inputs: no. Proved: (3.1) (Theorem 1 + A5), Theorem 2, identities (I-a)–(I-c), Proposition 3. Open: Lemma Z (or (Z1)–(Z4)), (H̄0)–(H̄2) for `Ū` at `ū < ℓt`. Conditional closure: Lemma Z with `E_Z ≤ εVt⁴` and (H̄0)–(H̄3) with `ū ≤ ε'ℓt` ⇒ `k(t) ≤ (6/π²)Vt⁴(1 + O(δ + η + ε + ε' + ℓ²t² + 1/(Nt)))`.

---

## 4. Toy (2D U(1), `N = 36`, overlap `ρ = 1`, antiperiodic time, seed 11; `toy2d_cii.py`)

Fields: `free`; `smooth`: link angles `c·a_μ`, `a_μ` Gaussian-filtered white noise (correlation `ξ = 4`), plus a random gauge transformation; `c` fixed so that the coarse plaquette flux (block sum of the real fine flux) has rms `F̄ = amp`. `zz = ‖Z^♭Π_t‖²_HS`, `hh = Σ_{μ,±}‖ΔT^±_μΠ_t‖²_HS`, `L2 = Λ_2`, `yy = ‖YE_S‖²_HS`. Each run `≈ 20 s`, `≤ 0.77 GB`; replay byte-identical apart from timing lines (checked: `t_smooth0.1_l3.out`, `free4d_cii.out`).

Exact statements, every run, every `τ`: Theorem 1 at `(δ,η) = (.2,.2), (.2,.05)` holds; Theorem 2 at `ζ = .3` holds; `‖D̄E_S − D̂E_S − Z^♭L^♭E_S‖_max ≤ 3·10^{−15}`; `#D_c(τ) = #{σ(D̂) ≤ τ̂}`.

`ℓ = 3` (`N̄ = 12`):
| `F̄` | `τ` | `k` | `#D_c` | `#D̄(τ)` | `zz/k` | `hh/k` | `L2/(kt⁴)` | T1 `(.2,.2)`: `#D̄(τ_1)+S_1/δ+Z` | `‖D̄E_S‖/τ̂` |
|---|---|---|---|---|---|---|---|---|---|
| 0 | 0.15 | 4 | 4 | 4 | 4.3e-7 | 0 | 9.3 | 4+0.10+0.00 | 0.88 |
| 0 | 0.50 | 24 | 24 | 24 | 7.9e-4 | 0 | 5.8 | 32+4.57+2.36 | 1.01 |
| 0.01 | 0.15 | 4 | 4 | 4 | 5.8e-6 | 4.5e-5 | 9.8 | 4+0.10+0.03 | 0.89 |
| 0.03 | 0.15 | 4 | 4 | 4 | 4.9e-5 | 4.0e-4 | 14.1 | 4+0.10+0.27 | 0.91 |
| 0.03 | 0.30 | 10 | 8 | 10 | 1.3e-4 | 3.9e-4 | 9.1 | 14+0.85+0.45 | 0.99 |
| 0.1 | 0.15 | 4 | 4 | 4 | 5.6e-4 | 4.7e-3 | 65.5 | 4+0.14+3.13 | 0.96 |
| 0.1 | 0.50 | 24 | 22 | 24 | 1.3e-3 | 4.4e-3 | 6.4 | 36+4.65+3.81 | 1.02 |
| 0.3 | 0.15 | 4 | 4 | 4 | 6.1e-3 | 5.2e-2 | 652 | 4+0.39+33.8 | 0.94 |
| 0.3 | 0.50 | 22 | 22 | 22 | 5.1e-3 | 3.9e-2 | 9.5 | 38+4.41+14.1 | 1.03 |
| 0.6 | 0.15 | 8 | 8 | 6 | 2.5e-2 | 2.3e-1 | 3379 | 8+2.05+280 | 1.57 |
| 0.6 | 0.50 | 24 | 22 | 24 | 1.8e-2 | 1.6e-1 | 25.5 | 36+6.83+53.1 | 1.05 |

[N] `zz/k − (zz/k)_free ≈ c_ZF̄²`, `c_Z = 0.054, 0.055, 0.056, 0.068, 0.070` (`F̄ = .01,.03,.1,.3,.6`, `τ = 0.15`), `τ`-independent within the table: `‖Z^♭ψ‖ ≈ 0.24F̄`, first order in the coarse flux. `hh/k ≈ (0.45–0.65)F̄²` (bound (iv) exceeds `‖Z^♭Π‖` by `≈ 3`).
`ℓ = 9` (`N̄ = 4`; `k ≤ 4` for `τ ≤ 0.5`): `(zz − zz_free)/(kF̄²) = 0.070, 0.076, 0.071`, `hh/(kF̄²) = 1.01, 1.01, 1.00` (`F̄ = .03,.1,.3`, `τ = 0.4`); counts `#D̄(τ)` within `2` of `k`.
`L2/(kt⁴)`: free `≈ 6–10`; smooth fields add a curvature floor (`L2/k ≳ ⟨F²⟩`), e.g. `65` at `F̄ = 0.1`, `t = 0.05`: (Z1) holds only with `δ_3 ≍ ⟨F²⟩`.
Error term of Theorem 1: `Z ≈ c_ZF̄²k/((1−δ)η²τ²)` `< 1` iff `F̄ ≲ ητ` (rows `F̄ ≤ 0.03`); for `F̄ ≥ 0.1` the bound holds through `#D̄(τ_1)` alone, the `Z`-term being `O(k)`–`O(10k)`.
Same-threshold counts: `|#D̄(τ) − k| ≤ 2`, `|#D_c(τ) − k| ≤ 2` for `F̄ ≤ 0.6` (as `OS@P:201`); `‖D̄E_S‖/τ̂ ≤ 1.05` for `F̄ ≤ 0.3`, `1.57` at `F̄ = 0.6, τ = 0.15`.
