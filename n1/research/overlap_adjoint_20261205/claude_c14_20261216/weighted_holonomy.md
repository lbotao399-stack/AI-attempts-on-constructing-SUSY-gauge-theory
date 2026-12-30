Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head cb58d50; review #604. Distinct (non-Anthropic) analytic review requested.

# (S-b): weighted holonomy term `Σ_y h(y) trΠ_t(y,y)` for the actual hierarchical paths of `Q_ℓ`

Keys. `P` = `cb58d50624a0cf7cd4b28b048ebda06fdf079b5c` (PR #600 head, read-only clone). `R` = `9f7be593dc328d7212c1d98132145a37bc56d8ca` (review #604). `OA` = `n1/research/overlap_adjoint_20261205/`, `CC` = `OA/claude_c14_20261216/`, `NM` = `n1/research/november_majorana_transfer_20261201/`.
`OS` = `CC/one_scale_spectral_step.md`, `LMC` = `CC/low_mode_coercivity.md`, `AR` = `CC/annealed_reduction.md`, `PB` = `CC/perimeter_block_holonomy.md`, `ER` = `CC/errata_review_604.md`, `CRV` = `OA/review_claude_c14_20261216/coercivity_review.md`, `UV` = `OA/uv20_exact_blocking.md`, `RM` = `OA/overlap_rectangle_moments_dec13.md`, `WR` = `NM/wilson_wide_rectangles_dec13.md`, `IT` = `NM/wilson_iterated_transport_dec13.md`.
[H] heuristic. [D] derived here from cited proof text (not a repo statement). Unmarked: proved here or imported. Scripts/outputs: `c14/Sb/paths.py, paths.out, hcheck.py, hcheck.out, hbar.py, hbar.out`.

## 0. Imported (read at the stated commit)

- (B1) `UV@P:33-37`: cells `3X+{0,1,2}⁴`, transport to root `3X` along the increasing-coordinate tree, coefficient `1/9`. `UV@P:66-71`: coarse link = ordered product of its three fine links. `UV@P:163-168`: `Q_b`, `b=3^j`: path of a fine site = concatenation of the coarse and fine tree paths, coefficient `b^{-2}`, exactly one path per site. Tree order: from the root, axis `1` first (`OA/quaternion_averaged_gauge_frame.md@P:26`; `OA/mirror_join_review.md@P:5`: the tree contains all links of the last direction). Axis convention does not change any count below (relabelling; both orders give the same inversion numbers).
- (B2) `OS@P:140-149` (Prop 5): `γ_{xy}` coordinate-ordered path `y→x` (coordinate 1 first), `T_{xry}` tree transport `y→root→x`, `L_{xy}=γ_{xy}^{-1}∘(xry)`, `h(y)=ℓ^{-d}Σ_{x∈B}‖1−hol(L_{xy})‖²_op`; `S_1(t) ≤ 2dℓ²Tr(Π_t(−Δ_U)Π_t) + 2Σ_yh(y)trΠ_t(y,y)`.
- (B3) `CRV@R:69-79`, `ER@P:28`: "at most `4²` rectangles" needs the actual hierarchical paths; full-site moments do not give block-root-sublattice moments; (S-b) open. `CRV@R:164-204` (also `ER@P:25-27`): for invertible `D`, `0<δ<1/2`: `k(t) ≤ rankΠ_{τ_{2δ}}(D_c) + 2S_1(t)/δ`, `τ_{2δ} ≤ ℓt/(1−2δ)`.
- (B4) `RM@P:24-41` (1): event `E_RM`, failure `≤ e^{−Vσ}`, `σ=β^{−1−1/440}`, `1≤d,l≤2H`, every orientation, `a≥0`: `⟨|1−U_{d×l}|²1_{X_{d,l}≥a}⟩ ≤ C[(dl/β)e^{−ca} + (dl)²σ/β]`, `X_{d,l}=β|1−U_{d×l}|²/(dl)`, `⟨·⟩=V^{-1}Σ_{x sites}`. `RM@P:52-70`: pure log moment of `(c_0/dl)Σ_{x sites}X1_{X≥a}` `≤ CN³(1+log β)+CVe^{−ca}/(dl)`, allowance `8Vσ`. `RM@P:72-74`: transfer to the sea/coefficient laws at cost `e^{CVs}` after the square root, `s=β^{−221/220}`.
- (B5) `WR@P:163-182`: for any subset `S` of a family of rectangles with disjoint gap-bond coordinates, joint-tail bound per subset; log moment of `aΣ_iX_i1_{X_i≥h}` `≤ CN³(1+log β)+C_D n e^{−c_Dh}` for `n` rectangles. `WR@P:184-193`: `≤ 2dl` families, Hölder, Jensen over the omitted gap (retained fraction `≥1/2`). `IT@P:180-193` (§3): "for the joint tail on a subset of rectangles only tilt those in the subset"; §4 of WR applies verbatim.
- (B6) `PB@P:157` (Step 6): `μ_0` translation invariant (time: seam moved by site-diagonal sign `Σ`). `RM@P:162-163`: seam signs cancel around every rectangle.
- (B7) `LMC@P:14` (J5): `‖1−Ad U‖ ≤ 2‖1−U‖`. `LMC@P:101-108` (Prop D), `LMC@P:163-176` (§6: `S_1 ≤ λk + A_def + 2Σhρ`, `λ=8ℓ²[4t²+(4−2√2)a]`, `A_def=Kℓ⁴Vσ/(εβ)`, `ℓ_max ≍ ε^{1/2}(β/log β)^{1/4}`, `t_lo=K^{1/4}ε^{−1/2}ℓβ^{−1/2−1/1760}`).
- (B8) `AR@P:34-35` (DL_h), `AR@P:134-138` (§5.3, `δ_2=C_DLC_h(log N)^aℓ²/β` using `sup_{E_RM}⟨h⟩ ≤ C_hℓ²/β`).
- (B9) `PB@P:110-118` (Lemma 4.2, dyadic remainder): not needed below; all bounds use the exact multiplicative form `‖1−∏g_i‖ ≤ Σ‖1−g_i‖` (unitary `g_i`).

Notation. `d=4`, `ℓ=3^j`, block `B`, root `r`, coordinates relative to `r`, `x=Σ_{s=0}^{j−1}3^s a^{(s)}`, `a^{(s)}∈{0,1,2}⁴`. `X^{(>s)}_κ := Σ_{s'>s}3^{s'}a^{(s')}_κ`, `δ^{(s)}_κ := 3^sa^{(s)}_κ`. Run `e_μ^L` = straight run of signed length `L` along `μ`. `P(w)` = ordered link product along a word `w` (fundamental, `SU(2)` unit quaternions); `c_R := ‖1−U(R)‖_op = (2(1−½TrU(R)))^{1/2}`, `A_R` = area, `X_R = βc_R²/A_R`. `ρ(y) := trΠ_t(y,y) ∈ [0,12]`, `Σ_yρ = k`.

---

## 1. Deterministic geometry

### 1.1 Words

Hierarchical path (B1), root → `x`:
`π_x = ∏_{s=j−1}^{0} e_1^{δ^{(s)}_1}e_2^{δ^{(s)}_2}e_3^{δ^{(s)}_3}e_4^{δ^{(s)}_4}` (axis changes at every ternary level; `4j` runs).
Canonical path: `c_x = e_1^{x_1}e_2^{x_2}e_3^{x_3}e_4^{x_4}`.
Prop 5 comparison path from `y`: `γ_{xy} = e_1^{x_1−y_1}e_2^{x_2−y_2}e_3^{x_3−y_3}e_4^{x_4−y_4}`.
`Ω_x := P(π_x)P(c_x)^{-1}`, `Θ_{xy} := P(c_y)P(γ_{xy})P(c_x)^{-1}` (closed loops based at `r`).

### 1.2 Swap identity (nonabelian Stokes, exact)

`w = A s t B`, `s = e_ν^{L}`, `t = e_μ^{δ}` (consecutive), `w' = A t' s' B` (swapped, same endpoints):
`P(w) = g·P(w')`, `g = P(A)U(R)P(A)^{-1}`, `U(R) = P(s)P(t)P(s')^{-1}P(t')^{-1}` = holonomy of the `|δ|×|L|` rectangle in plane `(μ,ν)` based at the end of `A`.
Merging `e_μ^{a}e_μ^{b} = e_μ^{a+b}` (backtracking included) is exact.
Insertion sort with merging, `w_0 → w_m`: `P(w_0)P(w_m)^{-1} = g_1⋯g_m` ⇒ `‖1−P(w_0)P(w_m)^{-1}‖ ≤ Σ_i c_{R_i}`.
Check (`paths.out`): `max|P(π_x)P(c_x)^{-1} − ∏g_i| ≤ 9.4·10^{−15}` (`ℓ=3,9,27`, random `SU(2)` links), `0` violations of the chord bounds.

### 1.3 `Ω_x`: count, sizes, base points, multiplicities

Insert level `s` (`s=j−2,…,0`) into the sorted prefix `e_1^{X^{(>s)}_1}⋯e_4^{X^{(>s)}_4}`: `e_μ^{δ^{(s)}_μ}` passes `e_ν^{X^{(>s)}_ν}` for `ν=4,…,μ+1`, then merges. Level `j−1`: no swap.
⇒ `Ω_x = ∏` of `n_Ω(x) ≤ 6(j−1)` lassos (6 per level; equality iff all sides nonzero).
Rectangle `R_{s,μν}(x)`, `μ<ν`: sides `δ^{(s)}_μ ∈ {3^s,2·3^s}` (dir `μ`) × `X^{(>s)}_ν ∈ 3^{s+1}{1,…,3^{j−1−s}−1}` (dir `ν`); corner
`c_κ = X^{(>s)}_κ+δ^{(s)}_κ (κ<μ)`, `c_κ = X^{(>s)}_κ (μ≤κ<ν)`, `c_κ = 0 (κ≥ν)`.
Base points: `r+3^sℤ⁴`, with `c_κ∈3^{s+1}ℤ` (`μ≤κ<ν`) and `c_κ=0` (`κ≥ν`): a block-periodic sublattice `ℓℤ⁴+O_{s,μν}`, `|O_{s,μν}|` per size `= 3^{(j−s)(μ−1)+(j−1−s)(ν−μ)} ≥ 3`.
Multiplicity (number of `x∈B` with the same rectangle):
`m_{s,μν} = 3^{4s+4−μ+(j−1−s)(4−ν)}`, max `m_{j−2,12} = ℓ⁴/27`.
Check (`paths.out`): exact enumeration `ℓ=9` (1560 rectangles), `ℓ=27` (158520): `0` mismatches with `m_{s,μν}`; total over the loop `L_{xy}`: `≤ 6+12(j−1) = 12j−6` lassos (vs `4²` of `OS@P:147`; agrees only at `j=1`).

### 1.4 `Θ_{xy}`

Sort `c_yγ_{xy} → c_x`: `e_μ^{x_μ−y_μ}` passes `e_ν^{y_ν}`, `ν=4,…,μ+1` ⇒ `≤ 6` lassos.
Rectangle `R^Θ_{μν}(x,y)`: sides `|x_μ−y_μ|` (dir `μ`) × `y_ν` (dir `ν`), corner `c_κ = x_κ (κ<μ)`, `min(x_μ,y_μ) (κ=μ)`, `y_κ (μ<κ<ν)`, `0 (κ≥ν)`.
Pair multiplicity `#{(x,y)} = 2ℓ^{7−ν}`; `|O^Θ_{μν}|` per size `= ℓ^{ν−2}(ℓ−d) ≥ 1`. Check: brute force `ℓ=3` (counts 486, 162, 54 = `2·3^{7−ν}`).

### 1.5 Bound on `h(y)`

`P(L_{xy}) = P(π_y)^{-1}P(π_x)P(γ_{xy})^{-1} = P(c_y)^{-1}Ω_y^{-1}Ω_xΘ_{xy}^{-1}P(c_y)`
⇒ `‖1−Ad P(L_{xy})‖ ≤ 2(‖1−Θ_{xy}‖+‖1−Ω_x‖+‖1−Ω_y‖)` (B7)
⇒ `h(y) ≤ 12[ℓ^{-4}Σ_{x∈B}θ_{xy} + ℓ^{-4}Σ_{x∈B}o_x + o_y]`, `θ_{xy} := ‖1−Θ_{xy}‖²`, `o_x := ‖1−Ω_x‖²`.
Cauchy–Schwarz with weights `√A_i`:
`o_x ≤ (Σ_ic_{R_i})² ≤ (Σ_i√A_i)(Σ_ic_{R_i}²/√A_i) = (Σ_i√A_i)Σ_i 2(1−½TrU(R_i))/√A_i`, same for `θ_{xy}`.
Hence `h(y) ≤ Σ_R c_R(y)(1−½TrU(R))`,
`c_R(y) = (24/√A_R)[ℓ^{-4}Σ_x1_{R∈Θ(x,y)}s_Θ(x,y) + ℓ^{-4}Σ_{x∈B}1_{R∈Ω(x)}s_Ω(x) + 1_{R∈Ω(y)}s_Ω(y)]`, `s(·) := Σ_i√A_i`.
No nonlinear remainder (B9 not used). Check (`hcheck.out`, `ℓ=9`, all 6561 `x`): bound/`h(y)` `= 30–618`, no violation.

### 1.6 Constants (`paths.out`, `hbar.out`)

`G_Ω := max_x s_Ω(x)² = 36[Σ_{s≤j−2}(2·3^s(ℓ−3^{s+1}))^{1/2}]² ≤ 24ℓ²(Σ_{r≥1}3^{−r/2})² = 44.8ℓ²`; `G_Θ := max s_Θ² = 36(ℓ−1)²`.
`S_Ω := max_xΣA_i ≤ 2ℓ²`, `S_Θ = 6(ℓ−1)²`, `n_Ω = 6(j−1)`, `n_Θ = 6`.
`M_Ω := Σ_{s,μν}m_{s,μν}Σ_{(d,l)}(1+dl) ≤ 0.0646ℓ⁴(ℓ²/2+ℓ)`; `M_Θ := Σ_{μ<ν}2ℓ^{3−ν}Σ_{d,l<ℓ}(1+dl)`.
`K_b := (G_ΘM_Θ+2G_ΩM_Ω)/ℓ⁸`, `K_m := [G_Θ(n_Θ+S_Θ)+2G_Ω(n_Ω+S_Ω)]/ℓ⁴ ≤ 420`.

| `ℓ` | `G_Ω/ℓ²` | `G_Θ/ℓ²` | `(G_Θ+2G_Ω)/ℓ²` | `M_Ω/ℓ⁶` | `M_Θ/ℓ⁵` | `K_b` | `K_m` |
|---|---|---|---|---|---|---|---|
| 3 | 0 | 16.0 | 16.0 | 0 | 0.642 | 3.42 | 53 |
| 9 | 5.33 | 28.4 | 39.1 | 0.0227 | 0.522 | 1.89 | 147 |
| 27 | 14.8 | 33.4 | 63.0 | 0.0224 | 0.503 | 1.28 | 225 |
| 81 | 22.8 | 35.1 | 80.7 | 0.0222 | 0.500 | 1.23 | 271 |
| 243 | 28.3 | 35.7 | 92.2 | 0.0222 | 0.500 | 1.33 | 296 |

`G_Ω/ℓ² → 36.5`, `K_b → 1.62`; analytic `G_Θ+2G_Ω ≤ 126ℓ²`, `K_b ≤ 22` for all `j≥1`.

---

## 2. Probability: sublattice sums

Base sets: for each family `F` (`(s,μν)` or `Θ,(μν)`) and size `(d,l)`: `Λ'_{F,dl} = ℓℤ⁴+O_{F,dl}` (field independent), `|Λ'|/V ≥ ℓ^{−4}` (§1.3–1.4).

(P1) Positivity (proved). `g ≥ 0`: `Σ_{z∈Λ'}g(R^{d×l}(z)) ≤ Σ_{z∈Λ}g(R^{d×l}(z))`. With (B4):
`Σ_{z∈Λ'}X1_{X≥a} ≤ CV[e^{−ca}+dlσ]`. Normalized by `|Λ'|`: loss factor `V/|Λ'| ≤ ℓ⁴`. This is what (B4) gives.

(P2) Lemma RM′ [D]. For a fixed base set `Λ'` with `|Λ'|/V ≥ C_1s/σ = C_1β^{−1/440}`, on an event of failure `≤ e^{−|Λ'|σ}` (union over sizes, orientations, thresholds: polynomial factor):
`Σ_{z∈Λ'}|1−U_{d×l}(z)|²1_{X≥a} ≤ C|Λ'|[(dl/β)e^{−ca} + (dl)²σ/β]`.
Derivation. (B5): the `n`-rectangle log moment holds for every subfamily (`WR@P:163-182`, `IT@P:190-193`); splitting `Λ'` into `≤2dl` subfamilies, Hölder, Jensen over the omitted gap (`WR@P:184-193`) ⇒ pure log moment of `(c_0/dl)Σ_{Λ'}X1_{X≥a}` `≤ CN³(1+log β) + C|Λ'|e^{−ca}/(dl)`. Markov with allowance `4|Λ'|σ`; transfer (B4, `RM@P:72-74`): failure `≤ exp(CVs − 2|Λ'|σ + o(Vσℓ^{−4})) ≤ e^{−|Λ'|σ}` iff `|Λ'|σ ≥ CVs`. ∎
Obstruction to a `|Λ'|`-proportional floor at failure `e^{−Vσ}` (any family): the transfer cost `e^{CVs}` is `V`-extensive (`RM@P:72-74`), so the allowance is `≥ 2CVs` ⇒ floor `≥ C dl·Vs` in `Σ_{Λ'}X1`. With `|Λ'|/V ≥ ℓ^{−4}`, RM′ applies iff `ℓ⁴ ≤ β^{1/440}/C_1`.
Exact missing lemma (to remove this restriction): a pure→`μ_0` transfer on events measurable w.r.t. rectangles based in `Λ'` at cost `e^{C|Λ'|s}`, or (S-b) with failure `e^{−Vσ}` and the `ℓ⁸` floor of §3.1.

(P3) In mean (proved). `μ_0` translation invariant (B6), `g(R^{d×l}(z))` translation covariant, `Λ'` block periodic ⇒ `E_0Σ_{z∈Λ'}g = (|Λ'|/V)E_0Σ_{z∈Λ}g`. With (B4) on `E_RM` and `X ≤ 4β/(dl)` off it:
`E_0Σ_{z∈Λ'}X1_{X≥a} ≤ C|Λ'|[e^{−ca}+dlσ] + |Λ'|(4β/dl)e^{−Vσ}`.

`σ`: only `σ = σ_RM = β^{−1−1/440}` enters (failure and floor). On `E_RM ∩ E_SW` the failure is `≤ e^{−Vσ_RM} + e^{−V/(β(log β)²)}`; the floor is unchanged.

---

## 3. Combination

### 3.1 Layer cake

`F ∈ {θ_{xy}, o_x}`, `λ_F := aG_F/β`. All `X_i ≤ a` ⇒ `F ≤ (Σ_i√(A_iX_i/β))² ≤ λ_F`.
`F > λ_F` ⇒ some `X_i > a`;
`F ≤ β^{-1}(Σ√A)(Σ_i√A_iX_i) ≤ β^{-1}(Σ√A)²[Σ_iX_i1_{X_i>a} + a1_{∃X_i>a}] ≤ (2G_F/β)Σ_iX_i1_{X_i>a}`.
Per term (`ρ ≤ 12`):
`Σ_yρ(y)ℓ^{-4}Σ_xθ_{xy} ≤ λ_Θk + 12T_Θ`, `T_Θ := ℓ^{-4}Σ_{B}Σ_{x,y∈B}θ_{xy}1_{θ>λ_Θ}`;
`Σ_yρ(y)ℓ^{-4}Σ_{x∈B(y)}o_x ≤ λ_Ωk + 12T_Ω`, `Σ_yρ(y)o_y ≤ λ_Ωk + 12T_Ω`, `T_Ω := Σ_{x∈Λ}o_x1_{o>λ_Ω}`.
⇒ `Σ_yh(y)ρ(y) ≤ 12(λ_Θ+2λ_Ω)k + 144(T_Θ+2T_Ω)`.
Regrouping by rectangle (§1.3–1.4): `T_Ω ≤ (2G_Ω/β)Σ_{F,dl}m_FΣ_{z∈Λ'_{F,dl}}X1_{X>a}`, `T_Θ ≤ (2G_Θ/β)Σ_{F,dl}(2ℓ^{3−ν})Σ_{z∈Λ'_{F,dl}}X1_{X>a}`.
`a := a_σ = (1+1/440)log β/c` ⇒ `e^{−ca} = σ`.

### 3.2 Theorem (S-b)

`δ_2 := 12(1+1/440)c^{-1}(G_Θ+2G_Ω)log β/β ≤ 1520c^{-1}ℓ²u_0²` (`u_0² = log β/β`).
For every field with `D` invertible, every `t`, `ℓ ≤ 2H+1`:
(E1) on `E_RM` (failure `≤ e^{−Vσ}`), by (P1):
`Σ_yh(y)trΠ_t(y,y) ≤ δ_2k(t) + 288CK_bℓ⁸Vσ/β`.
(E2) on `E_RM ∩ E_RM′` (failure `≤ e^{−Vσ} + e^{−Vσℓ^{−4}+O(log β)}`), `ℓ⁴ ≤ β^{1/440}/C_1`, by (P2):
`Σ_yh(y)trΠ_t(y,y) ≤ δ_2k(t) + 288CK_mℓ⁴Vσ/β`.
(M) in mean, no restriction beyond `ℓ ≤ 2H+1`, by (P3):
`E_0Σ_yh(y)trΠ_t(y,y) ≤ δ_2E_0k(t) + 288CK_mℓ⁴Vσ/β + 6912(G_Θ+n_ΩG_Ω)Ve^{−Vσ}`.
Proof. §3.1; (E1): `Σ_{F,dl}m_FCV(σ+dlσ) = CVσM_Ω` (same for `Θ`); (E2), (M): `m_F|Λ'_{F,dl}| = #{x: R_F(x) of size dl}` ⇒ `Σ_{F,dl}m_FC|Λ'_{F,dl}|σ(1+dl) = CσΣ_xΣ_i(1+A_i) ≤ CVσ(n_Ω+S_Ω)`; `Θ`: `ℓ^{-4}·#pairs = V`. ∎
`δ_2 → 0` ⟺ `ℓ = o(u_0^{−1})`; no factor `j` (weights `√A`).

### 3.3 `sup⟨h⟩` for (DL_h)

`⟨h⟩ = V^{-1}Σ_yh ≤ 12V^{-1}[ℓ^{-4}Σ_{x,y}θ + 2Σ_xo]`, `o_x ≤ √G_ΩΣ_ic_i²/√A_i`, (B4) at `a=0`:
(E1, P1): `sup_{E_RM}⟨h⟩ ≤ (12C/β)Σ_F√G_F(Mq_F + σMh_F)`, `Mq = Σm√(dl)`, `Mh = Σm(dl)^{3/2}`: `≤ 12C(1.16ℓ⁶ + 0.33σℓ⁸)/β` (`ℓ ≤ 243`, `hbar.out`). The `ℓ²/β` of `OS@P:147`, `AR@P:136` is not what (B4) gives.
(E2, P2): `sup⟨h⟩ ≤ 12C(G_Θ+2G_Ω+0.33σℓ⁸)/β ≤ 12C(126ℓ²+0.33σℓ⁸)/β`.
(DL_h) then gives `δ_2^{DL} = C_DL(log N)^a·1512Cℓ²/β` (E2 event, `ℓ⁶σ ≤ 1`) or `C_DL(log N)^a·14Cℓ⁶/β` (E1). Unconditional (M) has `δ_2 ≍ ℓ²u_0²` (one factor `log β` more) plus the floor `≍ ℓ⁴Vσ/β`, and needs no (DL_h).

### 3.4 `(ℓ,t)` window with (S-a) and the min–max bound

(B7) §6 with `ε → εδ/4`, (B2), §3.2:
`S_1 ≤ λk + A_def + 2δ_2k + 2A_b`; (B3): `k ≤ rankΠ_{τ_{2δ}}(D_c) + 2S_1/δ`.
Conditions: `λ ≤ εδ/4` (`ℓ ≤ ℓ_max(εδ/4)`, `ℓt ≤ √(εδ)/16`), `A_def ≤ (εδ/4)Vt⁴` (`t ≥ t_a := (16K)^{1/4}(εδ)^{−1/2}ℓβ^{−1/2−1/1760}`), `δ_2 ≤ εδ/8` (`ℓ ≤ (cεδ/12160)^{1/2}u_0^{−1}`, implied by `ℓ ≤ ℓ_max`), `2A_b ≤ (εδ/4)Vt⁴`:
(E1) `t ≥ t_b := (2304CK_b/(εδ))^{1/4}ℓ²β^{−1/2−1/1760}`; (E2)/(M) `t ≥ t_b' := (2304CK_m/(εδ))^{1/4}ℓβ^{−1/2−1/1760}`.
⇒ on the event (resp. in mean), for `max(t_a,t_b) ≤ t ≤ √(εδ)/(16ℓ)`:
`(1−ε)k(t) ≤ rankΠ_{ℓt/(1−2δ)}(D_c) + εVt⁴`.
Below `u_0`:
(E1) `t_b < u_0` ⟺ `ℓ < ℓ_b := (εδ/(2304CK_b))^{1/8}β^{1/3520}(log β)^{1/4}`.
(E2)/(M) `t_b' < u_0` ⟺ `ℓ < (εδ/(2304CK_m))^{1/4}β^{1/1760}(log β)^{1/2}`; `t_a < u_0` ⟺ `ℓ < (16K)^{−1/4}(εδ)^{1/2}β^{1/1760}(log β)^{1/2}` (same `β`-power; (S-b) is not binding in (E2)/(M)).
What the min–max bound needs beyond this: an upper bound `rankΠ_τ(D_c) ≤ (6/π²+o(1))(V/ℓ⁴)τ⁴` at `τ = ℓt/(1−2δ) < ℓu_0/(1−2δ)`. Prop 1 (`OS@P:107-111`) is the reverse inequality; area-type coarse window `τ ≥ ℓu_0` (`OS@P:54-58`) ⇒ `t ≥ (1−2δ)u_0`: no gain. With the [H] perimeter window `τ ≥ ℓ^{1/2}u_0` (`PB@P:197`): need `max(t_a,t_b) ≤ (1−2δ)ℓ^{−1/2}u_0`:
(E1) `ℓ^{5/2} ≲ (εδ)^{1/4}β^{1/1760}(log β)^{1/2}` ⇒ `ℓ** ≍ (εδ)^{1/10}β^{1/4400}(log β)^{1/5}`, lowest `t ≍ u_0/√ℓ**`;
(E2)/(M) binding `t_a`: `ℓ* ≍ (εδ)^{1/3}β^{1/2640}(log β)^{1/3}` (`PB@P:198`), lowest `t ≍ u_0/√ℓ*`.
