Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 443ed44. Distinct (non-Anthropic) analytic review requested.

# (W_ℓ): exact four-term decomposition; sign-function terms proved admissible by block telescoping; exact remaining obstruction (W'_ℓ) (pure Wilson kinematics)

Keys. `P` = `443ed44` (PR #600 head, branch `work/305-claude-c14-regime-finetags`, read-only clone). `CC` = `n1/research/overlap_adjoint_20261205/claude_c14_20261216/`.
`RR` = `CC/residual_R1p/residual_R1p.md`, `SO` = `CC/second_order/second_order.md`, `CO` = `CC/coarse_overlap_comparison.md`, `BG` = `CC/box_gauge/box_gauge.md`, `CL` = `CC/residual_R1p/cls.py` (all `@P`).
[N] numerical, [D] arithmetic, [C] conditional on a stated input; unmarked = proved here or imported. Files `c14/WL/`: `wl.py`, `fitw.py`, `wcls.py`, `run1.sh`, `run2.sh`, copies `rzlib.py`, `r1p.py`, `cls.py`, `ab_r1p.py`, `guard_v2.sh` (from `CC/residual_R1p/@P`); outputs `r_*.out`, `f_*.out`, `fitw.out`, `wcls.out`.

## 0. Imported

- (A1) `RR@P:11`: `g(λ) = ℓλ/(1+(ℓ−1)λ)`, `D♭ = g(D)`, `‖D♭‖ ≤ 1`, `CO@P:145` `D = ½D_W + ½V(1−S)`, `CO@P:146` `D♭ = ℓD − (ℓ−1)DD♭`, `CO@P:160` `‖DD♭Π_t‖_HS ≤ tt♭√k`, `CO@P:92` `t♭ ≤ ℓt`.
- (A2) `RR@P:16`: `[Π,D] = [Π,D^*] = [Π,χ] = 0`. `RR@P:18`: `D_W^{(ℓ)} = Σ_μ[1 − ½(1−γ_μ)T_μ^ℓ − ½(1+γ_μ)T_μ^{−ℓ}]`, `τ = ℓt`, `k = rankΠ`. `RR@P:12, 69`: `Q(X,y) = ℓ^{-d/2}R(T(y))`, `Q = ℓ^{-d/2}Σ_aJ_a^*`, `‖Q‖ = 1`.
- (A3) `RR@P:96-97` (W_ℓ); `RR@P:55` (1.2) ((R1') ⟸ (W_ℓ)); `RR@P:101-105` (expansion, termwise failure, Bloch telescoping); `RR@P:117-123` classes (H1), (H0), (Λ), (C); `CL@P:1-9` (`C^{H0}_max = τ²/(16bL)`, `C^{H1}_max = 1/(16bL)`).
- (A4) `SO@P:23` (`diff`, `lap`, `H_0 = −1 + Σ(lap_i + γ_idiff_i)`), `SO@P:11-14` (`S = |H|`, `X = χSχ = VSV^*`, `−Δ = 2L = 2Σlap`, `m`, `0 ≤ ρ ≤ 12`), `SO@P:68-70` Theorem F2 (5.1): `ω·TrΠ_t(−Δ)Π_t ≤ (4t² + π²η_2/r²)k + C_1Σm²ρ + (2+8/η_2)Σa_r²ρ + (π²/(8r²))Σwρ`, `C_1 = 3.5/η_1 + 308.83`, `ω = 1−η_1−η_2`.
- (A5) `BG@P:88-92`, `BG@P:104-107` (box gauge uniform in `r`; input `(GI^H[K])` [C]).

Notation. `P^∓_μ := ½(1∓γ_μ)`; **`B_μ := P^-_μT_μ + P^+_μT_μ^*`**; `inc_μ := 1 − B_μ = lap_μ + γ_μdiff_μ`; `𝒟² := TrΠ(−Δ)Π`; `M := Π^*DΠ` (`DΠ = ΠM`, `‖M‖ ≤ t`); `Y := (1+X)^{-1}Π`; `G_μ := Σ_{ν≠μ}inc_ν^*Y`.
Tree lassos: `h_μ(y) := T(y)U_μ(y)T(y+μ̂)^{-1}` (`y, y+μ̂ ∈ B(X)`), `λ̂_μ(y) := ‖1 − R(h_μ(y))‖²` (`0` otherwise); `L_μ := Σ_y[λ̂_μ(y−μ̂)‖P^-_μG_μ(y)‖² + λ̂_μ(y)‖P^+_μG_μ(y)‖²]`.
Slab `Σ^{(c)}_μ := {y: y_μ ≡ c mod ℓ}`.

---

## 1. Exact identities (every field, every `d`)

### 1.1 Wilson operators through `B_μ`
`P^-_μP^+_μ = 0`, `[P^±_μ,T_μ] = 0` ⇒ `B_μ^*B_μ = P^-_μ + P^+_μ = 1` (`B_μ` unitary), `B_μ^j = P^-_μT_μ^j + P^+_μT_μ^{−j}`.
**`D_W = Σ_μ(1 − B_μ)`, `D_W^{(ℓ)} = Σ_μ(1 − B_μ^ℓ)`.**
`inc_μ^*inc_μ = inc_μinc_μ^* = 2 − B_μ − B_μ^* = 2 − T_μ − T_μ^* = 2lap_μ` ⇒ **`Σ_μ‖inc_μΠ‖²_HS = Σ_μ‖inc_μ^*Π‖²_HS = 𝒟²`**.
`χγ_μχ = −γ_μ`, `(γ_μdiff_μ)^* = −γ_μdiff_μ` ⇒ `inc_μ^* = lap_μ − γ_μdiff_μ = χinc_μχ`.

### 1.2 `S²`, `X²`
`H_0 = D_W − 1`, `S² = H_0^*H_0` ⇒ `S² − 1 = D_W^*D_W − D_W − D_W^* = Σ_{μ,ν}inc_μ^*inc_ν − Σ_μ(inc_μ + inc_μ^*)`, `inc_μ^*inc_μ = inc_μ + inc_μ^*` ⇒
**`S² − 1 = Σ_{μ≠ν}inc_μ^*inc_ν`**, `X² − 1 = χ(S²−1)χ` ⇒ **`X² − 1 = Σ_{μ≠ν}inc_μinc_ν^*`** ⇒ (`X ≥ 0`)
**`1 − X = −Σ_{μ≠ν}inc_μinc_ν^*(1+X)^{-1}`**,  `(1−X)Π = −Σ_μinc_μG_μ`.   (1.1)
`|s−1| ≤ |s²−1|` (`s ≥ 0`), `‖Σ_{μ≠ν}inc_μ^*‖ ≤ 2(d−1)` ⇒ **`‖(S−1)Π‖_HS ≤ ‖(S²−1)Π‖_HS ≤ 2(d−1)√d·𝒟`**.   (1.2)

### 1.3 Sign part
`V = χsgnH`, `H_0 = VS`, `X = VSV^*` ⇒ `(X−1)V = VS − V = V(S−1)`; `VΠ = (2D−1)Π = Π(2M−1)`.

### 1.4 Theorem D (decomposition)
**`Q(D_W^{(ℓ)} − 2D♭)Π = E_2 + E_3 + E_4 + E_5`**,
`E_2 := 2(ℓ−1)QΠMg(M)`, `E_3 := 2ℓQ(X−1)ΠM`, `E_4 := ℓQ(1−X)Π`, **`E_5 := Q(D_W^{(ℓ)} − ℓD_W)Π`**.
Proof. `D_WΠ = 2DΠ + V(S−1)Π` (A1) `= 2ΠM + (X−1)Π(2M−1)` (1.3);
`ℓQD_WΠ = 2ℓQΠM + E_3 + E_4`; `D♭Π = Πg(M)`, `ℓλ − g(λ) = (ℓ−1)λg(λ)` ⇒ `2ℓQΠM − 2QΠg(M) = E_2`;
`Q(D_W^{(ℓ)} − 2D♭)Π = E_5 + ℓQD_WΠ − 2QΠg(M)`. ∎
`E_5` free: `D_W^{(ℓ)} − ℓD_W = Σ_μ[a_ℓ(T_μ) + iγ_μb_ℓ(T_μ)]` (`RR@P:101`, `CO@P:148`); `E_5` contains no `S`, `X`, `sgnH`, `D♭`.

---

## 2. Lemma T (block telescoping)

`f` any fine vector, `μ` fixed:
**`‖Q(1−T_μ)f‖² ≤ (6/ℓ)Σ_{y∈Σ^{(0)}_μ}‖f(y)‖² + 3Σ_yλ̂_μ(y)‖f(y+μ̂)‖²`,  `‖Q(1−T_μ^*)f‖² ≤ (6/ℓ)Σ_{y∈Σ^{(ℓ−1)}_μ}‖f(y)‖² + 3Σ_yλ̂_μ(y)‖f(y)‖²`;**
**`‖Q inc_μG‖²_HS ≤ (6/ℓ)‖G‖²_HS + 3Σ_y[λ̂_μ(y−μ̂)‖P^-_μG(y)‖² + λ̂_μ(y)‖P^+_μG(y)‖²]`.**
Proof. `T(y)U_μ(y) = h_μ(y)T(y+μ̂)` (`y, y+μ̂ ∈ B(X)`) ⇒
`ℓ^{d/2}(Q(1−T_μ)f)(X) = Σ_{y∈B(X),y_μ=ℓX_μ}R(T(y))f(y) − Σ_{y∈B(X),y_μ=ℓX_μ+ℓ−1}R(T(y)U_μ(y))f(y+μ̂) + Σ_{y,y+μ̂∈B(X)}(1 − R(h_μ(y)))R(T(y+μ̂))f(y+μ̂)`;
first two sums: `ℓ^{d−1}` terms each, sites in `Σ^{(0)}_μ`, each site of `Σ^{(0)}_μ` once in each sum over `X`; third: `ℓ^d` terms; `|a−b+c|² ≤ 3(|a|²+|b|²+|c|²)`, Cauchy–Schwarz ⇒ first claim. `T_μ^*`: same with `h_μ^{-1}`, slab `Σ^{(ℓ−1)}_μ`. `Q inc_μG = P^-_μQ(1−T_μ)P^-_μG + P^+_μQ(1−T_μ^*)P^+_μG`, ranges orthogonal, `Σ^{(c)}_μ ⊂` lattice. ∎
Gain: `‖Q inc_μG‖² ≲ ℓ^{-1}‖G‖²` against `‖inc_μG‖² ≤ 4‖G‖²`.

---

## 3. Theorem W (sign-function terms; every field, every `t < 1`, every `ℓ`)

### 3.1 Bounds
(E2) `‖Mg(M)‖ ≤ t·t♭ ≤ ℓt²` ⇒ **`‖E_2‖²_HS ≤ 4τ⁴k`**.
(E3) `‖(X−1)Π‖_HS = ‖(S−1)χΠ‖_HS = ‖(S−1)Π‖_HS` (A2), (1.2) ⇒ **`‖E_3‖²_HS ≤ 4τ²‖(S−1)Π‖²_HS ≤ 16(d−1)²d·τ²𝒟²`**.
(E4) (1.1): `E_4 = −ℓΣ_μQinc_μG_μ`; Lemma T ⇒ `‖E_4‖²_HS ≤ dℓ²Σ_μ[(6/ℓ)‖G_μ‖²_HS + 3L_μ]`;
`Σ_μ‖G_μ‖² ≤ (d−1)Σ_μΣ_{ν≠μ}‖inc_ν^*Y‖² = (d−1)²‖(−Δ)^{1/2}Y‖²_HS` (`Σ_νinc_νinc_ν^* = −Δ`);
`Y = ½Π + ½(1−X)(1+X)^{-1}Π`, `‖(−Δ)^{1/2}‖ ≤ 2√d`, `‖(1+X)^{-1}‖ ≤ 1`, (1.2) ⇒ `‖(−Δ)^{1/2}Y‖_HS ≤ (½ + 2d(d−1))𝒟` ⇒
**`‖E_4‖²_HS ≤ 6d(d−1)²(½+2d(d−1))²·ℓ𝒟² + 3dℓ²Σ_μL_μ`**  (`d = 4`: `1.297·10^5ℓ𝒟² + 12ℓ²ΣL_μ`; `d = 2`: `243ℓ𝒟² + 6ℓ²ΣL_μ`).
(E1) Combination, `θ > 0`:
**`‖Q(D_W^{(ℓ)}−2D♭)Π‖²_HS ≤ (1+θ)‖E_5‖²_HS + 3(1+θ^{-1})[4τ⁴k + 576τ²𝒟² + 1.297·10^5ℓ𝒟² + 12ℓ²ΣL_μ]`  (`d = 4`)**, and the same with `E_5` and `Q(D_W^{(ℓ)}−2D♭)Π` exchanged.

### 3.2 `𝒟²` through Theorem F2
(A4) at `η_1 = η_2 = ¼` (`ω = ½`, `C_1 = 322.83`, `2+8/η_2 = 34`), box size `r ≥ 1/t` (`BG@P:92`: constants uniform in `r`):
`𝒟² ≤ 12.93t²k + 645.7Σm²ρ + 68Σa_r²ρ + 2.47t²Σwρ` ⇒
**`‖E_3‖² ≤ 7.45·10³τ²t²k + 3.72·10^5τ²Σm²ρ + 3.92·10^4τ²Σa_r²ρ + 1.42·10³τ²t²Σwρ`**   (class (H1), coefficient `O(1)`),
**`‖E_4‖² ≤ ℓ[1.68·10^6t²k + 8.37·10^7Σm²ρ + 8.82·10^6Σa_r²ρ + 3.20·10^5t²Σwρ] + 12ℓ²Σ_μL_μ`**   (class (H0) with coefficient `∝ ℓ`; `k`-coefficient `1.68·10^6τ²/ℓ`).
`r = 2H+1` (R3 boxes, `SO@P:95`) instead: `π²η_2/r² ≤ 0.6(log β)²t²`, `k`-coefficient of `‖E_4‖²` `≤ 2.6·10^5·0.6(log β)²τ²/ℓ`.

### 3.3 Admissibility [D] (`wcls.py`, `wcls.out`; `CL@P:1-9` fixed point verbatim; margin := `C_max`/coefficient, to be compared with `[ε(1−δ)η²]^{-1}·(1+θ)(1+θ')(4μ_1)^{-1}·3(1+θ^{-1})`)

| `log β`, `ℓ` | `C^{H0}_max` chord² / box | `E_4`: `m²` margin | `E_4`: `a_r²` margin | `E_4`: `k` margin (`(1/16)τ²` budget) | `E_3`: (H1) margin | weight `cℓΣchord²ρ`, `c = 0.2`: margin |
|---|---|---|---|---|---|---|
| 69.50, `3^23` | `1.84·10^{18}` / `5.76·10^{17}` | `0.234` | `0.693` | `3.5·10³` | `8.5·10^{20}` | `9.8·10^7` |
| 79.00, `3^26` | `1.19·10^{21}` / `3.74·10^{20}` | `5.61` | `16.7` | `9.5·10^4` | `1.0·10^{25}` | `2.3·10^9` |
| 90.25, `3^30` | `6.97·10^{24}` / `2.19·10^{24}` | `404` | `1.2·10³` | `7.7·10^6` | `6.9·10^{29}` | `1.7·10^{11}` |

(H0) with coefficient `∝ ℓ`: admissible with margin `C^{H0}_max/ℓ = 1.96·10^7, 4.7·10^8, 3.4·10^{10}` (extends `RR@P:119`: `C ≍ ℓ²` not admissible, `C ≍ ℓ` admissible).
The analytic `E_4` constant (`8.37·10^7`) fails at `log β = 69.50` (margin `0.234 < 1`), passes raw at `79.00`, `90.25`; [N] `‖E_4‖²/(ℓ𝒟²) ≤ 0.46` (`d = 2`, 365 rows) against the analytic `243`: slack `≥ 5·10²` from (1.2) and `‖(−Δ)^{1/2}‖ ≤ 2√d`.
[C] `12ℓ²ΣL_μ`: (Λ)-class (tree lassos `h_μ` = 2-monotone-piece loops, family of `(G_0^+[ℓ])`) times the density of `G_μ`; admissible as (Λ) with coefficient `12ℓ²` (`≤` the `ℓ^d` multiplicity of Prop S, `RR@P:83`) given a local density bound `Σ_{μ}‖G_μ(y)‖² ≤ c·ρ̂(y)`, `Σρ̂ ≤ c'k` (Combes–Thomas for `(1+X)^{-1}`, `X ≥ μ_0`); not proved here.

### 3.4 Power counting (route of the task, checked)
`O(ℓA)` parts bounded as `ℓ‖inc_μΠ‖` + F2: `ℓ²𝒟² ≤ 12.9τ²k + 646ℓ²Σm²ρ + 68ℓ²Σa_r²ρ + …`: `k`-coefficient `≍ τ²` (budget `(ε/16)(1−δ)η²τ²`, `CL@P:1`) and (H0) coefficient `ℓ²` (`> C^{H0}_max`, `RR@P:119`): not admissible.
Lemma T gains one power: `ℓ²𝒟² → 6dℓ𝒟²`: admissible ((H0) `∝ ℓ`, `k`-coefficient `∝ τ²/ℓ`). Applies to `E_4` (leftmost factor `inc_μ` by (1.1)); not to `E_5` (§4).

---

## 4. Exact remaining obstruction

### 4.1 Statement
`E_5 = Q(D_W^{(ℓ)}−2D♭)Π − E_2 − E_3 − E_4` ⇒ by §3, modulo admissible terms (with the §3.3 caveats):
**(W_ℓ) ⟺ (W'_ℓ): `‖Q(D_W^{(ℓ)} − ℓD_W)Π_t‖²_HS ≤ C'_0τ⁴k + Σ_y c(y)ρ(y) + Σ_X c̄(X)ρ̄(X)`,** `c` ∈ (H0) with coefficient `≲ ℓ` or (H1) with `≲ ℓ²` or (Λ), `c̄` ∈ (C).
(W'_ℓ): `ℓ`-step against `ℓ×`(1-step) Wilson hop, block-averaged, on the overlap low modes; `Σ_μ(1−B_μ^ℓ) − ℓ(1−B_μ) = −Σ_μinc_μΣ_{i=1}^{ℓ−1}(1−B_μ^i)`; no `S`, `X`, `sgnH`, `D♭`. With (A3) (1.2): (R1') ⟸ (W'_ℓ) + §3.

### 4.2 Why §2 does not close `E_5`
`|1 − z^ℓ − ℓ(1−z)| ≤ C(ℓ,2)|1−z|²` (`|z| = 1`) ⇒ `‖E_5‖_HS ≤ C(ℓ,2)Σ_μ‖inc_μ²Π‖_HS`: needs `Λ_2`-type second-order smoothness (`CO@P:167` (Z1)), Bloch part of `inc_μ²Π` is `O(A)` ⇒ `ℓ²A`.
Lemma T on `E_5` with the eigen-equation: the leftmost `inc_μ` is followed by `Σ_i(1−B_μ^i)inc_μΠ` (`ℓ²` total weight of first-order terms) ⇒ at best `ℓ²𝒟²`-type after one telescoping.
Needed in addition: block-scale cancellation of the Bloch parts of `inc_μΠ` along straight runs (`RR@P:105`), i.e. a decomposition `Π = Π_s + Π_B` with `Π_B` pointwise bounded by local weights (slab-restricted weight `ℓ·1_{Σ^{(0)}}·|Π_B|²` admissible by §3.3) and `Σ_μ‖inc_μ²Π_s‖² ≤ Ct⁴k + ℓ^{-3}·`(weights) + coarse curvature (`C(ℓ,2)QKΠ ≈ ½W̄σ`, class (C)).

### 4.3 Face form [N-checked identity in flat fields]
In the tree gauge: `ℓQ(1−T_μ)f = ℓ^{1/2}(1−T̄_μ)F^-_μf + ℓ·`(tree-lasso term), `F^-_μf(X) := ℓ^{-(d−1)/2}Σ_{y∈B(X),y_μ=ℓX_μ}R(T(y))f(y)`; `Q(1−T_μ^ℓ) = (1−T̄_μ)Q − ΔT^+_μ` (`RR@P:13`) ⇒
`E_5 = Σ_μ[P^-_μ(1−T̄_μ)(Q − ℓ^{1/2}F^-_μ) + P^+_μ(1−T̄_μ^*)(Q − ℓ^{1/2}F^+_μ)]Π + `(lassos).
[N] (`f_*.out`): flat (free + random gauge): `‖E_5 − face‖²/k ≤ 1.8·10^{-31}`; nonflat: `‖E_5 − face‖²/ΣΣλ̂ρ ∈ [0.23, 9.6]` (growing `≈ ℓ²` on smooth fields): the tree-gauge potential term `ℓQ[(1−h)Π]` is part of (W'_ℓ).

---

## 5. Numerics (`wl.py`: 2D U(1), half overlap, Wilson `ρ = 1`, antiperiodic time, `r1p.py@P:16-41` field generator verbatim; `fitw.py` → `fitw.out`)

### 5.1 Exact statements, all 365 rows
Theorem D residual `≤ 2.3·10^{-13}`; (1.1) residual `≤ 9.9·10^{-16}`; Lemma T ratio `≤ 0.206`; `‖E_2‖²/(4τ⁴k) ≤ 0.493`; `‖E_3‖²/(4τ²‖(X−1)Π‖²) ≤ 0.853`; `‖E_4‖²/`(Lemma T bound) `≤ 0.100`.
Free (`N = 21, 30, 35`, `ℓ = 3,5,7`, `τ ≤ 0.8`): `sup‖E_5‖²/(kτ⁴) = 1.476`, `sup‖E_2‖²/(kτ⁴) = 1.360`, `sup‖Q(D_W^{(ℓ)}−2D♭)Π‖²/(kτ⁴) = 0.1495`.

### 5.2 Field rows
Weights: `Σwf ρ`, `wf(y) := Σ_{p∋y}|1−U_p|²` (fine chord², fine density); `ΣW̄²ρ̄` (coarse plaquettes of `Ū`, blocked density). Amplitude-additive constant `c[w] := sup((‖·‖ − (a τ⁴k)^{1/2})_+)²/w` (`a` = free sup).
`E_4`: `sup‖E_4‖²/(ℓΣwfρ) ≤ 0.042` (rough fields: perim, area, intra_rand), `sup‖E_4‖²/(ℓΣwfρ + ℓ^{-2}ΣW̄²ρ̄) ≤ 0.158` (all); `ℓ = 3 → 7` flat (perim `0.2`: `8.6e-3` (`ℓ=3`), `7.1e-3`–`7.5e-3` (`ℓ=5`), `7.5e-3`–`7.8e-3` (`ℓ=7`)).
`c[ℓΣwfρ + ΣW̄²ρ̄]`:

| field | `N` | `ℓ` | `E_5` | `Q(D_W^{(ℓ)}−2D♭)Π` |
|---|---|---|---|---|
| perim `0.2` | 21 | 3 / 7 | `0` / `3.36e-3` | `4.99e-3` / `7.42e-3` |
| perim `0.2` | 30 | 3 / 5 | `1.45e-4` / `1.63e-3` | `7.63e-3` / `8.35e-3` |
| perim `0.2` | 35 | 5 / 7 | `1.40e-3` / `2.41e-3` | `8.57e-3` / `8.10e-3` |
| area `0.3` | 21 | 3 / 7 | `0` / `1.93e-2` | `2.42e-2` / `4.91e-2` |
| area `0.3` | 30 | 3 / 5 | `4.80e-3` / `1.80e-2` | `2.84e-2` / `4.82e-2` |
| area `0.3` | 35 | 5 / 7 | `2.43e-2` / `2.79e-2` | `6.19e-2` / `6.88e-2` |
| smooth `0.3` | 30 | 3 / 5 | `2.50e-3` / `4.28e-2` | `7.14e-2` / `1.19e-1` |
| smooth `0.3` | 35 | 5 / 7 | `1.13e-2` / `4.66e-2` | `6.26e-2` / `8.38e-2` |
| flux `2` | 30 | 3 / 5 | `0` / `7.32e-3` | `4.51e-2` / `1.55e-1` |
| flux `2` | 35 | 5 / 7 | `0` / `4.34e-2` | `1.28e-1` / `1.83e-1` |
| intra_rand `1.0`, period 5 | 35 | 5 / 7 | `1.17e-2` / `6.34e-3` | `6.9e-6` / `6.5e-4` |
| intra_rand `1.0`, period 7 | 35 | 5 / 7 | `1.13e-2` / `1.65e-2` | `3.80e-3` / `8.1e-4` |

Period-`ℓ` rows (`𝓘_ℓ`): `‖E_5‖²/‖Q(D_W^{(ℓ)}−2D♭)Π‖² ≤ 311`, `E_4 + E_5 ≈ 0` (termwise failure `RR@P:104`), while `‖E_4‖²`, `‖E_5‖²` separately `≤ 0.042ℓΣwfρ` resp. `c ≤ 0.0165`: termwise admissible in the (H0)-`ℓ` form.
`ℓ`-dependence `3 → 7` of `c[ℓΣwfρ + ΣW̄²ρ̄]` for (W_ℓ): perim flat; area, smooth `×≤ 2.4`, saturating `5 → 7`; flux `×4.1` (`ℓ = 7`: `W̄ ≈ 0.5`).

---

## 6. Window

(W_ℓ) not proved (open: (W'_ℓ), §4.1; [C] density bound for `L_μ`, §3.3) ⇒ `RR@P:131-134` window unchanged and conditional; no constant of `ab_r1p.py` (`t_λ`, `t_def`, `t_{S1}`, `DEFC`) changes: not rerun.
Additional requirement from §3 (analytic constants): `ε(1−δ)η²·(4μ_1)/[3(1+θ)(1+θ')(1+θ^{-1})] ≥ 1/0.234, 1/5.61, 1/404` at `log β = 69.50, 79.00, 90.25` (`E_4`, `m²` term) ⇒ first R3 window (`69.50`) not reached by the analytic `E_4` constant; numerical constant (`0.46` vs `243`, `d = 2`) would give margins `≥ 10²` there.

---

## 7. Runs (`guard_v2.sh`: `python3 -I -B`, one thread, kill at 700 MB RSS / 115 s wall; one process at a time)

| command | output | wall | peak RSS |
|---|---|---|---|
| `run1.sh`: `wl.py 30 3,5 seed {free 0, perim .06/.2, area .1/.3, smooth .1/.3, intra_rand 1.0 (period 3, 5), flux 2} 1–2 0.3,…,0.7` | `r_*30*.out` | ≤ 13 s | ≤ 405 MB |
| `run2.sh`: `wl.py 35 5,7 …`; `wl.py 21 3,7 … 0.5,0.6,0.7,0.8` | `r_*35.out`, `r_*21.out` | ≤ 19 s | ≤ 529 MB |
| `wl.py 30 3,5 {1 free, 5 perim .2, 8 intra_rand 1, 7 smooth .3} 1 0.3,0.5,0.7` (face check) | `f_*.out` | ≤ 4 s | ≤ 334 MB |
| `fitw.py`, `wcls.py` | `fitw.out`, `wcls.out` | ≤ 1 s | — |

`run1.sh` used `numpy.linalg.eigh`, later runs `scipy.linalg.eigh` (lowest-subset, in place); `perim .06` seed 4 rows identical to 4 digits under both. `r_*.out` lack the face columns added afterwards (`fitw.py` reads columns 1–8). Largest array `2450²` complex (96 MB).
