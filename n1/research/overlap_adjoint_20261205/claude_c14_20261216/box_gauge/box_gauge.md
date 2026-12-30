Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 77e2b0d. Distinct (non-Anthropic) analytic review requested.

# Box gauge for (R3) of second_order: free-field box Landau constant (exact), shift-averaged hierarchical gauge (conditional, uniform in r), window

Keys. `Q` = `77e2b0d` (PR #600 head, read-only clone). `CC` = `n1/research/overlap_adjoint_20261205/claude_c14_20261216/`.
`SO` = `CC/second_order/second_order.md`, `NF` = `CC/second_order/num_f2.py`, `GD` = `CC/gaussian_domination_gauge.md`, `PL` = `CC/perimeter_lasso/perimeter_lasso.md`, `G0T` = `CC/g0_transfer/g0_transfer.md`, `CE` = `CC/coarse_excision/coarse_excision.md` (all `@Q`).
[N] numerical, [C] conditional on a stated unproved input, [H] heuristic; unmarked = proved here or imported. Files `c14/BG/`: `landau_box.py`, `hier.py`, `route2.py`, `num_bg.py` (`NF:1-139` verbatim + §5 code), `guard.sh` (copy of `c14/F2/guard.sh`), outputs `*.out`, `*.err`.

## 0. Imported

- (I1) `SO@Q:62-63`: `a_r(x)² := Σ_Bχ_B(x)²A_{g_B}(x)²`, `A_g(x)² = Σ_{b∋x}‖1−Ad U^g_b‖²` (8 links), box gauge `g_B` on `supp χ_B + 1`, side `2r`, 16 boxes per site, `Σ_Bχ_B² = 1`. `SO@Q:68-69` Theorem F2 (every choice of box gauges). `SO@Q:23`.
- (I2) `SO@Q:85-90`: layer cake `Σfρ ≤ ȳ_fk + 12Σ_xf1_{f>ȳ_f}`; each mean tail `≤ (εδ/8)Vt⁴`; Gaussian parts, `κ_K` shifts and `β^{−p}` remainders omitted. `SO@Q:93`: `A² ≤ 4Σ_{8 links}|a_e|²`, `P(a_r² > ȳ) ≤ 768e^{−λȳ/(192v)}`, `ȳ_a = 192vL_a/λ`. `SO@Q:95` (R3): `v = G(0)`, `r = 2H+1`. `SO@Q:121`: R3 first window `log β = 69.50` (`εδ = 0.5, θ = 30`), `83.00` (`εδ = 0.05, θ = 10`). `SO@Q:123-124`: R2 obstruction `A_g² ∝ rL/λ`; window opens [C] iff a box gauge with `O(1/λ)` link variance uniform in box size exists in mean.
- (I3) `NF@Q:104-122` (`ell_S1`; R3 branch `NF@Q:118-120`), `NF@Q:179-195` (`first`).
- (I4) `GD@Q:14`: `‖Ad U − 1‖ ≤ 2‖U − 1‖`. `GD@Q:53-55`: Hodge identity `curl^Tcurl + dd^T = −Δ⊗1_4` on `ℤ⁴`. `GD@Q:77-85`: Landau, Dirichlet box. `GD@Q:91-102`: G uniform in boundary data false. `GD@Q:182`: multiscale axial gauges with block averaging not checked.
- (I5) `PL@Q:15` (J5): `G = Δ^{−1}` on `ℤ⁴`, `G(x) = ∫_0^∞Π_μe^{−2t}I_{x_μ}(2t)dt`, `V_1(C) = ⟨j,Gj⟩`, `G_3(0) = 0.2527310099`. `PL@Q:18` (J8): `λ := β + 2κ_w`, `2κ_w = 236193.3`. `PL@Q:29-31`: Gaussian model, `A(C) ~ N(0,(V_1/λ)1_3)`, `E‖1−g‖² = 3V_1/λ + O(λ^{−2})`. `PL@Q:35-36`: `‖1−g‖² = 2−2g_0`. `PL@Q:44-46` (Lemma 1.1): `m` coordinate-monotone pieces ⇒ `⟨j_q,Gj_q⟩ ≤ mG_3(0)|q|`. `PL@Q:75-76`: lasso `F_2 ∝ ℓ` (straight line against averaged trunk). `PL@Q:100-106`: `(G_0[ℓ])`, `(GI[ℓ])`. `PL@Q:108-114`: Theorem 2.1 (`E_0e^{2Z_y} ≤ 2^{3/2}e^{K_0}`, `Z = β|A|²/(8σ_G²V_1)`).
- (I6) `CE@Q:119-120`: `(G_0^+[ℓ])` = `(G_0[ℓ])` enlarged by dyadic subpaths of 2-monotone-piece loops. `G0T@Q:42-46`: Hölder transfer `σ_G² → qσ̃²`. `G0T@Q:134-137`: `(G_0)` under `μ_0` open (H1), (H2).

Conventions. `SU(2)` = unit quaternions, `‖·‖` = Euclidean norm on `ℝ⁴` (`‖1−g‖² = 2−2g_0`), left/right multiplication by units isometric. `G(0) = 0.1549333902`. Box `Q_L = {0..L}⁴` (all vertices, links, plaquettes inside: free/Neumann complex). `D` = `L × (L+1)` difference matrix, `N := D^TD` (1D Neumann vertex Laplacian), `D D^T` (1D Dirichlet edge Laplacian), `λ^D_1 = 2−2cos(π/(L+1))`.

---

## 1. Free field: box Landau gauge (exact)

### Lemma 1.1 (box Hodge Laplacian factorises)
`d`, `curl` of `Q_L`, `L_1 := curl^Tcurl + dd^T`. On `μ`-links (axis `μ` edges `{0..L−1}`, axes `ν ≠ μ` vertices `{0..L}`):
**`(L_1a)_μ = (D_μD_μ^T + Σ_{ν≠μ}D_ν^TD_ν)a_μ`**,  `λ_min(L_1) = 2 − 2cos(π/(L+1)) > 0`,  `ker L_1 = 0` ⇒ `ker d^T = ran curl^T`.
Proof. `(curl a)_{μν} = D_μa_ν − D_νa_μ` ⇒ `(curl^Tcurl a)_μ = Σ_{ν≠μ}D_ν^T(D_νa_μ − D_μa_ν)`; `(dd^Ta)_μ = D_μΣ_νD_ν^Ta_ν`; `D_μD_ν^T = D_ν^TD_μ` (`ν ≠ μ`, distinct tensor factors) ⇒ cross terms cancel. `λ_min(N) = 0`, `λ_min(DD^T) = λ^D_1`. ∎ [N] `hodge.out`: `max|L_1 − product| = 0`, `λ_min = 1.000000, 0.585786` (`L = 2, 3`), `curl∘d = 0`.

### Proposition 1.2 (box Landau variance)
Gaussian model, Feynman representative `Cov(a_e,a_{e'}) = δ_{μμ'}G(x_e − x_{e'})/λ` per colour. Linearised gauge `a → a + dφ` on `Q_L`; minimiser of `Σ_{b∈Q_L}|a^φ_b|²`: `a^{Lan} = Π_La`, `Π_L := 1 − d(d^Td)^+d^T`. For each link `e`, `u_e := Π_L1_e`:
**`λVar(a^{Lan}_e) = v_L(e) := ⟨u_e,G_Lu_e⟩ ≤ ((curl^Tcurl)^+)_{ee} = ⟨u_e,L_1^{−1}u_e⟩ ≤ (L_1^{−1})_{ee}`**.
**`(L_1^{−1})_{ee} = ∫_0^∞h^D_t(e_μ)Π_{ν≠μ}h^N_t(x_ν)dt`**, `h^N_t(x) = (e^{−tN})_{xx}`, `h^D_t(e) = (e^{−tDD^T})_{ee}`.
Proof. `u_e = curl^Tw`, `w := (curl^+)^T1_e` (Lemma 1.1); `curl^Tw` = `ℤ⁴`-form `curl^Tw̃`, `w̃` = `w` extended by `0` (plaquettes of `Q_L` contain only links of `Q_L`) ⇒ `⟨u_e,G_Lu_e⟩ = ⟨w̃,curl G curl^Tw̃⟩`, `curl G curl^T = curl(curl^Tcurl + dd^T)^{−1}curl^T ≤ 1` (`GD@Q:53`) ⇒ `≤ ‖w‖² = ((curl^Tcurl)^+)_{ee}`. `L_1` commutes with `Π_L` (Hodge) ⇒ `(curl^Tcurl)^+ = L_1^{−1}Π_L ≤ L_1^{−1}`. Heat-kernel form: Lemma 1.1. ∎
Gauge-invariant form: `min_φΣ_b|a^φ_b|² = ‖Π_La‖² = ⟨F,(curl curl^T)^+F⟩`, `F = curl a`; `E min/#links = 3·mean_ev_L(e)/λ`.
Bulk: `ℤ⁴` Landau `⟨a_μa_μ⟩ = ∫(1 − k̂_μ²/k̂²)/k̂²`, `Σ_μ∫k̂_μ²/k̂⁴ = G(0)` ⇒ **`(3/4)G(0) = 0.1162000`**.

### 1.3 Values [N] (`scanA.out`, `scanB.out`: all link classes under the box symmetry group, multiplicities sum to `4L(L+1)³`; `ub.out`, `ulim.out`)

| `L` | 1 | 2 | 3 | 4 | 5 | 6 | 8 | 10 |
|---|---|---|---|---|---|---|---|---|
| `max_ev_L(e)` (central link) | .069790 | .095080 | .106471 | .110506 | .112458 | .113535 | .114632 | .115163 |
| `/G(0)` | .4505 | .6137 | .6872 | .7132 | .7258 | .7328 | .7399 | .7433 |
| `mean_ev_L(e)` | .069790 | .088430 | .096568 | .101060 | .103896 | .105845 | .108344 | .109877 |
| `max_e(L_1^{−1})_{ee}` | .2344 | .2469 | .2715 | .2761 | .2818 | .2836 | .2864 | .2879 |

`v_L(e) ≤ ⟨u,L_1^{−1}u⟩ ≤ (L_1^{−1})_{ee}` checked on every class. Boundary links: `v_L` smallest (free boundary); `(L_1^{−1})_{ee}` largest at transverse corners `x_ν ∈ {0,L}`, `e_μ` central.
`max_e(L_1^{−1})_{ee}`: `.290535, .290592, .290607, .290611` (`L = 64, 128, 256, 1024`), increasing to
**`U_∞ = ∫_0^∞(p_t(0) + p_t(1))³p_t(0)dt = 0.29061171`** (`p_t(n) = e^{−2t}I_n(2t)`; half-line Neumann `h^N_t(0) = p_t(0)+p_t(1)` by images).
⇒ **Free field: `sup_L max_e λVar(a^{Lan}_e) ≤ U_∞ = 1.876G(0)`** [N for `sup_L`, `L ≤ 1024`]; exact maximum `0.115163 = 0.743G(0)` (`L ≤ 10`), bulk limit `0.75G(0)`. Uniform in box size; no `r`, no `log r`.

---

## 2. `min_gF` does not feed (5.1) by itself

`F_B(g) := Σ_{b∈B}‖1−Ad U^g_b‖²`, `Σ_xA_g(x)² = 2F_B(g)`. (5.1) enters through `Σ_xa_r(x)²ρ(x)`, `0 ≤ ρ ≤ 12`, `Σρ = k` (`SO@Q:85`). Box-sum control only:
`Σ_xa_r²ρ ≤ 12Σ_xa_r² ≤ 24Σ_BF_B(g_B)` ⇒ mean `≍ VC/λ` (`E[F_B/#links] ≤ C/λ`) against the budget `(εδω/(64ℓ²))(k + Vt⁴)` (`SO@Q:88`), `t ≤ β^{−1/2}`: requires `C/λ ≲ β^{−2}ℓ^{−2}`: false.
⇒ (R3) needs per-site tails of `a_r(x)²` at level `ȳ ≍ L/λ` with `E[a_r²1_{a_r²>ȳ}] ≤ ` budget; `min_gF` (Landau, Gribov-free global minimiser) gives `E[min_gF_B/#links] ≤ E[F_B(g)]/#links` for any explicit `g` (§3 Cor. 3.4) but no pointwise tail. Explicit gauge required.

---

## 3. Shift-averaged hierarchical gauge (non-Gaussian, conditional)

### 3.1 Construction
Box `B` (side `2r`, `supp χ_B + 1` ⊂ `Q_0 + {0..2r+2}⁴`), `K := ⌈log_2(2r+3)⌉`. Shift `s ∈ S := {0..2^K−1}⁴`, top block `T_s = Q_0 − s + [0,2^{K+1})⁴ ⊃ B`; dyadic sub-blocks of `T_s`; `c_k(x)` = lowest corner of the level-`k` block containing `x`. Root `o := Q_0 − (2^K−1)(1,1,1,1)`.
`γ_x^s` := monotone path `o → c_{K+1}(x)` (fixed) then `c_{j+1}(x) → c_j(x)` for `j = K..0`, axes `1,2,3,4` in order (`PL@Q:48` form `π_x`); every `γ_x^s` coordinate-monotone.
`P(γ)` = ordered product of link variables, `P(γ) → h(o)P(γ)h(x)^{−1}`. **`m_x := |S|^{−1}Σ_sP(γ_x^s) ∈ ℝ⁴`**, **`g^H(x) := m_x/|m_x|`** (any unit if `m_x = 0`). `U^{g}_b := g(x)U_bg(y)^{−1}` ⇒ `U^{g^H}` covariant up to the global `h(o)`; `‖1−Ad U^{g^H}_b‖` gauge invariant. Depends on the field in `T_s ∪ [o, ·]` (side `≤ 4(2r+3)`); (5.1) holds for every measurable box gauge (I1).
Loops. `e = (x,y)`, `y = x+e_μ`, `k* = k*(s,e)` := least `k` with `c_k(x) = c_k(y)`:
`ℓ_e^s := c_{k*} →(γ)→ x → y →(γ^{−1})→ c_{k*}`, `|ℓ_e^s| = 2(|x − c_{k*}|_1 + 1)`, 2 monotone pieces (`c_{k*} → x → y` increasing, `y → c_{k*}` decreasing).
`λ_y^s := γ_y^s(γ_y^{s_0})^{−1}` (fixed `s_0`), 2 monotone pieces, `|λ| ≤ 2|y−o|_1 ≤ 16·2^K`.

### Lemma 3.1 (deterministic)
`Y_e := |S|^{−1}Σ_s‖1 − W(ℓ_e^s)‖`, `B_η := {|m_x| < 1−η} ∪ {|m_y| < 1−η}`. On `B_η^c`:
**`‖1 − U^{g^H}_e‖ ≤ Y_e/(1−η)`**,  `‖1 − Ad U^{g^H}_e‖ ≤ 2Y_e/(1−η)`;  always `‖1−U^{g^H}_e‖ ≤ 2`.
**`|m_y| ≥ 1 − ½|S|^{−1}Σ_s‖1 − W(λ_y^s)‖²`.**
Proof. `‖1 − m̂_xU_em̂_y^{−1}‖ = ‖m̂_xU_e − m̂_y‖`. Dunkl–Williams (inner product): `‖a/|a| − b/|b|‖ ≤ 2‖a−b‖/(|a|+|b|)` (`a,b` at angle `θ`: `4(|a−b|²) − (2−2cosθ)(|a|+|b|)² = 2(1+cosθ)(|a|−|b|)² ≥ 0`); `a = m_xU_e`, `b = m_y`. `m_xU_e − m_y = |S|^{−1}Σ_s(P(γ_x^s)U_eP(γ_y^s)^{−1} − 1)P(γ_y^s)`, `P(γ_x^s)U_eP(γ_y^s)^{−1}` = `W(ℓ_e^s)` conjugated by `P(o → c_{k*})` (common prefix) ⇒ `‖m_xU_e − m_y‖ ≤ Y_e`. `|m_y| ≥ Re(m_yP(γ_y^{s_0})^{−1}) = |S|^{−1}Σ_sRe W(λ_y^s)`, `Re W = 1 − ‖1−W‖²/2`. `‖1 − Ad V‖ ≤ 2‖1−V‖` (I4). ∎

### Lemma 3.2 (level law)
`s` uniform on `S` ⇒ for `k ≤ K`: `P(k* = k) = 2^{−k}`; `P(k* = K+1) = 2^{−K}`. Given `k* = k ≤ K`: `x_μ − c_{k,μ} = 2^{k−1}−1`, `x_ν − c_{k,ν}` (`ν ≠ μ`) i.i.d. uniform on `{0..2^k−1}`. Given `k* = K+1`: `|x − c_{K+1}|_1 ≤ 2^K − 1 + 3(2^{K+1}−1)`.
Proof. `(x_ν − Q_{0ν} + s_ν) mod 2^k` uniform, independent in `ν` (`2^k | 2^K`); `k* > k` ⇔ level-`k` boundary between `x_μ, x_μ+1` ⇔ `(x_μ − c_μ) mod 2^k = 2^k − 1`, probability `2^{−k}`; `T_s ⊃ B` ⇒ `k* ≤ K+1`. ∎
Same law for every `e` ⇒ every constant below is uniform in `e` and in `r`.

### Input (GI^H[K]) [C]
For every `ℓ ∈ 𝓛_K := {ℓ_e^s, λ_y^s}`: **`E_0exp(λ‖1−W(ℓ)‖²/(τ²V_1(ℓ))) ≤ 2`**.
Gauge-invariant minimal form of the type `(GI[ℓ])` (`PL@Q:106`) for 2-monotone-piece loops of every dyadic size `2^k ≤ 2^{K+1}` (the family of `(G_0^+[2^k])`, `CE@Q:120`).
- Abelianised Gaussian model (`‖1−W‖² = 2−2cos|A| ≤ |A|²`, `A ~ N(0,(V_1/λ)1_3)`): `E e^{|A|²/s²} = (1 − 2V_1/(λs²))^{−3/2} ≤ 2` ⇔ **`τ² = 2/(1−2^{−2/3}) = 5.4067`**.
- From `(G_0)`-type tails with `(σ_G,K_0)` (`PL@Q:112`: `E e^{β|A|²/(4σ_G²V_1)} ≤ 2^{3/2}e^{K_0}`), Jensen with power `4σ_G²/τ²`: **`τ² = 4σ_G²(3/2 + K_0/log 2)`** (`= 6` at `σ_G = 1`, `K_0 = 0`), `β → λ` (`PL@Q:121`), up to the `κ_K` shift and `β^{−p}` remainder of `PL@Q:113` [D]. Under `μ_0`: `σ_G² → qσ̃²` (`G0T@Q:42`).

### Theorem 3.3 (route 1: per-link sub-Gaussian tails, uniform in `r`) [C: (GI^H[K])]
`Σ_e := (|S|^{−1}Σ_sV_1(ℓ_e^s)^{1/2})²`, `V_max := max_{y,s}V_1(λ_y^s) ≤ 2G_3(0)·16·2^K < 64G_3(0)(2r+3)`. For every link `e` of `B`, `s > 0`, `η ∈ (0,1)`:
(a) **`P_0(‖1−U^{g^H}_e‖ > s) ≤ 2exp(−λ(1−η)²s²/(τ²Σ_e)) + 4exp(−2ηλ/(τ²V_max))`**;
(b) **`E_0‖1−U^{g^H}_e‖² ≤ τ²log 2·Σ_e/((1−η)²λ) + 16exp(−2ηλ/(τ²V_max))`** (abelianised Gaussian: `τ²log 2 → 3`);
(c) **`sup_{e,r}Σ_e ≤ 4G_3(0)sup_KS_K² = 9.4806 = 61.19G(0)`**, `S_K := E(|x − c_{k*}|_1 + 1)^{1/2}` (exact law, Lemma 3.2), `sup_KS_K = 3.062384`; with exact `V_1` on levels `k ≤ 4` [N]: **`sup Σ_e ≤ 4.2633 = 27.52G(0)`**.
Proof. (a) Orlicz `ψ_2` norm `‖X‖_{ψ_2} = inf{u: Ee^{X²/u²} ≤ 2}` is a norm ⇒ `‖Y_e‖_{ψ_2} ≤ |S|^{−1}Σ_s‖‖1−W(ℓ_e^s)‖‖_{ψ_2} ≤ τ(Σ_e/λ)^{1/2}` ⇒ `P(Y_e > u) ≤ 2e^{−λu²/(τ²Σ_e)}`; Lemma 3.1 on `B_η^c`. `B_η`: Lemma 3.1, `P(|S|^{−1}Σ_s‖1−W(λ_y^s)‖² > 2η) ≤ e^{−2ηκ}|S|^{−1}Σ_sEe^{κ‖1−W‖²} ≤ 2e^{−2ηκ}`, `κ = λ/(τ²V_max)` (convexity of `exp`; `V_1(λ_y^s) ≤ V_max`, Jensen with power `≤ 1`); two endpoints. `V_max`: Lemma 1.1 of PL, `m = 2`, `|λ| ≤ 2·8·2^K`, `2^K < 2(2r+3)`. (b) Minkowski in `L²`, `E X² ≤ ‖X‖²_{ψ_2}log 2`; `‖1−U‖ ≤ 2` on `B_η`. (c) `V_1(ℓ_e^s) ≤ 2G_3(0)|ℓ_e^s| = 4G_3(0)(|x−c_{k*}|_1+1)` (PL Lemma 1.1, `m = 2`); Lemma 3.2. ∎
Constants (`S.out`, `sig0.out`, `sig4.out`, `sk123.out`, `sk4.out`):

| `K` | 1 | 2 | 3 | 4 | 6 | 10 | 20 | `∞` |
|---|---|---|---|---|---|---|---|---|
| `4G_3(0)S_K²` | 5.998 | 7.137 | 7.860 | 8.344 | 8.912 | 9.337 | 9.476 | 9.4806 |
| `Σ_K` bound, exact `s_k` (`k ≤ 4`) | 4.120 | 3.871 | 3.644 | 3.486 | 3.872 | 4.164 | 4.260 | 4.2633 |

Exact `s_k := E_{s|k}V_1(ℓ)^{1/2}` (all `2^{3k}` loops, `V_1` by `ℤ⁴` heat kernel, check `V_1(1×1) = 0.500000`, `V_1(2×2) = 1.369312`): `0.725042, 1.392172, 2.266685, 3.475861` vs Lemma-1.1 bounds `1.5898, 2.5634, 3.8286, 5.5528`; `max V_1/(G_3(0)|ℓ|) = 0.517, 0.687, 0.810, 0.888` (`k = 1..4`; Lemma 1.1: `2`).
Scale structure: `P(k* = k)V_1(level k)^{1/2} ≍ 2^{−k}·2^{k/2}` ⇒ geometric; Jensen inside the average (`E_s‖·‖²`) would give `Σ_k2^{−k}·2^k ≍ K ≍ log r`; axial (R2): `≍ r`.

### Corollary 3.4 (box functional, uniform in `r`) [C]
`E_0[min_gF_B(g)/#links(B)] ≤ max_eE_0‖1−Ad U^{g^H}_e‖² ≤ 4τ²log 2·Σ/((1−η)²λ) + 64e^{−2ηλ/(τ²V_max)}`;
`τ² = 6`, `η = 0.01`, `Σ = 9.4806`: `4·6·0.6931·9.4806/0.9801 = 160.9` ⇒ **`E_0[min_gF_B/#links] ≤ 160.9/λ = 636.7G_3(0)/λ`** (+ `64e^{−2ηλ/(τ²V_max)}`); abelianised Gaussian, `Σ = 4.2633`: `4·3·4.2633 = 51.2/λ`. Free field, Landau (§1): `3·mean_ev_L ≤ 0.330/λ` (`L ≤ 10`).
Site form (5.1): `E_0a_r(x)² ≤ max_BE_0A_{g_B}(x)² ≤ 32max_eE_0‖1−U^{g^H}_e‖²`.

### 3.5 Route 2: averaged current (leading order) [C, leading order]
Linearisation (abelianised, `|A(λ_y^s)|² ≍ r/λ ≤ β^{−1/2}` small): `U^{g^H}_e ≈ exp(i⟨J̄_e,a⟩·σ)`, **`J̄_e := |S|^{−1}Σ_sj(ℓ_e^s) = Σ_kP(k* = k)J_k`**, `J_k := E_{s|k}j(ℓ_e^s)` (closed). Input: `(G_0^+)` with `s = uJ̄_e` (as `𝒮^{(2)}`, `PL@Q:103`), nonabelian remainders as `PL@Q:114` (c).
Gram `M_{kk'} = ⟨J_k,GJ_{k'}⟩` [N] (`route2.py`, torus `ℤ_N⁴`, zero mode dropped, `∂J_k = 0` exactly; `N = 40, 48` agree to `6·10^{−4}` relative; `r2_4_48.out`):
`M_kk = 0.23721, 0.44692, 0.63636, 0.81897` (`k = 1..4`; increments `0.210, 0.189, 0.183`), `M_{kk'} − M_{kk} ∈ [0.021, 0.022]` (`k < k'`).
`⟨J̄^{(K)},GJ̄^{(K)}⟩ = 0.30040, 0.31493, 0.31835` (`K = 1, 2, 3`; levels `1..K`, top level `K+1` weight `2^{−K}`, uniform law); increments `0.01453, 0.00342` (ratio `0.235`) ⇒ geometric limit `≈ 0.3194`; used `0.3196 = 2.06G(0)` [N, extrapolated].
Rigorous-tail version (`r2t.out`): `‖G^{1/2}J̄^{(K)}‖ ≤ 0.51741 + Σ_{k=5}^K2^{−k}(4G_3(0)(2^{k+1}−1.5))^{1/2} + 2^{−K}(4G_3(0)(2^K + 3(2^{K+1}−1)))^{1/2}` ⇒ **`sup_K⟨J̄,GJ̄⟩ ≤ 1.8797 = 12.13G(0)`** (levels `≤ 4` exact [N], above: PL Lemma 1.1 + Jensen).
Comparison per link, per colour, `λVar`: box Landau `0.1152` (`≤ 0.75G(0)`), hierarchical averaged `0.3196`, R3 input `G(0) = 0.1549`, R2 axial `8G_3(0)(12r+2)` (`SO@Q:94`).

---

## 4. Window (`num_bg.py`; `NF:1-139` verbatim; R3 branch with `P(a_r² > ȳ) ≤ PREF·e^{−λȳ/(192v)}`)

Route 1 in this form: `A² ≤ 4Σ_8‖1−U‖²` (I4), `a_r² ≤ max_BA_{g_B}²` ⇒ `P(a_r² > ȳ) ≤ Σ_{16 B}Σ_{8 b}P(‖1−U_b‖² > ȳ/32) ≤ 256e^{−λ(1−η)²ȳ/(32τ²Σ)}` (Thm 3.3(a)) ⇒ `PREF = 256`, `192v = 32τ²Σ/(1−η)²`, `v = τ²Σ/(6(1−η)²)`; `B_η` term `4e^{−2ηλ/(τ²V_max)}`, `V_max < 64G_3(0)(2R+3)`, `R = 2H+1 ≤ 2√β/log β + 1`: exponent `≥ 5·10^{−5}√β log β` (`η = 0.01`, `τ² = 6`) `≥ 10^{12}` at `log β ≥ 70`: negligible. Route 2 / Landau: `PREF = 768`, `v` = per-link proxy (as R3).
`first` = smallest `log β` (step `0.25`, range `[60,140]`) with `ℓ = 3^j` in the Z-window, (T2), `ℓ ≤ ℓ_{S1}`, `ℓt ≤ (εδω/256)^{1/2}`, `t = 0.999β^{−1/2}` (as `NF@Q:179-195`); `η_1 = η_2 = ¼`.

| route | `PREF` | `v` | `εδ = 0.5, θ = 30` | `εδ = 0.05, θ = 10` | status |
|---|---|---|---|---|---|
| R3 (`SO@Q:95`, reproduced) | 768 | `G(0) = 0.1549` | 69.50, `3^23`, `[0.917,1)` | 83.00, `3^28`, `[0.778,1)` | [C] single-link Lemma G |
| box Landau, free constant | 768 | 0.1162 | 69.50 | 83.00 | [C] single-link G in box Landau gauge |
| hierarchical, route 2, extrapolated | 768 | 0.3196 | 69.50 | 83.00 | [C] `(G_0^+)` on `J̄_e`, leading order, [N] |
| any `v ≤ 0.6` | 768 | 0.6 | 69.50 | 83.00 | (`ℓ_m` binding) |
| `v = 1` | 768 | 1.0 | 72.25 | 83.50 | |
| hierarchical, route 2, Lemma-1.1 tail | 768 | 1.8797 | 72.75, `3^24`, `[0.917,1)` | 86.25, `3^29`, `[0.777,1)` | [C] |
| hierarchical, route 1, exact `V_1` (`k ≤ 4`) | 256 | 4.3498 | 76.00, `3^25`, `[0.917,1)` | 89.50, `3^30`, `[0.776,1)` | [C] `(GI^H)`, [N] `s_k` |
| hierarchical, route 1, analytic constant | 256 | 9.673 | 79.00, `3^26`, `[0.86,1)` | 90.25, `3^30`, `[0.939,1)` | [C] `(GI^H)` only |

(`bg1.out`, `bg2.out`, `bg3.out`.) `log β = 80`, `εδ = 0.5`: `ℓ_P = 3.86·10^{13}` (R3), `7.38·10^{12}` (route 1, `v = 4.35`), `4.94·10^{12}` (`v = 9.67`); `ℓ_m = 1.96·10^{13}` all routes: route 1 binding term `ℓ_P`, `ℓ_{S1} ≍ (β/log β)^{1/2}` unchanged in exponent (no `r` dependence, `r = R`).
Lower window end set by `t_def` ((T2)) in every row except route 1 analytic (`t_S1`/`t_def` `0.86`); `ℓ/β^{1/3}` same order as R3.

---

## 5. Exact status

- Proved: Lemma 1.1, Proposition 1.2 (free field, every `L`), Lemmas 3.1–3.2, Theorem 3.3 and Corollary 3.4 as implications from `(GI^H[K])`; `sup_eΣ_e ≤ 9.4806` analytic.
- [N]: `max_ev_L ≤ 0.1152 < 0.75G(0)` (`L ≤ 10`), `sup_L(L_1^{−1})_{ee} = U_∞ = 0.29061` (`L ≤ 1024`); `s_k` (`k ≤ 4`); route-2 Gram.
- R2 obstruction (`SO@Q:123`) removed at the level of the box gauge: with the same input class (gauge-invariant 2-monotone-piece loop tails, now at all dyadic sizes `2^k ≤ 2^{K+1}`) the link proxy is `O(1/λ)` uniformly in `r` (`v ≤ 9.673`), not `∝ r`; window opens [C] at `log β = 79.00` (`εδ = 0.5, θ = 30`), `90.25` (`εδ = 0.05, θ = 10`).
- Open inputs (unchanged class): `(GI^H[K])` under `μ_0` for loops of length up to `2^{K+4} ≍ 32r ≍ β^{1/2}/log β` (same obstruction list as `(G_0[ℓ])`: `G0T@Q:134-137`, `GD@Q:91-102`); `2A_b ≤ (εδ/8)Vt⁴` without the (M) floor (`SO@Q:124`), not addressed here; `κ_K` shifts and `β^{−p}` remainders omitted as in `SO@Q:90`.
- Route 2 needs `(G_0^+)` on the averaged current `J̄_e` (`≍ r⁴` links) plus nonabelian remainders; not needed for the window (route 1 suffices, `+9.5` in `log β`).

---

## 6. Runs (`guard.sh`: kill at 900 MB RSS / 115 s wall; `python3 -I -B`; one thread; one process at a time)

| command | output | wall | peak RSS |
|---|---|---|---|
| `landau_box.py hodge` / `g0` | `hodge.out`, `g0.out` | 0 s | 55 MB |
| `landau_box.py scan 1,2,3,4,5,6 120` / `8,10 120` | `scanA.out`, `scanB.out` | 3 / 14 s | 58 / 62 MB |
| `landau_box.py ubound 2,8,12,64,128,256,512,1024`; `ulim` | `ub.out`, `ulim.out` | 1 s | 120 MB |
| `hier.py S`; `V1 1,2,3,4`; `sk 1,2,3`; `sk 4`; `sigma …` (2); `r2tail …` | `S.out`, `V1a.out`, `sk123.out`, `sk4.out`, `sig0.out`, `sig4.out`, `r2t.out` | ≤ 23 s | ≤ 60 MB |
| `route2.py 3 24/32/40`, `4 40/48` | `r2_*.out` | ≤ 1 s | ≤ 563 MB |
| `num_bg.py bg …` (3) | `bg1.out`, `bg2.out`, `bg3.out` | ≤ 2 s | 29 MB |

An earlier `ubound` run (4D eigen-sum form) passed `L = 96` arrays: sampled RSS 1.44 GB before the guard kill; replaced by the 1D heat-kernel form above (`ub.out`). Largest array in kept runs: `48⁴` float64 (42 MB).
