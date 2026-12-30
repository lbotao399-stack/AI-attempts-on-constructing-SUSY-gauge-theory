Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head afad6fb. Distinct (non-Anthropic) analytic review requested.

# Lemma Z in mean under μ_0: exact identities, proved first-order part, exact remaining inputs

Keys. `P` = `afad6fb3966db8507b914aa11c158bf9e4666515` (PR #600 head, read-only clone). `CC` = `n1/research/overlap_adjoint_20261205/claude_c14_20261216/`.
`CO` = `CC/coarse_overlap_comparison.md`, `W1` = `CC/w1_vacuum/w1_vacuum.md`, `HM` = `CC/higher_moments/higher_moments.md`, `LMC` = `CC/low_mode_coercivity.md`, `WH` = `CC/weighted_holonomy.md`, `GD` = `CC/gaussian_domination_gauge.md`, `ER` = `CC/errata_review_604.md`, `FD` = `CC/flat_distance/flat_distance.md`, `CG` = `CC/coarse_gate/coarse_gate.md` (all `@P`).
[N] numerical, [H] heuristic, [D] derived here, unmarked = proved here or imported with citation. Files (`c14/Z/`): `zmean.py`, `agg.py`, `dloc.py`, `guard.sh` (copy of `c14/Fa/guard.sh`); outputs `free_N18.out`, `free_N30.out`, `flux{1,2,4}_N30.out`, `area05.out`, `area10.out`, `perim03.out`, `perim06.out`, `smooth10.out`, `agg.out`, `dloc.out`.

## 0. Imported

- (I1) `CO:103-105`: `Z♭ = D̄Q − QD♭`, `D♭ = (1+iK/ℓ)^{-1}`, covariance `Z♭ ↦ ḠZ♭G^{-1}`, `D♭ψ = λ♭ψ ⇒ Z♭ψ = (D̄−λ♭)Qψ`. `CO:77,80`: free `‖Z♭ψ_p‖/σ(D♭)³ ∈ (1−ℓ^{-2})[1/3,5/6]`, `‖Z♭Π_t‖²_HS = z_ℓτ⁶k`, `z_ℓ = 0.149, 0.183, 0.187`.
- (I2) `CO:116-123` Theorem 1; `CO:126-130` form version (1′); `CO:145-162` Proposition 3; `CO:154` loop `Ω^+_μ(y)`, `y'→r(X+μ̂)→r(X)→y→y'`; `CO:167-174` (Z1)–(Z4), Lemma Z; `CO:182-184` chain (3.1); `CO:189-192` (H̄0)–(H̄3); `CO:229` toy `‖Z♭ψ‖ ≈ 0.24F̄`.
- (I3) `W1:62-67` (2.2), (Z_mean), (H̄_mean); `W1:102` (G-meso, "in-mean decorrelation … needed").
- (I4) `HM:65-77` Theorem M (Hölder between `0 ≤ W_k ≤ trF` and translation-averaged counts).
- (I5) `LMC:14` `‖1−Ad U‖ ≤ 2‖1−U‖`; `LMC:101-103` Prop D; `LMC:170` `ℓ_max`.
- (I6) `WH:14` (B4) rectangle tails on `E_RM`: `⟨X_{d,l}1_{X≥a}⟩ ≤ C[e^{−ca} + dlσ]`, `σ = β^{−1−1/440}`, `X ≤ 4β/(dl)`; `WH:33` `Ω_x := P(π_x)P(c_x)^{-1}`; `WH:37-40` swap identity; `WH:46` `Ω_x` = product of `≤ 6(j−1)` lassos; `WH:73` `G_Ω ≤ 44.8ℓ²`; `WH:103-104` (P3) in mean; `WH:114-116` layer cake; `WH:122` `a_σ = (1+1/440)log β/c`; `WH:126-133` Theorem (S-b), `δ_2 ≲ ℓ²u_0²`.
- (I7) `FD:51-54`: `sgn H = π^{-1}∫(H−it)^{-1}dt`, `|H| ≥ 2^{-1/2}`; `FD:58-62`: `‖P^−_μX + P^+_μY‖ ≤ (‖X‖²+‖Y‖²)^{1/2}`.
- (I8) `GD:198-202`: (H̄0) as a supremum fails under `μ_β` (`E#{rough coarse loops} → ∞`); `GD:204-206`: Lemma Z needs `Σ_yω(y)ρ(y)`.
- (I9) `CG:207`: `Ū` carries the straight root-to-root line phase; block-averaged tree transports differ.

Notation. `d = 4`, `ℓ = 3^j`, `τ = ℓt`, `Π = Π_t(D)`, `k = rank Π`, `P = Q*Q`, `ρ̄(X) := tr(QΠQ*)(X,X) ∈ [0,12]`, `Σ_Xρ̄ = k − S_1`. Coarse links `b = (X,μ)`. `u_0² = log β/β`.

---

## 1. Needed form

(3.1) (`CO:183`) in mean, `E_Z := E_0‖Z♭Π_t‖²_HS/((1−δ)η²τ²)`. Absorption: if
**(Z_mean)** `E_0‖Z♭Π_t‖²_HS ≤ λ_ZE_0k(t) + A_Z`, `λ_Z ≤ (ε/4)(1−δ)η²τ²`, `A_Z ≤ (ε/4)(1−δ)η²τ²·Vt⁴`,
then `(1 − 3ε/4)E_0k(t) ≤ E_0rankΠ_{ℓt[(1−δ)^{-1/2}+η]}(D̄) + (3ε/4)Vt⁴ + O(Ve^{−Vσ})`. No upper bound on `k` is used. `W1:66` (`C_Zη²ℓ²t²Vt⁴`) is the case `λ_Z = 0`.

---

## 2. Exact identities (every field)

### 2.1 Flat fields
`Z♭ ≠ 0` for `U ≡ 1`: (I1) `‖Z♭Π_t‖² = z_ℓτ⁶k(1+O(τ²))`. Per mode `O(τ³)`. `z_ℓτ⁶k ≤ λ_Zk` ⟺ `z_ℓτ⁴ ≤ (ε/4)(1−δ)η²`.

### 2.2 Theorem 1_G (coarse unitary freedom)
`G` any unitary on the coarse space. Then Theorem 1 (`CO:117`) holds with `Z♭` replaced by `Z_G := D̄GQ − GQD♭`.
Proof. `CO:118` with `W := GQUM^{-1/2}`: `W*W = M^{-1/2}U*PUM^{-1/2} = 1`; `D̄W = GQD♭UM^{-1/2} + Z_GUM^{-1/2}`, `‖GQD♭UM^{-1/2}z‖ ≤ t♭(1−δ)^{-1/2}‖z‖`; rest of `CO:121-122` verbatim. ∎
`G = e^{iχ}` site-diagonal: `Z_G = G[D(Ū^G)Q − QD♭]`, `Ū^G_μ(X) = e^{−iχ(X)}Ū_μ(X)e^{iχ(X+μ̂)}`; `S_1` unchanged.

### 2.3 Zero modes
`ψ ∈ ker D` ⇒ `Z♭ψ = D̄Qψ`, `D̄` GW-normal ⇒ `Re⟨ψ,Q*Z♭ψ⟩ = ⟨Qψ,Re D̄ Qψ⟩ = ‖D̄Qψ‖² = ‖Z♭ψ‖²`: on `ker D` the form version (1′) and Theorem 1 see the same quantity.

### 2.4 Split
`QP = Q`, `[D♭,Π] = 0`, `D̃ := QD♭Q*`:
`Z♭ = (D̄ − D̃)Q − Q[P,D♭]`, `Z♭Π = (D̄−D̃)QΠ − QD♭(1−P)Π`.

### 2.5 Blocked transport, mismatch
`T(y)` = tree transport root `→ y` (`WH:11` (B1)), `Q(X,y) = ℓ^{-d/2}R(T(y))`, `y' = y + ℓμ̂`, `R` colour representation. `T_μ^ℓ` maps `B(X)` onto `B(X+μ̂)` ⇒
`(QT_μ^ℓQ*)(X,Y) = δ_{Y,X+μ̂}·ℓ^{-d}Σ_{y∈B(X)}R(T(y)U^{(ℓ)}_μ(y)T(y')^{-1}) = δ_{Y,X+μ̂}R(Ū_μ(X))·m^R_μ(X)`,
`g_μ(y) := Ū_μ(X)^{-1}T(y)U^{(ℓ)}_μ(y)T(y')^{-1}` (loop `r'→r→y→y'→r'`, cyclic conjugate of `Ω^+_μ(y)` of `CO:154`), `m^R_μ(X) := ℓ^{-d}Σ_yR(g_μ(y))`.
⇒ `T̄_μ − QT_μ^ℓQ* = T̄_μ·(1 − m^R_μ)(·+μ̂-shifted)`: coarse-site-diagonal, `‖1 − m^R_μ(X)‖ ≤ ℓ^{-d}Σ_y‖1−R(g_μ(y))‖`.
Fundamental `m_μ(X) := ℓ^{-d}Σ_yg_μ(y)` (real combination of unit quaternions), `m ≠ 0`: `Ū^a_μ(X) := Ū_μ(X)m_μ(X)/|m_μ(X)| ∈ SU(2)`.
`|1 − m/|m|| ≤ |1−m| + |1−|m|| ≤ 2|1−m|`; (I5) ⇒
`ε_b := ‖Ad Ū_b − Ad Ū^a_b‖ ≤ 2‖1 − m_b/|m_b|‖ ≤ 4ℓ^{-d}Σ_y‖1−g_b(y)‖`, `ε_b² ≤ 16ℓ^{-d}Σ_y‖1−g_b(y)‖²`.
Exact decomposition: `Z♭ = [D(Ū) − D(Ū^a)]Q + Z♭_a`, `Z♭_a := D(Ū^a)Q − QD♭`.

### 2.6 Lasso decomposition of `g_μ(y)` (fills `CO:168` "not written")
`P(π_y) = Ω_yP(c_y)` (`WH:33`); `y'−r' = y−r` ⇒ `P(π_{y'}) = Ω'_yP(τc_y)` (`τ` = translation by `ℓμ̂`, `Ω'_y` the translate).
`g ≅ Ω_y·P(c_y e_μ^ℓ (τc_y)^{-1} e_μ^{-ℓ})·Ω'^{-1}_y` (≅: cyclic conjugation).
Word `e_1^{y_1}⋯e_d^{y_d}e_μ^ℓe_d^{−y_d}⋯e_1^{−y_1}e_μ^{−ℓ}`: swap `e_μ^ℓ` left past `e_ν^{y_ν}`, `ν = d,…,μ+1`; merge; cancel `ν > μ` backtracks; swap `e_μ^ℓ` right past `e_ν^{−y_ν}`, `ν = μ−1,…,1`; cancel. `d−1` swaps, rectangles `ℓ × y_ν` (`WH:37-40`).
⇒ `‖1−g_μ(y)‖ ≤ Σ_{i≤n_M}c_{R_i}`, `n_M ≤ (d−1) + 12(j−1) ≤ 12j` (`WH:46`), `s_M := Σ_i√A_i ≤ (d−1)√(ℓ(ℓ−1)) + 2G_Ω^{1/2} ≤ (3 + 2·44.8^{1/2})ℓ`,
`G_M := max s_M² ≤ 268.6ℓ²`; Cauchy–Schwarz (`WH:66`): `‖1−g‖² ≤ s_MΣ_ic_{R_i}²/√A_i`.

### 2.7 Proposition L (local Lipschitz bound for the overlap; Combes–Thomas)
Coarse kernels `H = chir(D_W−1)` for links `Ū`, `Ū'`, `|H|, |H'| ≥ 2^{-1/2}`, `ε_b := ‖AdŪ_b − AdŪ'_b‖`, `α_0 := log(1+1/(4d))`, `S := 2coth(α_0/2)^d`. For every `φ`:
`‖(D(Ū) − D(Ū'))φ‖² ≤ 4dS Σ_b ε_b²ρ_b(φ)`, `ρ_b(φ) := Σ_Ye^{−α_0dist(b,Y)}‖φ(Y)‖²`.
Proof.
(a) `f` 1-Lipschitz, `H_α := e^{αf}He^{−αf}`: `H_α − H = Σ_μchir(−P^−_μw_+T_μ − P^+_μw_−T_μ*)`, `|w_±| ≤ e^α−1`; (I7) ⇒ `‖H_α−H‖ ≤ √2d(e^α−1)`.
(b) `‖(H−it)^{-1}‖ ≤ (½+t²)^{-1/2} ≤ √2`; `α = α_0` ⇒ `‖(H−it)^{-1}(H_α−H)‖ ≤ 2d(e^{α_0}−1) = ½` ⇒ `‖(H_α−it)^{-1}‖ ≤ 2(½+t²)^{-1/2}`; `f = dist(·,Y)` ⇒ `‖1_b(H−it)^{-1}1_Y‖ ≤ 2(½+t²)^{-1/2}e^{−α_0dist(b,Y)}`.
(c) `δH := H − H' = Σ_bδH_b`, `δH_b` supported on the two sites of `b`, `‖δH_b‖ = max(‖P^−Δ_b‖,‖P^+Δ_b*‖) ≤ ε_b`; each site in `≤ 2d` links ⇒ `‖δHψ‖² ≤ 2dΣ_b‖δH_b‖²‖1_bψ‖²`.
(d) `ψ = (H'−it)^{-1}φ`: `‖1_bψ‖² ≤ 4(½+t²)^{-1}S_bρ_b(φ)`, `S_b := Σ_Ye^{−α_0dist(b,Y)} ≤ 2Σ_{z∈ℤ^d}e^{−α_0|z|_1} = S`.
(e) `sgnH − sgnH' = −π^{-1}∫(H−it)^{-1}δH(H'−it)^{-1}dt` (I7):
`‖(sgnH−sgnH')φ‖ ≤ π^{-1}∫2(½+t²)^{-1}dt·(2dSΣ_bε_b²ρ_b)^{1/2} = 2√2(2dSΣ_bε_b²ρ_b)^{1/2}`; `δD = ½chir·δsgn`. ∎
`d = 4`: `α_0 = 0.0606`, `S = 2.37·10^6`. Summed over columns of `QΠ`: `ρ̄_b := Σ_Ye^{−α_0dist(b,Y)}ρ̄(Y) ≤ 12S`, `Σ_bρ̄_b ≤ dS(k−S_1)` (`e^{−αdist(b,Y)} ≤ Σ_{x∈b}e^{−αdist(x,Y)}`, `2d` links per site).
**Corollary (first-order part).** `|H(Ū)|, |H(Ū^a)| ≥ 2^{-1/2}` ⇒ `‖[D(Ū)−D(Ū^a)]QΠ_t‖²_HS ≤ 4dSΣ_bε_b²ρ̄_b`.

---

## 3. In mean

### 3.1 Theorem Z1 (first-order part in mean; proved)
`G_c := {|H(Ū)|, |H(Ū^a)| ≥ 2^{-1/2}}`. For every `t`, `ℓ`:
`E_0[‖[D(Ū)−D(Ū^a)]QΠ_t‖²_HS1_{G_c}] ≤ λ_1E_0k(t) + A_1`,
`λ_1 = 64d²S²a_σG_M/β ≤ 2.76·10^5S²ℓ²u_0²/c`, `A_1 ≤ 1.58·10^8jS²CVσ/β + O(jS²Ve^{−Vσ})`.
Proof. `F_y := ‖1−g_b(y)‖²`; (2.6) and `WH:114-116`: `F_y ≤ λ_M + (2G_M/β)Σ_iX_{R_i}1_{X_{R_i}>a}`, `λ_M := aG_M/β`;
(2.5): `ε_b² ≤ 16λ_M + (32G_M/β)ℓ^{-d}Σ_{y,i}X1`;
`Σ_bε_b²ρ̄_b ≤ 16λ_MdS·k + 12S(32G_M/β)T_M`, `T_M := ℓ^{-d}Σ_bΣ_{y∈B(X_b)}Σ_iX_{R_i}1_{X>a}`;
`μ_0` translation invariant (`WH:103`), (I6) per fixed rectangle position: `E_0T_M ≤ ℓ^{-d}·dV·n_M·[C(e^{−ca}+ℓ²σ) + 4βe^{−Vσ}]`; `a = a_σ`, `1+ℓ² ≤ 2ℓ²`, `G_M ≤ 268.6ℓ²`, `n_M ≤ 12j`, `d = 4`. Prop L corollary. ∎
Use in (Z_mean): `λ_1 ≤ (ε/8)(1−δ)η²τ²` ⟺ `t ≥ 1486·S·u_0/(η(cε(1−δ))^{1/2})`. Constant-free structure: `λ_1 ∝ ℓ²u_0²` vs `η²ℓ²t²` ⇒ `t ≳ u_0/(η√ε)` for any locality constant. No window below `u_0`.

Correction (`perimeter_lasso/perimeter_lasso.md` §3): event floor `A_1` of Theorem Z1 in (Z_mean): `(ε/4)(1−δ)η²ℓ²t⁶ ≥ 1.58·10⁸jS²Cσ/β` ⇒ `t ≥ 3.9·10³(jC/(εη²ℓ²))^{1/6}β^{−1/3−1/2640} > u_0` for every `ℓ`; the perimeter lines of §3.2 require floor-free mean tails (`G_0[ℓ]` or (GI) of `perimeter_lasso.md`).

### 3.2 Origin of each factor
- `ℓ²` in `G_M`: area-type tails (I6) applied to `ℓ × y_ν` rectangles; same as `δ_2` of (S-b) (`WH:126`).
- `log β` in `a_σ`: layer cake against the floor `dlσ` of (I6) (no decorrelation used; `ρ̄ ≤ 12` only).
- `S²`: Combes–Thomas with gap `2^{-1/2}` (not optimized).

### 3.3 Decorrelation: exactly what is needed
`κ := E_0Σ_bε_b²ρ̄_b / (E_0⟨ε²⟩·E_0Σ_bρ̄_b)`, `⟨ε²⟩ := (dV̄)^{-1}Σ_bε_b²`.
Exact: translation averaging gives `E_0Σ_bε_b²ρ̄_b = dV̄·E_0[ε_{b_0}²ρ̄_{b_0}]` (one-point correlation, `b_0` any fixed link); no factorization. The Pfaffian weight enters only the law; no identity found that bounds `κ`.
Means (I6) at `a = 0`: `E_0⟨ε²⟩ ≤ 16·s_M·Σ_i C(√A_i/β)(1+A_iσ) ≤ 32CG_M/β ≤ 8.6·10^3Cℓ²/β` (on `E_RM`, `ℓ²σ ≤ 1`).
With `κ` (`Σ_bρ̄_b ≤ dSk`): `λ_1 → 4d²S²κE_0⟨ε²⟩` and (Z_mean) needs `4d²S²κ·E_0⟨ε²⟩ ≤ (ε/8)(1−δ)η²ℓ²t²`:
- area-type `E_0⟨ε²⟩ = a_Mℓ²/β`: `t² ≥ 32d²S²κa_M/(ε(1−δ)η²β)`; inside `(0,β^{-1/2}]` iff `32d²S²κa_M < ε(1−δ)η²`: **κ ≤ 1 does not suffice**; the requirement is a small constant `κa_M`, not decorrelation.
- perimeter-type `E_0⟨ε²⟩ = a_Pℓ/β` [H] (`CO:199`, `CG:207` mismatch rms `∝ √ℓ`): `t ≥ (32d²S²κa_P/(ε(1−δ)η²ℓβ))^{1/2}`; window below `β^{-1/2}` iff `ℓ > 32d²S²κa_P/(ε(1−δ)η²)`.
- perimeter-type tails without decorrelation (layer cake): `κ` replaced by `≍ log β`: `t ≳ u_0/(η(εℓ)^{1/2})`; below `u_0` iff `ℓ ≫ 1/(εη²)`, below `β^{-1/2}` iff `ℓ ≫ log β/(εη²)`, compatible with `ℓ ≤ ℓ_max ≍ (β/log β)^{1/4}` (I5).
Hölder substitute [D] (Theorem-M type, (I4)): `0 ≤ g := ρ̄_b ≤ g_max = 12S`, `f := ε_b²1_{ε_b²≤A}`:
`E_0Σ_bfg ≤ (g_maxE_0Σ_bf^s)^{1/s}(E_0Σ_bg)^{1−1/s} ≤ θ(1−s^{-1})E_0Σ_bg + s^{-1}θ^{1−s}g_maxE_0Σ_bf^s`;
tails (I6) with union over `n_b = ℓ^dn_M` rectangles: `E_0f^s ≤ n_bs!(16G_M/(cβ))^s + (floor ∝ σ)`; optimal `s ≍ log(n_bg_max/(εη²τ⁶))`:
`λ ≍ (16G_M/(cβ))·log(n_bg_max/(εη²τ⁶))`: `log β` → `log(12jℓ^dS/(εη²τ⁶))`; gain only for `ℓ^d ≪ β^{O(1)}`. Moments `s > 2+1/440` of the unbounded part are not controlled by (I6) (floor `dlσ` at every threshold).

### 3.4 Residual and Proposition 3
- `Z♭_a` (2.5): no deterministic local bound proved. Proposition 3 applied to `Z♭` gives none below `u_0` in mean: its (Z3) term `(ℓ/2)²TrΠW²Π` with layer cake (`LMC:101-103`, `a_* ≍ 60u_0/√c`) requires `t ≳ 30u_0/(η√(cε))` for every `ℓ`; its (Z1) term needs `Λ_2 ≲ t⁴k`, not available even in mean (`Λ_2 ≤ 4d·TrΠ(−Δ)Π` is first order: `ℓ⁴Λ_2 ≍ ℓ²τ²k ≫ η²τ²k`).
- (2.4) does not help: `‖QD♭(1−P)Π‖² ≤ S_1 ≍ τ²k`.

### 3.5 Sharpest proved statement
**Lemma Z (in mean), proved part.** On `G_c`, `Z♭Π_t = [D(Ū)−D(Ū^a)]QΠ_t + Z♭_aΠ_t` and the first term obeys Theorem Z1 for all `t`, `ℓ ≤ 2H+1`. Useful in (Z_mean) only for `t ≥ 1486·S·u_0/(η(cε(1−δ))^{1/2})` (above `u_0`; outside `(0,β^{-1/2}]`). Full (Z_mean): not proved for any `t`.
**Exact remaining inputs** (each necessary on this route):
(R1) deterministic local bound for the residual: `‖Z♭_aΠ_t‖²_HS ≤ C_0τ⁴k + C_aΣ_bω^a_bρ̄_b`, `ω^a_b` built from coarse-scale holonomies only (no fine plaquette chord without a factor `‖(1−P)Π‖`).
(R2) coarse gap in excision form: `G_c` fails with probability `→ 1` (I8); Prop L must be localized away from rough coarse loops (same input as (H̄0), `CO:189`).
(R3) perimeter-type mean or tail for `‖1−g_b(y)‖²` (`∝ ℓ/β`, not `ℓ²/β`); with area-type inputs no choice of `κ`, `s`, `G` gives `t < β^{-1/2}`.
(R4) only with (R3): either `κ = O(1)` or perimeter tails + layer cake/Hölder (log loss absorbed by `ℓ ≫ log β/(εη²)`); decorrelation is not the binding input.

---

## 4. Toy (2D U(1), `N = 30`, `ℓ = 3, 5`, overlap `ρ = 1`, antiperiodic time; `zmean.py`)

Fields: `flux` (uniform, `n` units, `F = 2πn/N²`), `area` (iid plaquette angles `σ`), `perim` (iid link angles `σ`), `smooth` (`toy2d_cii` model, `ξ = 4`, coarse flux rms `0.1` at `ℓ = 3`); random gauge transformation; `free` reference. `zz = ‖Z♭Π‖²`, `za = ‖Z♭_aΠ‖²`, `zG = ‖Z_GΠ‖²` (`χ` = least-squares fit `∇χ ≈ δĀ := arg(Ū^a/Ū)`), `z1 = ‖[D(Ū)−D(Ū^a)]QΠ‖²`, `Om := Σ_Xω̄(X)ρ̄(X)`, `ω̄(X) := ⅛Σ_μ(δĀ_μ(X)² + δĀ_μ(X−μ̂)²)`, `κ` as §3.3 with `ω̄`. Ensembles: 8–10 samples (`agg.out`).

### 4.1 Uniform flux: first-order coefficient
2D, uniform `F̄ = ℓ²F`, tree of `toy2d_cii` [D]: `Φ^+_μ(y)` = flux of an `ℓ × a_ν` rectangle, `⟨a_ν⟩ = (ℓ−1)/2` ⇒ `δĀ_μ = ±(1−ℓ^{-1})F̄/2`; `D(p) = iγ·p/2 + O(p²)` ⇒ `Z^{(1)} = (i/2)Σ_μγ_μδĀ_μQ`, `{γ_0,γ_1} = 0` ⇒ `‖Z^{(1)}ψ‖² = (1−ℓ^{-1})²F̄²‖Qψ‖²/8`; `Z^{(1)}` anti-Hermitian. `ℓ = 3`: `(√2/4)(2/3) = 0.2357` (`CO:229`: `0.24`).

| `n` | `ℓ` | `δĀ` rms (pred.) | `z1/Om` | `za/zz` (`τ ≤ 0.3`) | `zG/zz` |
|---|---|---|---|---|---|
| 1 | 3 | 0.0209 (0.0209) | 0.997–0.999 | 0.04–0.12 | 1.000 |
| 1 | 5 | 0.0698 (0.0698) | 0.990–0.996 | 0.03–0.08 | 1.000 |
| 2 | 3 | 0.0419 (0.0419) | 0.995–0.998 | 0.03–0.07 | 1.000 |
| 4 | 5 | 0.2793 (0.2793) | 0.928 | 0.047 | 1.000 |

### 4.2 Rough fields (`τ ≤ 0.3` unless stated)

| ensemble | `ℓ` | fine rms | `δĀ` rms | fine²/`δĀ`² | `zz/(k·δĀ²)` | `za/(k·δĀ²)` | `z1/Om` | `za/zz` | `zG/zz` | `κ_ens` |
|---|---|---|---|---|---|---|---|---|---|---|
| area .05 | 3 | .049 | .058 | 0.74 | 0.26–0.32 | .041–.068 | 0.48 | 0.16–0.17 | 0.31 | 1.00–1.01 |
| area .05 | 5 | .049 | .100 | 0.25 | 0.28–0.30 | .035–.053 | 0.51 | 0.15 | 0.27 | 0.97–1.00 |
| area .1 | 3 | .098 | .113 | 0.78 | 0.25–0.34 | .037–.064 | 0.49 | 0.15–0.16 | 0.31–0.33 | 1.00–1.02 |
| area .1 | 5 | .098 | .200 | 0.21 | 0.21–0.33 | .035–.060 | 0.46 | 0.17 | 0.33 | 1.00 |
| perim .03 | 3 | .061 | .046 | 2.00 | 0.25–0.28 | .020–.026 | 0.50 | 0.08 | 0.25 | 1.00 |
| perim .06 | 3 | .121 | .091 | 1.62 | 0.24–0.31 | .019–.028 | 0.50 | 0.09 | 0.25 | 1.00 |
| perim .06 | 5 | .121 | .127 | 0.70 | 0.22–0.32 | .013–.030 | 0.50 | 0.07 | 0.25 | 1.00 |
| smooth .1 | 3 | .012 | .034 | 0.12 | 0.49–0.56 | .055–.145 | 0.84–0.85 | 0.13–0.18 | 0.50–0.55 | 1.02–1.04 |
| smooth .1 | 5 | .012 | .104 | 0.01 | 0.37–0.49 | .058–.103 | 0.65–0.71 | 0.15–0.19 | 0.43–0.50 | 1.06–1.10 |

[N] readings:
- `zz/(k·δĀ²) ∈ [0.21, 0.56]` while fine²/`δĀ`² ranges over `[0.01, 2.0]`: `‖Z♭Π‖²` is controlled by the coarse mismatch `δĀ`, not by fine plaquettes ((Z3) of `CO:169` is a bound artefact in the toy).
- `z1 ≤ Om` in every row (`z1/Om ∈ [0.46, 1.0]`; `0.5` = uncorrelated adjacent links, `1` = uniform).
- `za/zz ≤ 0.19` (`τ ≤ 0.3`): `≥ 81%` of `‖Z♭Π‖²` is the line-vs-averaged-transport mismatch (I9); residual `za/(k·δĀ²) ≤ 0.145`, also coarse-controlled.
- Local form (`dloc.out`): `zz ≤ C_0τ⁶k + 1.07·Om` in all rows, `C_0 = sup_free zz/(kτ⁶) = 0.0616`.
- Theorem 1_G: `zG/zz ∈ [0.25, 0.55]` (rough), `1.00` (uniform: constant `δĀ` has no gradient part on the torus).
- `κ_ens ∈ [0.97, 1.10]` (quenched; `k ≤ 16`, delocalized low modes).
- Form version: `Tr(Re ΠQ*Z♭Π)_+ / zz ∈ [1.0, 13]`; `= 1` for `k` = zero modes (§2.3): no gain from (1′).

### 4.3 Runs (`guard.sh`: `python3 -I -B`, one thread, kill at 900 MB RSS / 115 s; one process at a time)

| command (`zmean.py …`) | output | wall | peak RSS |
|---|---|---|---|
| `18 3 1 free 0 1` | `free_N18.out` | 0.5 s | 96 MB |
| `30 3,5 1 free 0 1` | `free_N30.out` | 5.9 s | 383 MB |
| `30 3,5 1 flux {1,2,4} 1` | `flux{1,2,4}_N30.out` | 6.1 s (CPU) each | ≤ 388 MB |
| `30 3,5 2 area 0.05 8` | `area05.out` | 51.6 s | 443 MB |
| `30 3,5 3 area 0.1 10` | `area10.out` | 63.7 s | 437 MB |
| `30 3,5 4 perim 0.03 10` | `perim03.out` | 64.9 s | 455 MB |
| `30 3,5 5 perim 0.06 10` | `perim06.out` | 66.1 s | 444 MB |
| `30 3,5 6 smooth 0.1 10` | `smooth10.out` | 65.6 s | 451 MB |
`flux4`: wall 150 s, CPU 6.1 s (host stall during a connection reset; guard counter not reached). Largest array `1800×1800` complex (52 MB). `agg.py`, `dloc.py`: aggregation only.
