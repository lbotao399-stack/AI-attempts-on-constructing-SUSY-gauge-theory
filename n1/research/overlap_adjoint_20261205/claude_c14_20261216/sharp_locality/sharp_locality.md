Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 67c9d09. Distinct (non-Anthropic) analytic review requested.

# Sharp locality constant for Proposition L: S = 2.37·10⁶ → S' = 1/2 (resolvent-sandwich form)

Keys. `P` = `67c9d09` (PR #600 head, read-only clone, branch `work/305-claude-c14-regime-finetags`). `CC` = `n1/research/overlap_adjoint_20261205/claude_c14_20261216/`.
`LZ` = `CC/lemma_Z_mean/lemma_Z_mean.md`, `PL` = `CC/perimeter_lasso/perimeter_lasso.md`, `PLn` = `CC/perimeter_lasso/numbers.py`, `BL` = `CC/bernstein_locality/bernstein_locality.md`, `FD` = `CC/flat_distance/flat_distance.md`, `PZ` = `CC/peierls_zeta1/peierls_zeta1.md` (all `@P`).
[N] numerical, [D] derived here; unmarked = proved here or imported. Files `c14/S/`: `sharp.py`, `numbers_S.py`, `runs.list`, `guard.sh` (copy of `c14/R3/guard.sh`); outputs `*.out`, `*.err`.

## 0. Imported

- (K1) `LZ@P:68-76` Prop L: `H = chir(D_W−1)`, `|H|,|H'| ≥ 2^{-1/2}`, `ε_b = ‖AdŪ_b − AdŪ'_b‖`, `α_0 = log(1+1/(4d))`, `S = 2coth(α_0/2)^d`, `‖δDφ‖² ≤ 4dSΣ_bε_b²ρ_b(φ)`; steps (a)–(e).
- (K2) `LZ@P:77-78`: `ρ̄_b ≤ 12S`, `Σ_bρ̄_b ≤ dS(k−S_1)`, Corollary `‖[D(Ū)−D(Ū^a)]QΠ_t‖²_HS ≤ 4dSΣ_bε_b²ρ̄_b`; `LZ@P:21` `ρ̄(X) = tr(QΠQ*)(X,X) ∈ [0,12]`, `Σ_Xρ̄ = k−S_1`.
- (K3) `LZ@P:84-92` Theorem Z1 (`λ_1 = 64d²S²a_σG_M/β`, `A_1 ≤ 1.58·10⁸jS²CVσ/β`); `LZ@P:99` (`S²`: Combes–Thomas, not optimized); `LZ@P:102-107` (§3.3, `κ`).
- (K4) `PL@P:127-159` (§3.1–3.3: `λ_1^{(1)} = 4d²S²·16(1+θ)8σ_G²af_1ℓ/β`, `λ_1^{(2)}`, remainders, `t_λ`, `t_A`, `A_1^{(1)}`, `ℓ_1`, `ℓ_2`, `ℓ_3`, smallest `β`); `PL@P:159` (`S²` binding); `PLn@P` (arithmetic; `f_1 = 1.4293`, `f_2 = 0.3709` hier, `v_max = 2.41`, `C_T = 2^{3/2}/e`).
- (K5) `FD@P:51-62`: `sgnH = π^{-1}∫(H−it)^{-1}dt`; `‖P^−_μX + P^+_μY‖ ≤ (‖X‖²+‖Y‖²)^{1/2}`; `‖H−H^♯‖ ≤ 4√2ε_∞`.
- (K6) `BL@P:49-53` (1.4): `b := d(e^α−1)` (per-direction bound `‖e^{αφ}T_μe^{−αφ}−T_μ‖ ≤ e^α−1`), `W_σ = π^{-1}∫‖P_eG_t^*E_σ‖_2²dt`, `Σ_σW_σ = tr(P_e|H_0|^{-1})` (resolvent-sandwich trace identity, same mechanism as §2.2 below). `PZ@P:65`: `b = g/2` ⇒ `α = 0.084698`.

Notation. `μ := min|spec H|`, `μ' := min|spec H'|` (admissible: `μ, μ' ≥ 2^{-1/2}`). `R_t := (H−it)^{-1}`, `R'_t := (H'−it)^{-1}`. `P := QΠQ*` (`0 ≤ P ≤ 1`, `trP = k−S_1`). `1_b` = projection on the two sites of `b` (rank `2·12 = 24`). `E := Σ_bε_b²1_b` (site-diagonal, `E(y) = Σ_{b∋y}ε_b²`).

---

## 1. Source of each factor in S (Prop L, K1)

(a) `‖H_α − H‖ ≤ √2d(e^α−1)` (K5 per direction, `|w_±| ≤ e^α−1`, `d` directions).
(b) `‖R_t‖ ≤ (½+t²)^{-1/2} ≤ √2` ⇒ Neumann margin `‖R_t(H_α−H)‖ ≤ 2d(e^α−1) := ½` ⇒ `e^{α_0} = 1+1/(4d)`, `α_0 = log(17/16) = 0.060625`; `‖1_bR_t1_Y‖ ≤ 2(½+t²)^{-1/2}e^{−α_0dist(b,Y)}`.
(c) `‖δHψ‖² ≤ 2dΣ_bε_b²‖1_bψ‖²` (`2d` links per site).
(d) `S_b = Σ_Ye^{−α_0dist(b,Y)} ≤ 2Σ_{z∈ℤ^d}e^{−α_0|z|_1} = 2(Σ_{n∈ℤ}e^{−α_0|n|})^d = 2coth(α_0/2)^d`; `coth(0.030312) = 33.00` ⇒ `S = 2·33.00⁴ = 2.372·10⁶`.
(e) `π^{-1}∫2(½+t²)^{-1}dt = 2√2`.
In Theorem Z1 / `PL` §3 the constant enters twice: once in Prop L (`4dS`), once in `Σ_bρ̄_b ≤ dS(k−S_1)` resp. `ρ̄_b ≤ 12S` ⇒ `4d²S²`, `48dS²`. Factor `S² = 5.63·10¹²` = `(2coth(α_0/2)^4)²`: Combes–Thomas rate `α_0 ≍ μ/(4d)` raised to the power `−2d = −8`.

---

## 2. Sharpening

### 2.1 Decay rate (any locality-sum route)
Per-direction unitarity (K6): `(P^−_μAT_μ + P^+_μBT_μ^*)^*(…) = P^−_μT_μ^*|A|²T_μ + P^+_μT_μ|B|²T_μ^*` (`P^−P^+ = 0`) ⇒ `‖H_α−H‖ ≤ d(e^α−1)`; margin ½: `e^{α_1} = 1 + 1/(2√2d)`.
Hernández–Jansen–Lüscher (Chebyshev expansion of `(H²)^{-1/2}` on `[u,v]`): `D_W − 1 = (d−1) − Σ_μV_μ`, `V_μ := P^−_μT_μ + P^+_μT_μ^*`, `V_μ^*V_μ = P^−_μT_μ^*T_μ + P^+_μT_μT_μ^* = 1` ⇒ `‖H‖ ≤ 2d−1 = 7` (attained free at `p = (π,π,π,π)`); `u = μ² = ½`, `v = 49`.
`x^{-1/2}` analytic inside the Bernstein ellipse of `[u,v]` with parameter `ρ = (1+√(u/v))/(1−√(u/v))`; degree-`n` polynomial in `H²` has range `2n` ⇒ `‖(H²)^{-1/2}(x,y)‖ ≤ C_θ'e^{−θ'|x−y|}`, every `θ' < θ := ½log ρ`.
`√(u/v) = 1/(7√2) = 0.101015`, `ρ = (7√2+1)/(7√2−1) = 1.224732`, **`θ = 0.101361`**.

| rate | `α` | `2coth(α/2)^4` | square |
|---|---|---|---|
| `α_0` (K1) | 0.06062 | 2.372·10⁶ | 5.63·10¹² |
| `α_1 = log(1+1/(2√2d))` (= `PZ@P:65`) | 0.08470 | 6.23·10⁵ | 3.89·10¹¹ |
| HJL `θ` | 0.10136 | 3.04·10⁵ | 9.25·10¹⁰ |
| CT supremum `log(1+μ/d)` | 0.16278 | 4.60·10⁴ | 2.11·10⁹ |

⇒ every route through `Σ_Ye^{−αdist(b,Y)}` with a gap-only rate `α ≤ log(1+μ/d)` keeps `S² ≥ 2·10⁹`. The sum must be removed, not the rate improved.

### 2.2 Proposition L' (resolvent sandwich; proved)
`H`, `H'` Hermitian, `|H| ≥ μ`, `|H'| ≥ μ'`, `δH := H − H'` the Wilson-hopping difference of `Ū`, `Ū'`. For every `φ`:
**`‖(D(Ū)−D(Ū'))φ‖² ≤ (d/(4πμ))Σ_bε_b²⟨φ,N_bφ⟩`,   `N_b := ∫_ℝR'^*_t1_bR'_tdt`.**   (2.1)
For every `0 ≤ P ≤ 1`, `ρ̂_b := tr(1_b𝒩)`, `𝒩 := ∫_ℝR'_tPR'^*_tdt`:
**`‖(D(Ū)−D(Ū'))P^{1/2}‖²_HS ≤ (d/(4πμ))Σ_bε_b²ρ̂_b`,   `0 ≤ ρ̂_b ≤ 24π/μ'`,   `Σ_bρ̂_b = 2dπ·tr(P|H'|^{-1}) ≤ 2dπ·trP/μ'`.**   (2.2)
Proof.
(i) `δsgn := sgnH − sgnH' = −π^{-1}∫R_tδHR'_tdt` (K5; absolutely convergent, `‖R_t‖‖R'_t‖ ≤ (μ²+t²)^{-1/2}(μ'²+t²)^{-1/2}`).
(ii) `‖δsgnφ‖ ≤ π^{-1}∫‖R_t‖‖δHR'_tφ‖dt ≤ π^{-1}(∫(μ²+t²)^{-1}dt)^{1/2}(∫‖δHR'_tφ‖²dt)^{1/2}`, `∫(μ²+t²)^{-1}dt = π/μ` ⇒ `‖δsgnφ‖² ≤ (πμ)^{-1}∫‖δHR'_tφ‖²dt`.
(iii) `δH = chirΣ_μδH_μ`, `δH_μ = −P^−_μX_μ − P^+_μX_μ^*`, `(X_μψ)(x) = Δ_{(x,μ)}ψ(x+μ̂)`, `Δ_b := AdŪ_b − AdŪ'_b` (⊗ spin 1), `‖Δ_b‖ = ε_b`. `P^−_μP^+_μ = 0` ⇒ `‖δH_μψ‖² ≤ ‖X_μψ‖² + ‖X_μ^*ψ‖² = Σ_{b∥μ}(‖Δ_bψ(x_b+μ̂)‖² + ‖Δ_b^*ψ(x_b)‖²) ≤ Σ_{b∥μ}ε_b²‖1_bψ‖²`; Cauchy–Schwarz over `μ`:
`‖δHψ‖² ≤ dΣ_μ‖δH_μψ‖² ≤ dΣ_bε_b²‖1_bψ‖² = d⟨ψ,Eψ⟩`   (`2d` of K1(c) → `d`).
(iv) (ii)+(iii): `‖δsgnφ‖² ≤ (d/(πμ))Σ_bε_b²∫‖1_bR'_tφ‖²dt = (d/(πμ))Σ_bε_b²⟨φ,N_bφ⟩`; `δD = ½chir·δsgn` (`LZ@P:76`) ⇒ (2.1).
(v) `P = Σ_iv_iv_i^*`: Σ_i of (2.1) at `φ = v_i`: `Σ_i⟨v_i,N_bv_i⟩ = tr(N_bP) = tr(1_b𝒩)` ⇒ first part of (2.2).
(vi) `P ≤ 1` ⇒ `R'_tPR'^*_t ≤ R'_tR'^*_t = (H'²+t²)^{-1}` ⇒ `𝒩 ≤ ∫(H'²+t²)^{-1}dt = π|H'|^{-1} ≤ (π/μ')1` ⇒ `ρ̂_b ≤ (π/μ')rank1_b = 24π/μ'`.
(vii) `Σ_b1_b = 2d·1` ⇒ `Σ_bρ̂_b = 2d·tr𝒩 = 2d·tr(P∫R'^*_tR'_tdt) = 2dπ·tr(P|H'|^{-1}) ≤ 2dπtrP/μ'`. ∎
Eigenbasis of `H'` (`H'e_i = λ_ie_i`): `∫dt/((λ_i−it)(λ_j+it)) = 2π/(|λ_i|+|λ_j|)` if `λ_iλ_j > 0`, `= 0` if `λ_iλ_j < 0` (both poles in one half-plane) ⇒ `𝒩_{ij} = P_{ij}·2π/(|λ_i|+|λ_j|)·1[λ_iλ_j>0]` (used in `sharp.py`).

### 2.3 Drop-in form; S'
`S' := (8μμ')^{-1/2}`, `ρ'_b := ρ̂_b/(16πμS')`. Then (2.2) reads
**`‖[D(Ū)−D(Ū')]QΠ_t‖²_HS ≤ 4dS'Σ_bε_b²ρ'_b`,   `ρ'_b ≤ 12S'`,   `Σ_bρ'_b ≤ dS'(k−S_1)`**:
`4dS'ρ'_b = (d/(4πμ))ρ̂_b` ✓; `ρ'_b ≤ 24π/(16πμμ'S') = 3/(2μμ'S') = 12S'` ⟺ `S'² = 1/(8μμ')` ✓; `Σρ'_b ≤ 2dπ(k−S_1)/(16πμμ'S') = dS'(k−S_1)` ⟺ same ✓.
Admissible (`μ = μ' = 2^{-1/2}`): **`S' = 1/2`**, `S'² = 1/4`; `S²/S'² = 4S² = 2.25·10¹³`.
Downstream coefficients (identical form to K2, K3): uniform `4d²S'² = d²/(2μμ') = 16` (old `4d²S² = 3.60·10¹⁴`), tail `48dS'² = 6d/(μμ') = 48` (old `48dS² = 1.08·10¹⁵`).
Theorem Z1 (K3) and `PL` §3 (K4) hold verbatim with `S → S' = 1/2`, `ρ̄_b → ρ'_b` (only `ρ̄_b ≤ 12S`, `Σ_bρ̄_b ≤ dS(k−S_1)` and nonnegativity are used, `LZ@P:90-91`); `κ` of `LZ@P:102` is redefined with `ρ'_b`.
Sharpness of the steps: (ii) is attained at first order (`dsgn[X]_{ij} = 2X_{ij}/(|λ_i|+|λ_j|)·1[λ_iλ_j<0]`, `‖dsgn[X]‖ ≤ ‖X‖/μ`, equality for `X` coupling `±μ`); uniform case of (2.2): `d²ε_∞²trP/(2μμ') = (√2dε_∞)²trP/(4μμ')`, equal to the global bound `FD@P:61-62` (`‖δD‖² ≤ ‖δH‖²/(4μμ')`, `‖δH‖ ≤ √2dε_∞`): localization costs nothing.

### 2.4 Numerics [N] (`sharp.py`; dense, periodic, `ρ = 1`, 4-spinors, `ε_b` exact)
Columns: `C_op := ‖δD‖²/ε_∞²`; `C_PL := sup_φ‖δDφ‖²/Σ_bε_b²ρ_b(φ)` at `α_0` (= `‖δD W^{-1/2}‖²`, `W` diagonal; proved `≤ 4dS = 3.80·10⁷` (4D)); `r_op := sup_φ` of LHS/RHS of (2.1) with actual `μ` (generalized eigenvalue, regularization `η‖M‖`, `η = 10^{-6,-9,-12}` identical to 3–4 digits; proved `≤ 1`); `r_HS` := LHS/RHS of (2.2), actual `μ`, `P` = 12 lowest modes of `D(Ū')^*D(Ū')` (4 for `u1`); `c_u := ‖δDP‖²_HS/(ε_∞²k)` (proved `≤ d²/(2μμ')`, = 16 admissible 4D); `c_t := ‖δD‖²_HS/Σ_bε_b²` (`P = 1`; proved `≤ 6d/(μμ')`, = 48 admissible 4D). adj = SU(2) adjoint (`n = 12L^d`); u1 = charge-1 sector for `U(1) ⊂ SU(2)` links (`n = 4L^d`). bg `rand s`: `U = exp(is g·σ/2)`, `g ~ N(0,1)³`. pert: `link φ` (one link, rotation `φ`), `all p` / `cube p` (every link / links of a `2^d` cube, extra `exp(ip g·σ/2)`).

| run | `d`,`L`,rep | bg, pert | `μ`, `μ'` | `C_op` | `C_PL` | `r_op` | `r_HS` | `c_u` | `c_t` |
|---|---|---|---|---|---|---|---|---|---|
| A | 4,3,adj | free, link .5 | 1.000, .971 | .0095 | .0097 | .049 | .014 | .0003 | .126 |
| t1 | 4,3,adj | rand .2, link .5 | .719, .718 | .0094 | .0096 | .036 | .0088 | .0004 | .128 |
| B | 4,3,adj | rand .2, link 1 | .717, .714 | .0096 | .0098 | .036 | .0093 | .0004 | .128 |
| C | 4,3,adj | free, all .1 | 1.000, .878 | .064 | .0010 | .068 | .014 | .025 | .127 |
| C' | 4,3,adj | rand .2, all .1 | .708, .670* | .081 | .0012 | .048 | .0086 | .030 | .127 |
| C'' | 4,3,adj | rand .2, all .3 | .722, .378* | .063 | .0012 | .051 | .0061 | .024 | .132 |
| D | 4,3,adj | rand .2, cube .3 | .703*, .642* | .040 | .0037 | .075 | .011 | .0054 | .137 |
| D' | 4,3,adj | rand .4, link .5 | .348*, .348* | .0097 | .0099 | .018 | .0033 | .0005 | .134 |
| E | 4,4,u1 | free, link .5 | 1.000, .986 | .0091 | .0093 | .048 | .020 | .0001 | .058 |
| E' | 4,4,u1 | rand .3, link .5 | .734, .734 | .0091 | .0093 | .036 | .012 | .0002 | .059 |
| E'' | 4,4,u1 | rand .3, all .1 | .739, .713 | .040 | .0004 | .069 | .012 | .017 | .059 |
| E''' | 4,4,u1 | rand .3, all .3 | .742, .578* | .033 | .0006 | .071 | .012 | .014 | .062 |
| F | 3,4,adj | rand .2, link .5 | .719, .715 | .023 | .023 | .075 | .022 | .0008 | .244 |
| F' | 3,5,adj | rand .2, link .5 | .750, .748 | .022 | .023 | .079 | .021 | .0004 | .237 |
| F'' | 3,5,adj | rand .2, all .2 | .700*, .567* | .064 | .0013 | .088 | .018 | .026 | .247 |
| G | 2,6,adj | rand .2, link .5 | .698*, .693* | .069 | .071 | .20 | .058 | .0026 | .610 |
| G' | 2,10,adj | rand .2, link .5 | .691*, .691* | .069 | .071 | .18 | .056 | .0009 | .606 |
| G'' | 2,10,adj | rand .2, all .2 | .664*, .463* | .13 | .0044 | .19 | .053 | .046 | .636 |

`*` = below `2^{-1/2}` (not admissible; (2.1)–(2.2) still hold with the actual `μ`, `μ'`, which `r_op`, `r_HS` use).
Readings:
- `C_PL(α_0) ≤ 0.010` (4D) against the proved `4dS = 3.8·10⁷`: the Prop L form with Combes–Thomas weight is loose by `≥ 3·10⁹` already before the second `S` from `Σ_bρ_b`; `C_PL` single link `= C_op` to 2%, independent of `L` (`3 → 5` in 3D, `6 → 10` in 2D): the true kernel is local on scale `≤ 1`.
- (2.1), (2.2): `r_op ≤ 0.079`, `r_HS ≤ 0.022` (4D, 3D); `≤ 0.20` (2D). Proved bound loose by `≍ 10–100`, not `10¹³`.
- Effective constants (admissible 4D): `c_u ≤ 0.030` vs 16, `c_t ≤ 0.13` vs 48 ⇒ numerically `S'²_eff ≲ 10^{-3}`; `tr(P|H'|^{-1})/k ∈ [1.00, 1.27]` for low modes (bound `1/μ' ≤ √2`).
- Single link: `C_op ≈ 0.0095` (4D) vs proved `ε²/(4μμ')` per link: `δD` first order only couples opposite-sign `H'`-eigenpairs with weight `2/(|λ_i|+|λ_j|)`, typical `|λ| ≍ 3` (`‖H‖ ≈ 5.3–7`).

---

## 3. Sharpest proved S' and the window (`numbers_S.py`)

**Proved: `S' = (8μμ')^{-1/2} = 1/2` on `G_c`** (Prop L' (2.2), drop-in §2.3). Old `S = 2.372·10⁶`.
Recomputed (K4 formulas, `S → S'`):
- `t_λ^{(1)} = 256S'σ_G((1+θ)af_1)^{1/2}/(η(ε(1−δ)ℓβ)^{1/2})`: `256S' = 128` (old `6.07·10⁸`); `t_λ^{(2)}`: `128S' = 64`; `LZ@P:92` threshold `1486S → 743`.
- `ℓ_1 = 65536S'²f_1(1+θ)σ_G²a/(ε(1−δ)η²) = 2.34·10⁴(1+θ)σ_G²a/(ε(1−δ)η²)` (old `5.27·10¹⁷`).
- `ℓ_2 = 16384S'²f_2(1+θ)σ_G²a/(m_0²ε(1−δ)η²) = 1.52·10³(…)` (hier `f_2 = 0.3709`; canon `0.4212`: `1.73·10³`) (old `3.42·10¹⁶`).
- `ℓ_3 = 6144S'²f_2κ(1+θ)σ_G²(1+K_0')/(m_0²ε(1−δ)η²) = 6.45·10²κ(…)` (old `1.46·10¹⁶`).
- `a = max(0, 2logβ + log(7.86·10⁵(1+θ)σ_G²v_maxS'²C_T/(ε(1−δ)η²ℓ⁵)))`, `p = max(1, 3 + log(4.72·10⁷S'²e^{K_0}/(ε(1−δ)η²ℓ⁵))/logβ)`.
- `t_A` (Theorem Z1 as stated, event floor): `(4·1.58·10⁸S'²)^{1/6} = 23.3` (old `3.91·10³`); still `t_A ≍ β^{−1/3−1/2640} > u_0`: unchanged conclusion `PL@P:141-143`.
Smallest `β` with a window `t_λ < β^{-1/2}`, `ℓ = 3^j ∈ (ℓ_i, 2H+1]`:

| convention | route | `logβ` | `β` | `2H+1` | `ℓ` | `a` |
|---|---|---|---|---|---|---|
| `PLn` (`ε=η=σ_G=1`, `θ,δ→0`, `K_0=0`, remainders dropped); check old | 1 / 2 | 96.5 / 92.3 | 8.1·10⁴¹ / 1.2·10⁴⁰ | — | 3^40 / 3^38 | 17.1 / 19.7 |
| same, `S'` | 1 | 33.4 | 3.2·10¹⁴ | 1.05·10⁶ | 3^12 = 5.3·10⁵ | 14.0 |
| same, `S'` | 2 | 27.5 | 8.8·10¹¹ | 6.6·10⁴ | 3^10 = 5.9·10⁴ | 13.2 |
| `S'`, `θ = 1`, `λ`-budget halved (main ½, `δ`-remainder ½: `β ≥ 2·3.28·10⁶S'²(1+θ^{-1})K²(logβ)²L_n²`), range `40KℓL_n²logβ ≤ β`, `K = 24pG_3(0)` | 1 | 34.9 | 1.4·10¹⁵ | 2.1·10⁶ | 3^13 = 1.6·10⁶ | 12.2 |
| `PLn` + `ℓ ≤ (β/logβ)^{1/4}` (`c_max = 1`, `LZ@P:108`), `S'` / old | 1 | 61.3 / 189.9 | 4.2·10²⁶ / 3.0·10⁸² | — | 3^13 / 3^42 | 64.3 / 192.9 |

(old route 2 `92.5` in `PL@P:156` is the `0.5`-grid value of `92.3`.)
Binding constraint now: `ℓ_1a ≈ 2.3·10⁴·a < ℓ ≤ 2H+1 ≈ 2√β/logβ` (route 1), i.e. `√β/logβ ≳ 1.2·10⁴a`; `S'` no longer binds (`PL@P:159` superseded).
Collar proxy (`PL@P:157`): `ℓ_1β/λ = 0.099aβ` (old `2.2·10¹²aβ`); `B_T` with `β ≲ 7·10²` (`ℓ ≤ 3`): needs `aβ < 30` and Thm 2.1 range `ℓL_n² = 108 ≤ β/(40Klogβ)` ⇒ `β ≳ 3·10⁵`: no window on `B_T`.
Unchanged: everything is conditional on (G_0[ℓ]) / (GI[ℓ]) (`PL@P:165-166`) and on `G_c` (`LZ@P:122`, (R2)); the residual (R1) `LZ@P:121` is untouched.

---

## 4. Runs (`guard.sh`: `python3 -I -B`, one thread, kill at 900 MB RSS / 115 s wall; one process at a time)

| command | output | wall | peak RSS |
|---|---|---|---|
| `sharp.py 4 3 adj rand 0.2 link 0.5 1 12,48` | `t1.out` | 4 s | 348 MB |
| `sharp.py` × 17 (`runs.list`, 4D `L=3` adj, 4D `L=4` u1, 3D `L=4,5`, 2D `L=6,10`) | `<name>.out` | 1–13 s | 106–724 MB |
| `numbers_S.py` | `nS.out` | 0 s | — |
`t0.out`: 2D `L=4` smoke test (not admissible, not used). Largest array `1500²` complex (36 MB).
