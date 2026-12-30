Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 6850532. Distinct (non-Anthropic) analytic review requested.

# (R2): G_c replaced by spectral excision — Lemma HJL_loc, Proposition L'_X, Theorem Z1_X in mean; B_T window

Keys. `P` = `6850532` (PR #600 head, branch `work/305-claude-c14-regime-finetags`, read-only clone). `OA` = `n1/research/overlap_adjoint_20261205/`, `CC` = `OA/claude_c14_20261216/`.
`LZ` = `CC/lemma_Z_mean/lemma_Z_mean.md`, `SL` = `CC/sharp_locality/sharp_locality.md`, `RZ` = `CC/residual_Za/residual_Za.md`, `PL` = `CC/perimeter_lasso/perimeter_lasso.md`, `CO` = `CC/coarse_overlap_comparison.md`, `GD` = `CC/gaussian_domination_gauge.md`, `CG` = `CC/coarse_gate/coarse_gate.md`, `FD` = `CC/flat_distance/flat_distance.md`, `BL` = `CC/bernstein_locality/bernstein_locality.md`, `GW` = `OA/gauge_weight.md`, `RM` = `OA/overlap_rectangle_moments_dec13.md` (all `@P`).
[N] numerical, [H] heuristic, [D] derived here; unmarked = proved here or imported. Files `c14/R2/`: `lib.py`, `lhjl.py`, `plx.py`, `num_x.py`, `guard.sh` (copy of `c14/R1/guard.sh`); outputs `*.out`, `*.err`.

## 0. Imported

- (E1) `CO@P:116-122` Theorem 1: every field, every coarse operator `D̄`: `k(t) ≤ rankΠ_{τ_1}(D̄) + S_1/δ + ‖Z_{D̄}Π_t‖²_HS/((1−δ)η'²)`, `Z_{D̄} := D̄Q − QD♭`. `CO@P:182-184` chain (3.1). `CO@P:189-194` (H̄0)–(H̄3) and the coarse Weyl count (SW).
- (E2) `LZ@P:27-29` (Z_mean). `LZ@P:58` `Z♭ = [D(Ū)−D(Ū^a)]Q + Z♭_a`. `LZ@P:55-57` `Ū^a_b = Ū_bV_b`, `V_b = m_b/|m_b|`, `ε_b = ‖AdŪ_b − AdŪ^a_b‖`. `LZ@P:84-91` Theorem Z1 (event `G_c`), `LZ@P:122` (R2).
- (E3) `SL@P:50-64` Prop L' (i)–(vii): `‖(D(Ū)−D(Ū'))P^{1/2}‖²_HS ≤ (d/(4πμ))Σ_bε_b²ρ̂_b`, `ρ̂_b = tr(1_b𝒩)`, `𝒩 = ∫R'_tPR'^*_tdt`, `ρ̂_b ≤ 24π/μ'`, `Σ_bρ̂_b ≤ 2dπ trP/μ'`; uses `|H| ≥ μ`, `|H'| ≥ μ'` only through `‖R_t‖ ≤ (μ²+t²)^{-1/2}` (ii) and `R'_tPR'^*_t ≤ (H'²+t²)^{-1}` (vi). `SL@P:66-72` drop-in `S' = (8μμ')^{-1/2}`. `SL@P:37` `D_W − 1 = (d−1) − Σ_μV_μ`, `V_μ = P^−_μT_μ + P^+_μT_μ^*`.
- (E4) `GW@P:88-92`: fundamental cap `1/120` ⇒ adjoint cap `1/60` ⇒ `H² ≥ (1 − 30·(1/60))1 = ½` (global form, `‖1−AdU‖ ≤ 2‖1−U‖`).
- (E5) `GD@P:198-202`: (H̄0) as a supremum fails with probability `→ 1` along `B_T` (`log V = (4π²/3)β(1+o(1))`). `RZ@P:39` same for `G_c`'s sufficient criterion.
- (E6) `PL@P:100-106` (G_0[ℓ]), (GI[ℓ]); `PL@P:108-115` Thm 2.1: (b) `P_0(‖1−g_b(y)‖ > r + 2κ_KnL_n) ≤ 6e^{K_0}e^{−βr²/(6σ_G²V_1(C_y))} + 12e^{K_0}nβ^{−p}`; (c) `P_0(ε_b > 2.07(r + 2κ_KnL_n)) ≤ 6e^{K_0}e^{−βr²/(6σ_G²F_2)} + 12e^{K_0}nℓ⁴β^{−p}`, `K = 24pσ_G²G_3(0)`, `κ_K = K log β/β`, `n = 10ℓ`. `PL@P:48` `F_2 ≤ F_1 < 24G_3(0)ℓ`; `PL@P:113` `F_2 ≤ 0.42ℓ` [N]; `PL@P:49` `V_1(d×l) < 2G_3(0)(d+l)`.
- (E7) `RZ@P:22-36` part 0 (window on `B_T`, `num0.py`): "all constraints" opens at `log β_0 = 34.85`, open for all `log β ≥ 37.75`, conditional on (G_0[ℓ]) and `G_c`. `RZ@P:79-84` coarse–fine resolvent sandwich.
- (E8) `RM@P:24-41` (1): on `E_RM` (failure `≤ e^{−Vσ}`), `1 ≤ d,l ≤ 2H`: `⟨|1−U_{d×l}|²1_{X_{d,l}≥a}⟩ ≤ C[(dl/β)e^{−ca} + (dl)²σ/β]`, `X = β|1−U|²/(dl)`, `σ = β^{−1−1/440}`.
- (E9) `CG@P:173-182`: coarse index `≠` fine index on non-admissible `Ū` (2D U(1), 2D SU(2) adjoint).

Notation. Coarse lattice, `d = 4`, `V̄ = V/ℓ⁴` sites, `n_sn_c = 4·3 = 12` components per site. `ω_p := ‖1 − AdŪ_p‖` (`≤ 2‖1−Ū_p‖`), `w(x) := Σ_{p∋x}ω_p` (24 plaquettes). `μ_1 > 0`; `E := 1_{|H|<μ_1}(H)`, `N(H) := rankE`. `sgn 0 := +1` (then `D(Ū) = ½(1 + chir sgnH(Ū))` is GW-normal for every `Ū`).

---

## 1. Where G_c enters

- Theorem 1 (E1): nowhere (any `D̄`).
- Theorem Z1 (E2): only through Prop L / L' (E3) applied to `H(Ū)`, `H(Ū^a)`; Prop L' uses the gap only spectrally ((ii), (vi), (vii)).
- (H̄0) of SW (E1, `CO@P:189`): admissibility of every coarse plaquette for the coarse Weyl count of `rankΠ_{τ_1}(D(Ū))`; separate use, §6.
- Proposition R (`RZ@P:65`): `H_0`, `H̄^a_0` invertible only.

---

## 2. Lemma HJL_loc (local Wilson gap)

**For every coarse field `Ū` (any representation `R`, any `d`, periodic or seam-signed boundary): `H² ≥ 1 − 3W`, `W` := site multiplication by `w(x) = Σ_{p∋x}‖1−R(Ū_p)‖`.**
Hence `N(H) = #{eig H² < μ_1²} ≤ n_sn_c·#{x: 3w(x) > 1 − μ_1²}` (min–max).
Proof. `T_μψ(x) = R(Ū_μ(x))ψ(x+μ̂)`, `T^+ := T`, `T^− := T^*`, `∇_μ = ½(T_μ−T_μ^*)`, `W_μ = 1 − ½(T_μ+T_μ^*)`, `B_μ = 1 − T_μ`, `W_μ = ½B_μ^*B_μ`.
`D_W − 1 = (W−1) + A`, `A = Σ_μγ_μ∇_μ` (anti-Hermitian), `H² = (D_W−1)^*(D_W−1) = (W−1)² − A² + [W,A]`.
`T_μ` unitary: `−∇_μ² = ½ − ¼(T_μ²+T_μ^{*2}) = 2W_μ − W_μ²` ⇒ `(W−1)² − Σ_μ∇_μ² = 1 + Σ_{μ≠ν}W_μW_ν`.
`−A² + Σ_μ∇_μ² = −½Σ_{μ≠ν}γ_μγ_ν[∇_μ,∇_ν]`; `[W,A] = Σ_{μ≠ν}γ_ν[W_μ,∇_ν]` (`[W_μ,∇_μ] = 0`).
`B_μ^*B_μB_ν^*B_ν = (B_νB_μ)^*(B_νB_μ) + B_μ^*[T_μ,T_ν^*]B_ν + B_μ^*B_ν^*[T_μ,T_ν]` ⇒
`H² = 1 + ¼Σ_{μ≠ν}(B_νB_μ)^*(B_νB_μ) + R_1 + R_2`,
`R_1 = ¼Σ_{μ≠ν}(B_μ^*[T_μ,T_ν^*]B_ν + B_μ^*B_ν^*[T_μ,T_ν])`, `R_2 = Σ_{μ≠ν}Σ_{σσ'}(−⅛σσ'γ_μγ_ν − ¼σ'γ_ν)[T^σ_μ,T^{σ'}_ν]`.
`([T^σ_μ,T^{σ'}_ν]ψ)(x) = c(x)ψ(x+σμ̂+σ'ν̂)`, `‖c(x)‖ = ω_p`, `p` the plaquette with diagonal corners `x`, `x+σμ̂+σ'ν̂` (seam signs cancel around `p`).
`|⟨u,[T^σ_μ,T^{σ'}_ν]v⟩| ≤ ½Σ_xω_p(‖u(x)‖² + ‖v(x+σμ̂+σ'ν̂)‖²)`; `‖(B_μψ)(y)‖² ≤ 2Σ_{2 ends}‖ψ‖²`, `‖(B_νB_μψ)(y)‖² ≤ 4Σ_{4 corners}‖ψ‖²`.
Weight per plaquette `p` = `[0,1]_μ×[0,1]_ν`, corners `a=(0,0), b=(1,0), c=(0,1), e=(1,1)`, summed over `(μ,ν)`, `(ν,μ)`:
`R_2`: `8` terms × `⅜·½ω_p` on two diagonal corners ⇒ `¾ω_p` per corner;
`R_1`, second terms: `a,b,c: 1.0ω_p`, `e: 1.25ω_p`; first terms (`p = p(y;μ,−ν)`, `p(y';ν,−μ)`): `b, c: 0.5ω_p`, `e: 1.0ω_p`, `a: 0`;
per corner `≤ 2.25 + 0.75 = 3ω_p` ⇒ `|⟨ψ,(R_1+R_2)ψ⟩| ≤ ⟨ψ,3Wψ⟩`; first sum `≥ 0`. ∎
Global check: `w ≤ 24max ω_p` ⇒ `H² ≥ 1 − 72max ω_p` (E4 has `30`).
[N] (`lhjl.py`): `c_min := min{c: H² − 1 + cW ≥ 0}`; `λ_min(H² − 1 + 3W) > 0` in every row.

| run | fields | `c_min` | `λ_min(H²−1+3W)` | `N(2^{-1/2})` / bound `n_sn_c#{3w>½}` |
|---|---|---|---|---|
| `h2d` (2D U(1), `L=8`) | iid link angle `.02,.1,.3,.6,1,3`; one link kicked `1,2,3` | 0.214–0.374 | 0.18–8.3 | 0–29 / 16–128 |
| `h4d` (4D SU(2) adj, `L=3`, `n = 972`) | iid `s = .02,.1,.3,1`; kick `1, 3` | 0.015–0.059 | 4.2–114 | 0–12 / 972 |

Constant `3` is loose by `8` (2D) to `50–200` (4D); the count bound is loose at `O(1)` roughness (all sites flagged) and is used below only at density `≪ 1`.

---

## 3. Proposition L'_X (spectral excision; no gap, no admissibility)

`H = H(Ū)`, `H' = H(Ū')` any two coarse fields, `μ_1 > 0`, `θ > 0`, `0 ≤ P ≤ 1`.
`Γ := (μ_1sgnH − H)E`, `Ȟ := H + Γ = H(1−E) + μ_1sgn(H)E` ⇒ **`|Ȟ| ≥ μ_1`, `sgnȞ = sgnH`, `rankΓ = N(H)`, `Γ^*Γ = (μ_1−|H|)²E ≤ μ_1²E`**; same for `H'`.
`Ř'_t := (Ȟ'−it)^{-1}`, `𝒩̌ := ∫_ℝŘ'_tPŘ'^*_tdt`, `ρ̌_b := tr(1_b𝒩̌)`.
**`‖(D(Ū)−D(Ū'))P^{1/2}‖²_HS ≤ (1+θ)(d/(4πμ_1))Σ_bε_b²ρ̌_b + (1+θ^{-1})c_X`,**   (3.1)
**`c_X := (2πμ_1)^{-1}[tr(Γ^*Γ𝒩̌) + tr(Γ'^*Γ'𝒩̌)] ≤ (μ_1/2π)tr((E+E')𝒩̌) ≤ ½(N(H) + N(H'))`,**   (3.2)
`0 ≤ ρ̌_b ≤ 24π/μ_1`, `Σ_bρ̌_b = 2dπ tr(P|Ȟ'|^{-1}) ≤ 2dπ trP/μ_1`.
Proof. `δsgn := sgnH − sgnH' = sgnȞ − sgnȞ' = −π^{-1}∫Ř_t(δH + Γ − Γ')Ř'_tdt` (E3 (i) for `Ȟ, Ȟ'`).
(E3 (ii)) with `‖Ř_t‖ ≤ (μ_1²+t²)^{-1/2}`: `‖δsgnφ‖² ≤ (πμ_1)^{-1}∫‖(δH + Γ − Γ')Ř'_tφ‖²dt`;
`‖(δH+Γ−Γ')v‖² ≤ (1+θ)‖δHv‖² + (1+θ^{-1})·2(‖Γv‖² + ‖Γ'v‖²)`; (E3 (iii)) `‖δHv‖² ≤ dΣ_bε_b²‖1_bv‖²`;
`P = Σ_iv_iv_i^*`, `Σ_i∫‖ΓŘ'_tv_i‖²dt = tr(Γ^*Γ𝒩̌)`; `δD = ½chir δsgn` ⇒ (3.1).
(E3 (vi)) for `Ȟ'`: `𝒩̌ ≤ π|Ȟ'|^{-1} ≤ π/μ_1` ⇒ `tr(Γ^*Γ𝒩̌) ≤ μ_1²tr(E𝒩̌) ≤ μ_1²(π/μ_1)rankE` ⇒ (3.2); bounds on `ρ̌_b` = E3 (vi)–(vii). ∎
Drop-in (E3 `SL@P:66-72` with `μ = μ' = μ_1`): `S' = (8μ_1²)^{-1/2}`, `ρ'_b := ρ̌_b/(16πμ_1S')`:
**`‖(D(Ū)−D(Ū'))QΠ_t‖²_HS ≤ (1+θ)4dS'Σ_bε_b²ρ'_b + (1+θ^{-1})c_X`, `ρ'_b ≤ 12S'`, `Σ_bρ'_b ≤ dS'(k−S_1)`**; `μ_1 = 2^{-1/2}` ⇒ `S' = ½` (unchanged).
With Lemma HJL_loc: **`c_X ≤ 6·#{x: 3w_Ū(x) > 1−μ_1²} + 6·#{x: 3w_{Ū'}(x) > 1−μ_1²}`**.
`G_c` (`μ = μ' ≥ 2^{-1/2}`) ⇒ `N = N' = 0`, `Ȟ = H` ⇒ (3.1) at `θ → 0` = Prop L' (E3).
Exactness: the defect term is attained ([N] below: pure sign flip, `LHS/RHS_ref → 1.000`).

[N] (`plx.py`; 2D U(1), lump: centre plaquette `f`, eight neighbours `−f/8`, minimal-norm links, common noise `s_0`, random gauge; `f*` = zero of the lowest `|eig H|`; `Ū` at `f*−df`, `Ū'` at `f*+df` plus link noise `s_1`; `μ_1 = 2^{-1/2}`; `RHS_L'` = (E3) with actual `μ, μ'`; `RHS_ref/crude` = `min_θ` of (3.1) `= (√a + √c_X)²` with `c_X` refined / `½(N+N')`; `P` = 1, 12 lowest modes of `D(Ū')`, 8 (12 at `L=16`) lowest free modes (delocalized proxy for `QΠQ*`)).

| run (`L, s_0, s_1, df`) | `μ`, `μ'` | flip | `P` | LHS | `LHS/RHS_L'` | `a` | `c_X` ref | `LHS/RHS_ref` | `LHS/RHS_crude` |
|---|---|---|---|---|---|---|---|---|---|
| `x_0.0005` (12,.05,0,5e-4) | 1.9e-4, 1.9e-4 | yes | 1 / low / free | 1.000 / .308 / .0786 | .65 / .65 / .65 | 6e-7 / 6e-8 / 2e-8 | .9995 / .3074 / .0785 | .999 / 1.000 / 1.000 | .999 / .307 / .079 |
| `x_0.005` (12,.05,0,5e-3) | 1.9e-3, 1.9e-3 | yes | same | 1.000 / .307 / .0786 | .65 | 6e-5 / 6e-6 / 2e-6 | .995 / .306 / .078 | .990 / .996 / .995 | .985 / .306 / .078 |
| `x_0.05` (12,.05,.01,.05) | 1.9e-2, 1.5e-2 | yes | same | 1.005 / .305 / .079 | .18 / .28 / .23 | .072 / .0046 / .0028 | .952 / .289 / .075 | .650 / .830 / .739 | .626 / .267 / .072 |
| `x_0.2` (12,.05,.01,.2) | 7.7e-2, 7.3e-2 | yes | same | 1.009 / .301 / .080 | .35 / .54 / .47 | .157 / .013 / .0058 | .799 / .242 / .063 | .606 / .816 / .741 | .517 / .242 / .069 |
| `x16` (16,.03,.01,.02) | 7.7e-3, 1.1e-2 | yes | same | 1.008 / .266 / .068 | .072 / .18 / .11 | .104 / .0036 / .0035 | .974 / .260 / .066 | .588 / .820 / .681 | .576 / .237 / .061 |
| `x1` (12,.05,.02,.02) | 7.7e-3, 8.9e-4 | no | same | .0205 / .0015 / .0010 | 7e-5 / 3e-5 / 5e-5 | .265 / .016 / .011 | .988 / .190 / .078 | .009 / .005 / .007 | .009 / .001 / .001 |
| `x_noise` (12,.05,.02,5e-4) | 1.9e-4, 8.4e-3 | no | same | .0205 / .0015 / .0010 | 1.0e-5 / 5.6e-6 / 8.0e-6 | .264 / .016 / .011 | .988 / .190 / .078 | .009 / .005 / .007 | .009 / .001 / .001 |
| `x_noise3` (seed 3) | 1.9e-4, 5.2e-3 | no | same | .0180 / .0013 / .0008 | 8.6e-6 / 4.4e-6 / 6.9e-6 | .226 / .014 / .0088 | .992 / .198 / .070 | .008 / .004 / .007 | .008 / .001 / .001 |

Readings: (3.1) holds in all 24 rows (max ratio `1.000`); on a sign flip `LHS → c_X` (refined) exactly, i.e. the defect term is the overlap weight of `P` on the crossing mode (`.079` for delocalized `P`, against crude `1`); `RHS_L'` with actual gap is `1/(μμ')`-type (`2·10³` at `μ = 1.9·10^{-4}`, `ε ≍ .07`).

---

## 4. Theorem Z1_X (in mean, no event)

`Ū' := Ū^a` (E2), `μ_1 = 2^{-1/2}`. `ω^a_p := ‖1−AdŪ^a_p‖ ≤ ω_p + Σ_{b∈∂p}ε_b` (four unitary factors, `‖(AdŪ^a_b)^{±1} − (AdŪ_b)^{±1}‖ = ε_b`) ⇒ `w_{Ū^a}(x) ≤ w(x) + Σ_{p∋x}Σ_{b∈∂p}ε_b`.
Star of `x`: `24` plaquettes, `Σ_{p∋x}#∂p = 96`, `56` distinct links. Union bounds:
`{3w_Ū(x) > ½} ∪ {3w_{Ū^a}(x) > ½} ⊂ {3w(x) > ¼} ∪ {3Σ_{p∋x}Σ_{b∈∂p}ε_b > ¼}`, `{3w > ¼} ⊂ ∪_{p∋x}{‖1−Ū_p‖ > 1/576}`, `{3ΣΣε > ¼} ⊂ ∪_{b∈star}{ε_b > 1/1152}`.
`μ_0` invariant under coarse translations (`LZ@P:91`, `WH@P:103` via LZ) ⇒
**`E_0[N(H(Ū)) + N(H(Ū^a))] ≤ 12V̄·p_def`,   `p_def := 48·max_{p̄}P_0(‖1−Ū_p̄‖ > 1/576) + 56·max_bP_0(ε_b > 1/1152)`.**   (4.1)
**Theorem Z1_X.** For every `t`, `ℓ ≤ 2H+1`, `θ_X > 0`, every field (no `G_c`):
**`E_0‖[D(Ū)−D(Ū^a)]QΠ_t‖²_HS ≤ (1+θ_X)[λ_1'E_0k(t) + A_1'] + 6(1+θ_X^{-1})V̄p_def`,**
`λ_1'`, `A_1'` = Theorem Z1 (`LZ@P:86-87`) and its perimeter forms (`PL@P:127-153`) with `S → S' = ½`, `1_{G_c}` deleted (their proofs use only `ρ'_b ≤ 12S'`, `Σρ'_b ≤ dS'(k−S_1)`, `ρ'_b ≥ 0`, `ε_b ≤ 2`, `LZ@P:90-91`).
Proof. §3 drop-in at `θ = θ_X`, (3.2) with Lemma HJL_loc, (4.1). ∎
(Z_mean) absorption, budgets `λ`: `(1+θ_X)λ_1' ≤ (ε/8)(1−δ)η²τ²`; `A`: `(1+θ_X)A_1' ≤ (ε/16)(1−δ)η²τ²Vt⁴`, defect `≤ (ε/16)(1−δ)η²τ²Vt⁴`:
**acceptable defect density `p_def ≤ p_req := (ε/16)(1−δ)η²ℓ⁶t⁶/(6(1+θ_X^{-1}))`;  at `t = β^{-1/2}`: `p_req = (ε/96)(1−δ)η²(ℓ²/β)³/(1+θ_X^{-1})`.**
Per defect cost `6(1+θ_X^{-1})` (no low-mode density); `p_def` is a density of bad coarse sites, so `E#{bad} = V̄p_def → ∞` (E5) is allowed.
Refined (3.2) [D, not used]: `c_X ≤ (μ_1/2π)tr((E+E')𝒩̌)`; if `E` were localized on the defect set `Y` and `𝒩̌` local there, `E_0c_X ≲ κ_X·p_def·E_0k`, i.e. `p_def ≲ εη²τ²` instead of `(ℓ²t²)³`; needs Agmon localization of `E` and locality of the nonlocal `Ȟ'`; not proved, not needed on `B_T`.

---

## 5. Tails and the B_T window (`num_x.py`, `nx.out`)

### 5.1 Conditional route (G_0^+[ℓ])
(G_0^+[ℓ]) := (G_0[ℓ]) (E6) with `𝒮_b` enlarged by `u1_q`, `q` dyadic subpaths (from `r(X)`) of the coarse plaquette loops `∂p̄ ⊂ B_b` (straight `ℓ×ℓ` rectangles, `n_□ = 4ℓ`); Gaussian model: true, `σ_G = 1`, `K_0 = 0` (`PL@P:105`). Thm 2.1(b) proof verbatim [D] (subpaths of `∂p̄` from a corner: `≤ 2` monotone pieces, `⟨1_q,G1_q⟩ ≤ 4G_3(0)|q|` holds), `V_1(∂p̄) < 4G_3(0)ℓ` (`PL@P:49`):
`P_0(‖1−Ū_p̄‖ > r + 2κ_Kn_□L_{n_□}) ≤ 6e^{K_0}e^{−βr²/(6σ_G²·4G_3(0)ℓ)} + 12e^{K_0}n_□β^{−p}`; `ε_b`: Thm 2.1(c) (route 2, already in (G_0[ℓ])).
`r_□ = 1/576 − 2κ_Kn_□L_{n_□}`, `r_ε = (1/1152)/2.07 − 2κ_KnL_n`, `9024 = 48·12·4 + 56·12·10` (`ℓ ≥ 1`):
`p_def ≤ 288e^{−λr_□²/(6·4G_3(0)ℓ)} + 336e^{−λr_ε²/(6F_2)} + 9024ℓ⁵λ^{−p}` (`σ_G = 1`, `K_0 = 0`, `β → λ = β+2κ_w` as in E7); `p` raised to `p_X = [log(2·9024) + 5logℓ − log p_req]/log λ`, range and `δ`-remainder of E7 rechecked with this `p`.
Window (E7 "all constraints", `ε = η = σ_G = 1`, `δ → 0`, `θ = 1`, `t_hi = min(β^{-1/2}, 1/(16ℓ))`; changes: `×(1+θ_X)` on `λ_1`, `A_1`, `δ`-remainder; `A_1` budget `ε/8 → ε/16`; constraint `p_def ≤ p_req`):

| variant | `2κ_w` | `θ_X` | `F_2` | `log β_0` (first) | `ℓ` | `p` | open for all `log β ≥` |
|---|---|---|---|---|---|---|---|
| E7 reference (`G_c` assumed) | 236193.3 | — | — | 34.85 | 3^13 | 1.42 | 37.75 |
| excision | 0 or 236193.3 | 0.01 / 0.1 | `0.42ℓ` [N] | 35.60 / 35.55 | 3^13 | 3.1 | 37.75 |
| excision | same | 1 | `0.42ℓ` [N] | 37.80–37.85 | 3^14 | 3.0 | 37.85 |
| excision | same | 0.01 / 0.1 / 1 | `< 24G_3(0)ℓ = 6.07ℓ` (proved) | 38.40 / 38.35 / 38.30 | 3^14 | 3.0–3.1 | 38.40 / 38.35 / 38.30 |

Margins (`2κ_w = 236193.3`, `θ_X = 0.01`, rigorous `F_2`):

| `log β` | `ℓ` | `log(p_req/2)` | log Gaussian part | log remainder (`p = p_X`) | `λ(1/2384.6)²/(6F_2)` | `λ(1/576)²/(24G_3(0)ℓ)` |
|---|---|---|---|---|---|---|
| 38.40 | 3^14 | −32.8 | −33.7 | −32.8 | 48.0 | 4.9·10³ |
| 40 | 3^14 | −37.6 | −223 | −37.6 | 2.4·10² | 2.4·10⁴ |
| 50 | 3^14 | −67.6 | −5.2·10⁶ | −67.6 | 5.2·10⁶ | 5.4·10⁸ |
| 150 | 3^16 | −354 | −1.6·10⁴⁹ | −354 | 1.6·10⁴⁹ | 1.6·10⁵¹ |

Binding near `β_0`: the `Ū^a` part (`ε_b > 1/1152`, rigorous `F_2`), from the constant `3` of Lemma HJL_loc and the union counts; Gaussian exponent `∝ λ/ℓ ≥ √β log β/2` grows, `β^{−p}` remainder absorbed by `p ≈ 3` (range `4κ_KnL_n² ≤ 1` and `δ`-remainder still hold). `log N_0 ≈ (π²/3)β_0`: `8.2·10¹⁶` (`37.75`), `1.6·10¹⁷` (`38.40`).
⇒ **The B_T window survives with `G_c` deleted**: conditional on (G_0^+[ℓ]) (one extra loop family in the same box, same form as (G_0[ℓ])), open for all `log β ≥ 37.75` with `F_2 ≤ 0.42ℓ` [N], `≥ 38.40` with the proved `F_2 < 6.07ℓ`.

### 5.2 Proved area route (E8, `C = c = 1`), plaquette part only
`P(‖1−Ū_p̄‖ > s) ≤ (C/s²)[(ℓ²/β)e^{−cβs²/ℓ²} + ℓ⁴σ/β] + e^{−Vσ}`, `s = 1/576`; `48·(·) ≤ p_req/2` at `t = t_hi`, some `ℓ = 3^j ≤ 2H`:
floor `48·576²ℓ⁴β^{−2−1/440} ≤ p_req/2 ∝ ℓ⁶β^{−3}` ⇒ `ℓ ≳ β^{1/2−1/880}`; Gaussian part ⇒ `ℓ² ≲ cβs²/(3log β)`; both ⇒ **`log β ≥ 2.06·10⁴`** (`ℓ = 3^9356`; none at `log β ≤ 2·10⁴`, admissible at `2.5·10⁴`). `ε_b` part under event-floor tails not evaluated (floor per lasso rectangle, `PL@P:137-143` type). Same order as `RZ@P:38` (`t_lo`: `log β ≥ 1.45·10⁴`).

---

## 6. What remains (precise)

- (H̄0) of SW (`CO@P:189`) is not removed: `rankΠ_{τ_1}(D(Ū))` with rough coarse patches; (E9) rough `Ū` can carry exact zero modes of `D(Ū)` absent for the fine field. An excision form needs either a local Weyl law for `D(Ū)` with defects, or an admissible comparison field `Ũ = Ū` off `Ŷ` plus Theorem 1 with `Q = 1` (`rankΠ_τ(D(Ū)) ≤ rankΠ_{τ+η'}(D(Ũ)) + ‖(D(Ũ)−D(Ū))Π_τ(D(Ū))‖²_HS/η'²`, the HS term bounded by (3.1) with `ε_b` supported on `Ŷ`). Existence of `Ũ` (admissible filling of the boundary data of `Ŷ`) is not established; topological charge inside `Ŷ` obstructs it for small `Ŷ`.
- Theorem 1 needs no gap (E1); Theorem Z1 needs none after §3–4.
- (R1)/(R1'): `Z♭_a = D(Ū^a)Q − QD♭` is defined for every field (`sgn 0 := 1`); any proof through the coarse–fine sandwich (`RZ@P:79-84`) admits `H̄^a → Ȟ^a`: `(Ȟ^a−it)^{-1}Q − Q(H−it)^{-1} = (Ȟ^a−it)^{-1}[chir(QD_W − D̄^a_WQ) − Γ^aQ](H−it)^{-1}`, extra term rank `≤ N(H̄^a)`, norm `≤ μ_1` [D]: same density cost.
- Global-gap alternative (a): `{|H(Ū)|,|H(Ū^a)| ≥ μ}` for fixed `μ` fails with probability `→ 1` on `B_T` [H] (E5 mechanism: `log V/β → 4π²/3` exceeds the Gaussian cost `βθ²/(2V_1(ℓ))` of any fixed local coarse configuration, including spectral-flow configurations); not needed.
- Field-repair alternative (b): not needed (D̄ = D(Ū) unchanged; the excision acts on the kernel spectrum only).
- Inputs: (G_0^+[ℓ]) (or (GI^+[ℓ]) with coarse-plaquette and `ε_b` exponential moments), (G_0[ℓ]) for the rest of the window, (R1'), SW/(H̄0)–(H̄2); `κ` not used.

---

## 7. Runs (`guard.sh`: `python3 -I -B`, one thread, kill at 900 MB RSS / 115 s wall; one process at a time)

| command | output | wall | peak RSS |
|---|---|---|---|
| `lhjl.py 2 8 u1 1 iid:…,kick:…` | `h2d.out` | 0 s | 36 MB |
| `lhjl.py 4 3 adj 2 iid:…,kick:…` | `h4d.out` | 20 s | 172 MB |
| `plx.py 12 .05 {0,.01,.02} {5e-4,5e-3,.02,.05,.2} {1,3} 8`, `plx.py 16 .03 .01 .02 2 12` | `x_*.out`, `x1.out`, `x16.out` | 1–5 s | ≤ 148 MB |
| `num_x.py` | `nx.out` | 6 s | 28 MB |
Largest array `972²` complex (15 MB).
