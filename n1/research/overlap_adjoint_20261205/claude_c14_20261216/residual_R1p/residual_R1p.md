Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head d62a1ef. Distinct (non-Anthropic) analytic review requested.

# (R1'): flat-kernel sandwich, sublattice decomposition, exact remaining obstruction (W_ℓ)

Keys. `P` = `d62a1ef` (PR #600 head, branch `work/305-claude-c14-regime-finetags`, read-only clone). `CC` = `n1/research/overlap_adjoint_20261205/claude_c14_20261216/`.
`RZ` = `CC/residual_Za/residual_Za.md`, `CO` = `CC/coarse_overlap_comparison.md`, `LZ` = `CC/lemma_Z_mean/lemma_Z_mean.md`, `SL` = `CC/sharp_locality/sharp_locality.md`, `CE` = `CC/coarse_excision/coarse_excision.md`, `SO` = `CC/second_order/second_order.md`, `DW` = `CC/defect_weyl/defect_weyl.md`, `FB` = `CC/floor_Ab/floor_Ab.md`, `FR` = `CC/frontier.md` (all `@P`).
[N] numerical, [D] derived here (arithmetic, no new analysis), [H] heuristic; unmarked = proved here or imported. Files `c14/R1p/`: `r1p.py`, `rzlib.py`, `rz.py` (copies of `CC/residual_Za/` `@P`), `fit.py`, `fitl.py`, `fitI.py`, `cls.py`, `ab.py` (copy of `CC/floor_Ab/ab.py@P`), `ab_r1p.py`, `guard_v2.sh`; outputs `*.out`, `*.err`.

## 0. Imported

- (A1) `CO@P:89-91`: `g(λ) = ℓλ/(1+(ℓ−1)λ)`, `D♭ = g(D)` normal, `D♭ + D♭* = 2D♭*D♭`, `‖D♭‖ ≤ 1`, defined for every field. `CO@P:145-150` Prop 3 (i) `D = ½D_W + ½V_pol(1−S)`, (ii) `D♭ = ℓD − (ℓ−1)DD♭`, (iv) `D̄_WQ − ℓQD_W = Σ_μ{Q[a_ℓ(T_μ)+iγ_μb_ℓ(T_μ)] − ½(1−γ_μ)ΔT^+_μ − ½(1+γ_μ)ΔT^−_μ}`. `CO@P:160` `‖DD♭Π_t‖_HS ≤ tt♭√k`.
- (A2) `LZ@P:51-58`: `Q(X,y) = ℓ^{-d/2}R(T(y))`, `g_μ(y) = Ū_μ(X)^{-1}T(y)U^{(ℓ)}_μ(y)T(y')^{-1}`, `y' = y+ℓμ̂`, `Ū^a = Ūm/|m|`. `LZ@P:27-29` (Z_mean): `λ_Z ≤ (ε/4)(1−δ)η²τ²`, `A_Z ≤ (ε/4)(1−δ)η²τ²Vt⁴`.
- (A3) `RZ@P:18` notation (`V_b`, `h_y = V_b^{-1}g_b(y)`, `ΔT^{a±}_μ`, `ρ̄`, `s_1`); `RZ@P:52-59` Lemma H; `RZ@P:63-71` Prop R (with `+½[2√6Λ̄_2^{a1/2} + (ΣW̄^{a2}ρ̄)^{1/2}]`, coarse sign part); `RZ@P:67` `‖ΔT^{a±}_μΠ‖_HS ≤ 4(Σ_{b∥μ}v_b²ρ̄(X_b^±))^{1/2} + 2(Σ_{b∥μ}v_bs_1(X_b^±))^{1/2}`; `RZ@P:79-84` §3.1 (sandwich with fine kernel `H`: `O(1)` mass mismatch); `RZ@P:88-108` §4 (`𝓘_ℓ`, witness); `RZ@P:112-118` §5 ((R1'), constants, open item).
- (A4) `SL@P:50-64` Prop L' (2.1)–(2.2), steps (i)–(vii); `SL@P:66-72` drop-in `S' = (8μμ')^{-1/2}`.
- (A5) `CE@P:34-37` Lemma HJL_loc: `N(H) := #{eig H² < μ_1²} ≤ n_sn_c·#{x: 3w(x) > 1−μ_1²}`; `CE@P:63-79` Prop L'_X (`Ȟ := H(1−E) + μ_1sgn(H)E`, `sgnȞ = sgnH`, `|Ȟ| ≥ μ_1`, `Γ^*Γ ≤ μ_1²E`, `rankΓ = N(H)`); `CE@P:99-112` Theorem Z1_X, (4.1) `E_0[N(H(Ū))+N(H(Ū^a))] ≤ 12V̄p_def`, `p_req`.
- (A6) `DW@P:13` (`LMC@P:24` (F1) `[Π,D] = [Π,D^*] = [Π,χ] = 0`; `H_0^* = χH_0χ`). `SO@P:29-30` (1.1). `FB@P:118-124` window table, `ab.py@P` (`window_l`, `first_g`, `first_h`). `FR@P:205-225` §7 chain state.

Notation. `χ = chir`, `Π = Π_t(D)`, `k = rankΠ`, `τ = ℓt`, `T_μ` fine shift, `D_W^{(ℓ)} := Σ_μ[1 − ½(1−γ_μ)T_μ^ℓ − ½(1+γ_μ)T_μ^{−ℓ}]` (fine Wilson operator with `T → T^ℓ`), `H_ℓ := χ(D_W^{(ℓ)} − 1)`, `D_ℓ := ½(1 + χsgnH_ℓ)`. For a Hermitian `H'`: `D(H') := ½(1+χsgnH')`, `sgn0 := +1`, `N_{μ_1}(H') := rank1_{|H'|<μ_1}`.
`V♭ := 2D♭ − 1`, **`H♭ := χV♭`** (flat kernel).

---

## 1. Theorem A (flat-kernel sandwich)

### 1.1 Lemma (the flat kernel)
`V♭` unitary: `(2D♭−1)^*(2D♭−1) = 4D♭^*D♭ − 2D♭ − 2D♭^* + 1 = 1` (A1).
`χDχ = D^*` (A6) ⇒ `χg(D)χ = g(D^*) = g(D)^*` (`g` real rational) ⇒ `χV♭χ = V♭^*` ⇒ `H♭^* = V♭^*χ = χV♭ = H♭`, `H♭² = χV♭χV♭ = V♭^*V♭ = 1`.
⇒ `sgnH♭ = H♭`, `|H♭| = 1`, **`D♭ = ½(1 + χsgnH♭) = D(H♭)`**.
`[Π,D] = [Π,D^*] = [Π,χ] = 0` (A6) ⇒ `[Π,H♭] = 0`. No gap, no invertibility of `D`, `ker D` included.

### 1.2 Theorem A
`A` bounded, `[A,χ] = 0`; `H'` Hermitian; `μ_1 > 0`; `E := 1_{|H'|<μ_1}`, `Ȟ' := H'(1−E) + μ_1sgn(H')E`, `Γ := Ȟ' − H'`; every `θ > 0`, every `0 < t < 1`:
**`‖(D(H')A − AD♭)Π_t‖²_HS ≤ (1+θ)(4μ_1)^{-1}‖(H'A − AH♭)Π_t‖²_HS + (1+θ^{-1})(μ_1/4)N_{μ_1}(H')`;  `|H'| ≥ μ_1` ⇒ `θ → 0`, last term absent.**
Proof.
`D(H')A − AD♭ = ½χ(sgnȞ'·A − A·sgnH♭)` (`sgnȞ' = sgnH'`, A5; `[A,χ] = 0`).
`Ř_s := (Ȟ'−is)^{-1}`, `R♭_s := (H♭−is)^{-1}`: `Ř_sA − AR♭_s = Ř_s(AH♭ − Ȟ'A)R♭_s` ⇒
`sgnȞ'A − AsgnH♭ = π^{-1}∫Ř_sYR♭_sds`, `Y := AH♭ − Ȟ'A = −(H'A − AH♭) − ΓA` (`‖Ř_s‖‖R♭_s‖ ≤ (μ_1²+s²)^{-1/2}(1+s²)^{-1/2}`, A4 (i)).
Cauchy–Schwarz in `s` (A4 (ii)): `‖(sgnȞ'A − AsgnH♭)φ‖² ≤ (πμ_1)^{-1}∫‖YR♭_sφ‖²ds`.
`{φ_i}` orthonormal basis of `ranΠ`: `Σ_i∫‖YR♭_sφ_i‖²ds = ∫tr(YR♭_sΠR♭_s^*Y^*)ds`, `R♭_sΠR♭_s^* = Π(H♭²+s²)^{-1} = Π(1+s²)^{-1}` (1.1) ⇒ `= π‖YΠ‖²_HS`.
`‖YΠ‖²_HS ≤ (1+θ)‖(H'A−AH♭)Π‖²_HS + (1+θ^{-1})‖ΓAΠ‖²_HS`, `‖ΓAΠ‖²_HS = tr(ΠA^*Γ^*ΓAΠ) ≤ μ_1²tr(EAΠA^*) ≤ μ_1²rankE` (`‖A‖ ≤ 1` for `A = Q, J_a^*, 1`; general `A`: factor `‖A‖²`).
`‖½χ·‖² = ¼‖·‖²` ⇒ claim. ∎

### 1.3 Wilson form
`H' = χ(D'_W − 1)`: `H'A − AH♭ = χ(D'_WA − A) − χ(2AD♭ − A) = χ(D'_WA − 2AD♭)` ⇒
**`‖(D(H')A − AD♭)Π‖²_HS ≤ (1+θ)(4μ_1)^{-1}‖(D'_WA − 2AD♭)Π‖²_HS + (1+θ^{-1})(μ_1/4)N_{μ_1}(H')`.**   (1.1)
Instances:
- `A = Q`, `H' = H(Ū^a)`: `Z♭_a`; `A = Q`, `H' = H(Ū)`: `Z♭`;
- `A = 1`, `H' = H_ℓ`: `‖(D_ℓ − D♭)Π‖²_HS ≤ (4μ_ℓ)^{-1}‖(D_W^{(ℓ)} − 2D♭)Π‖²_HS`, `μ_ℓ := min|specH_ℓ|`.
Compare `RZ@P:84`: kernel `H` on the fine side ⇒ `QD_W − D̄^a_WQ ≈ (1−ℓ)Qγ·∇` and mass mismatch `(1−ℓ^{-1})χQ`; kernel `H♭` ⇒ both removed (free: `D_W(ℓp) − 2D♭(p) = O(τ³)`, §4).

### 1.4 Corollary A (residual, every field)
`D̄^a_WQ − QD_W^{(ℓ)} = −Σ_μ[½(1−γ_μ)ΔT^{a+}_μ + ½(1+γ_μ)ΔT^{a−}_μ]` (`[Q,γ_μ] = 0`; A3 notation) ⇒
`D̄^a_WQ − 2QD♭ = −Σ_μ[P^−_μΔT^{a+}_μ + P^+_μΔT^{a−}_μ] + Q(D_W^{(ℓ)} − 2D♭)`;
`P^∓_μ = ½(1∓γ_μ)` orthogonal, `P^−_μP^+_μ = 0` ⇒ `‖(P^−_μX_μ + P^+_μY_μ)Π‖²_HS = ‖P^−_μX_μΠ‖²_HS + ‖P^+_μY_μΠ‖²_HS` ⇒ (Cauchy–Schwarz over `μ`) `‖Σ_μ(P^−_μX_μ + P^+_μY_μ)Π‖²_HS ≤ dΣ_μ(‖X_μΠ‖²_HS + ‖Y_μΠ‖²_HS)`; (A3) `RZ@P:67` squared:
**`‖Z♭_aΠ_t‖²_HS ≤ (1+θ)(4μ_1)^{-1}[(1+θ')‖Q(D_W^{(ℓ)}−2D♭)Π_t‖²_HS + (1+θ'^{-1})d·Σ_{μ,±}Σ_{b∥μ}(32v_b²ρ̄(X_b^±) + 8v_bs_1(X_b^±))] + (1+θ^{-1})(μ_1/4)N_{μ_1}(H(Ū^a))`.**   (1.2)
`μ_1 = 2^{-1/2}`, adjoint `d = 4`, `n_sn_c = 12`, Lemma HJL_loc (A5): last term `≤ 2.121(1+θ^{-1})#{x: 3w_{Ū^a}(x) > ½}`.
Removed relative to Prop R (`RZ@P:66`): `½V̄^a_pol(1−S̄^a)Q` entirely (coarse `Λ̄_2^a`, `W̄^a`, coarse second-order smoothness), `c_ℓΛ_2` (kept inside `Q(D_W^{(ℓ)}−2D♭)`), gap of the fine `H` (not used), gap of `H(Ū^a)` (excision).
Exact identity: `2Z♭_a − V̄^a_pol(1−S̄^a)Q = D̄^a_WQ − 2QD♭` (A1 (i) for `Ū^a`); (1.2) = Prop R with the coarse sign part deleted at cost `(1+θ)/(4μ_1)` (`≤ 0.354(1+θ)` at `μ_1 = 2^{-1/2}`).

### 1.5 [N] (`r1p.py`, 2D U(1), `N = 30`, 141 rows of `RZ@P:115` + 30 rows `𝓘_5`; `fit.out`, `fitI.out`)
`r_A := ‖Z♭_aΠ‖²·4μ̄/‖(D̄^a_WQ−2QD♭)Π‖²` (`μ̄ = min|specH(Ū^a)| ≥ 0.811`, no excision): `r_A ∈ [0.025, 1.000]`; `= 1.000` (4 digits) for free rows and all `k = 4` lowest-cluster `𝓘` rows.
`‖(D̄^a_WQ − QD_W^{(ℓ)})Π‖²/‖(D̄^a_WQ−2QD♭)Π‖² ≤ 0.165`: the hopping part is subdominant; `‖Q(D_W^{(ℓ)}−2D♭)Π‖²/‖(D̄^a_WQ−2QD♭)Π‖² ∈ [0.962, 1.028]`.

---

## 2. Theorem S (sublattice decomposition; exact, every field)

### 2.1 Identity
`a ∈ {0,…,ℓ−1}^d`, `(J_a^*f)(X) := R(T(ℓX+a))f(ℓX+a)`: `J_a^*J_a = 1`, `Σ_aJ_aJ_a^* = 1`, **`Q = ℓ^{-d/2}Σ_aJ_a^*`** (A2).
`y = ℓX+a`: `(J_a^*T_μ^ℓJ_au)(X) = R(T(y)U^{(ℓ)}_μ(y)T(y')^{-1})u(X+μ̂) = R(Ū_μ(X)g_μ(y))u(X+μ̂)`;
`T_μ^{±ℓ}` preserve the sublattices ⇒ `[H_ℓ, J_aJ_a^*] = 0`, `J_a^*H_ℓJ_a = H(Ūg^{(a)})`, `g^{(a)}_b := g_b(ℓX_b+a)` ⇒ **`J_a^*D_ℓ = D(Ūg^{(a)})J_a^*`**.
`T(ℓX) = 1` ⇒ `g^{(0)} ≡ 1`: offset `0` is `Ū`. `Ū^a_bh_y = Ū_bV_bV_b^{-1}g_b(y) = Ū_bg_b(y)`.
**`Z♭ = Z_sub + Z_ℓ`, `Z♭_a = Z^a_sub + Z_ℓ`,**
`Z_sub := ℓ^{-d/2}Σ_a[D(Ū) − D(Ūg^{(a)})]J_a^*`, `Z^a_sub := ℓ^{-d/2}Σ_a[D(Ū^a) − D(Ū^ah^{(a)})]J_a^*`, **`Z_ℓ := Q(D_ℓ − D♭) = ℓ^{-d/2}Σ_aJ_a^*(D_ℓ − D♭)`**.
`‖Z_ℓΠ‖_HS ≤ ‖(D_ℓ − D♭)Π‖_HS` (`‖Q‖ = 1`); `‖(D_ℓ−D♭)Π‖²_HS = Σ_a‖D(Ūg^{(a)})J_a^*Π − J_a^*D♭Π‖²_HS` (decimation defects).
Free: `g^{(a)} ≡ 1` ⇒ `Z_sub = 0`, `Z_ℓ = Z♭`. `𝓘_ℓ` (`RZ@P:91-93`): `g ≡ 1` ⇒ `Z_sub = Z^a_sub = 0`, `Z♭_a = Z♭ = Z_ℓ`.

### 2.2 Proposition S (sublattice part; Prop L', L'_X)
`‖ℓ^{-d/2}Σ_aB_a‖² ≤ Σ_a‖B_a‖²` (`ℓ^d` terms); `‖[D(Ū)−D(Ūg^{(a)})]J_a^*Π‖_HS = ‖[·]P_a^{1/2}‖_HS`, `P_a := J_a^*ΠJ_a`, `0 ≤ P_a ≤ 1`, `Σ_atrP_a = k`; (A4) (2.2) per `a`, `ε_{a,b} := ‖1 − Ad g_b(ℓX_b+a)‖ ≤ 2‖1 − g_b(ℓX_b+a)‖`:
**`‖Z_subΠ_t‖²_HS ≤ Σ_a(d/(4πμ_0))Σ_bε_{a,b}²ρ̂_{a,b}`,  `ρ̂_{a,b} ≤ 24π/μ_a'`,  `Σ_bρ̂_{a,b} ≤ 2dπtrP_a/μ_a'`**
(`μ_0 = min|specH(Ū)|`, `μ_a' = min|specH(Ūg^{(a)})|`). Drop-in (A4 §2.3): `≤ 4dS'Σ_{a,b}ε_{a,b}²ρ'_{a,b}`, `ρ'_{a,b} ≤ 12S'`, `Σ_{a,b}ρ'_{a,b} ≤ dS'k`. Excision (A5) per `a`: `+ (1+θ^{-1})Σ_ac_X^{(a)}`, `c_X^{(a)} ≤ 6#{x: 3w_Ū(x) > ½} + 6#{x: 3w_{Ūg^{(a)}}(x) > ½}`.
Same with `Ū^a`, `h^{(a)}` for `Z^a_sub`.
In mean [D]: `ε_{a,b}² ≤ 4F_y`, `F_y = ‖1−g_b(y)‖²` (same lasso family as Theorem Z1, `LZ@P:88-91`); per-`(a,b)` weight `12S'` instead of per-`b` ⇒ additive tail `×ℓ^d`, layer-cake level `a → a + d logℓ − log4` (`ab.py` `window_l`: `−5logℓ → −logℓ`), `k`-coefficient prefactor `16 → 4`; `E_0Σ_ac_X^{(a)} ≤ 12ℓ^dV̄p'` (`p'`: sublattice plaquettes, translates of coarse plaquettes, same law).

### 2.3 [N]
Decomposition residual `≤ 2.4·10^{-16}` (141 rows), `≤ 1.5·10^{-16}` (`𝓘_5`); Prop L' per offset: `LHS/RHS ≤ 0.229`; `‖Z_subΠ‖²/Σ_a‖[·]J_a^*Π‖² ≤ 0.640`.
`‖Z^a_subΠ‖²/‖Z♭_aΠ‖² ≤ 0.204`, `‖Z_ℓΠ‖²/‖Z♭_aΠ‖² ∈ [0.791, 1.014]` (non-free rows): `Z_ℓ` carries `Z♭_a`.
(R1') with the constants of `RZ@P:115` (`C_0 = 9.857·10^{-3}`, `C_a = 2.363·10^{-2}`, `C_in = 2.9·10^{-3}`) holds for `‖Z_ℓΠ‖²` on all 141 rows.
Unblocked: `‖(D_ℓ−D♭)Π‖²/‖Z_ℓΠ‖² ∈ [1.01, 87]`; `𝓘_5` rows: `‖(D_ℓ−D♭)Π‖²/k = 1.90·10^{-3}` vs `‖Z_ℓΠ‖²/k = 1.09·10^{-5}` (`A = 1`, `τ = 0.3`): the block average `Q` cancels the first-order decimation defect.

---

## 3. Exact remaining obstruction

### 3.1 Statement
By (1.2), (R1') (any constants, `RZ@P:114`) follows from
**(W_ℓ) `‖Q(D_W^{(ℓ)} − 2D♭)Π_t‖²_HS ≤ C^W_0τ⁴k + Σ_X c(X)ρ̄(X)`,** `c` a local weight of the classes of §3.4.
`D♭Π = Πg(D)Π`: (W_ℓ) is a statement on the low modes only: the blocked low modes solve the `ℓ`-step fine Wilson equation with eigenvalue `2g(λ)`. Local, linear in `Π`, no sign function, no coarse field.

### 3.2 Exact expansion and why termwise bounds fail
(A1) (i), (ii), (iv): **`D_W^{(ℓ)} − 2D♭ = Σ_μ[a_ℓ(T_μ) + iγ_μb_ℓ(T_μ)] − ℓV_pol(1−S) + 2(ℓ−1)DD♭`**.
`‖2(ℓ−1)DD♭Π‖²_HS ≤ 4τ⁴k` (A1, `CO@P:160`).
Free: `Σa_ℓ ≈ ((ℓ²−ℓ)/2)p²`, `2(ℓ−1)DD♭ ≈ −((ℓ²−ℓ)/2)p²`, `1−S = O(p⁴)`: cancellation between first and third terms.
`𝓘_ℓ`, low mode `ψ` with Bloch factor `u(y mod ℓ)`: `a_ℓ(T)ψ = lap^{(ℓ)}ψ − ℓlapψ`, `lap^{(ℓ)}ψ = O(τ²)` (sublattice-constant `u`), `ℓlapψ = O(ℓA)`, `ℓ(1−S)ψ = O(ℓA)` [H]: the `O(ℓA)` parts cancel only through the eigen-equation `D_W − (1−S) = 2DS` (`2DS = D_W − 1 + S` from A1 (i)), whose `S` is nonlocal. Termwise: `RZ@P:77` (`ZS/za ≤ 8.7·10³` on `𝓘_3`).
Equivalent: `D_W^{(ℓ)}ψ − 2ℓλψ` for `Dψ = λψ` (`2D♭ − 2ℓD = −2(ℓ−1)DD♭`); `T^{±ℓ}ψ − ψ = Σ_{j<ℓ}T^{±j}(T^{±1}−1)ψ`: the Bloch parts of `(T−1)ψ` (size `O(A)`) must telescope along straight runs to `O(A)` (not `O(ℓA)`); the line-holonomy parts are the lassos `g_b(y)` (λ-class, §3.4). Proof of this telescoping = homogenization of overlap low modes: not available (`SO@P:69` (5.1) gives `⟨−Δ⟩` to first order in `t²`, not second-order smoothness).

### 3.3 [N] constants for (W_ℓ) and for the proved bound (1.2) (`fit.out`, `fitI.out`; `C_0` = sup over free rows of `·/(kτ⁴)`)
| quantity | `C_0` | `C_a` (`ΣW̄^{a2}ρ̄`, non-`𝓘`) | `C_g` (`Fg := Σ_{a,b}ε_{a,b}²ρ_a`, non-`𝓘`) | `C_in` (`τ²Σω^{in2}ρ̄`), `𝓘_3` / `𝓘_5` | `C_1` (`τ²Σω^{in}ρ̄`), `𝓘_3` / `𝓘_5` |
|---|---|---|---|---|---|
| `‖Z♭_aΠ‖²` | `9.86·10^{-3}` | `2.36·10^{-2}` | `2.27·10^{-2}` | `2.79·10^{-3}` / `4.32·10^{-3}` | `3.23·10^{-3}` / `4.82·10^{-3}` |
| (1.2) main, `‖(D̄^a_WQ−2QD♭)Π‖²/(4μ̄)` | `1.05·10^{-2}` | `7.86·10^{-2}` | `8.81·10^{-2}` | `2.77·10^{-3}` / `4.32·10^{-3}` | `3.21·10^{-3}` / `4.82·10^{-3}` |
| (W_ℓ), `‖Q(D_W^{(ℓ)}−2D♭)Π‖²` | `4.20·10^{-2}` | `0.251` | `0.329` | `1.11·10^{-2}` / `1.73·10^{-2}` | `1.28·10^{-2}` / `1.93·10^{-2}` |
| unblocked `‖(D_W^{(ℓ)}−2D♭)Π‖²` | `4.35·10^{-2}` | `1.55` (`W̄_max`: `0.266`) | `0.332` | `1.52·10^{-2}` / `3.51` | `1.76·10^{-2}` / `0.397` |

(1.2) main term with its own `𝓘_3` constants: 0 violations in the 141 rows; `𝓘_5` rows need `C_in = 4.32·10^{-3}`. `𝓘_5` rows: decomposition residual `≤ 1.5·10^{-16}`, `r_A = 1.000`, `μ̄ = 1.000`. `ℓ`-dependence of `C_in` (blocked) `3 → 5`: `×1.55`; unblocked `C_1`: `×22.6`.

### 3.4 Chain classes for the weight `c` in (W_ℓ) [D] (`cls.py`, `cls.out`; (A2) budget `(ε/16)(1−δ)η²τ²` per unit `k`, Orlicz layer cake `FB@P` Lemma 4.2, tail fixed point `L`)
- (H1) `c = C·τ²·r`, `r` = block mean of fine chord² (`ψ_1`-scale `b = 6·0.5/λ`, conditional single-plaquette (GI)-type tail) or box-gauge potential² (`b = 9.48/λ`, proxy from `box_gauge`): admissible iff `C ≤ C^{H1}_max·ε(1−δ)η²`, `C^{H1}_max = 3.2·10^{26}, 3.8·10^{30}, 2.6·10^{35}` (`logβ = 69.5, 79, 90.25`; `ℓ = 3^{23}, 3^{26}, 3^{30}`; `t = 0.999β^{-1/2}`) vs `ℓ² = 8.9·10^{21}, 6.5·10^{24}, 4.2·10^{28}`, `ℓ⁴ = 7.9·10^{43}, 4.2·10^{49}, 1.8·10^{57}`: any `C ≲ ℓ²` admissible, `ℓ⁴` not.
- (H0) `c = C·r` (no `τ²`): `C^{H0}_max = 1.8·10^{18}, 1.2·10^{21}, 7.0·10^{24}` `< ℓ²`: `C = O(1)` admissible, `C ≍ ℓ²` not (this is Prop R's `(ℓ/2)²TrΠW²Π`, `W = 30m`, `RZ@P:75`).
- (Λ) lasso weights (`Fg`, `v_bρ̄`, `v_bs_1`, `v_b²ρ̄`): same family as Theorem Z1_X (`F_y`), enter `t_λ` (`ab.py` `window_l`), prefactor ratio to Theorem Z1 `≈ 1.41C_g(1+θ)/256` with `a → a + d logℓ`.
- (C) `C_aΣW̄^{a2}ρ̄`: coarse plaquettes, perimeter tail (`CE@P:121` form) ⇒ λ-class with `ℓ`-gain; `W̄^a` does not occur in (1.2).
⇒ sufficient for the chain: (W_ℓ) with `c ∈` (H1) with coefficient `≤ ℓ²` (or (H0) with `O(1)` coefficient) + (Λ) + (C). The second-order form `τ²ω^{in2}` of (R1') is not needed.
[H] caveat: on `𝓘_ℓ` with sub-block-coherent flux the Bloch potential `φ = Δ^{-1}F` grows like `ℓ²A` (2D) at fixed plaquette amplitude `A`; the weight `ω^{in}` (local plaquette mean) can then carry `ℓ`-growing coefficients (unblocked `C_1`: `×22.6` for `ℓ = 3 → 5`); the natural weight is the box-gauge potential `a_r²` (`SO@P:62-69`), class (H1). Not resolved at `ℓ ≤ 5`.

### 3.5 Proved / not proved
Proved (every field, every `t`, every `ℓ`): Lemma 1.1, Theorem A, (1.1), Corollary A (1.2) incl. excision; Theorem S, Proposition S; the reduction (R1') ⟸ (W_ℓ) with `C(R1') = (1+θ)(1+θ')(4μ_1)^{-1}C(W_ℓ)` plus Lemma H terms plus excision defect.
Not proved: (W_ℓ) for any nonflat field class with constants uniform in `ℓ`; flat (pure gauge) fields: (W_ℓ) = free value (gauge covariance of `D_W^{(ℓ)}`, `D♭`, `Q`).

---

## 4. Window (`ab_r1p.py`, `win.out`)

Only new constant entering the existing chain: excision defect of (1.2), `(μ_1/4)·12 = 2.121` per bad coarse site of `Ū^a` (bad sites counted by `CE@P:105` (4.1)); shared with Theorem Z1_X's `6` in the defect budget `(ε/16)(1−δ)η²τ²Vt⁴`: `p_req → p_req·6/8.121` (`ab.py` `lpreq`: `log(6(1+θ_X^{-1})) → log(8.121(1+θ_X^{-1}))`; nothing else changed).
Result: identical to `FB@P:118-124` for all four routes and both `(εδ,θ)`: first `logβ = 69.50 / 72.75 / 76.00 / 79.00` (`εδ = 0.5`, `θ = 30`; `ℓ = 3^{23..26}`), `83.00 / 86.25 / 89.50 / 90.25` (`εδ = 0.05`, `θ = 10`); lower ends `t_def` unchanged. (R1') of `FR@P:221` replaced by (W_ℓ) (§3.1) with weights in §3.4 classes; no constant of (W_ℓ) in these classes moves `t_λ`, `t_def`, `t_{S1}` at the window `ℓ` (§3.4 margins `≥ 10^4`).

---

## 5. Runs (`guard_v2.sh`: `python3 -I -B`, one thread, kill at 700 MB RSS / 115 s wall; one process at a time)

| command | output | wall | peak RSS |
|---|---|---|---|
| `r1p.py 30 3,5 1 free 0 1 0.15,0.2,0.3,0.4,0.5` | `free30.out` | 6 s | 398 MB |
| `r1p.py 30 3 2 intra {0.5,1.0} 1 0.15,…,0.5` | `intra30_a05.out`, `intra30_a10.out` | 6 s | 405 MB |
| `r1p.py 30 3 {8,9} intra_rand {0.5,1.0} 4 0.15,…,0.5` | `ir05.out`, `ir10.out` | 24 s | 471 MB |
| `r1p.py 30 3,5 {4,5,6} {perim .06, area .1, smooth .1} 4` | `p06.out`, `a10.out`, `s10.out` | 24–25 s | 472 MB |
| `r1p.py 30 3,5 7 flux 2 1` | `f2.out` | 7 s | 399 MB |
| `r1p.py 30 5 12 intra {0.5,1.0} 1 …`; `r1p.py 30 5 {10,11} intra_rand {0.5,1.0} 4 …` | `i5_a05.out`, `i5_a10.out`, `ir5_05.out`, `ir5_10.out` | 6 / 25 s | 428 MB |
| `fit.py`, `fitl.py`, `fitI.py`, `cls.py` (arithmetic) | `fit.out`, `fitl.out`, `fitI.out`, `cls.out` | ≤ 1 s | — |
| `ab_r1p.py win R3=768:0.1549333902 RH2b=768:1.8797 RH1x=256:4.3498 RH1=256:9.673` | `win.out` | 4 s | 29 MB |
Fields, seeds, `τ` lists as `RZ@P:127-131` (same rows reproduced: free `za/(kτ⁴)` sup `9.8555·10^{-3}`, `𝓘_3` `C_in = 2.789·10^{-3}`). Largest array `1800×kmax` complex plus the fine overlap `1800²` complex (52 MB).
