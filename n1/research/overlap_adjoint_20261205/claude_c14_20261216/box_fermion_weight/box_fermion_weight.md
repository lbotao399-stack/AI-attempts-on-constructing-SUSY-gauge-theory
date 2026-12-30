Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 722d085. Distinct (non-Anthropic) analytic review requested.

# Box fermion weight (F_B,p) at fixed L: exact identities, homogeneous-zero lower bound, flux counterexample family, averaged replacement

Keys. `P` = `722d085d9870f4e4a9e5e0b41cf2ae0b1925fead` (PR #600 head, read-only clone). `CC` = `n1/research/overlap_adjoint_20261205/claude_c14_20261216/`. `GD` = `CC/gaussian_domination_gauge.md`, `FM` = `CC/fibre_moment.md`, `SLF` = `CC/single_link_fibre/single_link_fibre.md`, `BL` = `CC/bernstein_locality/bernstein_locality.md`, `LW` = `CC/local_wegner/local_wegner.md`, `ZL` = `CC/zeta1_logmoment/zeta1_logmoment.md`, `PZ` = `CC/peierls_zeta1/peierls_zeta1.md`, `TL` = `CC/toron_lemmas/toron_lemmas.md`, `AR` = `CC/annealed_reduction.md`. All read at `P`.
[N] numerical, [H] heuristic, unmarked = proved here or imported. Scripts/outputs in `c14/FB/`: `fb2d.py`, `fb4d.py`, `tab.py`, `guard.sh` (copy of `c14/Fa/guard.sh`); outputs `*.out`, `*.err` (time, RSS), samples `lf_*.npy`.

## 0. Imported (read at P)

- (I1) `GD@P:132-136`: `ρ_B := dμ_0(·|out)/dμ_β(·|out) = p_0/E_β[p_0|out]`; Hölder `E_0[e^{⟨s,a⟩}|out] ≤ ‖ρ_B‖_{L^p(μ_β(·|out))}exp(qσ_G²⟨s,Gs⟩/(2β)+K_0/q)`; (F_B,p) `sup_out‖ρ_B‖_p ≤ K_F`; `p_0` non-local, `μ_β` Markov (`:131`).
- (I2) `FM@P:25-31` (Theorem 1): `p∋e` admitted ⇒ `sup_{F_e}Ω_e/inf_{F_e}Ω_e ≤ e^{β/4800}`, `M` links: `e^{Mβ/4800}`; `FM@P:32`: on `B_T`, `e^{β/4800} = N^{6.33·10^{−5}+o(1)}`. `FM@P:45` (Prop 2(a)). `FM@P:91-94` (Prop 5). `FM@P:120-129` (§4.4 `k`-quartet model, `logΦ^w ≈ 8.4√k`).
- (I3) `SLF@P:54-70` (Theorem A, (A1)–(A3)); `SLF@P:80` (`M` links: `d = 3M`, `A_κ → 4dκ_0(1−1/κ)/j_0^M`, `κ_0 < 2.54`); `SLF@P:84-89` (Prop C: zero of order `q` at `U_0 ∈ F̄` ⇒ `B ≥ q log κ_0`); `SLF@P:169-171` (§8.3: single-link (F_B,p) ⇐ `sup_env(s^w_F,B_e) < ∞`; box: no `L`-independent constant).
- (I4) `BL@P:25-30` (Lemma L); `BL@P:97-115` (Prop R: abelian flux `n`, `k = 2|n|`, `ν = 0`, admitted iff `|n| < 1.3263·10^{−3}N²`; `dim ker D = 8|n|` given (R4), [N] at `N = 28, 40`); `BL@P:117-129` (§3.3 [N]: one link lifts `≤ 1` quartet, `4k−4` persist, `f_e ≡ 0`); `BL@P:134`: `‖D(U)−D(U^{flux})‖ ≤ 4√2ε`, `ε := max_l‖AdU_l−AdU_l^{flux}‖` ⇒ `p_0(U) ≤ (32ε²)^k`; Wilson factor `e^{−2π²βn²N_3T/N²}` (`BL@P:99`).
- (I5) `LW@P:44-47` (Lemma L'), `:57-64` (Cor 2.3, first moment of `B_e`), `:72-74` (§2.5, tail exponent `a ≈ 3.4` [N, toy]), `:98-100` (§4.2), `:124-131` (Theorem 6.2: (LR_γ), (T_ρ̄), (LW_λ) ⇒ (B_p), `t = pa_1`).
- (I6) `ZL@P:84-88`: index change by `S` ⇒ `M > 4800(9π²/5−2η) ≈ 85273`; `ZL@P:97`: then `F̄_S` disconnected. `AR@P:90`: single-link fibre convex, `ν` constant.
- (I7) `GD@P:116-125` (§3.4): `κ_w = 240²Φ_w''(0)/2 = 118083`, `−log w` convex increasing in the chord [N]; `λ := β + 2κ_w`.
- (I8) `PZ@P:126` (d) [H]: nonlocal near-zero pair; only an in-mean statement can hold. `TL@P:160-163`: (P1)–(P3) under `μ_c` need (F_B,p) or a replacement.

Notation. Box `B`, `M` := number of box links, `d := 3M`. `out` fixed; `F_B` = admitted box fibre; `ν := μ_β(dU_B|out)`; `f(U_B) := p_0(U_B,out)`; `ν^w` = same with `W_β → w`. `R_p(f;ν) := ‖f/E_νf‖_{L^p(ν)}` (`= ‖ρ_B‖_{L^p(μ_β(·|out))}`). `Φ_B := sup_{F_B}f/E_νf`. `p_0 = ∏_lσ_l²`, `σ_l` = quartet singular values of `D`.

---

## 1. Exact identities (proved)

(1.1) `R_p^p = E_νf^p/(E_νf)^p`; `R_p(cf) = R_p(f)`, `c > 0`.
(1.2) `E_νf^p ≤ (sup f)^{p−1}E_νf` ⇒ **`1 ≤ R_p ≤ Φ_B^{1−1/p}`**.
(1.3) `μ_0(dU_B|out) = ρ_Bν` ⇒ `E_0[ρ_B^{p−1}|out] = E_ν[ρ_B^p] = R_p^p` ⇒ **`E_0[R_p^p] = E_0[ρ_B^{p−1}]`** (`ρ_B` evaluated at the field).
(1.4) Lifting lemma. `f = ∏_{j=1}^k(a_j+g_j)`, `a_j ≥ 0` constants, `g_j ≥ 0`, `g_S := ∏_{j∈S}g_j`, `g_∅ = 1`:
`f = Σ_Sa_{S^c}g_S` (`a_{S^c} := ∏_{j∉S}a_j`), Minkowski ⇒ `‖f‖_p ≤ Σ_Sa_{S^c}‖g_S‖_p ≤ max_SR_p(g_S)·Σ_Sa_{S^c}‖g_S‖_1 = max_SR_p(g_S)‖f‖_1`
⇒ **`R_p(f) ≤ max_{S: E g_S>0}R_p(g_S)`**. `k = 1`: `R_p(a+g) ≤ R_p(g)` for every `a ≥ 0`.
Reading: lifting the base of near-zero factors never raises `R_p` above the exact-zero sub-products; one near-zero quartet with `σ² = a + g` gives `R_p ≤ R_p(g)`, independent of `a` (scale invariance).

## 2. Lower bound at a homogeneous zero (Lemma H, proved)

Chart `φ: F_B → K ⊂ ℝ^d`, `φ(U_0) = 0`, `K` star-shaped about `0`, `ρ_θ := sup{s: sθ ∈ K}`. `ν = p(z)dz`. Hypotheses:
(H1) `f(sθ) = s^{2q}a(θ)e^{h(sθ)}`, `a ≥ 0`, `|h| ≤ η` on `K`;
(H2) `C_1 := sup_θsup_{0≤s≤s'<ρ_θ}p(s'θ)/p(sθ) < ∞` (`C_1 = 1`: `p` radially nonincreasing).
**`R_p(f;ν) ≥ e^{−2η}C_1^{−1}R(q,d,p)`, `R(q,d,p) := (1+2q/d)(1+2qp/d)^{−1/p}`.**
Proof. `p_(sθ) := inf_{s'≤s}p(s'θ)1_{s<ρ_θ}` nonincreasing, `p_ ≤ p ≤ C_1p_` (H2). Layer cake: `p_(sθ) = ∫1_{s<t}dm_θ(t)`, `m_θ ≥ 0` ⇒ `p_dz = ∫dθ∫dm_θ(t)(t^d/d)λ_{θ,t}`, `λ_{θ,t}` = law `ds^{d−1}t^{−d}ds` on `{sθ: s<t}`.
`f_0 := s^{2q}a(θ)`: `E_{λ_{θ,t}}s^α = dt^α/(d+α)` ⇒ `E_λf_0^p = a^pt^{2qp}d/(d+2qp) = R^p(E_λf_0)^p`.
Mixture, Jensen (`x^p` convex): `∫f_0^pp_ ≥ R^p(∫f_0p_)^p/(∫p_)^{p−1} ≥ R^p(∫f_0p_)^p` (`∫p_ ≤ 1`).
`E_νf^p ≥ e^{−pη}∫f_0^pp_`, `E_νf ≤ e^ηC_1∫f_0p_` ⇒ `R_p^p ≥ e^{−2pη}C_1^{−p}R^p`. ∎
Growth: `R(q,d,p) ~ p^{−1/p}(2q/d)^{1−1/p} → ∞` (`q → ∞`, `d`, `p` fixed).
Gaussian form. `ν = N(0,Σ)`, `f ≥ 0` `2q`-homogeneous: `z = Σ^{1/2}u`, `|u|²~χ²_d` independent of `û`, `E|u|^{2m} = 2^mΓ(d/2+m)/Γ(d/2)`, Jensen in `û` ⇒
**`R_p ≥ R_G(q,d,p) := [Γ(d/2+qp)/Γ(d/2)]^{1/p}/[Γ(d/2+q)/Γ(d/2)]`**, independent of `Σ` (in particular of the overall scale `λ^{−1}`); `log R_G ≈ q log p` for `q ≫ d`.
[N] `tab.out`: `d = 96` (`2⁴` box), `p = 2`: `log R = 0.032, 0.198, 0.617, 1.218` and `log R_G = 2.04, 19.5, 127, 629` at `q = 16, 64, 256, 1024`.

## 3. Zero order of f at a box-fibre point

### 3.1 Upper bound (proved; `FM@P:91-94` with `BL@P:134`)
`U_0 ∈ F̄_B`, `dim ker D(U_0) = 4k`, `ε(U) := max_{l∈B}‖AdU_l−AdU_{0,l}‖`: Weyl ⇒ `4k` singular values `≤ 4√2ε`, others `≤ 1` ⇒ **`f(U) ≤ (32ε(U)²)^k`**: order `≥ 2k` at `U_0`.
Prop C (`SLF@P:84-89`, same Jensen step on the `M`-link discs) ⇒ **`B_B ≥ 2k log κ_0`** whenever `f ≢ 0` on `F_B`.

### 3.2 Chiral selection (proved)
`[γ_5, D^†D] = 0` ⇒ `ker D(U_0)` has a chiral basis; `ψ ∈ ker`, `γ_5ψ = sψ` ⇒ `εψ = −γ_5ψ = −sψ` (`ε = sign H`). `ε² = 1` ⇒ `ε∂ε + ∂εε = 0` ⇒ `⟨φ,(ε∂ε+∂εε)ψ⟩ = −(s+s')⟨φ,∂εψ⟩ = 0`; `∂D = ½γ_5∂ε` ⇒
**`⟨φ,∂Dψ⟩ = 0` for `φ, ψ ∈ ker D(U_0)` of equal chirality.**
2D toy flux kernel: colour `e_±` (charge `±2`), each of one chirality (`BL@P:105-113`: `ind = ∓2n = ∓dim ker`); `∂H` changes adjoint charge by `0, ±2` (`ad(iy·σ)`), `e_+ ↔ e_−` needs `4` ⇒ first-order effective matrix on the kernel `= 0` ⇒ lift `∝ |z|²`, order `4` per quartet [N below]. 4D flux kernel: both chiralities in each `e_±` sector (`BL@P:100`, two `σ_{34}` copies) ⇒ first order allowed, order `2` per quartet.

### 3.3 Numerics: a fixed box lifts all k quartets [N]
Flux environments of `BL@P:98` (non-admitted sizes, same structure), `out` = flux off the box, `U_0` = flux on the box, rays `U_l = exp(isθ_l·σ)U_{0,l}`, `θ ∈ S^{d−1}` random, exponent `= Δlog f/log 2` between `s = r/4, r/2, r`, `r = 0.05`.
4D (`fb4d.py`, Wilson `r=1`, mass `−1`, antiperiodic spin direction 4, box `2⁴` sites, links with both endpoints in the box, all directions, `M = 32`, `d = 96`):

| lattice, `n` | `k` (sv `<10^{−8}` at `U_0`)/4 | `min|H|` | exponents (rays) | lifted sv at `s = r` (one per quartet) |
|---|---|---|---|---|
| `6²×2²`, 1 | 2 | 0.821 | 3.998 3.997 / 4.003 4.007 | `3.0·10^{−6}`, `1.9·10^{−4}` |
| `6²×2²`, 2 | 4 | 0.628 | 7.990 7.981 / 8.004 8.008 | `3.5·10^{−7}` … `4.5·10^{−4}` |
| `7²×2²`, 3 | 6 | 0.589 | 11.968 11.935 | `3.8·10^{−8}`, `1.8·10^{−6}`, `7.1·10^{−6}`, `1.9·10^{−5}`, `1.2·10^{−4}`, `5.1·10^{−4}` |

2D toy (`fb2d.py`, SU(2) adjoint, `γ = (σ_1,σ_2)`, antiperiodic spin direction 2, box `2×2` sites, `M = 4`, `d = 12`):

| `N`, `n` | quartets at `U_0` | exponents (3 rays) | lifted sv at `s = r` |
|---|---|---|---|
| 12, 1 | 1 | 4.01–4.03 | `2–7·10^{−7}` |
| 12, 2 | 2 | 7.98–8.06 | `2–3·10^{−9}`, `0.7–2·10^{−6}` |
| 12, 3 | 3 | 12.01–12.07 | `0.6–1.6·10^{−10}` … `1.2–3.8·10^{−6}` |
| 12, 4 | 4 | 15.99–16.14 | `0.2–3·10^{−11}` … `1.5–5.8·10^{−6}` |
| 16, 6 | 6 | 23.4–24.9 | `1.3–1.8·10^{−15}` (round-off floor) … `2–4·10^{−6}` |

Readings [N]: exponent `= 2k` (4D), `= 4n` (2D, §3.2); every quartet lifted (`f ≢ 0`, no persisting kernel), in contrast to one link (`BL@P:117-129`: `≤ 1` lifted, `f_e ≡ 0`); lifted singular values geometric in rank (tail coupling); `f(sθ) = s^{2k}a(θ)e^{O(s)}` on `s ≤ 0.05` (H1 with `η` small).

### 3.4 L^p ratio, 2D toy [N] (`ν` uniform on `∏_l{|z_l| ≤ r}`: convex, `C_1 = 1`; `S = 150`, bootstrap sd in brackets)

| `n` (`q = 2n`) | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| `log R_2` | 0.426 (0.040) | 1.070 (0.160) | 1.120 (0.098) | 1.984 (0.254) |
| `log R_4` | 0.934 (0.071) | 2.060 (0.253) | 2.002 (0.161) | 3.182 (0.376) |
| Lemma H `log R(q,12,2)` | 0.032 | 0.087 | 0.142 | 0.198 |

Outside noise `δ` (iid `exp(iδg·σ)` off the box, `n = 2`, same fibre samples): `log R_2 = 1.070, 1.070, 0.986, 0.441, 0.313` at `δ = 0, 10^{−6}, 10^{−4}, 10^{−3}, 10^{−2}`: continuous at `δ = 0`, decreasing in the base lift (1.4).

## 4. (F_B,p) at fixed L

### 4.1 Sufficient (proved; `SLF@P:54-80`, `FM@P:25-31`)
(1.2), Theorem A (`M` links) with `ν^w`, Theorem 1:
**`R_p ≤ Φ_B^{1−1/p} ≤ [e^{Mβ/4800}·8s^w_B·exp(a_1^{(M)}(s^w_B)B_B)]^{1−1/p}`** ⇒ (F_B,p) ⇐ `sup_out(s^w_B, B_B) < ∞` (constants depend on `L`, `p`, and on `β` through `e^{Mβ/4800}`).

### 4.2 sup_out B_B = ∞ (proved given (R4) and f ≢ 0)
Admitted flux outsides `out_n` (`BL@P:97-115`): `|n| < 1.3263·10^{−3}N²`, `k = 2|n|`, `dim ker D(U_0) = 4k` given (R4). 3.1 ⇒ `B_B ≥ 4|n|log κ_0 → ∞` along `N → ∞`, whenever `f ≢ 0` on `F_B` ([N] 3.3 for `k ≤ 6`). The route 4.1 cannot give a uniform `K_F`.

### 4.3 Counterexample family (conditional)
`out_n` as in 4.2, `B` of fixed side, `U_0` = flux on `B`. Given
(C1) (R4) for all admitted `(N,n)` ([N] `N = 28, 40`; `BL@P:115`);
(C2) the box lifts all `k` quartets at first order: (H1) with `2q = 2k`, `η ≤ η_0` independent of `n` ([N] 3.3, `k ≤ 6`, non-admitted sizes);
(C3) (H2) for `ν` about `U_0` with `C_1 ≤ C_1(L,β)` independent of `n` ([H]: `p = J∏_{p∋B}W_β(U_p)`, `W_β` decreasing in the chord (`GD@P:124`); along a ray a chord can decrease only while `s ≲` chord at `U_0` `= 2sin(π|n|/N²)`; with `|n| ≤ 10^{−4}N²` the increase of `log W_β` there is `≤ sup|(log W_β)'|·O(|n|/N²)` per plaquette, `≤ 6M` plaquettes);
Lemma H ⇒ **`‖ρ_B‖_{L^p(μ_β(·|out_n))} ≥ e^{−2η_0}C_1^{−1}(1+2k/d)(1+2kp/d)^{−1/p} → ∞`** (`k = 2|n| ~ N²/377`, `d = 3M` fixed); in the collar-Gaussian approximation (§5) the bound is `R_G(k,d,p)`, `log R_G ≈ k log p`.
Open neighbourhoods: `f^{out} → f^{out_n}` uniformly on `F_B` and `ν^{out} → ν^{out_n}` as `out → out_n`, `E_νf^{out_n} > 0` ⇒ `R_p` continuous at `out_n` ([N] 3.4, `δ`-scan).
**(F_B,p) is false for every fixed `L` (and every fixed `β`), given (C1)–(C3).** The single-link analogue fails differently: `f_e ≡ 0` on the flux fibres (`BL@P:129`), so the flux family is outside the single-link env-support while it is inside the box env-support.
Index: `M ≤ 4L⁴ ≪ 85273` ⇒ no index change on `F_B` (`ZL@P:84-88`); the divergence is not an index effect.

## 5. The β-factor

(5.1) Proved. `ν = Ων^w/E_{ν^w}Ω`, `Ω = ∏_{p∋B}e^{(β/2)TrU_p}`:
`R_p(ν)^p = E_{ν^w}[Ωf^p](E_{ν^w}Ω)^{p−1}/E_{ν^w}[Ωf]^p ≤ Ω_max^pE_{ν^w}f^p/(Ω_min^p(E_{ν^w}f)^p)` ⇒ **`R_p(ν) ≤ (Ω_max/Ω_min)R_p(ν^w) ≤ e^{Mβ/4800}R_p(ν^w)`**.
(5.2) Not intrinsic. Near flat, `−log W_β(U) = const + (κ_w + β/2)‖1−U‖² + O(chord⁴) = const + (λ/2)chord² + …` (`GD@P:124`; `(β/2)TrU = β − (β/2)‖1−U‖²`): Wilson and collar enter through the same quadratic form `Q_0` in the box links ⇒ Gaussian approximation `ν ≈ N(U_*, (λQ_0)^{−1})`, shape `β`-independent; Lemma H Gaussian form: `R_p` at a homogeneous zero is independent of the scale, hence of `β` [H for the Gaussian approximation; `Φ_w''` varies `3.4–7.4` on `v ≤ 1`, `GD@P:124`]. Fixed `out`, `f` real-analytic: `β → ∞` ⇒ `R_p → ‖P_q‖_{L^p(γ)}/‖P_q‖_{L^1(γ)}` (`P_q` leading homogeneous part of `f` at the Wilson minimiser, `γ` Gaussian), finite [H, Laplace]. The `β`-dependence is through `λ^{1/2}·`(distance of the minimiser to the zero set), bounded in both limits; `e^{Mβ/4800}` is the sup/inf artefact of (5.1).

## 6. Averaged replacement

### 6.1 Statement and downstream use (proved)
**(F̄_B,p): `E_0[ρ_B^{p−1}] = E_0[‖ρ_B‖^p_{L^p(μ_β(·|out))}] ≤ K̄_p`**, uniform in `N`, `β` along `B_T` ((1.3)).
`G_q(out) := (E_β[e^{q⟨s,a⟩}|out])^{1/q}`: `E_0e^{⟨s,a⟩} = E_0[E_ν[ρ_Be^{⟨s,a⟩}]] ≤ E_0[R_pG_q] ≤ sup_outG_q·(E_0R_p^p)^{1/p}`
⇒ **`E_0e^{⟨s,a⟩} ≤ K̄_p^{1/p}exp(qσ_G²⟨s,Gs⟩/(2β) + K_0/q)`** provided G holds for every `out` (`GD@P:133`), `q = p/(p−1)`.
If G holds only on an `out`-event `𝒢`: `μ_0(out ∉ 𝒢) = E_β[E_β[p_0|out]1_{𝒢^c}]/Z_0` (tilt by the non-local `E_β[p_0|out]`) is not controlled by `μ_β(𝒢^c)`: out-uniform G is required. `p → 1`: variance factor `q = p/(p−1)`. Same for (P1)–(P3) under `μ_c` with `p_c` (`TL@P:163`).

### 6.2 Sufficient conditions (proved reduction)
(1.2), 4.1 ⇒ `E_0[ρ_B^{p−1}] ≤ E_0[Φ_B^{p−1}] ≤ e^{(p−1)Mβ/4800}E_0[(8s^w_B)^{p−1}exp(tB_B)]`, **`t := (p−1)a_1^{(M)}`**: an exponential `μ_0`-moment of `B_B` at rate `→ 0` as `p ↓ 1` (single-link (B_p) needs rate `pa_1 ≥ 7.786p`, `LW@P:131`).
Lemma L box form (`BL@P:25-30` steps use only `‖Δ‖ ≤ ε < g`, `rank Δ ≤ r_Δ`, `LW@P:52`) + Theorem 6.2 of `LW@P:124-131` with `t = (p−1)a_1^{(M)}`: needed `μ_0(N^*_B ≥ k) ≤ C_Re^{−γk log k}`, `γ > 24t`; `E_0(1+½c_Br^*_B)^{12tN^*_B} < ∞`; `E_0e^{3.403tR^*_B} < ∞` — all rates `∝ p−1`. [H] (`LW@P:72-74`, toy tail exponent `a ≈ 3.4` of `r_max`): middle condition with `N^*_B = 1` iff `12t < a`, i.e. `p − 1 < a/(12a_1^{(M)})`.
By (1.4) the intrinsic charge of an isolated lifted quartet is bounded independently of its base value; the counterexample outsides of 4.3 enter `E_0` with `p_0 ≤ (32ε²)^k` on their `ε`-neighbourhood (`BL@P:134`) and Wilson weight `e^{−2π²βn²N_3T/N²}` (`BL@P:99`), and `R_p` is large only within the weakest tail lift (geometric hierarchy, 3.3) [N]. Consistent with `PZ@P:126` (d): in-mean only.
First moment (same steps as `LW@P:58-63`): `Σ_xP_{B+x} = |sites(B)|·1` ⇒ `Σ_xQ_{B+x} = |sites(B)||H|^{−1}` ⇒
`E_0𝒢'_B = |sites(B)|V^{−1}E_0tr(|D|^{−1}|H|^{−1}) ≤ √2|sites(B)|V^{−1}E_0tr|D|^{−1} ≤ 4√2|sites(B)|[3 + (R_1−L_1) + E_0Y]`, `𝒢'_B := tr(|D|^{−1}Q_B)`;
with the box form of Lemma L' (`S = ∅`): `E_0B_B ≤ (r^B_Δ/4)c'_BE_0𝒢'_B` (`r^B_Δ`, `c'_B`: box constants in the `κ_0 < 2.54` regime, not evaluated here).
Status: (F̄_B,p) not proved; exponential moments at rate `t`: open.

## 7. Runs (`guard.sh`: `python3 -I -B`, one thread, kill at 900 MB RSS / 115 s; one process at a time)

| command | output | time | max RSS |
|---|---|---|---|
| `fb2d.py 12 n 2 0.05 0 1 -3`, `n = 1..4` | `ray_N12_n{1..4}.out` | 5.1–5.5 s | 174 MB |
| `fb2d.py 16 6 2 0.05 0 1 -2` | `ray_N16_n6.out` | 14.3 s | 428 MB |
| `fb2d.py 12 n 2 0.05 0 1 150`, `n = 1..4` | `mc_N12_n{1..4}.out`, `lf_*.npy` | 56–59 s | 174 MB |
| `fb2d.py 12 2 2 0.05 δ 1 150`, `δ = 1e-6,1e-4,1e-3,1e-2` | `mcd_n2_*.out`, `lf_*.npy` | 25–27 s | 174 MB |
| `fb4d.py 6,6,2,2 n 2,2,2,2 2,2,0,0 0.05 2`, `n = 1,2` | `r4d_n{1,2}.out` | 14.6 s | 307 MB |
| `fb4d.py 7,7,2,2 3 2,2,2,2 2,2,0,0 0.05 1` | `r4d_N7n3.out` | 18.9 s | 514 MB |
| `tab.py` | `tab.out` | 0.2 s | 34 MB |
