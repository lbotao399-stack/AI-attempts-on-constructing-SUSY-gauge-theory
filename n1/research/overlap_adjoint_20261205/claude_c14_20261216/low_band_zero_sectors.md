Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input main cb7d6c68d83ecc5e92b9ce64de56eda02922084f. Distinct (non-Anthropic) analytic review requested.

# Low band and zero sectors: Sub-problem B restated, ζ_h, partial bounds on E_0Y

Keys. `M` = main `cb7d6c68d83ecc5e92b9ce64de56eda02922084f`. `P` = PR #600 head `f92c07c25ae6536a4db246e1012b191d1126d039` (= `M` + five added files under `OA/claude_c14_20261216/`; no other file differs). `OA` = `n1/research/overlap_adjoint_20261205/`. `FT` = `OA/claude_c14_20261216/fine_tags_one_variable.md@P`, `KR` = `OA/claude_c14_20261216/kappa_regime.md@P`.
[H] = heuristic, not proved. [J] = imported, proof not re-derived here. Unmarked = derived here from [J].

## 0. Imported statements

- [J1] `OA/gauge_weight.md@M:74-77,203-205`: every field of nonzero gauge density has `‖1−U_p‖<1/120` for all p; no topological sector is imposed; on the open set `Ω={‖1−U_p‖<1/100 ∀p}` one has `H²>(2/5)1`, D smooth.
- [J2] `OA/full_source_legendre_axial_dec07.md@M:18`, `OA/nonabelian_center_index.md@M:7-11,66` (untwisted `B=0`): `ν=Tr[chir(1−D)]∈4ℤ`; each chiral nullity `n_±` is even; `ν=n_+−n_-`; accidental kernels (`n_+=n_->0`) are not excluded.
- [J3] `OA/cubical_index_action.md@M:3-17` (Codex derivation, internal AI reviews only): `E=Σ_p(1−Tr U_p/2)` (each unoriented plaquette once), cell energies `E_K`, `Σ_K E_K=E`; gauge-invariant `q_K` with `2π²|q_K| ≤ (10/9)E_K`, `|Σ_K q_K|=|ν|/4`; hence `E ≥ (9π²/5)|ν|/4`. Continuum value `2π²|ν|/4` (`:93`).
- [J4] `OA/local_index_change_probability.md@M:5,17-36`: connected edge set S, `|S|=M`, exterior fixed, region R, low filling `U_0` (`E_R(U_0)≤η`); for any admitted completion U with `ν(U)≠ν(U_0)` and the Haar ball `B=B_S(U_0,β^{-1/2})`:
  `sup_U W(U)/inf_{U'∈B} W(U') ≤ exp[−β(9π²/5−2η)+C√(βMη)+CM]`, `|B| ≥ (cβ^{-3/2})^M`; shapes with locations `≤ 4N^4 C_0^M` (`:50-52`). Fermion oscillation `sup|log p_m(U)−log p_m(U')| ≤ CM(1+|log m|)²`, `m>0` (`:42-46`).
- [J5] `OA/in_range_thermal_zero_modes.md@M:5,11,13,15`: flat seam `iσ_1` on the last temporal slice, other links 1, direction-one links `exp(i(−1)^nασ_3)`: exact zero modes (eight at `α=0`, at least four for α in an interval inside the collar); these fields lie in the connected component of the positive-collar gapped set containing the identity; on that component `p_0` is real analytic and `p_0(1)>0`.
- [J6] `OA/microscopic_defect_detection.md@M:3,11`: on a full-dimensional single-insertion patch of index-four fields, almost every field has exactly four zero modes; positive gauge weight there. `OA/in_range_thermal_zero_modes.md@M:24-31`: a Haar-open region of `|ν|=8` fields in the support.
- [J7] `OA/overlap_spectral_windows_dec13.md@M:11-29,31-33,51-67`: `A=chir D`, `Π_t` = projection on `|A|≤t` (exact zeros included); on the common event `E` (complement probability `≤e^{-Vσ}` under every physical mass in `[0,1]`, every coefficient law through `j_f(1/2)`), for `u_0≤t≤t_0`: `|rank Π_t/(Vt^4) − 6/π²| ≤ C[u_0/t+t²+1/(Nt)]`.
- [J8] `OA/overlap_threshold_erasure_dec13.md@M:69-80`: `σ=1/[β(log β)²]`, failure probability `≤e^{-Vσ}` in every stated law (coefficient laws `p_{2j}dμ_β/P_{2j}`, `j≤j_f(1/2)` included).
- [J9] `OA/overlap_weighted_tail_dec16.md@M:121-138`: `log(Z_m/Z_0) ≤ CV(m²+m/β+β^{-221/220})`, `m≤1`, and `(m²+m/β+β^{-221/220})/σ→0` at `m=x_b√y`.
- [J10] `OA/nonabelian_quartet_tube_probability.md@M:3-10`: tube `T_ε` (links within `ε/N` of a gauge transform of the tuned non-Abelian links), `β=4log N/K_0`: `|log P_0(T_ε, 2Nσ_min<s) + 9V log N − (9/2)V log(1+β) − 6 log s| ≤ C_εV` (vacuum, `d_*=6`).
- [J11] `FT:60-65,69-72,147-158`: on `{h(U)=h}`, `p_{2j}=1_{j≥h} p_red e_{j−h}(w_Pos)`; `L_j` exact in `E_0ε_k`, `ζ_hE_{*,h}ε_k`; fine tags through every degree ⇔ `E_0ε_k→0 ∀k≥1`, `ζ_hE_{*,h}ε_k→0 ∀h≥1,k≥0`.

Setting as `FT:5-6`: `v_l∈[0,1]` once per quartet (`3V` quartets, `4` complex dimensions each), `w=(1−v)/v`, `Lo={0<v≤1/β}`, `Y=ε_1`, `u_0=√(log β/β)`, `q=log β/√β`, `s=β^{-221/220}`, `x_b=2/(b+1)`, `b=N/32`.
Counting functions: `n(ε)=V^{-1}E_0#{l:0<v_l≤ε}`; `n_k(ε_1..ε_k)=V^{-k}E_0#{(l_1..l_k) distinct: 0<v_{l_i}≤ε_i}`.

---

## 1. Sub-problem B restated

### 1.1 Rigorous implication (Stieltjes, k marks)

`a=1/β`, `f(v)=1/v ≥ w(v)`, `f(v)=f(a)+∫_v^a t^{-2}dt`:

`∏_{i≤k}f(v_i) = Σ_{S⊂[k]} f(a)^{k−|S|} ∫_{(0,a]^S} ∏_{i∈S} t_i^{-2} 1{v_i≤t_i} dt`,

`k!E_0ε_k ≤ ∫_{(0,a]^k}∏f dn_k = Σ_S a^{-(k−|S|)} ∫∏_{i∈S}t_i^{-2} n_k(t_S, a_{S^c}) dt`.

Hypothesis `(W_k)`: `n_k(ε_1..ε_k) ≤ C_k ∏ε_i²`, `0<ε_i≤1/β`. Then

`k!E_0ε_k ≤ C_k Σ_S a^{-(k−|S|)}a^{2(k−|S|)} ∏_{i∈S}∫_0^a dt = 2^kC_k a^k`,

  **`E_0ε_k ≤ 2^kC_kβ^{-k}/k!`**, `k=1`: `E_0Y ≤ 2C_1/β`.  (1.1)

Same with `E_{*,h}`, `n_k^{(h)}` (law `1_{h}p_red dμ_β/∫1_h p_red`).

### 1.2 Correct form of Lemma B [H]

Matched trajectory `B_T`: `β_N=(3/π²)log N+(1/π²)log log N+β_*`, `ℓ_*=ΛL=2^{1/3}e^{-π²β_*/3}` (`KR:42-44`).

[H-B1] `(W_k)` holds with `C_k=C_k(ℓ_*)`, uniformly in N and in `0<ε_i≤1/β` (down to `ε→0`). Exponent 2, not `1+δ`:
- bulk `N^{-2} ≪ ε ≤ 1/β`: `n(ε)=(3/(2π²))ε²(1+O(ε)+O(log β/β))` (free symbol `√v=|p|/2`, three quartets per momentum; consistent with [J7]: `rank Π_t = 4·#{√v≤t}`, `4·3/(2π²)=6/π²`);
- IR `ε ≲ N^{-2}`: fixed physical box, `z=2N√v` (kernel mass 1); `P_0(z_min≤δ) ≲ δ^6` near zero [H; exponent as in [J10]: chGSE `δ^4` × Pfaffian weight `δ²`] ⇒ `n(ε) ≲ V^{-1}(2N√ε)^6 = 64N²ε³ ≤ 64ε²`;
- `C_1(ℓ) ≳ max(1, ℓ^{12})`: condensed form `n(ε) ~ (aΛ)³√ε` above `v_min ~ (NΣ̂)^{-2}`, `Σ̂~ℓ³` ⇒ `n(v_min)/v_min² ~ Σ̂^4 ~ ℓ^{12}`.

Consequently `(W_k)` uniform in `ℓ_*` (or along `κ<3/π²`) is false [H]; for `κ>3/π²`, `ℓ→0`, `C_1 → 96/π^4` (first thermal mode, §4(A)).

[H-B2] rates, `k≥1`, `h≥1`, along `B_T`:
- `E_0Y = ∫_0^{1/β}w dn = (β−1)n(1/β)+∫_0^{1/β}n(v)v^{-2}dv = (3/(2π²))(2/β−1/β²)(1+O(log β/β)) + O_{ℓ_*}((β/N)²)`;
- `E_0ε_k = (1/k!)(3/(π²β))^k(1+o(1))` (`e_k ≈ Y^k/k!`: `V^{-2}Σ_{Lo}w² = O(V^{-1}log N + N^{-4})`);
- `ζ_h = c_h(ℓ_*)(β/N)^{2h}(1+o(1))`: physical coefficient of `m_q^{2h}` in the `|ν|=4h` sector over `Z_0`, `m_q = 2N m·β/β_L` (one-loop `γ_0/(2b_0)=12/12=1` for the adjoint mass, `b_0=6`; §4(B)); `c_h(ℓ) ~ (cℓ^6)^h/h!` (dilute), `~ℓ^{6h}·O(1)` (condensed, `KR:68-82`);
- `E_{*,h}ε_k = (1/k!)(3/(π²β))^k(1+o(1))` (UV dominated);
- hence `ζ_hE_{*,h}ε_k ≍ c_h(ℓ_*)(β/N)^{2h}β^{-k}`.

Free regime `κ>3/π²`: same `E_0ε_k`; `ζ_h ≤ (C N^{4−2π²κ}(log N)^C)^h`.
Window `2/π²<κ<3/π²`: `(W_1)` fails, `E_0Y = 3/(π²β)+O(N^{4−2π²κ}(log N)^C) → 0` still (`KR:73-82`).

Rigorous target replacing Lemma B (each item sufficient by [J11] and (1.1)):
- **B'(i)** `(W_k)` on `B_T` with `C_k=C_k(β_*)`, for `n_k` and every `n_k^{(h)}`;
- **B'(ii)** `ζ_h ≤ C_h(β_*)(β/N)^{2h}` (any `o(1)` suffices).

---

## 2. Zero sectors

### 2.1 Structure (proved)

[J2]: `n_±∈2ℤ`, `n_+−n_-=ν∈4ℤ` ⇒ `dim ker D = n_++n_- = ν+2n_- ∈ 4ℤ`, i.e. `dim ker D=4h`;
`h ≥ |ν|/4`; `h>|ν|/4` ⇔ accidental kernel (`min(n_+,n_-)≥2`).
[J11] at `j=h`: on `{h(U)=h}`, `p_{2h}=p_red` ⇒ `ζ_h = V^{-h}Z_0^{-1}∫_{h(U)=h}p_{2h}dμ_β ≤ R_h`.

### 2.2 Trivial topology

Pointwise: `h≥1` occurs at `ν=0` inside the collar ([J5]: seam `iσ_1`; `h=2` at `α=0`). §4(C) (3³×4, antiperiodic time): `h=2` at `α=0`, `10^{-3}` (`max‖1−U_p‖=2·10^{-3}<1/120`), `0.05`, `0.2`; random `10^{-3}` link noise (`max‖1−U_p‖=7.5·10^{-3}<1/120`) gives `h=0`, `σ_min=1.9·10^{-4}`.

Measure: `Ω_1` = component of `Ω` containing `1`. `p_0` real analytic on `Ω_1`, `p_0(1)>0` ([J5:15]) ⇒ `{p_0=0}∩Ω_1` Haar-null (real-analytic zero set, [J6:11]) ⇒ `{h≥1}∩Ω_1` contributes `0` to every `ζ_h`.

**Lemma G (missing).** Every connected component of `Ω∩{ν=0}` meeting `supp μ_β` contains a field with `ker D=0`.
Equivalent: `μ_β({ν=0, h≥1})=0`. Not implied by [J1]–[J11]; connectivity of `Ω∩{ν=0}` is not proved in the repo. Without it, `ζ_h^{acc}:=V^{-h}Z_0^{-1}∫_{ν=0,h}p_red` has no bound at all.

### 2.3 Positivity

[J6] ⇒ `ζ_1>0` for all large N; `μ_β(h≥2)>0` for all large N.

### 2.4 Exceptional event (proved)

`ζ_hE_{*,h}[ε_k1_{E^c}] ≤ V^{-h-k}Z_0^{-1}∫_{E^c}p_{2(h+k)}dμ_β ≤ e^{-Vσ}R_{h+k}` ([J11]: `p_{2(h+k)} ≥ p_red e_k(w_Lo)` on `{h}`; [J8] with `j=h+k ≤ j_f(1/2)`),
`R_j = P_{2j}/(V^jP_0) ≤ (Vm²)^{-j}Z_m/Z_0` (`P_{2j}m^{2j} ≤ Z_m`, nonnegative coefficients), `m=x_b`, `Vx_b² ≥ 1`:
`e^{-Vσ}R_j ≤ exp[−Vσ(1 − C(x_b²+x_b/β+s)/σ)] → 0` ([J9]). Same for `E_0[ε_k1_{E^c}] ≤ e^{-Vσ}R_k`.
⇒ all of B'(i),(ii) may be restricted to `E`, error `o(1)`, no extensive price.

### 2.5 Action bound

[J3]: `W_β=e^{(β/2)Tr U}w(U)` ⇒ `∏_pW_β = e^{6Vβ}e^{-βE}∏_pw(U_p)`, and on `{|ν|=4k}`: `e^{-βE} ≤ e^{-(9π²/5)βk}`.
Status: repo-internal proof (OpenAI Codex, internal AI reviews), uses the Hernández–Jansen–Lüscher gap and the AFFMOY smooth index identification as cited there; not re-derived here; no external refereeing recorded. It is the only lattice Bogomolny-type bound used below.

### 2.6 Localized part: conditional bound

`A_S` = `{h(U)=1, ν(U)≠0}` ∩ {exterior of S has an admitted low filling `U_0(ext)` with `E_R≤η`, `ν(U_0)=0`, chosen measurably}; `A_loc(M)=∪_{|S|≤M}A_S`, `ζ_1^{loc}(M)=V^{-1}Z_0^{-1}∫_{A_loc(M)}p_red dμ_β`.

**Lemma F (missing; massless local comparison).** For U ∈ A_S, `B=B_S(U_0,β^{-1/2})`:
`p_red(U) ≤ e^{Λ_F(M,β)} |B|^{-1}∫_B p_0(U')dU'`.

Under Lemma F, with [J4]:
`∫_{fill∈A_S} p_red W ≤ e^{Λ_F}|B|^{-1}(sup W/inf_B W)∫_B p_0 W ≤ e^{Λ_F}(c^{-1}β^{3/2})^M e^{-β(9π²/5−2η)+C√(βMη)+CM}∫_B p_0W`,
integrate over exteriors, sum over `≤4N^4C_0^M` shapes, `∫d(ext)∫_Bp_0W ≤ Z_0`:

  `ζ_1^{loc}(M) ≤ 4(C'β^{3/2})^M exp[Λ_F − β(9π²/5−2η) + C√(βMη) + CM]`.  (2.1)

`V^{-1}` cancels the position entropy `N^4`. On `β=κ log N`:
- M fixed, η fixed, `Λ_F ≤ C_FM log β`: `ζ_1^{loc}(M) ≤ C_{M,η} N^{-(9π²/5−2η)κ+o(1)} → 0`, **every κ>0**;
- `M_N=α log N/log log N`, `η=(log log N)^{-1/2}`, `Λ_F ≤ C_FM log β`: `ζ_1^{loc}(M_N) ≤ N^{-(9π²/5)κ+α(3/2+C_F)+o(1)}`.
`h≥2`: h disjoint sets, factor per set (same proof, `ν` changes by 4 per set) [not written out].

Why Lemma F is not available (exact failure points):
- (c1) mass route: `p_red ≤ m^{-2h}Pf(CD_m)` ⇒ `ζ_h ≤ (Vm²)^{-h}(Z_m/Z_0)P_m(h)`; [J9] price `e^{CVs}`, `Vs=N^4β^{-221/220}→∞`; no lower bound on `Z_0` without `e^{-CVs}` (`OA/overlap_coefficient_laws_dec13.md@M:55-56`). Useless.
- (c2) [J4] oscillation `CM(1+|log m|)²` diverges at `m=0`.
- (c3) Weyl interlacing: `D(U')−D(U)` = rank `r` + tail `≤Cq_0^n` (`q_0=97/98`, `r≤CMn`, [J4:40]); ordered singular values `s'_k ≥ s_{k+r}` give
  `log p_0=(1/2)Σ_{k≤12V}log s_k`, `s_k≤1`: `log p_0(U') ≥ log p_red(U) + (1/2)Σ_{k>12V−r−4h} log s'_k` (tail ignored),
  i.e. a loss equal to the product of the `r+4h` smallest singular values of `D(U')`; these are `≍1/N` already in the free field (`v_min=π²/(4N²)`, §4(A)), and the tail must be `≤1/N` ⇒ `n ≳ log N`, `r ≳ M log N` ⇒ loss `N^{-cM log N}` against gain `N^{-(9π²/5)κ}`. Useless.
  Lemma F needs exactly a lower bound on the averaged product of the smallest `O(M log N)` singular values over `B` relative to those of U: a localized Wegner estimate.

### 2.7 Delocalized part

`ζ_1^{del}(M)=ζ_1−ζ_1^{acc}−ζ_1^{loc}(M)`. [H]: instantons of size `ρ` with `ρ^4 ≳ M`; dilute `m²`-coefficient per lattice volume `ρ^{-5}(ρaΛ)^6(2ρβ/β_L)²dρ = 4(aΛ)^6(β/β_L)²ρ^3dρ` ⇒ `ζ_1^{del} ≈ c(aΛ)^6(β/β_L)²∫_{M^{1/4}}^{N}ρ^3dρ ≈ c(ΛL)^6(β/β_L)²N^{-2}`; → 0 iff `κ>2/π²` (`KR:73-82`); on `B_T`: `(β/N)²`.
**Lemma D (missing).** `ζ_1^{del}(M_N) → 0` along `B_T`. Requires multiscale control of large-instanton sectors; [J3]+[J4] give no entropy bound for `M ≫ log N`: (2.1) has `β^{3M/2}` against a gain bounded by `e^{-(9π²/5)β}`, independent of M.

Result for ζ_h: unconditional upper bound → 0: **none, for any κ**. Conditional: Lemma G + Lemma F (`Λ_F ≤ C_FM log β`) + Lemma D ⇒ `ζ_1 → 0` along `B_T` and for every compact κ-interval in `(2/π²,∞)` [κ range from Lemma D, H].

---

## 3. E_0Y: rigorous partial bounds

### 3.1 Trivial bound

`E_0Y ≤ L_1 ≤ R_1 ≤ (Vx_b²)^{-1}Z_{x_b}/Z_0 ≤ exp[CV(x_b²+x_b/β+s)] = exp[O(N^4β^{-221/220})]`.

### 3.2 Count bound to u_0 (proved)

[J7] at `t=u_0≤t_0`, `N u_0 ≥ 1`, rank = 4 × quartet count:
`#{l: v_l ≤ u_0²} = rank Π_{u_0}/4 ≤ (V u_0^4/4)(6/π²+C[1+u_0²+1/(Nu_0)]) ≤ c_1Vu_0^4` on `E`, `c_1=(6/π²+3C)/4`, C of [J7] (N-independent; depends on the compact κ-interval).
`1/β < u_0²` ⇒ `#Lo ≤ c_1Vu_0^4 = c_1V(log β)²/β²` on `E`.
`n(1/β) ≤ c_1u_0^4 + e^{-Vσ}·3`.

### 3.3 Upper part of the low band (proved)

`0<v_1≤1/β`, `Y^{>v_1}=V^{-1}Σ_{v_1<v_l≤1/β}w_l ≤ V^{-1}#{v≤u_0²}/v_1`; on `E`: `Y^{>v_1} ≤ c_1u_0^4/v_1`; everywhere: `Y^{>v_1} ≤ 3/v_1`.
`P_0(E^c) ≤ e^{-Vσ}` ([J7], mass 0); `ζ_hP_{*,h}(E^c) ≤ V^{-h}Z_0^{-1}∫_{E^c}p_{2h} ≤ e^{-Vσ}R_h` (§2.4):

  `E_0[(Y^{>v_1})^k] ≤ (c_1u_0^4/v_1)^k + (3/v_1)^k e^{-Vσ}`,  `ζ_hE_{*,h}[(Y^{>v_1})^k] ≤ ζ_h(c_1u_0^4/v_1)^k + (3/v_1)^k e^{-Vσ}R_h`.

`v_1=β^δu_0^4=β^{δ−2}(log β)²`, `0<δ<1−2log log β/log β`:

  **`E_0[(Y^{>v_1})^k] ≤ c_1^kβ^{-kδ} + 3^kβ^{2k}e^{-Vσ}`**, `c_1` independent of N and β; sector analog with `ζ_h` factor and `3^kβ^{2k}e^{-Vσ}R_h → 0` (§2.4).

Unresolved: `0<v≤β^{δ−2}(log β)²`, i.e. `√v ≤ β^{δ/2−1}log β`; contains the physical window `√v≍1/N`.

### 3.4 Below v_1

- Tube (proved, [J10]): `P_0(T_ε,2Nσ_min<s) = s^6 exp[−9V log N+(9/2)V log(1+β)+O_ε(V)]`, s-uniform; the exponent 6 is visible only for `log(1/s) ≫ V` (error `e^{±C_εV}`), so no N-uniform conditional constant follows; `P_0(T_ε) ≤ exp[−9V log N+(9/2)V log(1+β)+C'_εV]`; nothing about `E_0Y` on `T_ε^c`.
- chGSE repulsion: no repo input; it is (W_k) restricted to `ε_i ≤ v_1`.
- Mass comparison: `E_0[V^{-1}Σ_{v≤v_1}1/v] ≤ (Z_m/Z_0)E_m[V^{-1}#{v≤v_1}]/(m²(1−v_1))` (`∏_{k≠l}v_k ≤ Pf_m/(v_l+m²(1−v_l))`): constant `e^{CVs}`; useless.

**Missing lemma (exact).** `(W_k)` for `0<ε_i≤β^{δ−2}(log β)²` under `μ_0` and under each `h`-sector law, with `C_k` independent of N along `B_T`. With 3.3 (on `E`, `ε^{>v_1}_{k−i} ≤ (c_1β^{-δ})^{k−i}/(k−i)!` pointwise; (1.1) with `a=v_1` for `ε_i^{≤v_1}`) it gives `E_0ε_k = O_k(β^{-δ})`, and with Lemmas G, F, D the full fine-tag convergence through every degree ([J11]).

---

## 4. Checks

`check_low_band_zero_sectors.py`, output `check_low_band_zero_sectors.out` (15 s, 0.4 GB peak, single thread).

(A) Free thermal half overlap, `v(p)=(1+(b−1)/ω)/2`, `b=Σ(1−cos p_μ)`, `ω²=Σsin²p_μ+(b−1)²`, `p_0∈2π(ℤ+1/2)/N`, three quartets per momentum:

| N | β | `Y_free` | `(3/2π²)(2/β−1/β²)` | `sup_ε n/ε²` | `N²v_min` |
|---|---|---|---|---|---|
| 48 | 20 | 0.015130 | 0.014818 | 0.9862 | 2.4665 |
| 64 | 20 | 0.014855 | 0.014818 | 0.9859 | 2.4669 |
| 64 | 40 | 0.007641 | 0.007504 | 0.9859 | 2.4669 |
| 96 | 40 | 0.007329 | 0.007504 | 0.9857 | 2.4672 |

`sup n/ε² → 6/V ÷ (π²/(4N²))² = 96/π^4 = 0.9855` (first mode `p_0=±π/N`); `N²v_min → π²/4`.

(B) `b_0=6`, `γ_0=6C_A=12`, `γ_0/(2b_0)=1`.

(C) Adjoint half overlap `D=(1+γ_5 sign(γ_5(D_W−1)))/2`, 3³×4, antiperiodic spin time, γ_5-hermiticity and `sign²=1` asserted:
identity: `dim ker D=0`, `σ_min=0.38`; seam `iσ_1`, `α∈{0,10^{-3},0.05,0.2}`: `ν=0`, `dim ker D=8`; seam, `α=10^{-3}`, noise `10^{-3}`: `dim ker D=0`, `σ_min=1.9·10^{-4}`; identity + noise: `dim ker D=0`.
