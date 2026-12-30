Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 5a646d1. Distinct (non-Anthropic) analytic review requested.

# Perimeter-type block holonomy: one loop, Monte Carlo, conditional proof, intrinsic floors

Keys. `M` = `5a646d1c3a6976d81ed933ff19984f111f35dc2b` (PR #600 head, read-only clone). `OA` = `n1/research/overlap_adjoint_20261205/`, `NM` = `n1/research/november_majorana_transfer_20261201/`, `J65` = `n1/research/joint65_20261211/`.
`OS` = `OA/claude_c14_20261216/one_scale_spectral_step.md`, `LMC` = `OA/claude_c14_20261216/low_mode_coercivity.md`, `RM` = `OA/overlap_rectangle_moments_dec13.md`, `BA` = `OA/overlap_binary_averages_dec13.md`, `TE` = `OA/overlap_threshold_erasure_dec13.md`, `GW` = `OA/gauge_weight.md`, `JS` = `J65/joint_strip_law_dec12.md`, `GT` = `NM/wilson_geometric_transport_dec13.md`, `IT` = `NM/wilson_iterated_transport_dec13.md`, `CL` = `OA/overlap_coefficient_laws_dec13.md`.
[H] = heuristic. [N] = numerical. Unmarked = proved here or imported with citation. Scripts/outputs: `c14/P/oneloop.py,.out`, `mc_su2.py`, `mc_beta{4,8,16}.out`, `analyze.py,.out`, `collar_consts.py,.out`.

Imported (read at `M`):
- (K1) `RM@M:24-41`: event `E_RM`, failure `≤ e^{−Vσ}`, `σ = β^{−1−1/440}`, `1 ≤ d,l ≤ 2H`: `⟨|1−U_{d×l}|²1_{X_{d,l}≥a}⟩ ≤ C[(dl/β)e^{−ca} + (dl)²σ/β]`. `RM@M:52-70`: proof = pure-gauge log moment of `(c_0/(dl))Σ_x X_{d,l}1_{X≥a}` `≤ CN³(1+log β) + CVe^{−ca}/(dl)`, then Markov with allowance `8Vσ`.
- (K2) `RM@M:72-81`: transfer to sea/coefficient laws by Cauchy–Schwarz at cost `e^{CVs}` after the square root, `s = β^{−221/220}` (`CL@M:18`); terminal law via `Z_{x_b}/Z_0`, cost `≤ C'Vs`. `TE@M:62-80`: same argument with `σ = 1/(β(log β)²)`; only requirement `s = o(σ)`, `N³(1+log β) = o(Vσ)`.
- (K3) `RM@M:142-163`, `BA@M:69-86`: area-type chords `C√((dl/β)(1+d/H)(1+l/H))` (site `L²`, `L⁴`) by tiling with pieces of side `≤ H`.
- (K4) `JS@M:30-47`: temporal gauge on the open time chain, `Δ_{je} = X_{je} − X_{j+1,e}` (quaternions), for all fixed `t_{je} ∈ ℝ⁴`: `E_g exp(Σ t_{je}·Δ_{je}) ≤ exp[(1/2β)Σ|t_{je}|² + CV_s(1+log β)]`. Proof `JS@M:56-140`: crossing weight `e^{−β|X−Y|²/2}w(X^{-1}Y)/w(1)` = Gram kernel of `φ_X ⊗ (collar vectors)`; tilt = translation `S_{t/β}` (unitary); `‖B_j‖_n ≤ e^{Σ|t|²/2β}‖L‖²_{2n} = e^{Σ|t|²/2β}‖A‖_n` (Schatten–Hölder); `M` = multiplication by the square root of the transverse (spatial-plaquette) weights enters only through `L`.
- (K5) `JS@M:142-189`, `IT@M:105-133`, `GT@M:57-81`: rectangle chords from (K4) by telescoping on one bond, Gaussian linearisation with independent `g_y`, grouping into `r` (resp. `dl`) disjoint classes, Hölder; this is the origin of the tilt `c_0/(dl)` in (K1).
- (K6) `GW@M:22-77`: `W_β(U) = e^{(β/2)TrU}w(U)`, `w = f*f`, `f(U) = exp[−1/(1−240²(2−TrU))]_+`; admitted fields `‖1−U_p‖ < 1/120`. `GW@M:154-193`: gauge-sector reflection positivity for `W_β`. `GW@M:195-199`, `OA/README.md@M:94,251`, `OA/CONTINUE.md@M:103-105`: joint gauge–fermion RP open.
- (K7) `OS@M:46-61` (§1.3: coarse chord under (K3), `ū = ℓu_0`, Correction 2), `OS@M:63-68` (§1.4: `σ`-floor, rough density `ρ_r ≍ σ/β`), `OS@M:140-149` (Prop 5, `h(y)`), `LMC@M:163-176` (§6: `ℓ_max ≍ ε^{1/2}(β/log β)^{1/4}`, `t_lo = K^{1/4}ε^{−1/2}ℓβ^{−1/2−1/1760}`).

Conventions. `U = exp(i a·σ)`, `a ∈ ℝ³`, `|a| ≤ π` = eigen-angle; `‖a‖_op = |a|`. `1 − ½TrU = 1 − cos|a| = ½‖1−U‖²_op`. `C` = `d×d` square, `j` = its current (1-chain, `∂j = 0`). `G = Δ^{-1}` (`ℤ⁴`, Feynman kernel `δ_{μν}G(x−y)`), `G(x) = ∫_0^∞ Π_μ e^{−2t}I_{x_μ}(2t) dt`. `G_3(0)` = same in `d = 3` at `0`. `V_1(C) := ⟨j,Gj⟩`. `L_d := ⌈log₂ 4d⌉ + 1`.

---

## 1. One loop

### 1.1 Formula

`g² = 4/β`, `C_F = 3/4`, Feynman gauge:
`1 − ⟨½Tr W(C)⟩ = (g²C_F/2)V_1(C) + O(β^{−2}) = (3/(2β))V_1(C) + O(β^{−2})`.
`V_1(d) = 4S_self(d) − 4S_opp(d)`, `S_self = Σ_{|n|<d}(d−|n|)G(ne_1)`, `S_opp = Σ_{|n|<d}(d−|n|)G(ne_1 + de_2)`. Perpendicular sides: `δ_{μν} = 0`.
Check `d = 1`: `−ΔG = δ` ⇒ `Σ_ν 2(G(0)−G(e_ν)) = 1` ⇒ `G(0)−G(e) = 1/8` ⇒ `V_1(1) = 1/2`, `1−⟨½TrU_p⟩ = 3/(4β)`.

### 1.2 Proposition 1.1 (rigorous, all `d`)

(i) `Σ_{n∈ℤ}G(ne_1 + v) = G_3(v_⊥) ≤ G_3(0)`; (ii) `V_1(d) < 4G_3(0)d`.
Proof. `Σ_n e^{−2t}I_n(2t) = 1` (generating function) ⇒ (i) equality; `|I_m| ≤ I_0` ⇒ `G_3(v) ≤ G_3(0)`. `G > 0` ⇒ `S_self < dG_3(0)`, `S_opp > 0`. ∎
`G_3(0) = 0.2527310099` [N, `oneloop.out`].

### 1.3 Values [N]

| `d` | 1 | 2 | 3 | 4 | 8 | 16 | 32 | 64 |
|---|---|---|---|---|---|---|---|---|
| `V_1(d)` | 0.500000 | 1.369312 | 2.305193 | 3.261484 | 7.167860 | 15.115398 | 31.149865 | 63.359009 |
| `V_1/d` | 0.5000 | 0.6847 | 0.7684 | 0.8154 | 0.8960 | 0.9447 | 0.9734 | 0.9900 |
| `V_1` (8⁴ torus, `k≠0`) | 0.499878 | 1.367113 | 2.292041 | 3.210234 | | | | |

`V_1(d) − [4G_3(0)d − (2/π²)ln d] = −0.5109, −0.5121, −0.5050, −0.5013, −0.4982, −0.4975, −0.4974, −0.4974` (`d = 1,2,3,4,8,16,32,64`).
`S_opp → (π/2 − ln 2)/(4π²) = 0.022231` (continuum, `G ≈ 1/(4π²x²)`), lattice `0.022235` at `d = 64`.
⇒ `V_1(d) = 4G_3(0)d − (2/π²)ln d − 0.4974 + o(1)` [N]. The `ln d` coefficient `= 4 × (−1/(2π²))` = four right-angle cusps (`Σ_{|n|<d}|n|G(ne_1) ≈ (2π²)^{−1}ln d` per side).

### 1.4 Expected behaviour

`1 − ⟨½TrW_{d×d}⟩ = β^{−1}[6G_3(0)d − (3/π²)ln d − 0.746] + O(β^{−2}) = β^{−1}[1.5164d − 0.3040 ln d − 0.746] + O(β^{−2})`.
Perimeter law, `a = 0` in (P1); no `d log d` (that is the `d = 3` behaviour: line sum of `G ~ 1/(4π|x|)` diverges). Area-type `d²/β` overestimates by `d²/V_1 ≈ d/1.01`.
Range [H]: `−log⟨½TrW⟩ = Σ_n g^{2n}(c_n d + O(log² d))` (perimeter terms UV, Coulomb/cusp terms running); string tension `∝ Λ² = O(e^{−cβ})`. (P1) with `a = 0` expected for all `d ≤ e^{cβ}`; for `d ≥ 2β/C_P` trivial (`1−½TrU ≤ 2`). So `d_max` is limited by proofs only.
Fermion weight [H, perturbative]: `log p_0(e^{a}) − log p_0(1) = −½⟨a,Π_f a⟩ + O(a³)`, `Π_f` = adjoint-Majorana overlap vacuum polarisation, `β`-independent, transverse, `Π̂_f(k) = k²(b_f ln(1/k) + c_f) + O(k⁴)`. Quadratic form `(β/2)⟨a,(Δ + Π_f/β)a⟩` ⇒ propagator `β^{−1}G − β^{−2}GΠ_fG + …` ⇒ `δV_1 = −β^{−1}⟨j,GΠ_fGj⟩ = O(d/β) + O(log²d/β)`: relative `O(1/β)`; enters `1−⟨½TrW⟩` at `O(β^{−2})` (two loops).
Collar [N, `oneloop.out`]: `−log w(e^{iu·σ}) = const + κ_w|u|² + …`, `κ_w = 240²·(1/6)∫|∇g|²/∫g² = 118096.7` (`g(y) = e^{−1/(1−|y|²)}`, ratio `12.3017`) ⇒ `β_eff = β + 2κ_w = β + 2.362·10⁵` at quadratic order. Relative correction `O(2.4·10⁵/β)`; at every `β` below `10⁵` the collar sets the plaquette scale, and `−log w` is not quadratic on its support (`w(u)/w(1) = 0.631, 0.155, 3.8·10^{−3}, 3.2·10^{−12}` at `240|u| = 0.5, 1, 1.5, 1.9`, `collar_consts.out`).

---

## 2. Monte Carlo (pure SU(2) Wilson, `8⁴` periodic, cold start, KP heat bath + 2 OR/sweep, 500 therm + 4000 meas, all sites, 6 planes; each run 126 s, 41 MB, single thread)

`E_d := −β ln⟨½TrW_{d×d}⟩` (20-bin errors), one loop `1.5V_1(d)`:

| `β` | `E_1` | `E_2` | `E_3` | `E_4` | `E_d/(1.5V_1)`, `d=1..4` | `E_4/E_1` |
|---|---|---|---|---|---|---|
| 4 | 0.8942(2) | 2.5865(5) | 4.4610(11) | 6.3754(27) | 1.192, 1.259, 1.290, 1.303 | 7.13 |
| 8 | 0.8114(1) | 2.2710(5) | 3.8549(11) | 5.4605(20) | 1.082, 1.106, 1.115, 1.116 | 6.73 |
| 16 | 0.7786(1) | 2.1527(4) | 3.6345(9) | 5.1338(18) | 1.038, 1.048, 1.051, 1.049 | 6.59 |
| one loop | 0.75 | 2.0540 | 3.4578 | 4.8922 | 1 | 6.52 (area: 16) |

`β(1 − ⟨½TrW⟩)`: `β = 16`: `0.7600, 2.0142, 3.2513, 4.3916`; `β = 4`: `0.8013, 1.9048, 2.6887, 3.1874` (saturation, `1−W_4 = 0.80`).
Fits of `E_d`, `d = 1..4`: one-parameter `A·V_1(d)`: max rel. deviation `0.050, 0.022, 0.008` (`β = 4, 8, 16`); `B·d²`: `0.53, 0.70, 0.66`; `B·d`: `0.32, 0.35, 0.31`.
Three-parameter `ad + b ln d + c` at `β = 16`: `a = 1.599, b = −0.316, c = −0.82` vs one loop `1.516·(1.05), −0.304, −0.746`.
`E_d/(1.5V_1) − 1 ≈ c/β`, `c ≈ 0.6–0.8` (`d = 1`), `0.8–1.2` (`d = 4`): two-loop size. 8⁴ torus: `V_1^{tor}(4)/V_1(4) = 0.984`; toron/zero-mode effects not separated [H].
Tails, `X_d(y) := β(1−½TrW_{d×d}(y))/d`, `β = 16`, fraction `X_d > λ`, `λ = 2,3,4,6`:
`d=1`: `4.8·10^{−2}, 7.6·10^{−3}, 1.1·10^{−3}, 2.2·10^{−5}`; `d=4`: `1.37·10^{−1}, 3.3·10^{−2}, 5.9·10^{−3}, 5.6·10^{−5}`.
Model `X_d = (⟨X_d⟩/3)χ²_3` (Gaussian holonomy angle): `d=4`: `1.41·10^{−1}, 4.2·10^{−2}, 1.2·10^{−2}, 9.4·10^{−4}`. Exponential tails, rate `≈ 1.3–2` per unit `λ`; lighter than `χ²_3` at large `λ` (`X_4 ≤ 2β/4 = 8`).
Verdict [N]: perimeter law (one-loop shape `V_1(d)`, ratio `E_4/E_1 → 6.52`), `O(1/β)` corrections, `(P2)`-type exponential tails per site.

---

## 3. Where the area bound loses

### 3.1 Mechanism

(K1)–(K5) have one probabilistic input, (K4). In (K4) the transverse multiplier `M` is removed by Schatten–Hölder: `‖L*SL‖_n ≤ ‖L‖²_{2n}` with `‖S‖ = 1`. Result: temporal-gauge increments `Δ_{je}` sub-Gaussian with proxy `β^{−1}·1`, independently over all `(j,e)`.
Gaussian picture [H]: `Δ ≈ E_i = F_{0i}`, true `⟨F_{01}F_{01}⟩(k) = β^{−1}(k̂_0² + k̂_1²)/k̂²`; (K4) replaces `(k̂_0² + k̂_1²)/k̂² ≤ 1` by `1`. Sum over the flat `d×d` surface: `∫|χ̂_d(k_0)χ̂_d(k_1)|²·1 = d²` (area) vs `∫|χ̂_d χ̂_d|²(k̂_0²+k̂_1²)/k̂² = V_1(d)` (perimeter). The factor `(k̂_2²+k̂_3²)/k̂²` is the magnetic (spatial-plaquette) suppression, i.e. exactly the part of `M` discarded.

### 3.2 Proposition 3.1 (the input (K4) is dimension-blind)

The proof `JS@M:56-140` uses: transfer positivity of the slice operator `A = L*L`, the Gram representation of the crossing kernel, the projection comparison `A_0 ≤ (Cβ^{3/2})^{3V_s}A`, cyclic Hölder. None uses the transverse dimension; for the `2`-dimensional torus (`V_s = n`, no spatial plaquettes, `M = 1`) (K4) holds verbatim.
In `d = 2` (plane, free boundary) plaquettes are independent with density `∝ e^{(β/2)TrU}`, `⟨½TrU_p⟩ = ∫cosθ e^{βcosθ}sin²θ/∫e^{βcosθ}sin²θ = I_2(β)/I_1(β)` (`∂_β(πI_1/β) = πI_2/β`), so
`1 − ⟨½TrW_{d×d}⟩ = 1 − (I_2(β)/I_1(β))^{d²} ≥ c·min(1, d²/β)`, `I_2/I_1 = 1 − 3/(2β) + O(β^{−2})`.
⇒ No argument whose only probabilistic input is (K4) (plus deterministic geometry, gauge invariance, Hölder/Markov) can give (P1) for `1 ≪ d ≤ β^{1/2}` [statement about the method; torus-vs-plane finite-size corrections in `d = 2` not quantified here].

### 3.3 Route (i): frames

Abelian linear level: `Φ_C = ⟨w,F⟩` for every 2-chain `w` with `∂w = j`. If the plaquette field obeyed, jointly over all six orientations and in one frame, `log E e^{⟨h,F⟩} ≤ (σ²/2β)‖h‖²`, then with the optimal `w*` (Prop 4.1) `Var Φ_C ≤ σ²V_1/β`: perimeter. Hölder over the three orientation classes (time axes `0,1,2`) costs only the factor `3`.
Obstruction: (K4) tilts are fixed vectors in the temporal-gauge frame of each bond; relative frames of different bonds are the spatial links of that gauge (Haar-distributed under the residual time-independent gauge group), and (K4) holds only for field-independent tilts (the Schatten step needs a fixed unitary `S`; a slice-dependent translation keeps `‖L_t‖_2 = ‖L‖_2` but not `‖·‖_{2n}`). Gauge-invariant output of (K4) is limited to norms of telescoped single-bond sums (K5). Coherent multi-bond sums need a smooth gauge: Lemma G (§5).

---

## 4. Deterministic lemmas

### 4.1 Proposition 4.1 (optimal fat surface)

`w* := dGj` (2-cochain). Then `∂w* = j`, `‖w*‖² = V_1(C) = min{‖w‖²: ∂w = j}`.
Proof. `ĵ(0) = 0`, `|ĵ(k)| ≤ C|k|` ⇒ `Gj ∈ ℓ²`. `∂dGj = (Δ − d∂)Gj = j − dG∂j = j`. `‖w*‖² = ⟨Gj,∂dGj⟩ = ⟨Gj,j⟩`. `∂(w − w*) = 0` ⇒ `⟨w*, w−w*⟩ = ⟨Gj, ∂(w−w*)⟩ = 0` ⇒ `‖w‖² = ‖w*‖² + ‖w−w*‖²`. ∎
Flat surface: `‖1_{S_flat}‖² = d²`; `V_1(d)/d² < 4G_3(0)/d`.

### 4.2 Lemma 4.2 (dyadic remainder)

Path `q = (e_1,…,e_m)`, signed Lie coordinates `a_i` (fixed gauge), `P(q) = Π_i e^{a_i}`, `A(q) = Σ a_i`, `δ(q) = ‖P(q) − 1 − A(q)‖_op`.
(i) `q = q_1q_2` ⇒ `δ(q) ≤ δ(q_1) + δ(q_2) + (|A(q_1)| + δ(q_1))(|A(q_2)| + δ(q_2))`.
(ii) `δ(e) ≤ (e^π−1−π)π^{−2}|a_e|² ≤ 2|a_e|²`.
(iii) Binary splitting tree `Q` of a path of length `n` (`m → ⌈m/2⌉, ⌊m/2⌋`), `κ := max_{q∈Q}|A(q)|²/|q|`. If `4κnL²_n ≤ 1`, `L_n := ⌈log₂n⌉ + 1`, then `δ(q) ≤ 2κ|q|L_{|q|}` for all `q ∈ Q`; in particular `δ ≤ 2κnL_n`.
Proof. (i) `P_1P_2 − 1 − A_1 − A_2 = (P_1−1−A_1) + (P_2−1−A_2) + (P_1−1)(P_2−1)`, `‖P_i − 1‖ ≤ |A_i| + δ_i`. (ii) `‖e^a − 1 − a‖ ≤ e^{|a|} − 1 − |a|`, `(e^x−1−x)/x²` increasing. (iii) Induction: `δ(m_i) ≤ 2κm_iL_{m_i} ≤ √(κm_i)` (hypothesis), `L_{m_i} ≤ L_m − 1`, `√(m_1m_2) ≤ m/2`: `δ(m) ≤ 2κm(L_m−1) + 4κ√(m_1m_2) ≤ 2κmL_m`. ∎
For `C`: `n = 4d`, `#Q ≤ 8d − 1`, `δ_C ≤ 8κdL_d`, `1 − ½TrU(C) = ½‖A_C + R_C‖² ≤ ½(|A_C| + δ_C)²`.
Open subpaths of the square: `⟨1_q,G1_q⟩ ≤ 2G_3(0)|q|` (parallel edges of `q` lie on `≤ 2` lines; Prop 1.1(i)).

---

## 5. The missing lemma and what it implies

### 5.1 Lemma G (missing)

Box `B ⊃ C` of side `2d+2`. There is a measurable gauge `U ↦ g_B(U)` on `B` such that the Lie coordinates `a` of `U^{g_B}` on links of `B` satisfy, for all `s: links(B) → ℝ³`,
`log E_μ exp⟨s,a⟩ ≤ (σ_G²/2β)⟨s,Gs⟩ + K_0`, `σ_G, K_0` absolute.
Joint form G_V(σ'): boxes `B_y` (`y` in a class `S = c + Rℤ⁴`, `R | N`, `2d+2 ≤ R ≤ 4d+4`; such `R` exists for `N = 32·3^i`), each with its own gauge:
`log E_{μ_β} exp Σ_{y∈S}⟨s_y,a^{(y)}⟩ ≤ (σ_G²/2β)Σ_{y∈S}⟨s_y,Gs_y⟩ + K_V`, `K_V ≤ Vσ'`.
Minimal form actually used: `s ∈ {u1_q: q ∈ Q_y, u ∈ ℝ³}` (dyadic subpaths of `C_y`, incl. `C_y` and single links).
Status. Gaussian (one loop, Feynman gauge): equality with `σ_G = 1`, `K_0 = 0` (single box). Landau-type gauge [H]: propagator `(δ − kk/k²)/k² ≤ 1/k²`. Temporal gauge: false (`(δ_{ij} + k_ik_j/k_0²)/k²` unbounded by `C/k²`). (K4) is the analogue with `G` replaced by `1` for temporal increments only (§3).

### 5.2 Theorem 5.1 (pure gauge, single loop; conditional on Lemma G under `μ_β`)

`κ_K := K log β/β`, `K := 6.1σ_G²`, `0 < η ≤ 1`. If `16dL_d²κ_K ≤ 1`:
`E_{μ_β}[1 − ½TrU(C)] ≤ (1+η)(3σ_G²(1+K_0')/(2β))V_1(d) + (1+η^{−1})·32K²d²L_d²(log β)²/β² + 96e^{K_0}d/β²`, `K_0' = 0` if `K_0 = 0`, else `K_0' = 2K_0 + 2 log 2 + 1`.
⇒ `E_{μ_β}[1−½TrU(C)] ≤ (1+ε)6G_3(0)σ_G²(1+K_0')d/β` for `d ≤ c_ε β/(σ_G⁴L_d²(log β)²)`, i.e. `d_max ≍ β/(log β)⁴`.
Proof. Good event `𝒢`: `|A(q)|² ≤ κ_K|q|` for all `q ∈ Q`. Per component `u·A(q)`: proxy `v_q = σ_G²⟨1_q,G1_q⟩/β ≤ 2σ_G²G_3(0)|q|/β`; `P(|A(q)|² > κ_K|q|) ≤ 6e^{K_0}exp(−κ_K|q|/(6v_q)) ≤ 6e^{K_0}β^{−K/(12σ_G²G_3(0))} ≤ 6e^{K_0}β^{−2}`; union over `≤ 8d` segments. On `𝒢`: Lemma 4.2(iii), `δ_C ≤ 8κ_K dL_d`; `½(|A|+δ)² ≤ ½(1+η)|A|² + ½(1+η^{−1})δ²`. `E|A_C|² ≤ 3v_C(1+K_0')`, `v_C = σ_G²V_1/β` (`K_0 = 0`: `log E e^{λu·A} ≤ λ²v/2` ⇒ `E u·A = 0`, `E(u·A)² ≤ v`; else integrate `P(|u·A|>t) ≤ 2e^{K_0−t²/2v}`). On `𝒢^c`: `1−½Tr ≤ 2`. Prop 1.1(ii). ∎

### 5.3 Theorem 5.2 (event version and `μ_0`; conditional on G_V)

`γ := 16σ_G²G_3(0)/β`, `κ_* := 1/(16dL_d²)`, `Z_{q,y} := β|A(q_y)|²/(4c_q)`, `c_q := 4σ_G²G_3(0)|q|` (`q ≠ C`), `c_C := 2σ_G²V_1(d)` (so `σ_G²⟨1_q,G1_q⟩ ≤ c_q/2`).
(a) On an event `E_P` with `μ_β(E_P^c) ≤ e^{−Vσ'/2}`, for every `q`-type and every real `h ≥ 0`:
`⟨Z_q 1{Z_q ≥ h}⟩ ≤ 9e^{−h} + 2R⁴σ'`.
(b) (P2, linear proxy) on `E_P`: `#{y: β|A_y|²/(8σ_G²V_1) ≥ h}/V ≤ (9e^{−h} + 2R⁴σ')/h`.
(c) (P2/P1 for the holonomy) on `E_P`, with `f_bad := #{y: κ_y > κ_*}/V`:
`⟨1 − ½TrU(C_y)⟩ ≤ (1+η)(4σ_G²V_1/β)(1.35 + 2R⁴σ') + (1+η^{−1})·[4608d³L_d²γ² + 64d²γR⁴σ'] + 2f_bad`,
`f_bad ≤ 128d²L_d²γ(9e^{−κ_*/γ} + 2R⁴σ')`.
(d) `σ' := 8C_{K2}s`. `μ_0` translation invariant ⇒
`E_{μ_0}[1 − ½TrU(C)] ≤ C_P d/β` for `d ≤ c·min{β^{1/2}/L_d, s^{−1/5}L_d^{−2/5}}`, i.e. `d_max(μ_0) ≍ β^{221/1100}(log β)^{−2/5}`.
Proof.
Step 1 (one class, one `q`-type, subset `a ⊂ S`). `e^{2Z} = E_g exp(√(β/c_q) g·A)`, `g ~ N(0,1_3)`; Tonelli, G_V, `σ_G²⟨1_q,G1_q⟩ ≤ c_q/2`: `E e^{2Σ_{y∈a}Z_{q,y}} ≤ e^{K_V}E_g e^{Σ_y|g_y|²/4} = e^{K_V}2^{3|a|/2}`.
Step 2 (product expansion, as `JS@M:179-183`). `(e^Z−1)1{Z≥h} ≤ e^{−h}e^{2Z}`: `E exp Σ_{y∈S}Z1{Z≥h} ≤ Σ_{a⊂S}e^{−h|a|}E e^{2Σ_aZ} ≤ e^{K_V}(1 + 2^{3/2}e^{−h})^{|S|}`.
Step 3 (Hölder over `R⁴` classes). `E exp(R^{−4}Σ_{y∈Λ}Z1{Z≥h}) ≤ e^{K_V}(1+3e^{−h})^{V/R⁴}`.
Step 4 (Markov). Allowance `Vσ'`; union over `≤ 8d` types and integer `h ≤ h_max` (`Z ≤ β(4dπ)²/(4c_{min})`, polynomial) ⇒ failure `≤ e^{−Vσ'/2}` (large `V`); integer → real `h`: factor `e`; `K_V ≤ Vσ'`. This is (a); `h = 0`: `⟨Z_C⟩ ≤ log(1+2^{3/2}) + 2R⁴σ' ≤ 1.35 + 2R⁴σ'`. (b): Markov in `y`.
Step 5 (sites). `x_q := |A(q_y)|²/|q| ≤ γZ_q` (`c_C/|C| ≤ c_q/|q|` by Prop 1.1(ii)). Good site `κ_y ≤ κ_*` ⇒ Lemma 4.2(iii) (`4κ_*(4d)L_d² = 1`) ⇒ `δ_y ≤ 8dL_dκ_y`, `κ_y² ≤ Σ_{q}x_q²`. `⟨Z²1{Z ≤ M}⟩ ≤ ∫_0^M 2⟨Z1{Z≥h}⟩dh ≤ 18 + 4R⁴σ'M`, `M = κ_*/γ` ⇒ `⟨κ_y²1_good⟩ ≤ 8dγ²(18 + 4R⁴σ'κ_*/γ)` ⇒ `⟨δ_y²1_good⟩ ≤ 64d²L_d²·8d(18γ² + 4R⁴σ'γκ_*)`. Bad sites: `1−½Tr ≤ 2`, `f_bad ≤ Σ_q⟨Z_q1{Z_q ≥ κ_*/γ}⟩γ/κ_*`. Combine with `½(|A|+δ)² ≤ ½(1+η)|A|² + ½(1+η^{−1})δ²`, `|A_y|² = (4c_C/β)Z_C`. This is (c).
Step 6 (`μ_0`). (K2): `μ_0(E_P^c) ≤ e^{C_{K2}Vs}μ_β(E_P^c)^{1/2} ≤ e^{−C_{K2}Vs}`. Translation invariance of `μ_0`: spatial periodic; time: the sign unitary `Σ = −1` on slice `0` moves the antiperiodic seam, `ΣD_WΣ` = seam-shifted `D_W`, commutes with `γ_5` ⇒ overlap of the translated field unitarily equivalent ⇒ `p_0(τU) = p_0(U)`; `W_β` translation invariant. Hence `E_{μ_0}f(C_y) = E_{μ_0}⟨f(C_y)⟩_y ≤ sup_{E_P}⟨f⟩ + 2μ_0(E_P^c)`. With `R ≤ 8d`, `γ ≍ β^{−1}`: (c) `≤ C[d/β + d⁵σ'/β + d³L_d²/β² + d⁶L_d²σ'/β]`. ∎
No `e^{CVs}` enters (d) except through the failure probability. The range in (d) is set by the floors `∝ R⁴σ'`, `σ' ≥ 8C_{K2}s`; §6 shows a floor `≍ σ'd⁴/β` is unavoidable for every event at failure `e^{−Vσ'}`.

---

## 6. Intrinsic floors (lower bounds at probability level `e^{−Vσ'}`)

### 6.1 Proposition 6.1 (rough plaquettes; rigorous for `μ_β`)

(i) Wilson weight (`w ≡ 1`), `R_1 := #{p: ‖1−U_p‖ ≥ 1}`: `μ_β(R_1 ≥ m) ≥ (0.8045e^{−12β})^m`, `m ≤ V/16`.
(ii) Collar weight `W_β`, `r = 1/120`, `R_c := #{p: ‖1−U_p‖ ≥ r/4}`: `μ_β(R_c ≥ m) ≥ (c_*e^{−β/8533})^m`, `m ≤ V/16`, `c_* = (w_min/w(1))⁶h > 0`, `w_min = min_{‖1−V‖≤3r/4}w(V)`, `h = [Haar B(r/2) − Haar B(r/4)]/Haar B(r) = 7/64·(1+O(r²))`; [N] `c_* = 3.2·10^{−16}`, `log(1/c_*) = 35.7`.
Proof. `S = {(x,1): x ∈ (2ℤ)⁴}`, `|S| = V/16`: no plaquette contains two links of `S` ⇒ plaquette stars of `S`-links disjoint. `Ω_e := {∃p ∋ e: p rough}` ⇒ `R ≥ Σ_{e∈S}1_{Ω_e}`. Given all links off `S' ⊂ S`, the links of `S'` are independent with density `∝ exp((β/2)Tr(U_eΣ_i S_i))Π_iw(U_eS_i)` (`S_i` staples, `U_{p_i} = U_eS_i` cyclically) ⇒ `μ_β(∩_{e∈S'}Ω_e) ≥ (inf_{env} P(Ω_e|env))^{|S'|}`.
(i): density ratio `≤ e^{12β}`; `P(Ω_e|env) ≥ P(‖1−U_eS_1‖ ≥ 1|env) ≥ e^{−12β}Haar{U: ‖S_1^{−1} − U‖ ≥ 1} = e^{−12β}(1 − 1/3 + √3/(4π)) = 0.8045e^{−12β}`.
(ii): admissible set `A = ∩_iB(S_i^{−1}, r)`. Case 1: some `U ∈ A` with all `‖1−US_i‖ < r/4`. Then `B(U,r/2) ⊂ A`, and on `B(U,r/2)∖B(S_1^{−1},r/4)`: `‖1−U'S_1‖ ≥ r/4`, all `‖1−U'S_i‖ ≤ 3r/4` (bi-invariant chordal metric). `Haar(A) ≤ Haar B(r)`; `sup_A` density `≤ e^{6β}w(1)⁶` (`w` positive type ⇒ `w ≤ w(1)`); `inf` on the good set `≥ e^{6β − (27/16)βr²}w_min⁶`; `w > 0` on `‖1−V‖ ≤ 3r/4` (supports `B(1,r/2)`, `B(V,r/2)` overlap: `2sin(θ/4) < r/2` there). Hence `P(Ω_e|env) ≥ e^{−(27/16)βr²}(w_min/w(1))⁶h = c_*e^{−β/8533}`. Case 2: every `U ∈ A` has some `‖1−US_i‖ ≥ r/4`: `P(Ω_e|env) = 1`. ∎
Consequence. If `μ_β(E^c) ≤ e^{−Vσ'}` and `E ⊂ {R ≤ ρV}`, then `ρ ≥ σ'/(12β + 0.218) − 1/V` (Wilson), `ρ ≥ σ'/(β/8533 + 35.7) − 1/V` (collar). Any rank count charging fibre dimension `12` per site whose plaquette chord exceeds a threshold `≤ r/4` (resp. `≤ 1`) has error `≥ 12ρV` on some configurations of `E`; `≤ εVt⁴` forces
`t ≥ t_floor := (12σ'/(ε(β/8533 + 35.7)))^{1/4}`, with `σ' ≥ s` ⇒ `t_floor ≳ ε^{−1/4}β^{−1/2−1/880}`.
This makes `OS@M:65-68` (Correction 3) rigorous for `μ_β`; the floor is independent of `ℓ` and of perimeter vs area. For `μ_0` a lower comparison `μ_0 ≥ e^{−CVs}μ_β` is not available [H: same conclusion].

### 6.2 Proposition 6.2 (coherent background; rigorous in the Gaussian model)

`ν_β`: Feynman-gauge Gaussian on the `N⁴` torus (`k ≠ 0`), precision `β(d*d + ∂∂*)` per colour, `A_y := ⟨j_y,a⟩`, loops in plane `(1,2)`. For `d³σ' ≥ 24·4G_3(0) = 24.3`:
`ν_β(#{y: |A_y|² ≥ σ'd⁴/(2β)} ≥ (½ − 2d/N)V) ≥ ½e^{−Vσ'}`,
`N ≥ N_0(d)` (so that the torus sum `V_1^{(N)} < 4G_3(0)d`; Riemann sum of the bounded continuous `|ĵ|²/k̂²`).
Proof. `b_2(x) = F_0s(x_1)` (colour 1), `s` triangle wave on `ℤ_N` (`s(x+1)−s(x) = ±1`, `Σs = 0`), `b_μ = 0` else: `(db)_{(x;1,2)} = ±F_0`, other components `0`, `∂b = 0` ⇒ `⟨b,(d*d+∂∂*)b⟩ = F_0²V`. `A_y(b) = F_0d(s(y_1+d) − s(y_1)) = ±F_0d²` off the kinks (fraction `≥ 1 − 2d/N`). Cameron–Martin, `E = −E`: `ν(E + b) = e^{−βF_0²V/2}∫_E cosh(β⟨Qb,a⟩)dν ≥ e^{−βF_0²V/2}ν(E)`. `E := {#{y: |A_y(a)| > F_0d²/2} ≤ V/2}`; `E|A_y|² = 3V_1^{(N)}/β` ⇒ `ν(E^c) ≤ 24V_1/(βF_0²d⁴) ≤ ½` for `F_0² ≥ 48V_1/(βd⁴)`. `βF_0²/2 := σ'`, Prop 1.1(ii). ∎
Consequence. In the Gaussian model, an event of failure `< ½e^{−Vσ'}` cannot bound `⟨|A_y|²⟩` below `≍ σ'd⁴/β`: the floor `(dl)²σ/β` of (K1) has the correct power of `d`; perimeter-type site-average events exist only for `d ≲ σ'^{−1/3}`; with `σ' ≥ s` (forced by (K2)): `d ≲ s^{−1/3} = β^{221/660}`. SU(2): same configuration `e^{ib_e σ_3}`, cost `(β/2)F_0²V(1+o(1))` [H].
Hence the target "(P2) removing the site-average floor at failure `e^{−cVσ'}`" is false in the Gaussian model; achievable: (b)/(c) of Thm 5.2, floor in `⟨|A_y|²⟩`: `≍ d⁵σ'/β` (upper, conditional, box colouring `R⁴`) vs `≍ d⁴σ'/β` (lower, Prop 6.2).

---

## 7. Routes (ii), (iii)

(ii) Reflection positivity: gauge sector only (K6); (K4) already is the RP/transfer argument, and its loss is §3.1. With `p_0`: joint RP open (K6). Chessboard estimates bound probabilities of local patterns, not Gaussian fluctuation sizes; not pursued.
(iii) Brascamp–Lieb [H]: in a fixed gauge on a box of side `L`, `Hess(action) ≥ β[M_U − C max_{p∈B}‖1−U_p‖] − C_Haar`, `λ_min(M_U) ≍ L^{−2}` (Dirichlet). Needs `C max‖1−U_p‖ ≤ cL^{−2}` and `C_Haar ≤ cβL^{−2}`; collar gives only `max ≤ 1/120` ⇒ `L = O(1)`; conditioning on `max ≤ L^{−2}` is a non-convex constraint in link coordinates. Missing ingredient identical in substance to Lemma G.

---

## 8. Consequence for Lemma C* (`ℓ`, `t`)

Inputs: `OS@M:46-61` (area: `ū = ℓu_0`, coarse window `[u_0, t_0/ℓ]`, no gain below `u_0`), `LMC@M:170-175` (`ℓ ≤ ℓ_max ≍ ε^{1/2}(β/log β)^{1/4}`, `t_lo = K^{1/4}ε^{−1/2}ℓβ^{−1/2−1/1760}`), §6.1 (`t_floor`).
(C*i) (fine ↔ `D_c`, Prop 5 route): binding constraints are coercivity (`a_* ≍ u_0`, first order) and `t_lo`; the holonomy term `⟨h⟩ ≤ Cℓ²/β(1+ℓ/H)²` → `Cℓ/β + Cℓ⁵σ'/β` under G_V ([H]: Thm 5.2 adapted to the loops `L_{xy}`, `≤ 8` straight pieces of length `≤ ℓ`, `V_1(L_{xy}) ≤ 64G_3(0)ℓ`; not written out) is not binding. No change.
(C*ii)/coarse chain [H, transcription of `OS@M:54-58` with `β̄ := β/(C_Pℓ)` in place of `β/ℓ²`, valid for `ℓ ≲ σ'^{−1/3}` by §6.2]: `ū ≍ ℓ^{1/2}u_0`, coarse window `[u_0ℓ^{−1/2}, t_0/ℓ]`.
With `t_lo(ℓ)` of LMC: `u_0ℓ^{−1/2} = t_lo(ℓ)` ⇒ `ℓ* ≍ ε^{1/3}(log β)^{1/3}β^{1/2640}`, `t* ≍ u_0(ε log β)^{−1/6}β^{−1/5280}`.
With an `ℓ`-independent rank floor (`t_floor`, §6.1, `σ' = σ`): `t_floor = (102396/ε)^{1/4}β^{−1/2−1/1760}(1+o(1))`, `ℓ ≍ (u_0/t_floor)² ≍ ε^{1/2}(log β)β^{1/880}/320`.
Net: area → empty window below `u_0`; perimeter (Lemma G_V + (C*ii)) → `[t*, u_0]`, ratio `u_0/t* ≍ K^{−1/12}(ε log β)^{1/6}β^{1/5280}` (current `t_lo`) or `u_0/t_floor = (log β)^{1/2}β^{1/1760}ε^{1/4}/17.9` (ideal floor). Both asymptotic only; the lower end is fixed by §6.1 at `≍ β^{−1/2−1/1760}`, not by perimeter vs area.
