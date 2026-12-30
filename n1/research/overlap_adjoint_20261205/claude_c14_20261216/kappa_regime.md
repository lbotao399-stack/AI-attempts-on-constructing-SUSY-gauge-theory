Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Heuristic regime check; not a proof. Input main 26b129885a391399e506eb9781f6badb5f4d6e26.

# κ-regime check for C14 (adjoint overlap): frontier.md §5.0(b)

Keys as in `frontier.md`: `M` = main `26b1298`, `OA` = `n1/research/overlap_adjoint_20261205/` at `M`, `CF` = `n1/research/chiral_flow_20261216/` at `M`, `TB` = `n1/research/transport_bounds_20261216/` at PR #597 head `8f2aedb`.
[H] marks a heuristic (non-rigorous) step. Unmarked steps are algebra or standard perturbative facts.

## 0. Conventions

- `a=1/N`, `L=1`, `V=N^4`, `β=4/g_0²`, SU(2), `N_c=2`.
- Half overlap `D=(1+V_ov)/2`, `a D_ov = 2ρ D` (`ρ` = fixed kernel mass parameter). For a near-zero pair `D_ov ψ = iμψ`:
  `√v = aμ/(2ρ) + O(a³μ³)`, `z := N√v = μ/(2ρ) + O(N^{-2})`.
- Mass: `D + m(1-D) = (a/2ρ)[(1 - a m_q/2ρ) D_ov + m_q]`, `m_q = 2ρ m/a = 2ρ N m`.
  Per quartet `v + m²(1-v) = (a/2ρ)²(μ² + m_q²) + O(a⁴)`.
- Blocking: `b=N/32`, `x_b = 2/(b+1) = 64/(N+32)`, `x_b N → 64`; blocked length `ℓ = 1/32`.

## 1. One- and two-loop map β ↔ aΛ

1.1 Coefficients (`μ dg/dμ = -b_0 g³/16π² - b_1 g⁵/(16π²)² - …`), one adjoint Majorana = half a Dirac adjoint:
- `b_0 = (11/3)N_c - (1/2)(4/3)N_c = 3N_c = 6`.
- `b_1 = (34/3)N_c² - (1/2)[(20/3)N_c·N_c + 4N_c·N_c] = (34/3 - 16/3)N_c² = 6N_c² = 24`.
- `b_1/(2b_0²) = 1/3`.
(General two-loop formula: W. E. Caswell, Phys. Rev. Lett. 33 (1974) 244; D. R. T. Jones, Nucl. Phys. B 75 (1974) 531.)

1.2 Lattice Λ (any mass-independent scheme, `b̂_i = b_i/(16π²)^{i+1}`):
`aΛ = (b̂_0 g_0²)^{-b_1/(2b_0²)} exp[-1/(2 b̂_0 g_0²)] (1 + O(g_0²))`,
`1/(2b̂_0 g_0²) = 16π²β/(2·6·4) = π²β/3`, `b̂_0 g_0² = 3/(2π²β)`,
`aΛ = e^{-π²β/3} (2π²β/3)^{1/3} (1 + O(1/β))`.

1.3 Inversion, `ℓ_a := log(1/(aΛ))`:
`π²β/3 = ℓ_a + (1/3) log(2π²β/3) + O(1/β)`,
`β = (3/π²) ℓ_a + (1/π²) log(2ℓ_a) + O(log ℓ_a/ℓ_a)`.
General `SU(N_c)` form: `β = 2N_c/g_0² = (N_c b_0/(4π²)) ℓ_a + (N_c b_1/(8π² b_0)) log(2ℓ_a)`; at `N_c=2`: `3/π²`, `1/π²`.

1.4 Scheme independence. `g'^{-2} = g^{-2} + s_0 + O(g²)` ⇒ `Λ'/Λ = exp(-8π² s_0/b_0)`: constant. `b_0, b_1` are universal (first two coefficients of the bare lattice β-function). Hence the coefficients `3/π²` (of `log N`) and `1/π²` (of `log log N`) are independent of scheme, of `ρ`, and of the β-independent collar `w` (`OA/gauge_weight.md@M:45-56`: `W_β = e^{(β/2)Tr U} w(U)`, `w` smooth, β-independent; `-log w(U_p) = const + c_w(2 - Tr U_p) + …` shifts `β → β + 2c_w`). All of these change only the `O(1)` term. [H: the support constraint of `w` is assumed not to change the universality class.]

1.5 Box scale at `a=1/N`, `L=1`, `β = κ log N`:
`ΛL = N aΛ = C N^{1-κπ²/3} (2π²κ/3)^{1/3} (log N)^{1/3} (1 + o(1))`.
`κ_c = 3/π² = 0.303964…`, `2/π² = 0.202642…`, `1/π² = 0.101321…`.
At `κ = κ_c` exactly: `ΛL ~ (log N)^{1/3} → ∞`.

1.6 Critical (matched) trajectory:
`β_N = (3/π²) log N + c log log N + β_* + o(1)`, `c = 1/π²`,
`ΛL = 2^{1/3} e^{-π²β_*/3} (1 + O(log log N / log N))`, `κ_N := β_N/log N = 3/π² + (1/π²)(log log N)/log N + O(1/log N) → 3/π²`.

1.7 Wilson benchmark `β = 4 log N` (`κ = 4`): `ΛL ~ N^{1-4π²/3} = N^{-12.159…}` (agrees with `n1/research/cliff40_20261126/17/all_depth_calendar_induction.md@M:445-498`, Theorem 3, exponent `< -12`).

## 2. What the repo fixes about κ

2.1 Overlap C14 notes: "`β/log N` in a fixed compact positive interval", no interval named:
`TB/README.md:15`, `TB/terminal.md:102`, `OA/overlap_weighted_marks_dec16.md@M:15-16`, `OA/source_columns_conditional_box.md@M:53`, `n1/research/joint65_20261211/overlap_current_hierarchy_dec12_second.md@M:43-45`, `…/wilson_current_mass_response_dec12_second.md@M:11`, `…/reviews/wilson_centered_mass_disk_review_20261212.md@M:49`; frontier §1.2 "constants may depend on the compact κ interval".
2.2 Explicit intervals used elsewhere on the overlap route: `β_N = 4 log N/K_0`, `K_0 ∈ [1,2]` ⇒ `κ ∈ [2,4]` (`OA/full_source_legendre_axial_dec07.md@M:204`, `OA/ward_mass_calibrated_domains.md@M:11`). Entirely in `κ > 3/π²`.
2.3 Wilson route: `β = 4 log N` benchmark (`TB/README.md:114-116` concerns Wilson–Majorana Ward signals, Issue #270, not the overlap C14 scalars); B08 refinement uniform for `β ≥ 4` hence every `β_N = 4 log N/K_0`, `K_0 > 0` fixed (`n1/milestones/B08_refinement_1_5.md@M:41`, `catalog.md@M:3272,3347`); D03/D08/E07 sequences `β_N = 4 log N`, "not asserted to be the Ward-critical Wilson trajectory" (`catalog.md@M:6409,6794,7807`).
2.4 Slope `3/π²` already recorded: `cliff40/17/all_depth_calendar_induction.md@M:427-498` (Lemma 4.1 `s_SYM = 3/π²`; Theorem 3 conditional obstruction for `4 log N` at fixed physical period; a positive drift `η ≤ 1/2` per step absorbs the two-loop term), `cliff40/20/same_witness_closure_and_gate_matrix.md@M:304-306` (NC1 slope mismatch), `CF/README.md@M:22-23` ("`g_N² = 1/log N` fails the fixed-input test"). No repo file found computing `c = 1/π²`.
2.5 Ledger:
- C14 acceptance (1)–(3) (`catalog.md@M:5509-5514`): no coupling trajectory. Gap text `:5520-5522`: "mass domain containing the interacting critical trajectory" (mass, not coupling).
- C16 (`:5869-5875`): item 3 "an arbitrarily chosen logarithmic coupling path alone is insufficient"; "coefficient six supplies a perturbative guide".
- B09 overlap remaining condition (`:3692`): "a matched physical interaction scale … on that trajectory remain open".
⇒ No milestone fixes κ for C14; C16 and B09 require a matched trajectory (1.6); C14 is to be used on it via B09.

## 3. Condensed regime `ΛL ≫ 1` (`κ < 3/π²`, or `β_N` below 1.6)

3.1 Finite-volume form [H]. SU(2) N=1 SYM: `U(1)_R → Z_4` (anomaly) `→ Z_2` (condensate), two vacua `⟨λλ⟩ = ±Σ`, mass gap, no Goldstone modes. For `ΛL ≫ 1`, unit volume, θ = 0 (Pfaffian `≥ 0`), sectors summed (method of H. Leutwyler, A. Smilga, Phys. Rev. D 46 (1992) 5607):
`Z(θ, m_q) ∝ Σ_{k=0,1} exp[Σ̂ m_q cos((θ+2πk)/2)] · e^{V f_an(m_q²)}`, `Σ̂ := ΣL⁴ ~ (ΛL)³`,
`Z(m)/Z(0) = cosh(2ρNΣ̂ m) · exp(V α'_N m² + O(m⁴))`, even in `m`, consistent with `∏_l[v_l + m²(1-v_l)]`.
Corrections: `e^{-M_gap L}`, domain walls `e^{-σ_w L³}`.

3.2 Sector split, `x := 2ρNΣ̂m`, `Z_ν = (2π)^{-1}∫_0^{2π} e^{-iνθ} 2cosh(x cos(θ/2)) dθ`, `cos²(θ/2) = (1+cos θ)/2`:
`Z_0(m)/Z_0(0) = 1 + x²/4 + …`, `Z_{±1}(m)/Z_0(0) = x²/8 + …` (numerically checked to `10^{-7}`).
⇒ `P_2/P_0 = V α'_N + (2ρNΣ̂)²/2`, condensate part split equally: neutral `S_N` ≈ exact-zero one-mark `S_0` ≈ `(2ρNΣ̂)²/4`.
Index: `dim ker D = 4|ν|` ⇒ one zero quartet per `|ν|=1`, weight `m²` ✓.

3.3 `R_1`. With `α'_N = α_N + O(q²) + O(1/β)` (UV part; `R_j - L_j = α_N^j/j! + O(q²)`, `OA/overlap_fine_susceptibility_dec14.md@M:76-90`):
`R_1 = P_2/(V P_0) = α'_N + 2ρ² Σ̂²/N²`,
`L_1 ≈ 2ρ²Σ̂²/N² + O(1/β)` [H],
`Σ̂²/N² ~ (ΛL)⁶/N² = C N^{4-2κπ²} (log N)²`.
Higher `j`: `P_{2j}/P_0 = Σ_{i≤j} (Vα'_N)^{j-i}/(j-i)! · (2ρNΣ̂)^{2i}/(2i)!` ⇒
`R_j = Σ_{i≤j} α'^{j-i}_N/(j-i)! · (2ρΣ̂/N)^{2i}/(2i)!`. Bounded ⇔ `Σ̂/N` bounded, every `j`.
Exact boundary: `(ΛL)⁶/N² = C N⁴ e^{-2π²β} β²` bounded ⇔
`β_N ≥ (2/π²) log N + (1/π²) log log N - C`.
⇒ linear `β = κ log N`: (F) bounded iff `κ > 2/π²` (at `κ = 2/π²`: `R_1 - α'_N ~ (log N)²`); for `κ > 2/π²` also `L_j → 0`, i.e. convergence to the free comparator, rate `N^{4-2κπ²}(log N)² + O(1/β) + O(q²)`.
Correction to 5.0(b): "(F) needs `κ ≥ 2/π²`" → `κ > 2/π²`.

3.4 `M_1` (`OA/overlap_weighted_marks_dec16.md@M:49-57`). Mark law `π_1` ⇒
`M_1 = x_b² E_0 Σ_l χ(z_l)(1-v_l)/v_l + (zero-quartet one-mark sector) = x_b² N² [E_0 Σ_l χ(z_l) z_l^{-2} + …]`.
- Free-like modes `z ≳ 1`: `Σ χ(z)z^{-2}` with density `~z³`, `∫ z³ z^{-6}(1+log z)² dz < ∞` ⇒ `O(1)`.
- Low modes [H, Banks–Casher scale]: spacing `~1/Σ̂ ≪ 1` ⇒ `χ = 1` on them; their total from 3.2: `x_b²(S_N + S_0) ≈ x_b²(2ρNΣ̂)²/2 → 4096·2ρ²Σ̂²`.
`M_1 ≈ 4096[c_free + 2ρ²Σ̂²] ~ (ΛL)⁶ = C N^{6-2κπ²}(log N)²`.
Higher: `M_j ≈ (128ρΣ̂)^{2j}/(2j)! ~ (ΛL)^{6j}`; window marks `B_q(x_b, δ) ~ (ΛL)^{6q}` (same `x_b² N²/z²` weight on `z < 64/√δ`).
Cyclic quotient (`CF/chiral/mass_quotient.md@M:44-48`): per quartet `r_k(v,s) = v coth² t ≍_k v + s²(1-v)` (`t ≈ y` for `y ≪ 1`, `coth t → 1` for `y ≫ k`), `s = εx_b` ⇒ `m_q → 128ρε` ⇒ `Z_k(εx_b)/Z_0 ~ cosh(c_k ε Σ̂) ~ exp(c_k ε (ΛL)³)` [H].
Boundary for all three: bounded (up to `β^{1/220}`) ⇔ `ΛL` bounded ⇔
`β_N ≥ (3/π²) log N + (1/π²) log log N - C`;
linear: iff `κ > 3/π²` (at `κ = 3/π²`: `M_1 ~ (log N)²`, `Z_k ~ N^{cε}`).
Correction to 5.0(b): "(T) needs `κ ≥ 3/π²`" holds for the spectral sufficient scalars `M_j, B_q, Z_k`, with `κ > 3/π²` strict.

3.5 `T(1)` itself (`TB/terminal.md:16-27`: mass `x_b P(1-D)`, `P = Q*Q`, not `m(1-D)`).
First coefficient (`OA/terminal_quadratic_response.md@M:26-36`): `(1/4)E_0‖Q(D^{-1}-1)Q^T‖²_HS + ∫_{dim ker D=4} … det_H(QΠ_0Q^T)^{1/2}`.
Low-mode part, `D^{-1} ⊃ Σ_l φ_l χ_l^*/λ_l`, `|λ_l| = z_l/N`:
`x_b²‖QD^{-1}_{low}Q^T‖²_HS ≈ x_b² N² Σ_l ‖Qφ_l‖²‖Qχ_l‖² z_l^{-2} + (off-diagonal)`.
[H_T] For `ΛL ≫ 32` the low modes are delocalized with correlation length `1/Λ`, and the transport inside `Q` decorrelates beyond `1/Λ`. A block sum is then incoherent over `(Λℓ)⁴` patches:
`(Qφ)(B) = b^{-2} Σ_{x∈B} φ_lat(x) ~ b^{-2}·(b⁴Λ⁴/N⁴)^{1/2}·(N/Λ)⁴·N^{-2} = Λ^{-2}`,
`‖Qφ_l‖² ~ 32⁴ Λ^{-4} = (32/ΛL)⁴`.
⇒ `T_1^{low} ~ 4096 (32/ΛL)⁸ · 2ρ²Σ̂² ~ 32⁸ (ΛL)^{-2}`; off-diagonal terms carry an extra `1/n`, `n = 12·32⁴`, times `(log Σ̂)²`.
High modes: transported propagator confined to `|x-y| ≲ 1/Λ`: `Σ_{y∈B} G ~ N/Λ` (free: `~ b`) ⇒ `T_1^{high} ~ (32/ΛL)² T_1^{free}`.
Gauge-invariant cross-check [H]: block-smeared bilinear `O_B`, physical mass `64·2ρ`, `⟨O_B⟩_± ~ ±Σ̂(Λℓ)^{-4}` per unit volume ⇒ `log T(1) ≈ log cosh(c·32⁴/(ΛL))`, whose square matches `T_1^{low}`.
⇒ [H] `T(1) → 1` as `ΛL → ∞`. `sup_{ΛL} T(1) < ∞`, independent of `N` (`T_1` peaks near `ΛL ~ 32`, of order `4096·32⁶`).
Hence in the condensed regime `T(1)` is expected bounded. Only the spectral sufficient scalars of 3.4 diverge, because they drop the projection weights `‖Qφ_l‖²`.

## 4. Free regime `κ > 3/π²`

4.1 Box coupling: `β(L) = β - (3/π²) log N - (1/π²) log(β/β(L)) + O(1)`,
`g²(L) = 4/β(L) = 4/[(κ - 3/π²) log N] · (1 + O(1/log N))`, `ΛL = C N^{-(κπ²/3 - 1)}(log N)^{1/3} → 0`.
4.2 `R_1` [H for the band estimate]:
`R_1 - α_N = O(q²)` (proved part) `+ L_1`, `L_1 ≈ V^{-1}Σ_{v≤1/β} 1/v ≈ 3(2ρ)²∫_{|p|≲2ρ/√β} d⁴p/((2π)⁴ p²) = O(1/β)`,
physical modes `O(N^{-2})`, instantons `(ΛL)^{b_0}/N² = (ΛL)⁶/N²`.
⇒ `R_1 → α_N` at rate `O(q²) = O((log log N)²/log N)`, set by the UV coupling `g_0² = 4/(κ log N)`, not by `g²(L)`. Consistent with asymptotic freedom.
4.3 `M_1 = M_1^{free} + O(g²(L)) + O((ΛL)⁶)`, `T(1) = T^{free}(1) + O(g²(L))`, rate `1/((κ - 3/π²) log N)` [H]. Unit-box limit Gaussian. 5.0(b) third bullet confirmed.

## 5. Status of (F) and (T) by regime

Exact boundaries in terms of `β_N` (all [H], constants `C` scheme-dependent):
- `B_F: β_N = (2/π²) log N + (1/π²) log log N + O(1)` ⇔ `ΛL ≍ N^{1/3}`.
- `B_T: β_N = (3/π²) log N + (1/π²) log log N + O(1)` ⇔ `ΛL ≍ 1`.

| trajectory | `ΛL` | (F) `R_j` bounded | (F) `L_j → 0` | `M_j, B_q, Z_k` bounded | `T(1)` bounded | unit-box limit |
|---|---|---|---|---|---|---|
| `κ < 2/π²` | `≫ N^{1/3}` | false | false | false | true [H_T] | trivial (`T → 1`) |
| `κ = 2/π²` | `~N^{1/3}(log N)^{1/3}` | false (`(log N)²`) | false | false | true [H_T] | trivial |
| `2/π² < κ < 3/π²` | `→ ∞` | true | true | false | true [H_T] | trivial |
| `κ = 3/π²` | `~(log N)^{1/3}` | true | true | false (`(log N)²`) | true [H_T] | trivial (slowly) |
| `B_T` (1.6) | fixed | true | true | true (constants `~(ΛL)^{6j}`, `exp(cε(ΛL)³)`) | true | interacting |
| `κ > 3/π²` | `→ 0` | true | true | true | true | free, rate `1/log N` |

Consequences for the repo statement "uniform for `β/log N` in a fixed compact positive interval `I`" [H]:
- (F): expected false iff `I ∩ (0, 2/π²] ≠ ∅`.
- (T) via `M_j`, `B_q`, `Z_k(εx_b)`: expected false iff `I ∩ (0, 3/π²] ≠ ∅`.
- (T) itself: not expected false on any `I` [H_T]. Correction to 5.0(b): proving it for `κ ≤ 3/π²` needs the overlaps `‖Qφ_l‖²` (decoupling of block-smeared gluino sources), not spectral windows.
- `I ⊂ (3/π², ∞)`, e.g. `κ ∈ [2,4]` (2.2) or `κ = 4`: everything is expected true, and the limit is free. On linear trajectories `κ_N` is constant, so `κ_N = 3/π²` is not the matched trajectory: it lies in the trivial regime by the `(log N)^{1/3}` factor.
- Target (C16 item 3, B09 `:3692`): `β_N = (3/π²) log N + (1/π²) log log N + β_* + o(1)`, with `ΛL = 2^{1/3}e^{-π²β_*/3}` fixed. It lies on `B_T` and is not of the form `κ log N` with constant `κ`. A C14 statement compatible with B09 should be uniform in `N` along `B_T`, with constants allowed to depend on `β_*` (equivalently `ΛL`). Requiring uniformity in `β_*` over a non-compact range is again false for `M_j, B_q, Z_k` by 3.4.
